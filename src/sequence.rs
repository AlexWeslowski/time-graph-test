#![allow(unused_imports)]

extern crate divisors;
extern crate num;
extern crate primes;
extern crate std;

use ahash::{AHasher, AHashMap, AHashSet, HashSetExt, RandomState};
use bit_vec::BitVec;
use fixedbitset::FixedBitSet;
use function_name::named;
use hashbrown::HashMap;
use lazy_static::lazy_static;
use num::integer::lcm;
use num::rational::Ratio;
use num::rational::Rational64;
use num_primes::Factorization as NumPrimesFactorization;
use prime_factorization::Factorization as PrimeFactorization;
use primes::{Sieve, PrimeSet};
use std::cmp::{max, min};
use std::collections::{BTreeSet, HashSet};
use std::result::Result;
use std::sync::{Arc, Mutex, RwLock};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use time_graph_macros::instrument;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Factor {
    i: u32,
    exp: u8,
}

macro_rules! generate_map {
    ($struct_name:ident, $key_type:ty, $value_type:ty) => {
        
        //#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq)]
        #[derive(Debug, Clone, PartialEq)]
        pub struct $struct_name {
            keys: Vec<[u32; 2]>,
            values: Vec<$value_type>,
            pub max_capacity: usize,
            pub resizeable: bool,
        }

        impl $struct_name {
            pub fn new(sz: usize, maxcapacity: usize, resize: bool) -> Self {
                $struct_name {
                    keys: vec![[0, 0]; sz + 1],
                    values: Vec::with_capacity(sz + 1),
                    max_capacity: maxcapacity,
                    resizeable: resize,
                }
            }
            
            pub fn keys_len(&self) -> usize {
                return self.keys.len();
            }
            
            pub fn values_len(&self) -> usize {
                return self.values.len();
            }
            
            pub fn insert(&mut self, n: $key_type, vec: Vec<$value_type>) {
                let i = self.values.len();
                if i < self.max_capacity {
                    let un = n as usize;
                    for val in vec {
                        self.values.push(val);
                    }
                    let j = self.values.len();
                    if self.resizeable && un > self.keys.len() - 1 {
                        self.keys.extend(vec![[0, 0]; 131072]);
                    }
                    self.keys[un] = [i as u32, j as u32];
                }
            }
            
            pub fn contains_key(&mut self, n: $key_type) -> bool {                
                let un = n as usize;
                if self.resizeable && un > self.keys.len() - 1 {
                    self.keys.extend(vec![[0, 0]; 131072]);
                } else if !self.resizeable && un > self.keys.len() - 1 {
                    return false;
                }
                return self.keys[un][0] != 0;
            }
            
            pub fn get(&self, n: $key_type) -> &[$value_type] {
                let i: usize = self.keys[n as usize][0] as usize;
                let j: usize = self.keys[n as usize][1] as usize;
                return &self.values[i..j];
            }
        }
    }
}

generate_map!(MapI32, u32, i32);
generate_map!(MapU32, u32, u32);
generate_map!(MapFactor, u32, Factor);
generate_map!(MapI64, u64, i64);
generate_map!(MapU64, u64, u64);


pub struct Sequence
{
    pub min_factors_len: usize,
    pub max_factors_len: usize,
    pub capacity: usize,
    capacity_sqrt: u32,
    half: Ratio<i32>,
    one: Ratio<i32>,
    combinations: Vec<Vec<u32>>,
    pub lcm_map: Arc<Mutex<HashMap<(i32, i32), i32, RandomState>>>,
    pub bitprimes: FixedBitSet,
    pub factors: Arc<Mutex<MapFactor>>,
    pub factor_slices: Arc<Mutex<MapU32>>,
    pub divisors: Arc<Mutex<MapU32>>,
    pub exhaustive_search: bool,
    pub global: bool,
    pub resize: bool,
    pub bln_gt_half: bool,
    pub bln_divisors: bool,
    pub bln_factors: bool,
    pub bln_factor_slices: bool,
}

lazy_static! {
    static ref BlnInit: Mutex<bool> = Mutex::new(false);
    static ref BlnPrimes: Mutex<bool> = Mutex::new(false);
    
    static ref LcmMapCapacity: AtomicUsize = AtomicUsize::new(1048576); 
    static ref LcmMap: Mutex<HashMap<(i32, i32), i32, RandomState>> = Mutex::new(HashMap::with_hasher(RandomState::new()));
    
    static ref Factors: Mutex<MapFactor> = Mutex::new(MapFactor::new(1023, 1024, true));
    static ref FactorSlices: Mutex<MapU32> = Mutex::new(MapU32::new(1023, 1024, true));
    
    static ref Divisors: Mutex<MapU32> = Mutex::new(MapU32::new(1023, 1048576, true));
    
    static ref VecPrimes: Mutex<Vec<u32>> = Mutex::new(Vec::<u32>::new());
    
    pub static ref Perf: Mutex<AHashMap<&'static str, f64>> = Mutex::new(AHashMap::new());
}




impl Sequence
{

pub fn new(capacity: usize, global: bool, resize: bool) -> Self
{
    let i1 = (0.24 * capacity as f32) as usize;
    let i2 = min(2_usize.pow(i1.ilog2() + 1), 2_usize.pow(26));
    LcmMapCapacity.store(i2, Ordering::Relaxed);
    let j1 = 122 * capacity;
    let j2 = min(2_usize.pow(j1.ilog2()), 2_usize.pow(34));
    if global {
        Factors.lock().unwrap().max_capacity = j2;
        FactorSlices.lock().unwrap().max_capacity = j2;
    }
    let k1 = (0.38 * capacity as f32) as usize;
    Self { 
        min_factors_len: 4,
        max_factors_len: 10,
        capacity: capacity,
        capacity_sqrt: capacity.isqrt() as u32,
        half: Ratio::<i32>::new(1, 2), 
        one: Ratio::<i32>::new(1, 1),
        combinations: Vec::<Vec<u32>>::with_capacity(3046), 
        lcm_map: Arc::new(Mutex::new(HashMap::with_hasher(RandomState::new()))),
        bitprimes: FixedBitSet::with_capacity(capacity + 1),
        factors: Arc::new(Mutex::new(MapFactor::new(j2, 2*j2, resize))),
        factor_slices: Arc::new(Mutex::new(MapU32::new(j2, 2*j2, resize))),
        divisors: Arc::new(Mutex::new(MapU32::new(k1, capacity, resize))),
        exhaustive_search: false,
        global: global,
        resize: resize,
        bln_gt_half: false,
        bln_divisors: false,
        bln_factors: false,
        bln_factor_slices: false,
    }
}

pub fn set_primes(&mut self, arc_primes: &Arc<Vec<u32>>) 
{
	for &p in arc_primes.iter() {
        self.bitprimes.insert(p as usize);
    }
    
    let mut bln = BlnPrimes.lock().unwrap();
    if *bln {
        return;
    }
	let isqrt = arc_primes.len().isqrt();
    *VecPrimes.lock().unwrap() = arc_primes[0..isqrt].to_vec();
    *bln = true;
    self.init();
}

pub fn init(&mut self)
{
    let mut bln = BlnInit.lock().unwrap();
    if *bln {
        return;
    }
    let icapacity = self.capacity as u32;
    let isqrtcapacity = icapacity.isqrt();
    let mut factors = Factors.lock().unwrap();
    let mut factor_slices = FactorSlices.lock().unwrap();
    let mut divisors = Divisors.lock().unwrap();
    let len = VecPrimes.lock().unwrap().len();
    for i in 0..len {
        let p1 = VecPrimes.lock().unwrap()[i];
        //factors.insert(p1 as u64, vec![p1, 1]);
        //divisors.insert(p1 as u64, vec![1, p1]);
        let mut factors2_vec: Vec<Factor> = vec![Factor { i: 0, exp: 1 }, Factor { i: 0, exp: 1 }];
        let mut factorslices2_vec: Vec<u32> = vec![0, 0];
        let mut divisors2_vec: Vec<u32> = vec![0, 0];
        for j in 0..len {
            let p2 = VecPrimes.lock().unwrap()[j];
            let iproduct = p1 * p2;
            if iproduct > isqrtcapacity {
                break;
            } else {
                //divisors2_vec[0] = 1;
                //divisors2_vec[3] = p2 * p1;
                if p1 == p2 {
                    if self.bln_factors { factors.insert(iproduct as u32, vec![Factor { i: p1, exp: 2 }]); }
                    if self.bln_factor_slices { factor_slices.insert(iproduct as u32, vec![p1, p1]); }
                    divisors.insert(iproduct as u32, vec![p1]);
                } else {
                    factors2_vec[0].i = p1;
                    factors2_vec[1].i = p2;
                    factorslices2_vec[0] = p1;
                    factorslices2_vec[1] = p2;
                    divisors2_vec[0] = p1;
                    divisors2_vec[1] = p2;
                    if self.bln_factors { factors.insert(iproduct as u32, factors2_vec.clone()); }
                    if self.bln_factor_slices { factor_slices.insert(iproduct as u32, factorslices2_vec.clone()); }
                    divisors.insert(iproduct as u32, divisors2_vec.clone());
                }
            }
            
            let mut factors3_vec: Vec<Factor> = vec![Factor { i: 0, exp: 1 }, Factor { i: 0, exp: 1 }, Factor { i: 0, exp: 1 }];
            let mut factorslices3_vec: Vec<u32> = vec![0, 0, 0];
            let mut divisors3_vec: Vec<u32> = vec![0, 0, 0, 0, 0, 0];
            for k in 0..len {
                let p3 = VecPrimes.lock().unwrap()[k];
                let iproduct = p1 * p2 * p3;
                if iproduct > isqrtcapacity {
                    break;
                } else {
                    //divisors3_vec[0] = 1;
                    //divisors3_vec[3] = p3 * p2 * p1;
                    if (p1 == p2 && p1 == p3) {
                        if self.bln_factors { factors.insert(iproduct as u32, vec![Factor { i: p1, exp: 3 }]); }
                        if self.bln_factor_slices { factor_slices.insert(iproduct as u32, vec![p1, p1, p1]); }
                        divisors.insert(iproduct as u32, vec![p1, p1*p1]);
                    } else if (p1 == p2) {
                        if self.bln_factors { factors.insert(iproduct as u32, vec![Factor { i: p1, exp: 2 }, Factor { i: p3, exp: 1 }]); }
                        if self.bln_factor_slices { factor_slices.insert(iproduct as u32, vec![p1, p1, p3]); }
                        let mut vec = vec![p1, p3, p1*p1, p1*p3];
                        vec.sort();
                        divisors.insert(iproduct as u32, vec);
                    } else if (p2 == p3) {
                        if self.bln_factors { factors.insert(iproduct as u32, vec![Factor { i: p1, exp: 1 }, Factor { i: p2, exp: 2 }]); }
                        if self.bln_factor_slices { factor_slices.insert(iproduct as u32, vec![p1, p2, p2]); }
                        let mut vec = vec![p1, p2, p1*p2, p2*p2];
                        vec.sort();
                        divisors.insert(iproduct as u32, vec);
                    } else {
                        factors3_vec[0].i = p1;
                        factors3_vec[1].i = p2;
                        factors3_vec[2].i = p3;
                        divisors3_vec[0] = p1;
                        divisors3_vec[1] = p2;
                        divisors3_vec[2] = p3;
                        divisors3_vec[3] = p1*p2;
                        divisors3_vec[4] = p1*p3;
                        divisors3_vec[5] = p2*p3;
                        if self.bln_factors { factors.insert(iproduct as u32, factors3_vec.clone()); }
                        if self.bln_factor_slices { factor_slices.insert(iproduct as u32, factorslices3_vec.clone()); }
                        divisors3_vec.sort();
                        divisors.insert(iproduct as u32, divisors3_vec.clone());
                    }
                }
            }
        }
    }
    if !self.bln_divisors {
        divisors.resizeable = false;
    }
    *bln = true;
}


#[instrument]
pub fn backtrack(&mut self, n: u32, istart: u32, itarget: u32, mut factors: Vec<u32>)
{
    let t0 = Instant::now();
    
    if itarget == 1 
    {
        if (factors.len() >= self.min_factors_len && factors.len() <= self.max_factors_len) 
        {
            factors.sort_unstable();
            if (self.bln_gt_half || factors[0] != 2) && factors[0] != factors[1]
            {
                let mut bappend: bool = true;
                let mut j: usize = factors.len();
                while j > 1
                {
                    j -= 1;
                    let mut k: usize = j;
                    while k > 0
                    { 
                        k -= 1;
                        if factors[j] % factors[k] == 0
                        {
                            bappend = false;
                            break;
                        }
                    }
                    if !bappend
                    {
                        break;
                    }
                }
                if bappend && self.combinations.iter().find(|&x| *x == factors).is_none()
                {
                    self.combinations.push(factors.clone());
                }
            }
        }
        
    } else {
        
        if unsafe { self.bitprimes.contains_unchecked(itarget as usize) } {
            //println!("{} is prime", itarget);
            factors.push(itarget);
            self.backtrack(n, itarget, 1, factors.clone());
            factors.pop();
        } else {
            //let bprint: bool = true;
            //let bprint: bool = itarget == 24 * 4373 || itarget == 1049520;
            if self.exhaustive_search {
                let mut i = istart;
                while i * i <= itarget {
                    if itarget % i == 0 {
                        factors.push(i);
                        //if bprint { println!("n = {}, istart = {}, itarget = {}, i = {}, factors = {:?}", n, istart, itarget, i, factors); }
                        self.backtrack(n, i, itarget / i, factors.clone());
                        factors.pop();
                    }
                    i += 1;
                }
            } else {
                let mut vecdivisors: Vec<u32> = self.divisor_gen(itarget, vec![]);
                vecdivisors.sort_unstable();
                if false {
                    vecdivisors.push(itarget);
                }
                for div in &vecdivisors {
                    if *div != vecdivisors[vecdivisors.len() - 1] {
                        factors.push(*div);
                        //if bprint { println!("n = {}, istart = {}, itarget = {}, div = {}, factors = {:?}", n, istart, itarget, div, factors); }
                        self.backtrack(n, *div, itarget / div, factors.clone());
                        factors.pop();
                    }
                }
                if true {
                    factors.push(itarget);
                    self.backtrack(n, itarget, 1, factors.clone());
                    factors.pop();
                }
            }
        }
    }
    
   return;
}
 

#[instrument]
pub fn factor_combinations(&mut self, i: u32) -> Vec<Vec<u32>>
{
    self.combinations.clear();
    let mut factors: Vec<u32> = Vec::<u32>::new();
    self.backtrack(i, 2, i, factors.clone());
    return self.combinations.clone();
}


#[instrument]
pub fn divisor_gen(&mut self, n: u32, factors1: Vec<Factor>) -> Vec<u32> {
    if self.bitprimes[n as usize] {
        return vec![];
    }    
    return divisors::get_divisors(n);
}


}




