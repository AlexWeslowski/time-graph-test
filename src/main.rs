#![allow(unused_imports)]
#![allow(unused)]

extern crate divisors;
extern crate itertools;
extern crate num;
extern crate primes;
extern crate std;

mod sequence;

// 
use ahash::{AHasher, AHashMap, AHashSet, HashSetExt, RandomState};
use bit_vec::BitVec;
use chrono::{Local, Timelike};
use clap::{Parser, Subcommand};
use fixedbitset::FixedBitSet;
use hashbrown::HashMap;
use itertools::Itertools;
use lazy_static::lazy_static;
use num::rational::{Ratio, Rational32, Rational64};
use primes::{PrimeSet, Sieve};
use raw_cpuid::CpuId;
use sequence::Sequence;
//use shared_memory::*;
use time_graph;

use std::clone::Clone;
use std::collections::{BTreeSet, HashSet};
use std::cmp::min;
use std::env;
use std::fs::OpenOptions;
use std::hash::Hash;
use std::io::{self, Write};
use std::process::Command;
use std::slice::Iter;
use std::thread;
use std::time::{Duration, Instant};
use std::str;
use std::sync::{Arc, Mutex, RwLock};
use std::sync::atomic::{AtomicI8, AtomicI32, AtomicI64, AtomicU32, Ordering};
use std::sync::mpsc;
use std::sync::mpsc::{Sender};


/*
lazy_static! {
    static ref Seq: Sequence = Sequence::new(2, 11457600, false);
}
*/


struct Main {
	debug: bool,
    ithread: u32,
    anumthreads: AtomicU32,
}


impl Main
{


#[function_name::named]
pub fn do_work(&mut self, mut nstart: u32, nfinish: u32, inumthreads: u32, mut seq: Sequence)
{
    let nstepby: u32 = 1;
    if nstart % nstepby > 0 
    {
        nstart += nstepby - (nstart % nstepby);
    }
	let mut n: u32 = if nstepby > nstart { 0 } else { nstart - nstepby };
	let mut nvec: Vec<u32> = Vec::new();
	while n < nfinish
    {
		n += nstepby;
        if ((n - nstart) / nstepby) % inumthreads != self.ithread
        {
            continue;
        }
		let mut prev_combination: Vec<u32> = Vec::new();
		for this_combination in seq.factor_combinations(n as u32)
		{ 
			let vec: String = Itertools::join(&mut this_combination.iter(), ", ");
			println!("{}", vec);
			prev_combination = this_combination;
		}
    }
}
}


fn init(maxprime: u32) -> Vec<u32>
{
    let mut primes: Vec<u32> = Vec::<u32>::new();
    let mut pset = Sieve::new();
    for p in pset.iter()
    {
        let up = p as u32;
        if up > maxprime
        {
            break;
        }
        primes.push(up);
    }
    return primes;
}


#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(index = 1)]
    numthreads: u8,
    #[arg(index = 2)]
    start: u32,
    #[arg(index = 3)]
    finish: u32,
    #[arg(short, long, default_value_t = false)]
    verbose: bool,
    #[arg(short, long, default_value_t = false)]
    debug: bool,
    #[arg(short, long, default_value_t = false)]
    perf: bool,
    #[arg(short, long, default_value_t = false)]
    file: bool,
    #[arg(long)]
    filepath: Option<String>,
}


/*
 * 
 * target\debug\time_graph_test.exe 2 2 65536 --perf
 * target\release\time_graph_test.exe 2 2 65536 --perf
 * 
 */

#[function_name::named]
fn main() 
{
	let t1 = std::time::Instant::now();
    let cpuid = CpuId::new();
    if let Some(brand) = cpuid.get_processor_brand_string() {
        println!("main() processor=\"{}\"", brand.as_str().trim());
    }
    let time = Local::now().time();
    let (pm, hour) = time.hour12();
    println!("main() time={:02}:{:02}:{:02}{}", hour, time.minute(), time.second(), if pm { "pm" } else { "am" });
    
    let vecargs: Vec<String> = env::args().collect();
    let mut args = Args::parse();
    if let Some(fp) = args.filepath.clone().filter(|fp| fp.len() > 0) {
        args.file = true;
    }
    if args.debug {
        println!("{:#?}", args);
    }
    if args.perf {
        time_graph::enable_data_collection(true);
    }
    let inumthreads: u8 = vecargs[1].parse::<u8>().ok().unwrap();
    let istart: u32 = vecargs[2].parse::<u32>().ok().unwrap();
    let ifinish: u32 = vecargs[3].parse::<u32>().ok().unwrap();
	
    let mut vecprimes1: Arc<Vec<u32>> = Arc::new(init(ifinish as u32));
    let mut seq1: Sequence = Sequence::new(std::cmp::max(ifinish as usize, 8192), false, false);
    seq1.bln_factors = true;
    seq1.bln_divisors = false;
    seq1.set_primes(&vecprimes1);

    println!("main() num_threads={}, istart={}, ifinish={}", inumthreads, istart, ifinish);
    println!("main() debug={}, perf={}, file={}{}", args.debug, args.perf, args.file, if args.file && let Some(ref fp) = args.filepath { format!(", file_path=\"{}\"", fp) } else { "".to_string() });
    
	if inumthreads == 1 {
		
		//let (tx1, rx1) = mpsc::channel::<Option<Message>>();
		let mut m = Main { 
			debug: args.debug,
			ithread: 0,
			anumthreads: AtomicU32::new(inumthreads as u32), 
		};
		m.do_work(istart, ifinish, 1, seq1);
		
	} else {
	
		thread::scope(|scp| 
		{
			let mut threads = vec![];
			for ith in 0..(inumthreads as usize)
			{
				let mut seq2: Sequence = Sequence::new(seq1.capacity, seq1.global, seq1.resize);
				seq2.min_factors_len = 2;
				seq2.bln_factors = seq1.bln_factors;
				seq2.bln_divisors = seq1.bln_divisors;
				seq2.bitprimes = seq1.bitprimes.clone();
				seq2.factors = Arc::clone(&seq1.factors);
				seq2.factor_slices = Arc::clone(&seq1.factor_slices);
				seq2.divisors = Arc::clone(&seq1.divisors);
				threads.push(scp.spawn(move || {
					let mut m = Main { 
						debug: args.debug,
						ithread: ith as u32,
						anumthreads: AtomicU32::new(inumthreads as u32), 
					};
					m.do_work(istart, ifinish, inumthreads as u32, seq2);
				}));
			}
			
			for th in threads 
			{
				let _ = th.join();
			}
			
		});
	}
    let sec = t1.elapsed().as_secs_f64();
    println!("finished from {} to {} with {} threads in {:.2} seconds)", istart, ifinish, inumthreads, sec);
    let time = Local::now().time();
    let (pm, hour) = time.hour12();
    println!("main() time={:02}:{:02}:{:02}{}", hour, time.minute(), time.second(), if pm { "pm" } else { "am" });

    if args.perf {
        let graph = time_graph::get_full_graph();
		println!("{}", graph.as_dot());
    }
}



