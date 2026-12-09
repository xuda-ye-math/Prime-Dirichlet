#!/usr/bin/env python3
"""
Full-scale Algorithm 1 (Dirichlet GRH, B = 1) benchmark sweep:
  - Binary: ./dirichlet_grh_limb_O2_native (-std=c++20 -O2 -march=native, mulx/adcx/adox)
  - Moduli: N = 2^1024, 2^1016, ..., 2^16, 2^8 (128 values, largest to smallest)
  - Samples per N: 32 distinct random odd k in (Z/NZ)^x (seed = 20261208)
  - Concurrency: 2 waves of 16 parallel runs per N; flush CSV & log after every wave.
"""

import csv
import datetime
import os
import random
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

BINARY = "./dirichlet_grh_limb_O2_native"
RAW_CSV = "sweep_alg1_2p8_to_2p1024.csv"
SUMMARY_CSV = "sweep_alg1_summary.csv"
LOG_FILE = "sweep_alg1_2p8_to_2p1024.log"
SEED = 20261208
EXPONENTS = list(range(1024, 0, -8))  # 1024, 1016, ..., 8 (128 values)
SAMPLES_PER_N = 32
WAVE_SIZE = 16


def sample_distinct_odds(rng: random.Random, N: int, count: int) -> list[int]:
    seen = set()
    out = []
    while len(out) < count:
        k = rng.randrange(1, N, 2)
        if k not in seen:
            seen.add(k)
            out.append(k)
    return out


def run_one(args: tuple[int, int, int, int, int]) -> dict:
    exp, sample_idx, wave, N, k = args
    N_s = str(N)
    k_s = str(k)
    proc = subprocess.run(
        [BINARY, N_s, k_s],
        capture_output=True,
        text=True,
        check=True,
    )
    line = proc.stdout.strip()
    cols = line.split(",")
    if len(cols) != 14:
        raise RuntimeError(f"Unexpected CSV columns ({len(cols)}): {line}")
    # Binary outputs:
    # N,k,M,p,t_star,H_final,pi_H,total_steps,arith_steps,sieve_steps,control_steps,work_space_bits,total_space_bits,time_ms
    M = int(cols[2])
    p = int(cols[3])
    t_star = int(cols[4])
    if M != exp + 1:
        raise RuntimeError(f"M mismatch at exp={exp}: got {M}")
    if p != k + t_star * N:
        raise RuntimeError(f"Congruence mismatch at exp={exp}, idx={sample_idx}")
    return {
        "exp": exp,
        "sample_idx": sample_idx,
        "wave": wave,
        "M": M,
        "t_star": t_star,
        "H_final": int(cols[5]),
        "pi_H": int(cols[6]),
        "total_steps": int(cols[7]),
        "arith_steps": int(cols[8]),
        "sieve_steps": int(cols[9]),
        "control_steps": int(cols[10]),
        "work_space_bits": int(cols[11]),
        "total_space_bits": int(cols[12]),
        "time_ms": float(cols[13]),
        "N": cols[0],
        "k": cols[1],
        "p": cols[3],
    }


def main() -> None:
    if not os.path.isfile(BINARY):
        sys.exit(f"Binary not found: {BINARY}")

    rng = random.Random(SEED)
    # Pre-generate all (exp -> 32 distinct odd k's) deterministically.
    plan = [(exp, sample_distinct_odds(rng, 1 << exp, SAMPLES_PER_N)) for exp in EXPONENTS]

    raw_fields = [
        "exp",
        "sample_idx",
        "wave",
        "M",
        "t_star",
        "H_final",
        "pi_H",
        "total_steps",
        "arith_steps",
        "sieve_steps",
        "control_steps",
        "work_space_bits",
        "total_space_bits",
        "time_ms",
        "N",
        "k",
        "p",
    ]
    summary_fields = [
        "exp",
        "M",
        "n_samples",
        "t_star_mean",
        "t_star_median",
        "t_star_max",
        "H_final_mean",
        "pi_H_mean",
        "total_steps_mean",
        "total_steps_median",
        "total_steps_min",
        "total_steps_max",
        "work_space_bits_mean",
        "work_space_bits_max",
        "total_space_bits_max",
        "time_ms_mean",
        "time_ms_median",
        "time_ms_min",
        "time_ms_max",
        "wall_s_for_32",
    ]

    t_start = time.perf_counter()
    summary_rows = []
    total_done = 0
    total_target = len(EXPONENTS) * SAMPLES_PER_N

    with open(RAW_CSV, "w", newline="") as f_csv, open(LOG_FILE, "w") as f_log:
        writer = csv.DictWriter(f_csv, fieldnames=raw_fields)
        writer.writeheader()
        f_csv.flush()

        def log(msg: str) -> None:
            ts = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            line = f"[{ts}] {msg}"
            f_log.write(line + "\n")
            f_log.flush()
            print(line, flush=True)

        log(
            f"START full sweep: binary={BINARY}, exponents=1024..8 (step -8, {len(EXPONENTS)} levels), "
            f"samples/N={SAMPLES_PER_N} (2 waves x {WAVE_SIZE} parallel), total={total_target}, seed={SEED}"
        )

        with ThreadPoolExecutor(max_workers=WAVE_SIZE) as pool:
            for level_idx, (exp, ks) in enumerate(plan, start=1):
                N = 1 << exp
                t_level0 = time.perf_counter()
                level_rows = []

                for wave in (1, 2):
                    start_i = (wave - 1) * WAVE_SIZE
                    batch_args = [
                        (exp, start_i + j, wave, N, ks[start_i + j])
                        for j in range(WAVE_SIZE)
                    ]
                    t_w0 = time.perf_counter()
                    results = list(pool.map(run_one, batch_args))
                    t_w1 = time.perf_counter()

                    for row in results:
                        writer.writerow(row)
                    f_csv.flush()
                    level_rows.extend(results)
                    total_done += len(results)

                    w_times = [r["time_ms"] for r in results]
                    w_steps = [r["total_steps"] for r in results]
                    log(
                        f"  N=2^{exp:<4d} wave {wave}/2 done in {t_w1 - t_w0:6.2f}s | "
                        f"time_ms mean={statistics.mean(w_times):8.2f} max={max(w_times):8.2f} | "
                        f"steps mean={statistics.mean(w_steps):.3e} | progress={total_done}/{total_target}"
                    )

                t_level1 = time.perf_counter()
                wall_32 = t_level1 - t_level0

                t_stars = [r["t_star"] for r in level_rows]
                steps_l = [r["total_steps"] for r in level_rows]
                wbits_l = [r["work_space_bits"] for r in level_rows]
                tbits_l = [r["total_space_bits"] for r in level_rows]
                times_l = [r["time_ms"] for r in level_rows]

                srow = {
                    "exp": exp,
                    "M": exp + 1,
                    "n_samples": len(level_rows),
                    "t_star_mean": round(statistics.mean(t_stars), 3),
                    "t_star_median": round(statistics.median(t_stars), 3),
                    "t_star_max": max(t_stars),
                    "H_final_mean": round(statistics.mean(r["H_final"] for r in level_rows), 2),
                    "pi_H_mean": round(statistics.mean(r["pi_H"] for r in level_rows), 2),
                    "total_steps_mean": round(statistics.mean(steps_l), 2),
                    "total_steps_median": round(statistics.median(steps_l), 2),
                    "total_steps_min": min(steps_l),
                    "total_steps_max": max(steps_l),
                    "work_space_bits_mean": round(statistics.mean(wbits_l), 2),
                    "work_space_bits_max": max(wbits_l),
                    "total_space_bits_max": max(tbits_l),
                    "time_ms_mean": round(statistics.mean(times_l), 4),
                    "time_ms_median": round(statistics.median(times_l), 4),
                    "time_ms_min": round(min(times_l), 4),
                    "time_ms_max": round(max(times_l), 4),
                    "wall_s_for_32": round(wall_32, 3),
                }
                summary_rows.append(srow)
                elapsed = t_level1 - t_start
                log(
                    f"LEVEL {level_idx:3d}/{len(EXPONENTS)} N=2^{exp:<4d} COMPLETE: wall={wall_32:6.2f}s "
                    f"(elapsed={elapsed:7.1f}s) | mean_time={srow['time_ms_mean']:8.2f}ms | "
                    f"work_bits_max={srow['work_space_bits_max']} | mean_steps={srow['total_steps_mean']:.3e}"
                )

        # Write summary CSV sorted ascending by exp (8..1024) for convenient plotting/analysis.
        summary_rows_sorted = sorted(summary_rows, key=lambda r: r["exp"])
        with open(SUMMARY_CSV, "w", newline="") as f_sum:
            sw = csv.DictWriter(f_sum, fieldnames=summary_fields)
            sw.writeheader()
            for r in summary_rows_sorted:
                sw.writerow(r)

        total_elapsed = time.perf_counter() - t_start
        log(
            f"FINISHED ALL {total_done}/{total_target} RUNS in {total_elapsed:.2f}s "
            f"({total_elapsed / 60.0:.2f} min). Saved {RAW_CSV} and {SUMMARY_CSV}."
        )


if __name__ == "__main__":
    main()
