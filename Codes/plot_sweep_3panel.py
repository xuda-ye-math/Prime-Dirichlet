#!/usr/bin/env python3
"""
Generate the 3-panel serif scaling figure (matching the Poisson manuscript
style) from the 4,096-run Algorithm 1 sweep:
  (a) Integer steps (log-log vs bit-length M)
  (b) Clock time in seconds (log-log vs bit-length M)
  (c) Working space in 10^3 bits (linear vs bit-length M)
Saves:
  - Standalone PDF & 400-DPI PNG (with suptitle) in /data/projects/Prime-Dirichlet/Codes/
  - Paper-ready PDF (no redundant suptitle) in /data/projects/Prime-Dirichlet/Paper/figures/fig_grh_scaling.pdf
"""

import csv
import os
import shutil
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FixedFormatter, NullFormatter, NullLocator

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_DIR = SCRIPT_DIR.parent
RAW_CSV = SCRIPT_DIR / "sweep_alg1_2p8_to_2p1024.csv"
SUM_CSV = SCRIPT_DIR / "sweep_alg1_summary.csv"
OUT_PDF = SCRIPT_DIR / "sweep_alg1_3panel.pdf"
OUT_PNG = SCRIPT_DIR / "sweep_alg1_3panel.png"
PAPER_PDF = REPO_DIR / "Paper" / "figures" / "fig_grh_scaling.pdf"
ARTIFACT_PNG = os.environ.get("SWEEP_ARTIFACT_PNG", "")

DPI = 400


def render_figure(
    M_raw, steps_raw, time_raw_s, mem_raw_kb,
    M_sum, steps_mean, time_mean_s, mem_mean_kb,
    ref_a, ref_b, ref_c_kb, slope_c_bits, intercept_c_bits,
    with_suptitle: bool,
):
    if with_suptitle:
        figsize = (9.8, 3.5)
        rc_local = {
            "font.size": 12, "axes.titlesize": 13.0, "axes.labelsize": 12.5,
            "legend.fontsize": 10.5, "xtick.labelsize": 11.2, "ytick.labelsize": 11.2,
        }
        dot_s, lw_m, lw_f = 9, 1.7, 1.35
    else:
        # 1:1 scale for 6.5-inch LaTeX textwidth (crisp 8-9pt typography!)
        figsize = (6.5, 2.28)
        rc_local = {
            "font.size": 8.5, "axes.titlesize": 9.2, "axes.labelsize": 8.8,
            "legend.fontsize": 7.6, "xtick.labelsize": 8.0, "ytick.labelsize": 8.0,
        }
        dot_s, lw_m, lw_f = 5.5, 1.3, 1.05
    plt.rcParams.update(rc_local)
    fig, axes = plt.subplots(1, 3, figsize=figsize)

    c_blue_pt, c_blue_ln = "#9EB8E0", "#3B62A0"
    c_green_pt, c_green_ln = "#9FD4AC", "#3E8E52"
    c_red_pt, c_red_ln = "#E69FA2", "#B53E42"
    c_fit = "#1A1A1A"

    log_xticks = [16, 64, 256, 1024]
    log_xlabels = ["16", "64", "256", "1024"]
    lin_xticks = [0, 256, 512, 768, 1024]

    leg_kw = dict(
        loc="upper left",
        framealpha=0.95,
        edgecolor="0.78",
        markerscale=1.4,
        handlelength=1.9,
        handletextpad=0.45,
        labelspacing=0.25,
        borderpad=0.36,
        borderaxespad=0.35,
    )

    # (a) Integer steps (log-log vs M)
    ax = axes[0]
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.scatter(
        M_raw, steps_raw, s=dot_s, color=c_blue_pt, alpha=0.55, edgecolors="none",
        zorder=2, label="run"
    )
    ax.plot(M_sum, steps_mean, color=c_blue_ln, linewidth=lw_m, zorder=4, label="mean")
    ax.plot(
        M_sum, ref_a, color=c_fit, linestyle=(0, (5.0, 2.8)),
        linewidth=lw_f, zorder=5, label=r"$\propto M^5/\log M$"
    )
    ax.set_title("(a) Instrumented 64-bit ops", pad=5)
    ax.set_xlabel(r"$M$", labelpad=2.5)
    ax.set_ylabel("operation count", labelpad=2.5)
    ax.set_xlim(7.2, 1300)
    ax.set_ylim(4e2, 4e11)
    ax.xaxis.set_major_locator(FixedLocator(log_xticks))
    ax.xaxis.set_major_formatter(FixedFormatter(log_xlabels))
    ax.xaxis.set_minor_locator(NullLocator())
    ax.yaxis.set_major_locator(FixedLocator([1e3, 1e5, 1e7, 1e9, 1e11]))
    ax.yaxis.set_minor_locator(FixedLocator([1e4, 1e6, 1e8, 1e10]))
    ax.yaxis.set_minor_formatter(NullFormatter())
    ax.grid(True, which="major", alpha=0.25, linewidth=0.5)
    leg0 = ax.legend(**leg_kw)
    leg0.legend_handles[0].set_alpha(0.95)

    # (b) Clock time (log-log vs M)
    ax = axes[1]
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.scatter(
        M_raw, time_raw_s, s=dot_s, color=c_green_pt, alpha=0.55, edgecolors="none",
        zorder=2, label="run"
    )
    ax.plot(M_sum, time_mean_s, color=c_green_ln, linewidth=lw_m, zorder=4, label="mean")
    ax.plot(
        M_sum, ref_b, color=c_fit, linestyle=(0, (5.0, 2.8)),
        linewidth=lw_f, zorder=5, label=r"$\propto M^5/\log M$"
    )
    ax.set_title("(b) Elapsed time", pad=5)
    ax.set_xlabel(r"$M$", labelpad=2.5)
    ax.set_ylabel("elapsed time (s)", labelpad=2.5)
    ax.set_xlim(7.2, 1300)
    ax.set_ylim(2.5e-6, 4e1)
    ax.xaxis.set_major_locator(FixedLocator(log_xticks))
    ax.xaxis.set_major_formatter(FixedFormatter(log_xlabels))
    ax.xaxis.set_minor_locator(NullLocator())
    ax.yaxis.set_major_locator(FixedLocator([1e-5, 1e-3, 1e-1, 1e1]))
    ax.yaxis.set_minor_locator(FixedLocator([1e-4, 1e-2, 1e0]))
    ax.yaxis.set_minor_formatter(NullFormatter())
    ax.grid(True, which="major", alpha=0.25, linewidth=0.5)
    leg1 = ax.legend(**leg_kw)
    leg1.legend_handles[0].set_alpha(0.95)

    # (c) Working space (linear-linear vs M)
    ax = axes[2]
    ax.scatter(
        M_raw, mem_raw_kb, s=dot_s, color=c_red_pt, alpha=0.55, edgecolors="none",
        zorder=2, label="run"
    )
    ax.plot(M_sum, mem_mean_kb, color=c_red_ln, linewidth=lw_m, zorder=4, label="mean")
    ax.plot(
        M_sum, ref_c_kb, color=c_fit, linestyle=(0, (5.0, 2.8)),
        linewidth=lw_f, zorder=5, label=rf"${slope_c_bits:.1f} M + {intercept_c_bits:.0f}$ bits"
    )
    ax.set_title("(c) Modeled work space", pad=5)
    ax.set_xlabel(r"$M$", labelpad=2.5)
    ax.set_ylabel(r"array space ($\times 10^3$ bits)", labelpad=2.5)
    ax.set_xlim(-22, 1054)
    ax.set_ylim(0, 15.6)
    ax.set_xticks(lin_xticks)
    ax.yaxis.set_major_locator(FixedLocator([0, 3, 6, 9, 12, 15]))
    ax.grid(True, which="major", alpha=0.25, linewidth=0.5)
    leg2_kw = dict(leg_kw, handlelength=1.5, borderpad=0.28, labelspacing=0.20)
    leg2 = ax.legend(**leg2_kw)
    leg2.legend_handles[0].set_alpha(0.95)

    if with_suptitle:
        fig.subplots_adjust(left=0.08, right=0.99, bottom=0.16, top=0.795, wspace=0.38)
        x_center = 0.5 * (axes[0].get_position().x0 + axes[2].get_position().x1)
        fig.suptitle(
            r"Empirical Scaling in Computing $p(N, k)$ by Algorithm 1",
            fontsize=14.2, x=x_center, y=0.962
        )
    else:
        fig.subplots_adjust(left=0.085, right=0.99, bottom=0.18, top=0.88, wspace=0.42)

    return fig


def main() -> None:
    plt.rcParams.update({
        "font.size": 12,
        "axes.titlesize": 13.0,
        "axes.labelsize": 12.5,
        "legend.fontsize": 10.5,
        "xtick.labelsize": 11.2,
        "ytick.labelsize": 11.2,
        "mathtext.fontset": "cm",
        "font.family": "serif",
    })

    M_raw, steps_raw, time_raw_s, mem_raw_kb = [], [], [], []
    with open(RAW_CSV) as f:
        for r in csv.DictReader(f):
            M_raw.append(int(r["M"]))
            steps_raw.append(float(r["total_steps"]))
            time_raw_s.append(float(r["time_ms"]) / 1000.0)
            mem_raw_kb.append(float(r["work_space_bits"]) / 1000.0)

    M_raw = np.array(M_raw, dtype=float)
    steps_raw = np.array(steps_raw, dtype=float)
    time_raw_s = np.array(time_raw_s, dtype=float)
    mem_raw_kb = np.array(mem_raw_kb, dtype=float)

    M_sum, steps_mean, time_mean_s, mem_mean_kb = [], [], [], []
    with open(SUM_CSV) as f:
        for r in csv.DictReader(f):
            M_sum.append(int(r["M"]))
            steps_mean.append(float(r["total_steps_mean"]))
            time_mean_s.append(float(r["time_ms_mean"]) / 1000.0)
            mem_mean_kb.append(float(r["work_space_bits_mean"]) / 1000.0)

    M_sum = np.array(M_sum, dtype=float)
    steps_mean = np.array(steps_mean, dtype=float)
    time_mean_s = np.array(time_mean_s, dtype=float)
    mem_mean_kb = np.array(mem_mean_kb, dtype=float)

    mask = M_sum >= 65

    # (a) & (b) Asymptotic reference ~ M^5 / log M anchored at M = 1025
    basis_a = (M_sum ** 5) / np.log(M_sum)
    ref_a = (steps_mean[-1] / basis_a[-1]) * basis_a
    ref_b = (time_mean_s[-1] / basis_a[-1]) * basis_a

    # (c) Linear fit in bits over M >= 65 (plotted in 10^3 bits)
    slope_c_bits, intercept_c_bits = np.polyfit(M_sum[mask], mem_mean_kb[mask] * 1000.0, 1)
    ref_c_kb = (slope_c_bits * M_sum + intercept_c_bits) / 1000.0

    # 1. Standalone figure (with suptitle)
    fig_sa = render_figure(
        M_raw, steps_raw, time_raw_s, mem_raw_kb,
        M_sum, steps_mean, time_mean_s, mem_mean_kb,
        ref_a, ref_b, ref_c_kb, slope_c_bits, intercept_c_bits,
        with_suptitle=True,
    )
    fig_sa.savefig(OUT_PDF, bbox_inches="tight", pad_inches=0.06)
    fig_sa.savefig(OUT_PNG, dpi=DPI, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig_sa)
    if ARTIFACT_PNG:
        shutil.copy2(OUT_PNG, ARTIFACT_PNG)

    # 2. Paper-embedded figure (no redundant suptitle; matches Figures 1, 3, 4)
    fig_paper = render_figure(
        M_raw, steps_raw, time_raw_s, mem_raw_kb,
        M_sum, steps_mean, time_mean_s, mem_mean_kb,
        ref_a, ref_b, ref_c_kb, slope_c_bits, intercept_c_bits,
        with_suptitle=False,
    )
    fig_paper.savefig(PAPER_PDF, bbox_inches="tight", pad_inches=0.04)
    plt.close(fig_paper)

    print(f"Saved standalone: {OUT_PDF}, {OUT_PNG}")
    print(f"Saved paper PDF:  {PAPER_PDF}")


if __name__ == "__main__":
    main()
