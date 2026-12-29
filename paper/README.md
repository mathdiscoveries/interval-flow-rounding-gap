# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computations for interval-flow rounding disaggregation. | Sections 1, 3, 4, 6 | 1 s |
| `paper/figures/discovery_architecture.py` | Section 1 figure: proof dependency and verification architecture. | not named in the text | 1 s |
| `paper/figures/hero.py` | Page-1 hero figure: quotient contraction and sharp factor-n integrality gap. | not named in the text | 1 s |
| `paper/figures/multiscale_drift.py` | Body figure: half-open round-half-up tightening and multi-scale tolerance drift. | not named in the text | 1 s |
| `paper/figures/separation_and_relief.py` | Body figure: 5-edge separation (OPT_int < OPT_tree) and semiannual relief. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-25-v5 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `293e81765eb6c6697b7627977ab23316f7f82521a0754cbd1639024a631bbbec`; of this copy: `bbac49e942a7ed92a5d2ebfe618aa10dc4f589fab27dcf1bb06227addfec2b5e`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
