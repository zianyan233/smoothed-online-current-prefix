# Batch learnability separates the current and prefix protocols in smoothed online classification

For the first two protocols distinguished in [Raman, Subedi and Tewari, NeurIPS 2024, §2.1, pp. 3–4](https://proceedings.neurips.cc/paper_files/paper/2024/file/7ddf0b49a46f57b8d7835e942c45f7fe-Paper-Conference.pdf#page=3), the preprint proves sublinear minimax regret when the label depends only on the current input and a jointly measurable agnostic PAC rule exists. It also constructs a properly agnostic-PAC-learnable example with at least T/2 expected regret for online learners when the label may depend on the input prefix without using future inputs. The positive result assumes the independent up-front schedules and the operational measurability conditions stated in the paper. Adaptive input laws and the separate questions in §5 are not addressed.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

The Lean modules check the finite deterministic append cap and the finite planted-pool likelihood identity, not either end-to-end learning theorem. The Python script checks an exact finite fixture of the likelihood argument.

```sh
python3 -I verification/exact.py
cd lean
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true LedgerCap.lean
lake env lean -j1 -DwarningAsError=true PlantedPool.lean
```

AI assistance was used in developing, drafting, and internally reviewing the work. Internal review is not external peer review.
