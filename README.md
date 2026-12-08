# Monoidal contexts in rigid categories are tubes

*A multi-hole dictionary between optics and annular categories*

The paper (LaTeX source and PDF) and its Lean 4 proofs.

Author: Kenneth Watkins

## Layout

- `TubeCategories/` — Lean 4 sources (toolchain in `lean-toolchain`, Mathlib pinned in `lake-manifest.json`).
  - `VecG.lean` — the base case for a group regarded as a discrete monoidal category:
    contexts and tubes agree via `(x, y) ↦ y * x⁻¹`, and one-sided optics collapse. Core Lean only.
  - `MultiHoleVecG.lean` — the multi-hole dictionary for the same example: n-hole
    combs correspond to n-legged tubes (`combEquiv`), compatibly with plugging a comb into a
    hole (`CombOK.subst`, `MTubeOK.subst`, `leftResiduals_subst`); two side-by-side holes give
    the same tubes (`parEquiv`).
  - `Contexts.lean` — for an arbitrary monoidal category (Mathlib), the category of monoidal
    contexts (two-sided Pastro–Street double): hom-sets as quotients, composition, and the
    category laws.
  - `Tube.lean` — for an arbitrary monoidal category, the tube category with dualisable
    residuals (`Category (Tube C)`), and the functor `tubeToCtx : Tube C ⥤ (Context C)ᵒᵖ`.
  - `OneHole.lean` — the one-hole theorem: if every object has a right dual, `tubeToCtx` is an
    equivalence of categories (`tubeToCtx_isEquivalence`, `tubeEquivCtxOp`).
  - `Optics.lean` — one-sided optics and their collapse: if `X` has a left dual `L`, optics
    from `(A, B)` to `(X, Y)` are the morphisms `(A ⊗ L) ⊗ Y ⟶ B` (`Opt.homEquiv`).
  - `Absorption.lean` — the absorption lemma behind the parallel dictionary: if `R` has a left
    and a right dual, a residual can be moved from the middle of a word to the front
    (`mid_front_equiv`), naturally in all variables (`PreMid.toFront_restrict` and friends).
- `paper/main.tex` — LaTeX source of the paper; build with `latexmk -pdf main.tex` in `paper/`.
  `paper/main.pdf` is the built paper.

## Building

```
lake exe cache get
lake build
```

No `sorry`; the only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Status

| Result | Lean |
| --- | --- |
| Contexts ≃ tubes, group case | proved (`VecG.lean`) |
| One-sided collapse, group case | proved (`VecG.lean`) |
| Multi-hole dictionary (sequential, with substitution), group case | proved (`MultiHoleVecG.lean`) |
| Two parallel holes, group case | proved (`MultiHoleVecG.lean`) |
| Category of contexts, any monoidal category | proved (`Contexts.lean`) |
| Tube category, any monoidal category (dualisable residuals) | proved (`Tube.lean`) |
| Functor from tubes to contexts, any monoidal category | proved (`Tube.lean`) |
| Contexts ≃ tubes, any monoidal category with right duals | proved (`OneHole.lean`) |
| One-sided collapse, any monoidal category, `X` with a left dual | proved (`Optics.lean`) |
| Absorption lemma (key step of the parallel dictionary), any monoidal category, `R` with both duals | proved, with naturality on representatives (`Absorption.lean`) |
| Parallel dictionary deduced from the absorption lemma, rigid monoidal category | hand proof in paper; not formalised |
| Sequential multi-hole dictionary with substitution, rigid monoidal category | hand proof in paper; not formalised |
| Linear (enriched over modules) versions | indicated in a remark in the paper, without details; not formalised |
