# Lean 4 check of the paper's propositions

`Leanproj/Props.lean` machine-checks the paper-specific steps of the results in
`note/proofs.tex` (tower lemma, Theorem 1's factorisation through an injection,
the kriging identity behind separable covariance, the symmetry average,
rare feasibility (blind sequence, union bound, E[T] >= 1/(2p)), the EI
factorisation for gates, and the new bound in Proposition 4(ii)).
No `sorry`, no new axioms; the `#print axioms` lines at the end of the file
show only `propext`, `Classical.choice`, `Quot.sound`.

What is *not* formalised (Gaussian conditioning, Lusin–Novikov, the
conditional-independence characterisation) is listed in
`note/proofs_lean_status.tex`.

To check:

```
cd lean
lake exe cache get   # downloads prebuilt Mathlib (~5 GB)
lake build
```

Toolchain: `leanprover/lean4:v4.37.0`; Mathlib pinned in `lakefile.toml`.
