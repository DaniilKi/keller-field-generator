# Plane Keller maps whose first coordinate is a field generator

7 December 2026. Author: Daniil Kiselev.

Archived on Zenodo: [doi:10.5281/zenodo.24946576](https://doi.org/10.5281/zenodo.24946576).

**Claim.** Let k be an algebraically closed field of characteristic 0 and F, G ∈ k[x, y] with Jacobian determinant a nonzero constant. If F is a field generator (k(F, t) = k(x, y) for some t; equivalently, the generic fibre of F is a rational curve), then (F, G) is a polynomial automorphism of the plane.

This is one case of the plane Jacobian conjecture. It does not settle the conjecture.

**Status.** A claimed proof with a machine-checked statement. The statement is proved in Lean 4 with Mathlib, using only the standard axioms. The hand proof and the Lean files were written and refereed by AI agents. No specialist and no human mathematician has read the proof. We found no proof of the general statement in print, several sources were not opened, and we do not claim priority (long paper, Sections 1.2 and 1.3).

## Contents

| File | What it is |
|---|---|
| `two-page-note.pdf` | Two-page note: statement, literature, proof outline, where to look first, formalisation. Start here. Source: `two-page-note.md`. |
| `long-paper.pdf` | The full manuscript, version 2 (33 pages): complete elementary proof, Sections 2 to 9; formalisation, Section 11; open questions, Section 12. Source: `long-paper.md`. |
| `first-version-v1.pdf` | Version 1 (6 December 2026, 34 pages), over ℂ, through Chau's theorem. Cited as [v1] in the long paper for the second, conditional proof (Section 10). Superseded as the main proof. |
| `lean/` | The Lean 4 sources: the 72 modules that the final theorem depends on (15,268 lines). |

## The Lean proof

- Final theorem: `RationalFibre.ThreeP.keller_fieldGenerator_isAut`, in `lean/RationalFibre/ThreeP/Statement.lean`. Cite the full name: `RationalFibre.keller_fieldGenerator_isAut` without `ThreeP` is an older conditional theorem.
- Statement in Mathlib terms only (`RefereeFinal.final_unfolded` in `lean/FinalAudit.lean`):

  ```
  ∀ {k} [Field k] [IsAlgClosed k] [CharZero k] (F G : MvPolynomial (Fin 2) k),
    IsUnit ((pderiv 0) F * (pderiv 1) G - (pderiv 1) F * (pderiv 0) G) →
    (∃ t, k⟮(algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))) F, t⟯ = ⊤) →
    Function.Bijective ⇑(aeval ![F, G])
  ```
- Versions: Lean `v4.35.0-rc3` (`lean/lean-toolchain`); Mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e` (`lean/lakefile.toml`).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
- `lean/MODULES.tsv` lists the 72 modules with the md5 of each source file. `lean/REBUILD_REPORT.md` is the report of the independent rebuild: all 72 modules compiled from source, axiom audit, and a kernel replay with `leanchecker`. Paths in that report refer to the author's working folders.
- `lean/FinalAudit.lean` prints the signature and the axioms; `lean/FinalAudit.expected.out` is the output it gave in the rebuild.

To check it yourself, in `lean/`:

```
lake exe cache get
lake build RationalFibre
lake build FinalAudit
```

The rebuild compiled one module at a time in about 40 minutes on a desktop PC.

**Not done:** this folder layout (`lakefile.toml` here, with Mathlib as the only dependency) has not itself been built. The 72 source files are byte-identical to the ones that were rebuilt and replayed, inside a larger project with the same Lean and Mathlib versions. Mathlib and the Lean toolchain were used as built; no second kernel was run. The equivalence between "field generator" and "rational generic fibre" is cited (Cassou-Noguès and Daigle), not formalised.

## Where to look first

The long paper's status table and Section 11 say who checked what. Arguments that exist in hand form for the first time in the long paper, and so have had the least checking as text, are listed there: Lemma 4.3 and Theorem 4.4, the proof of Lemma 8.1, Steps 0 and 2 to 4 of Theorem 8.3, and the bound in Lemma 5.4. All of these are covered by the Lean proof.

Corrections and comments are welcome.

## Licence

Papers: CC BY 4.0. Lean sources: Apache 2.0. See `LICENSE.md`.
