# Referee report: fresh rebuild from source, axiom audit and kernel replay of the Lean rational-fibre theorem

Written by the orchestrator on 7 Dec 2026 from the referee's final message (the referee could not write this file; condensed, not verbatim). Notes, scripts, logs and the module table are in this folder (`NOTES.md`, `table.md`, `modules.tsv`, `status.tsv`, `progress.log`, `logs/`, `audit/`, `leancheck/`, `compare.txt`, `scan.txt`, `tools/`, `build/`).

## Verdict: REBUILT CLEAN

`RationalFibre.ThreeP.keller_fieldGenerator_isAut` compiles from source with no hypothesis beyond those in its statement and depends only on `propext`, `Classical.choice`, `Quot.sound`. A kernel re-check (`leanchecker`) of all 72 freshly built modules passes.

**What is proved.** k an algebraically closed field of characteristic 0, F, G ∈ k[x,y]. If F_x·G_y − F_y·G_x is a unit and some t ∈ Frac(k[x,y]) has k(F, t) = Frac(k[x,y]), then the k-algebra map u ↦ F, v ↦ G is bijective. Hypothesis is "F is a field generator" (equivalent to generic fibre of genus 0 by Cassou-Noguès–Daigle arXiv:1906.08614 Rem. 1.4; that equivalence is not formalised).

## Versions

Lean v4.35.0-rc3; Mathlib rev `c55e6e786f49471c72fbddbec5415808896aec1e` (from `conjecture-E/agent3/lean`, the project the gate runs `lake env` in). No `RationalFibre*` module exists in that project's `.lake` folder.

## 1. Import closure

72 `RationalFibre` modules (`tools/closure.py`, `modules.tsv`). Every module present in more than one tree has the same md5 in each (6 base files in all three trees; 20 in both the 2-pole tree and u3). 11 C/* files only in the 2-pole tree; 35 files only in the 3-pole tree (Bridge, Chart, Path, PR, ThreeP). Source used: the 3-pole copy when it exists (41), otherwise the 2-pole copy (31). Not in the closure: Valued/*, RefereeBridge/*, the *Audit files.

## 2. Fresh rebuild

`rebuild.sh` compiled into the new folder `build/`, one module at a time, only through `leanrun.sh`, rechecking each source md5 first. **72 of 72 modules exit 0, wall time 2390 s (01:58–02:38), longest module 57 s.** No error, no `sorry`, no "declaration uses". Only linter warnings (121 deprecations, 32 unused section variables, 21 "Try this", 12 unused simp arguments, 3 others). All 72 sources still match `modules.tsv`; **all 72 fresh oleans are byte-identical to `a1/u4-moon-3pole/lean/_build_merged`** and to each tree's own `_build` copy. This settles the bridge referee's worry about olean consistency for this closure.

## 3. Audit

`audit/FinalAudit.lean` compiled through the gate against `build/` only (rc 0). Signature:

```
@RationalFibre.ThreeP.keller_fieldGenerator_isAut : ∀ {k : Type u_1} [inst : Field k] [IsAlgClosed k] [CharZero k]
  {F G : RationalFibre.Poly2 k}, RationalFibre.IsKeller F G → RationalFibre.IsFieldGenerator F → RationalFibre.IsAut F G
```

Axioms `[propext, Classical.choice, Quot.sound]` for each of: `ThreeP.keller_fieldGenerator_isAut`, `ThreeP.theorem3P_holds`, `keller_fieldGenerator_isAut_of_threeP`, `PR.lemmaPRStatement_holds`, `isAut_of_poly_in_generator` (1P), `no_laurent_form` (2L), `keller_fieldGenerator_isAut_split`, `shear_descent`, `RefereeFinal.final_unfolded`. `theorem3P_holds : Theorem3PStatement k` is a theorem, not an assumption. Definitions checked by `Iff.rfl`: `IsKeller F G` ↔ `IsUnit (pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G)`; `IsAut F G` ↔ `Function.Bijective (aeval ![F, G])`; `IsFieldGenerator F` ↔ `∃ t : FractionRing (MvPolynomial (Fin 2) k), adjoin k {algebraMap F, t} = ⊤`. Unfolded restatement in Mathlib terms only (`final_unfolded`, proved by `exact`):

```
∀ {k} [Field k] [IsAlgClosed k] [CharZero k] (F G : MvPolynomial (Fin 2) k),
  IsUnit ((pderiv 0) F * (pderiv 1) G - (pderiv 1) F * (pderiv 0) G) →
  (∃ t, k⟮(algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))) F, t⟯ = ⊤) →
  Function.Bijective ⇑(aeval ![F, G])
```

Non-vacuity: the theorem applies at k = AlgebraicClosure ℚ with (F, G) = (X 0, X 1).

## 4. Source scan

All 72 files, comments included (`scan.txt`): no sorry, admit, axiom, unsafe, implemented_by, native_decide, ofReduceBool, opaque, extern, csimp, elab, macro, syntax, run_cmd, #eval, #exit, partial. One `set_option`: `C/Vert2L.lean:60 set_option maxHeartbeats 1000000 in`. Notation: only local abbreviations for `algebraMap`. Instances: `IC/Poly.lean:49-50` (CommRing, IsDomain on the synonym `Tgt`), `Chart/LemmaC.lean:166` (global instance attribute on fields of a project structure; cannot affect the final statement; the `Iff.rfl` checks were made with them in scope). No section variable leaks into the final theorem.

## 5. Kernel re-check

`leanchecker --verbose <Module>` (non-fresh mode: replays each module's own declarations through the kernel on top of its imports), one module at a time under the gate's rules. **72 of 72 rc 0, 4397 s (02:42–03:56).**

## Findings (none affects the verdict)

1. `rebuild.sh` cannot resume (its skip test uses `grep -P`, rejected by this locale); not needed here. Fix: the awk test of `leancheck.sh`.
2. `leanrun.sh` refreshes its lock only while waiting for RAM, not while compiling: a compile over 30 minutes could lose its slot. No module here came close.
3. INTERFACE.md listed `Bridge/Mobius.lean` (already corrected by the orchestrator on 7 Dec).

## Not checked

Mathlib, its dependencies and the toolchain (used as built; `leanchecker --fresh`, leanchecker-paranoid, lean4lean, nanoda not run); that leanchecker rejects a deliberately corrupted olean; the audit file through leanchecker; whether the definitions match the intended mathematics beyond the `Iff.rfl` unfoldings ("field generator" versus "genus 0"); novelty; modules outside the closure.
