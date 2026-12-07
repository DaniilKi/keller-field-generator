/-
Lemma PL of `claude/a1/u3-leanfull/E-chart/PROOF.md` §7: the convexity argument of Theorem K-alg
(§8) as a statement about finitely many rational numbers.

Data: break points `β 0 < β 1 < … < β r`, values `A i`, `B i` (`i ≤ r`) of two piecewise affine
functions at the break points, and their slopes `a i`, `b i` (`i < r`) on `[β i, β (i+1)]`.
Sequences are functions `ℕ → ℚ`; values at indices outside the ranges named in the hypotheses
are never used.

Compared with §7 the Lean statement drops the hypothesis `β 0 = 0`, which the proof never uses,
so it is slightly more general.  `Λ i` of §7 is written out as `A i + B i + β i - 2`.
-/
import Mathlib.Tactic

namespace RationalFibre

/-- A sequence that is monotone on consecutive indices below `r` is monotone on `[0, r)`. -/
theorem PL_mono_of_succ {f : ℕ → ℚ} {r : ℕ} (h : ∀ i, i + 1 < r → f i ≤ f (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (h k hj)

/-- **Lemma PL** (PROOF.md §7).  Let `r ≥ 1` and rationals `β 0 < β 1 < … < β r`; put
`h i := β (i+1) - β i`.  Let `A 0, …, A r`, `B 0, …, B r`, `a 0, …, a (r-1)`, `b 0, …, b (r-1)`
be rationals with `A (i+1) = A i + a i * h i` and `B (i+1) = B i + b i * h i` for `i < r`, and
put `Λ i := A i + B i + β i - 2`.  Assume

* (H1) `a 0 ≤ a 1 ≤ … ≤ a (r-1) < 0` and `b 0 ≤ b 1 ≤ … ≤ b (r-1) ≤ 0`;
* (H2) `A r = B r = 0` and `B 0 > 0`;
* (H3) `Λ i ≥ 0` for `0 ≤ i ≤ r - 1`;
* (H4) if `i < r` and `Λ i > 0` then `A i * b i = B i * a i`;
* (H5) if `i < r` and `Λ i = 0` then `a i = 0` or `b i = 0`.

Then `b (r-1) < 0` and `a (r-1) * B 0 = b (r-1) * A 0`.

(§7 also assumes `β 0 = 0`; it is not needed.  In Theorem K-alg, §8, one takes
`A i = A_{P̃}(β i)`, `B i = A_{Q̃}(β i)`, `-a i`, `-b i` the multiplicities of `c*_i` in the
leading coefficients at `β i`, and gets `deg p · deg Q = deg q · deg P` from the second
conclusion.) -/
theorem lemmaPL (r : ℕ) (hr : 1 ≤ r) (β A B a b : ℕ → ℚ)
    (hβ : ∀ i < r, β i < β (i + 1))
    (hA : ∀ i < r, A (i + 1) = A i + a i * (β (i + 1) - β i))
    (hB : ∀ i < r, B (i + 1) = B i + b i * (β (i + 1) - β i))
    -- (H1)
    (ha_mono : ∀ i, i + 1 < r → a i ≤ a (i + 1)) (ha_last : a (r - 1) < 0)
    (hb_mono : ∀ i, i + 1 < r → b i ≤ b (i + 1)) (hb_last : b (r - 1) ≤ 0)
    -- (H2)
    (hAr : A r = 0) (hBr : B r = 0) (hB0 : 0 < B 0)
    -- (H3)
    (hΛ : ∀ i < r, 0 ≤ A i + B i + β i - 2)
    -- (H4)
    (hpos : ∀ i < r, 0 < A i + B i + β i - 2 → A i * b i = B i * a i)
    -- (H5)
    (hzero : ∀ i < r, A i + B i + β i - 2 = 0 → a i = 0 ∨ b i = 0) :
    b (r - 1) < 0 ∧ a (r - 1) * B 0 = b (r - 1) * A 0 := by
  -- every slope `a i` is negative and every `b i` is nonpositive (H1)
  have ha : ∀ i < r, a i < 0 := fun i hi =>
    lt_of_le_of_lt (PL_mono_of_succ ha_mono (by omega : i ≤ r - 1) (by omega)) ha_last
  have hb : ∀ i < r, b i ≤ 0 := fun i hi =>
    le_trans (PL_mono_of_succ hb_mono (by omega : i ≤ r - 1) (by omega)) hb_last
  -- step (1): `A i > 0` for `i < r` (downward induction from `A r = 0`)
  have hAnn : ∀ n i, i + n = r → 0 ≤ A i := by
    intro n
    induction n with
    | zero => intro i hi; rw [show i = r by omega, hAr]
    | succ n ih =>
      intro i hi
      have hi' : i < r := by omega
      have h1 := ih (i + 1) (by omega)
      have h2 := hA i hi'
      have h3 := mul_neg_of_neg_of_pos (ha i hi') (sub_pos.mpr (hβ i hi'))
      linarith
  have hApos : ∀ i < r, 0 < A i := by
    intro i hi
    have h1 := hAnn (r - (i + 1)) (i + 1) (by omega)
    have h2 := hA i hi
    have h3 := mul_neg_of_neg_of_pos (ha i hi) (sub_pos.mpr (hβ i hi))
    linarith
  have hA0 : 0 < A 0 := hApos 0 (by omega)
  -- steps (2)–(4): `A i * B 0 = B i * A 0` for all `i ≤ r`
  have hratio : ∀ i, i ≤ r → A i * B 0 = B i * A 0 := by
    intro i
    induction i with
    | zero => intro _; ring
    | succ i ih =>
      intro hi
      have hi' : i < r := by omega
      have e := ih (by omega)
      have hAi := hApos i hi'
      have hBi : 0 < B i := by
        have h1 : 0 < B i * A 0 := by rw [← e]; exact mul_pos hAi hB0
        by_contra hneg
        have hneg' : B i ≤ 0 := not_lt.mp hneg
        nlinarith
      rcases (hΛ i hi').lt_or_eq with hlt | heq
      · -- `Λ i > 0`: (H4) gives `A (i+1) * B i = B (i+1) * A i`
        have h4 := hpos i hi' hlt
        have key : A (i + 1) * B i = B (i + 1) * A i := by
          rw [hA i hi', hB i hi']
          linear_combination (β i - β (i + 1)) * h4
        apply mul_left_cancel₀ hBi.ne'
        linear_combination B 0 * key + B (i + 1) * e
      · -- `Λ i = 0`: (H5) forces `b i = 0`, hence `b j = 0` for `j ≥ i` and `B r = B i > 0`
        exfalso
        have hbi : b i = 0 := by
          rcases hzero i hi' heq.symm with h | h
          · exact absurd h (ha i hi').ne
          · exact h
        have hconst : ∀ j, i ≤ j → j ≤ r → B j = B i := by
          intro j hij
          induction j, hij using Nat.le_induction with
          | base => intro _; rfl
          | succ k hik ih2 =>
            intro hk
            have hk' : k < r := by omega
            have hmono := PL_mono_of_succ hb_mono hik hk'
            have hbk : b k = 0 := le_antisymm (hb k hk') (by linarith)
            rw [hB k hk', hbk, ih2 (by omega)]
            ring
        have h1 := hconst r (by omega) le_rfl
        rw [hBr] at h1
        linarith
  -- step (5): evaluate at `i = r - 1`
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ha_last hb_last ⊢
  have e := hratio n (by omega)
  have hAn := hA n (by omega)
  have hBn := hB n (by omega)
  rw [hAr] at hAn
  rw [hBr] at hBn
  have hh : 0 < β (n + 1) - β n := sub_pos.mpr (hβ n (by omega))
  have key : a n * B 0 = b n * A 0 := by
    apply mul_left_cancel₀ hh.ne'
    linear_combination (-B 0) * hAn + A 0 * hBn - e
  refine ⟨?_, key⟩
  have h1 : a n * B 0 < 0 := mul_neg_of_neg_of_pos ha_last hB0
  by_contra hc'
  have hc : 0 ≤ b n := not_lt.mp hc'
  have h2 : 0 ≤ b n * A 0 := mul_nonneg hc hA0.le
  linarith

end RationalFibre
