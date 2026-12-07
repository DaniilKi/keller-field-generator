/-
Lemma PP of `claude/a1/u4-moon-3pole/routeP/RESULT.md` §1 (path to a pole place), sequence form:
the convexity argument as a statement about finitely many rational numbers, in the style of
`RationalFibre.lemmaPL` (`Path/PL.lean`).

Data as in PL: break points `β 0 < … < β r`, values `A i`, `B i` (`i ≤ r`), slopes `a i`, `b i`
(`i < r`), `Λ i = A i + B i + β i - 2` written out.  Compared with PL, (H2) `A r = B r = 0`,
`B 0 > 0` is replaced by `A r = 0`, `B r > 0` (G has a pole at the end point); the slopes `a i`
are integers (they are `−deg` of leading coefficients) and (H3) is assumed up to `i = r`.
-/
import Mathlib.Tactic

namespace RationalFibre

/-- Consecutive monotonicity below `r` gives monotonicity on `[0, r)` (copy of `PL_mono_of_succ`,
kept here so that this file depends on Mathlib only). -/
theorem PP_mono_of_succ {f : ℕ → ℚ} {r : ℕ} (h : ∀ i, i + 1 < r → f i ≤ f (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (h k hj)

/-- **Lemma PP, sequence form** (routeP §1).  Let `r ≥ 1`, `β 0 < … < β r`,
`A (i+1) = A i + a i * (β (i+1) - β i)`, `B (i+1) = B i + b i * (β (i+1) - β i)` (`i < r`),
`Λ i := A i + B i + β i - 2`.  Assume

* (H1) `a 0 ≤ … ≤ a (r-1) < 0`, all `a i` integers; `b 0 ≤ … ≤ b (r-1) ≤ 0`;
* (H2′) `A r = 0` and `B r > 0`;
* (H3) `Λ i ≥ 0` for `i ≤ r`;
* (H4) `i < r`, `Λ i > 0` ⇒ `A i * b i = B i * a i`;
* (H5) `i < r`, `Λ i = 0` ⇒ `a i = 0 ∨ b i = 0`.

Then there is a first index `s < r` with `Λ s = 0` (`Λ i > 0` for `i < s`), the ratio
`A i * B 0 = B i * A 0` holds for `i ≤ s`, `b i = 0` and `a i = -1` for `s ≤ i < r`, `Λ i = 0` and
`B i = B r` for `s ≤ i ≤ r`, and `β s * B 0 = 2 * B 0 - B r * (A 0 + B 0)`
(i.e. `x* = 2 − (g/m)(1 + 1/β)` with `β = B 0 / A 0`). -/
theorem lemmaPP_seq (r : ℕ) (hr : 1 ≤ r) (β A B a b : ℕ → ℚ)
    (hβ : ∀ i < r, β i < β (i + 1))
    (hA : ∀ i < r, A (i + 1) = A i + a i * (β (i + 1) - β i))
    (hB : ∀ i < r, B (i + 1) = B i + b i * (β (i + 1) - β i))
    -- (H1)
    (ha_mono : ∀ i, i + 1 < r → a i ≤ a (i + 1)) (ha_last : a (r - 1) < 0)
    (ha_int : ∀ i < r, ∃ n : ℤ, a i = n)
    (hb_mono : ∀ i, i + 1 < r → b i ≤ b (i + 1)) (hb_last : b (r - 1) ≤ 0)
    -- (H2′)
    (hAr : A r = 0) (hBr : 0 < B r)
    -- (H3)
    (hΛ : ∀ i ≤ r, 0 ≤ A i + B i + β i - 2)
    -- (H4)
    (hpos : ∀ i < r, 0 < A i + B i + β i - 2 → A i * b i = B i * a i)
    -- (H5)
    (hzero : ∀ i < r, A i + B i + β i - 2 = 0 → a i = 0 ∨ b i = 0) :
    ∃ s < r, (∀ i < s, 0 < A i + B i + β i - 2) ∧ A s + B s + β s - 2 = 0 ∧
      (∀ i ≤ s, A i * B 0 = B i * A 0) ∧
      (∀ i, s ≤ i → i < r → b i = 0 ∧ a i = -1) ∧
      (∀ i, s ≤ i → i ≤ r → A i + B i + β i - 2 = 0 ∧ B i = B r) ∧
      β s * B 0 = 2 * B 0 - B r * (A 0 + B 0) := by
  classical
  -- signs of the slopes (H1)
  have ha : ∀ i < r, a i < 0 := fun i hi =>
    lt_of_le_of_lt (PP_mono_of_succ ha_mono (by omega : i ≤ r - 1) (by omega)) ha_last
  have ha1 : ∀ i < r, a i ≤ -1 := by
    intro i hi
    obtain ⟨n, hn⟩ := ha_int i hi
    have h1 := ha i hi
    rw [hn] at h1 ⊢
    have h2 : n < 0 := by exact_mod_cast h1
    have h3 : n ≤ -1 := by omega
    exact_mod_cast h3
  have hb : ∀ i < r, b i ≤ 0 := fun i hi =>
    le_trans (PP_mono_of_succ hb_mono (by omega : i ≤ r - 1) (by omega)) hb_last
  -- `A i ≥ 0` and `B i ≥ B r` for `i ≤ r` (downward induction)
  have hAnn : ∀ n i, i + n = r → 0 ≤ A i ∧ B r ≤ B i := by
    intro n
    induction n with
    | zero => intro i hi; rw [show i = r by omega, hAr]; exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      intro i hi
      have hi' : i < r := by omega
      obtain ⟨h1, h1'⟩ := ih (i + 1) (by omega)
      have h2 := hA i hi'
      have h2' := hB i hi'
      have h3 := mul_neg_of_neg_of_pos (ha i hi') (sub_pos.mpr (hβ i hi'))
      have h4 := mul_nonpos_of_nonpos_of_nonneg (hb i hi') (sub_pos.mpr (hβ i hi')).le
      constructor <;> linarith
  have hApos : ∀ i < r, 0 < A i := by
    intro i hi
    have h1 := (hAnn (r - (i + 1)) (i + 1) (by omega)).1
    have h2 := hA i hi
    have h3 := mul_neg_of_neg_of_pos (ha i hi) (sub_pos.mpr (hβ i hi))
    linarith
  have hBpos : ∀ i ≤ r, 0 < B i := fun i hi =>
    lt_of_lt_of_le hBr (hAnn (r - i) i (by omega)).2
  have hA0 : 0 < A 0 := hApos 0 (by omega)
  -- one step of the ratio (PL steps (2)–(4)): `Λ i > 0` propagates `A i B 0 = B i A 0`
  have hstep : ∀ i < r, 0 < A i + B i + β i - 2 → A i * B 0 = B i * A 0 →
      A (i + 1) * B 0 = B (i + 1) * A 0 := by
    intro i hi hlt e
    have hBi := hBpos i hi.le
    have h4 := hpos i hi hlt
    have key : A (i + 1) * B i = B (i + 1) * A i := by
      rw [hA i hi, hB i hi]
      linear_combination (β i - β (i + 1)) * h4
    apply mul_left_cancel₀ hBi.ne'
    linear_combination B 0 * key + B (i + 1) * e
  -- existence of a zero of `Λ` below `r`
  have hex : ∃ s, s < r ∧ A s + B s + β s - 2 = 0 := by
    by_contra hne
    push_neg at hne
    have hall : ∀ i, i ≤ r → A i * B 0 = B i * A 0 := by
      intro i
      induction i with
      | zero => intro _; ring
      | succ i ih =>
        intro hi
        have hi' : i < r := by omega
        exact hstep i hi' (lt_of_le_of_ne (hΛ i hi'.le) (hne i hi').symm) (ih hi'.le)
    have h1 := hall r le_rfl
    rw [hAr, zero_mul] at h1
    have h2 := mul_pos hBr hA0
    linarith
  obtain ⟨hsr, hΛs⟩ := Nat.find_spec hex
  set s := Nat.find hex with hs
  have hbefore : ∀ i < s, 0 < A i + B i + β i - 2 := by
    intro i hi
    have hir : i < r := by omega
    refine lt_of_le_of_ne (hΛ i hir.le) ?_
    intro h
    exact Nat.find_min hex hi ⟨hir, h.symm⟩
  -- the ratio on `[0, s]`
  have hratio : ∀ i ≤ s, A i * B 0 = B i * A 0 := by
    intro i
    induction i with
    | zero => intro _; ring
    | succ i ih =>
      intro hi
      exact hstep i (by omega) (hbefore i (by omega)) (ih (by omega))
  -- (H5) at `s`: `b s = 0`, hence `b j = 0` for `s ≤ j < r`
  have hbs : b s = 0 := by
    rcases hzero s hsr hΛs with h | h
    · exact absurd h (ha s hsr).ne
    · exact h
  have hbtail : ∀ j, s ≤ j → j < r → b j = 0 := by
    intro j hsj hj
    have hmono := PP_mono_of_succ hb_mono hsj hj
    exact le_antisymm (hb j hj) (by linarith)
  -- the tail: `Λ j = 0`, `B j = B s` for `s ≤ j ≤ r`
  have htail : ∀ j, s ≤ j → j ≤ r → A j + B j + β j - 2 = 0 ∧ B j = B s := by
    intro j hsj
    induction j, hsj using Nat.le_induction with
    | base => intro _; exact ⟨hΛs, rfl⟩
    | succ k hsk ih =>
      intro hk
      have hk' : k < r := by omega
      obtain ⟨ih1, ih2⟩ := ih hk'.le
      have hbk := hbtail k hsk hk'
      have hh := sub_pos.mpr (hβ k hk')
      have hAk := hA k hk'
      have hBk := hB k hk'
      rw [hbk, zero_mul, add_zero] at hBk
      have hnp : (a k + 1) * (β (k + 1) - β k) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [ha1 k hk']) hh.le
      have hΛk1 := hΛ (k + 1) hk
      refine ⟨?_, by rw [hBk, ih2]⟩
      have : A (k + 1) + B (k + 1) + β (k + 1) - 2 =
          (A k + B k + β k - 2) + (a k + 1) * (β (k + 1) - β k) := by
        rw [hAk, hBk]; ring
      linarith
  have hBsr : B s = B r := ((htail r hsr.le le_rfl).2).symm
  -- `a j = -1` on the tail
  have hatail : ∀ j, s ≤ j → j < r → a j = -1 := by
    intro j hsj hj
    obtain ⟨h1, _⟩ := htail j hsj hj.le
    obtain ⟨h2, _⟩ := htail (j + 1) (by omega) hj
    have hh := sub_pos.mpr (hβ j hj)
    have hAj := hA j hj
    have hBj := hB j hj
    rw [hbtail j hsj hj, zero_mul, add_zero] at hBj
    have h3 : (a j + 1) * (β (j + 1) - β j) = 0 := by
      have : A (j + 1) + B (j + 1) + β (j + 1) - 2 =
          (A j + B j + β j - 2) + (a j + 1) * (β (j + 1) - β j) := by
        rw [hAj, hBj]; ring
      linarith
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd h hh.ne'
  refine ⟨s, hsr, hbefore, hΛs, hratio, fun i h1 h2 => ⟨hbtail i h1 h2, hatail i h1 h2⟩,
    fun i h1 h2 => ⟨(htail i h1 h2).1, by rw [(htail i h1 h2).2, hBsr]⟩, ?_⟩
  have hrs := hratio s le_rfl
  linear_combination B 0 * hΛs - hrs - (A 0 + B 0) * hBsr

end RationalFibre
