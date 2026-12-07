/-
Theorem 3P′ (routeP/RESULT.md §2), step (1): the classes of valuations at the Gauss point.

For a valuation `w : AddValuation E (WithTop ℚ)` trivial on `k` with `w u = -1`:
* `w_aeval_u`: `w (p(u)) = −deg p` for `p ∈ k[U]` (`w` restricted to `k(u)` is `ord_∞`);
* `classes_cover` (`k` algebraically closed): `w = ζ`, or `w (t − e) > 0` for some `e ∈ k`
  (class `C_e`), or `w t < 0` (class `C_∞`);
* `classification`: exactly one of the three holds, and `e` is unique;
* (c) the algebraic half of "openness": `Ce_val_other`, `Cinf_val`, `inClass_unique`;
  `two_not_inClass`: of three distinct poles at most one class contains a given valuation.
-/
import RationalFibre.ThreeP.Zeta
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Polynomial

namespace RationalFibre.ThreeP

variable {k : Type*} [Field k] {E : Type*} [Field E] [Algebra k E]
variable {u t : E} (w : AddValuation E (WithTop ℚ))

/-! ### Elementary estimates -/

lemma w_const_nonneg (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) (c : k) :
    0 ≤ w (algebraMap k E c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [hk c hc]

lemma w_evT_nonneg (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) (ht : 0 ≤ w t) (b : k[X]) :
    0 ≤ w (evT k t b) := by
  induction b using Polynomial.induction_on with
  | C a => simpa using w_const_nonneg w hk a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add w hp hq
  | monomial n a _ =>
    simp only [map_mul, map_pow, evT_C, evT_X, AddValuation.map_mul, AddValuation.map_pow]
    exact add_nonneg (w_const_nonneg w hk a) (nsmul_nonneg ht _)

lemma w_multiset_prod_eq_zero (s : Multiset E) (hs : ∀ x ∈ s, w x = 0) : w s.prod = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, AddValuation.map_mul, hs a (Multiset.mem_cons_self a s),
      ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)), add_zero]

/-- If `w (t − e) = 0` for every `e ∈ k` (`k` algebraically closed), then `w (b(t)) = 0` for every
nonzero `b ∈ k[T]`. -/
lemma w_evT_eq_zero [IsAlgClosed k] (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0)
    (hne : ∀ e : k, w (t - algebraMap k E e) = 0) {b : k[X]} (hb : b ≠ 0) :
    w (evT k t b) = 0 := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := k) (p := b))
  rw [← hsplit, map_mul, evT_C, AddValuation.map_mul, hk _ (leadingCoeff_ne_zero.mpr hb), zero_add,
    map_multiset_prod, Multiset.map_map]
  apply w_multiset_prod_eq_zero
  intro x hx
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
  simp only [Function.comp_apply, map_sub, evT_X, evT_C]
  exact hne r

lemma w_u_pow (hu : w u = ((-1 : ℚ) : WithTop ℚ)) (i : ℕ) :
    w (u ^ i) = ((-(i : ℚ) : ℚ) : WithTop ℚ) := by
  rw [AddValuation.map_pow, hu, ← WithTop.coe_nsmul]
  congr 1; simp

/-- Lower bound `w (P(u,t)) ≥ −deg_u P` when all coefficients `P_j(t)` have `w ≥ 0`. -/
lemma w_ev_ge (hu : w u = ((-1 : ℚ) : WithTop ℚ)) (P : k[X][X])
    (hc : ∀ j, 0 ≤ w (evT k t (P.coeff j))) :
    ((-(P.natDegree : ℚ) : ℚ) : WithTop ℚ) ≤ w (ev k u t P) := by
  rw [ev, coe_eval₂RingHom, eval₂_eq_sum_range]
  apply AddValuation.map_le_sum
  intro i hi
  rw [AddValuation.map_mul, w_u_pow w hu]
  have hi' : (i : ℚ) ≤ P.natDegree := by
    have := Finset.mem_range.mp hi; exact_mod_cast Nat.lt_succ_iff.mp this
  calc ((-(P.natDegree : ℚ) : ℚ) : WithTop ℚ) ≤ ((-(i : ℚ) : ℚ) : WithTop ℚ) :=
        WithTop.coe_le_coe.mpr (by linarith)
    _ ≤ _ := le_add_of_nonneg_left (hc i)

/-- **Dominant term.** If every nonzero coefficient `P_j(t)` has `w = 0` and `w u = −1`, then
`w (P(u,t)) = −deg_u P`. -/
theorem w_ev_eq (hu : w u = ((-1 : ℚ) : WithTop ℚ)) {P : k[X][X]} (hP : P ≠ 0)
    (hc : ∀ j, P.coeff j ≠ 0 → w (evT k t (P.coeff j)) = 0) :
    w (ev k u t P) = ((-(P.natDegree : ℚ) : ℚ) : WithTop ℚ) := by
  have hc' : ∀ j, 0 ≤ w (evT k t (P.coeff j)) := by
    intro j
    by_cases hj : P.coeff j = 0
    · simp [hj]
    · rw [hc j hj]
  set n := P.natDegree
  have hlead : w (ev k u t (monomial n P.leadingCoeff)) = ((-(n : ℚ) : ℚ) : WithTop ℚ) := by
    have hl : w (evT k t P.leadingCoeff) = 0 := hc n (leadingCoeff_ne_zero.mpr hP)
    rw [ev, coe_eval₂RingHom, eval₂_monomial, AddValuation.map_mul, w_u_pow w hu, hl, zero_add]
  have hrest : ((-(n : ℚ) : ℚ) : WithTop ℚ) < w (ev k u t P.eraseLead) := by
    by_cases he : P.eraseLead = 0
    · rw [he, map_zero, AddValuation.map_zero]; exact WithTop.coe_lt_top _
    · have hn : n ≠ 0 := by
        intro hn0
        apply he
        rw [eq_C_of_natDegree_eq_zero hn0, eraseLead_C]
      have hdeg := eraseLead_natDegree_le P
      have hdeg' : (P.eraseLead.natDegree : ℚ) < n := by
        have : P.eraseLead.natDegree < n := by omega
        exact_mod_cast this
      have hce : ∀ j, 0 ≤ w (evT k t (P.eraseLead.coeff j)) := by
        intro j
        rw [eraseLead_coeff]
        split_ifs
        · simp
        · exact hc' j
      calc ((-(n : ℚ) : ℚ) : WithTop ℚ) < ((-(P.eraseLead.natDegree : ℚ) : ℚ) : WithTop ℚ) :=
            WithTop.coe_lt_coe.mpr (by linarith)
        _ ≤ _ := w_ev_ge w hu _ hce
  have hsplit := eraseLead_add_monomial_natDegree_leadingCoeff P
  rw [← hsplit, map_add, AddValuation.map_add_eq_of_lt_right w (hlead ▸ hrest), hlead]

/-- **`w` restricted to `k(u)` is `ord_∞`:** `w (p(u)) = −deg p`. -/
theorem w_aeval_u (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0)
    (hu : w u = ((-1 : ℚ) : WithTop ℚ)) {p : k[X]} (hp : p ≠ 0) :
    w (aeval u p) = ((-(p.natDegree : ℚ) : ℚ) : WithTop ℚ) := by
  have e : aeval u p = ev k u (0 : E) (p.map C) := by
    rw [ev, coe_eval₂RingHom, eval₂_map, aeval_def]
    congr 1
    ext c; simp [evT]
  rw [e, w_ev_eq (t := (0 : E)) w hu (by simpa using hp), natDegree_map_eq_of_injective C_injective p]
  intro j hj
  rw [coeff_map] at hj ⊢
  rw [evT_C]
  exact hk _ (by simpa using hj)

/-! ### The classes -/

/-- Class membership, poles indexed by `Option k` (`none` = `∞`):
`C_e : w (t − e) > 0`, `C_∞ : w t < 0`. -/
def inClass (t : E) (w : AddValuation E (WithTop ℚ)) : Option k → Prop
  | none => w t < 0
  | some e => 0 < w (t - algebraMap k E e)

/-- Two classes `C_e`, `C_{e'}` meet only if `e = e'`. -/
theorem Ce_unique (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) {e e' : k}
    (he : 0 < w (t - algebraMap k E e)) (he' : 0 < w (t - algebraMap k E e')) : e = e' := by
  by_contra hne
  have h1 : algebraMap k E (e' - e) = (t - algebraMap k E e) - (t - algebraMap k E e') := by
    rw [map_sub]; ring
  have h2 : 0 < w (algebraMap k E (e' - e)) := by
    rw [h1]
    exact lt_of_lt_of_le (lt_min he he') (AddValuation.map_sub w _ _)
  rw [hk _ (sub_ne_zero.mpr (Ne.symm hne))] at h2
  exact lt_irrefl _ h2

/-- `C_e` and `C_∞` are disjoint. -/
theorem Ce_not_Cinf (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) {e : k}
    (he : 0 < w (t - algebraMap k E e)) : 0 ≤ w t := by
  have : t = (t - algebraMap k E e) + algebraMap k E e := by ring
  rw [this]
  exact AddValuation.map_le_add w he.le (w_const_nonneg w hk e)

/-- (c) In class `C_e`, `w (t − a) = 0` for `a ≠ e`. -/
theorem Ce_val_other (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) {e a : k}
    (he : 0 < w (t - algebraMap k E e)) (hne : e ≠ a) : w (t - algebraMap k E a) = 0 := by
  have h1 : t - algebraMap k E a = (t - algebraMap k E e) + algebraMap k E (e - a) := by
    rw [map_sub]; ring
  have h2 : w (algebraMap k E (e - a)) = 0 := hk _ (sub_ne_zero.mpr hne)
  rw [h1, AddValuation.map_add_eq_of_lt_right w (by rw [h2]; exact he), h2]

/-- (c) In class `C_∞`, `w (t − a) = w t` for every `a ∈ k`. -/
theorem Cinf_val (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) (ht : w t < 0) (a : k) :
    w (t - algebraMap k E a) = w t :=
  AddValuation.map_sub_eq_of_lt_left w (lt_of_lt_of_le ht (w_const_nonneg w hk a))

/-- At most one class contains a given valuation. -/
theorem inClass_unique (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) {a b : Option k}
    (ha : inClass t w a) (hb : inClass t w b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some e => exact absurd ha (not_lt.mpr (Ce_not_Cinf w hk hb))
  | some e =>
    cases b with
    | none => exact absurd hb (not_lt.mpr (Ce_not_Cinf w hk ha))
    | some e' => rw [Ce_unique w hk ha hb]

/-- Of three distinct poles, at least two classes do not contain `w` (step (2): "`w_0` lies in at
most one class"). -/
theorem two_not_inClass (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) {a b c : Option k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (¬ inClass t w a ∧ ¬ inClass t w b) ∨ (¬ inClass t w a ∧ ¬ inClass t w c) ∨
      (¬ inClass t w b ∧ ¬ inClass t w c) := by
  by_cases ha : inClass t w a
  · right; right
    exact ⟨fun hb => hab (inClass_unique w hk ha hb), fun hc => hac (inClass_unique w hk ha hc)⟩
  · by_cases hb : inClass t w b
    · right; left
      exact ⟨ha, fun hc => hbc (inClass_unique w hk hb hc)⟩
    · left; exact ⟨ha, hb⟩

/-! ### Classification -/

/-- If `w` is in no class (`w (t − e) = 0` for all `e`; `k` algebraically closed), then `w = ζ`. -/
theorem eq_zeta_of_no_class [IsAlgClosed k] (h : IsPureTwo k u t)
    (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) (hu : w u = ((-1 : ℚ) : WithTop ℚ))
    (hne : ∀ e : k, w (t - algebraMap k E e) = 0) : w = zeta h := by
  have hpoly : ∀ P : k[X][X], P ≠ 0 →
      w (ev k u t P) = ((-(P.natDegree : ℚ) : ℚ) : WithTop ℚ) := fun P hP =>
    w_ev_eq w hu hP (fun j hj => w_evT_eq_zero w hk hne hj)
  apply AddValuation.ext
  intro z
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨P, Q, hQ, hzPQ⟩ := h.gen z
  have hP : P ≠ 0 := by
    rintro rfl; rw [map_zero] at hzPQ; exact mul_ne_zero hz (ev_ne_zero h.inj hQ) hzPQ
  rw [zeta_eq h hz hQ hzPQ]
  have hw := congrArg w hzPQ
  rw [AddValuation.map_mul, hpoly P hP, hpoly Q hQ] at hw
  have hfin : w z ≠ ⊤ := (AddValuation.ne_top_iff w).mpr hz
  lift w z to ℚ using hfin with q hq
  rw [← WithTop.coe_add, WithTop.coe_eq_coe] at hw
  rw [WithTop.coe_eq_coe]
  linarith

/-- **Classes cover** (`k` algebraically closed): `w = ζ`, or `w ∈ C_e` for some `e`, or `w ∈ C_∞`. -/
theorem classes_cover [IsAlgClosed k] (h : IsPureTwo k u t)
    (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) (hu : w u = ((-1 : ℚ) : WithTop ℚ)) :
    w = zeta h ∨ (∃ e : k, 0 < w (t - algebraMap k E e)) ∨ w t < 0 := by
  by_cases ht : w t < 0
  · exact Or.inr (Or.inr ht)
  by_cases hC : ∃ e : k, 0 < w (t - algebraMap k E e)
  · exact Or.inr (Or.inl hC)
  left
  apply eq_zeta_of_no_class w h hk hu
  intro e
  push_neg at ht hC
  exact le_antisymm (hC e) (AddValuation.map_le_sub w ht (w_const_nonneg w hk e))

theorem zeta_not_Ce (h : IsPureTwo k u t) (e : k) : ¬ 0 < zeta h (t - algebraMap k E e) := by
  rw [zeta_t_sub h e]; exact lt_irrefl _

theorem zeta_not_Cinf (h : IsPureTwo k u t) : ¬ zeta h t < 0 := by
  rw [zeta_t h]; exact lt_irrefl _

/-- **Classification at the Gauss point** (routeP §2 step (1)): exactly one of
`w = ζ`; `w ∈ C_e` for a unique `e ∈ k`; `w ∈ C_∞`. -/
theorem classification [IsAlgClosed k] (h : IsPureTwo k u t)
    (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) (hu : w u = ((-1 : ℚ) : WithTop ℚ)) :
    (w = zeta h ∧ (∀ e : k, ¬ 0 < w (t - algebraMap k E e)) ∧ ¬ w t < 0) ∨
    (w ≠ zeta h ∧ (∃! e : k, 0 < w (t - algebraMap k E e)) ∧ ¬ w t < 0) ∨
    (w ≠ zeta h ∧ (∀ e : k, ¬ 0 < w (t - algebraMap k E e)) ∧ w t < 0) := by
  rcases classes_cover w h hk hu with hz | ⟨e, he⟩ | ht
  · left
    subst hz
    exact ⟨rfl, zeta_not_Ce h, zeta_not_Cinf h⟩
  · right; left
    refine ⟨?_, ⟨e, he, fun e' he' => Ce_unique w hk he' he⟩,
      not_lt.mpr (Ce_not_Cinf w hk he)⟩
    rintro rfl; exact zeta_not_Ce h e he
  · right; right
    refine ⟨?_, fun e he => absurd ht (not_lt.mpr (Ce_not_Cinf w hk he)), ht⟩
    rintro rfl; exact zeta_not_Cinf h ht

/-- Classification in `inClass` form: `w = ζ` or `w` lies in some class. -/
theorem eq_zeta_or_inClass [IsAlgClosed k] (h : IsPureTwo k u t)
    (hk : ∀ c : k, c ≠ 0 → w (algebraMap k E c) = 0) (hu : w u = ((-1 : ℚ) : WithTop ℚ)) :
    w = zeta h ∨ ∃ a : Option k, inClass t w a := by
  rcases classes_cover w h hk hu with hz | ⟨e, he⟩ | ht
  · exact Or.inl hz
  · exact Or.inr ⟨some e, he⟩
  · exact Or.inr ⟨none, ht⟩

end RationalFibre.ThreeP
