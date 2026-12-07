/-
Linear coordinate changes for Lemma PR (and for anyone who needs common chart coordinates).

* `shearHom l`, `shear l`: the `k`-algebra automorphism `x ↦ x + l·y`, `y ↦ y` of `k[x,y]` (inverse `shear (-l)`);
  `jac_shear`: `J(σP, σQ) = σ J(P,Q)`; `isKeller_shear`.
* `shearF l`: its extension to `k(x,y)` (`IsFractionRing.algEquivOfAlgEquiv`), `shearF_algebraMap`.
* `mem_baseField_map`: an automorphism `σ` of `k[x,y]` maps `k(P)` into `k(σP)`.
* `comap_val_lt_one`: `𝔪` of a pulled-back valuation subring.
* `Good V l`: `x + l y ∉ V` and `y/(x + l y) ∈ V` (the chart normalisation of Lemma C in the coordinates
  `(x + l y, y)`); `bad_subsingleton`: for `V ⊇ k` with `k[x,y] ⊄ V` at most one `l` is bad;
  `exists_good`: for finitely many such `V` (and `k` infinite) one `l` is good for all of them
  (referee-3P F3).
-/
import RationalFibre.Chart.LemmaC

namespace RationalFibre.PR

open RationalFibre.Chart

universe u

variable {k : Type u} [Field k]

local notation "ι" => algebraMap (Poly2 k) (FunField k)

/-! ### The shear on `k[x,y]` -/

/-- `x ↦ x + l y`, `y ↦ y`. -/
noncomputable def shearHom (l : k) : Poly2 k →ₐ[k] Poly2 k :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1, MvPolynomial.X 1]

@[simp] lemma shearHom_X0 (l : k) :
    shearHom l (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1 := by
  simp [shearHom]

@[simp] lemma shearHom_X1 (l : k) : shearHom l (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [shearHom]

lemma shearHom_comp (l l' : k) : (shearHom l).comp (shearHom l') = shearHom (l + l') := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [MvPolynomial.C_add]
    ring
  · simp

lemma shearHom_zero : shearHom (0 : k) = AlgHom.id k (Poly2 k) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp

/-- The shear as an algebra automorphism. -/
noncomputable def shear (l : k) : Poly2 k ≃ₐ[k] Poly2 k :=
  AlgEquiv.ofAlgHom (shearHom l) (shearHom (-l))
    (by rw [shearHom_comp, add_neg_cancel, shearHom_zero])
    (by rw [shearHom_comp, neg_add_cancel, shearHom_zero])

lemma shear_apply (l : k) (P : Poly2 k) : shear l P = shearHom l P := rfl

lemma shear_symm_apply (l : k) (P : Poly2 k) : (shear l).symm P = shearHom (-l) P := rfl

lemma shearHom_eq_polyMap (l : k) :
    shearHom l = polyMap (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1) (MvPolynomial.X 1) :=
  rfl

lemma jac_shear_gen (l : k) :
    jac (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1) (MvPolynomial.X 1 : Poly2 k) = 1 := by
  simp [jac]

/-- `J(σP, σQ) = σ J(P,Q)` (determinant one). -/
theorem jac_shear (l : k) (P Q : Poly2 k) :
    jac (shearHom l P) (shearHom l Q) = shearHom l (jac P Q) := by
  rw [shearHom_eq_polyMap, jac_polyMap, jac_shear_gen, mul_one]

theorem isKeller_shear (l : k) {P Q : Poly2 k} (h : IsKeller P Q) :
    IsKeller (shearHom l P) (shearHom l Q) := by
  unfold IsKeller at h ⊢
  rw [jac_shear]
  exact h.map _

/-! ### Extension to `k(x,y)` -/

/-- The automorphism of `k(x,y)` induced by an automorphism of `k[x,y]`. -/
noncomputable def extF (σ : Poly2 k ≃ₐ[k] Poly2 k) : FunField k ≃ₐ[k] FunField k :=
  IsFractionRing.algEquivOfAlgEquiv σ

@[simp] lemma extF_algebraMap (σ : Poly2 k ≃ₐ[k] Poly2 k) (P : Poly2 k) :
    extF σ (ι P) = ι (σ P) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap σ P

/-- `σ` maps `k(P)` into `k(σP)`. -/
theorem mem_baseField_map (σ : Poly2 k ≃ₐ[k] Poly2 k) {P : Poly2 k} {w : FunField k}
    (hw : w ∈ baseField P) : extF σ w ∈ baseField (σ P) := by
  unfold baseField at hw ⊢
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hw
  rw [IntermediateField.mem_adjoin_simple_iff]
  refine ⟨r, s, ?_⟩
  rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
  simp only [AlgEquiv.coe_algHom, extF_algebraMap]

/-! ### Pulled-back valuation subrings -/

theorem comap_val_lt_one {L : Type*} [Field L] (V : ValuationSubring L) (σ : L ≃+* L) (z : L) :
    (V.comap σ.toRingHom).valuation z < 1 ↔ V.valuation (σ z) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀, map_eq_zero_iff _ σ.injective]

/-! ### Good shears -/

/-- `l` is good for `V`: in the coordinates `(x + l y, y)` the chart normalisation `x ∉ V`, `y/x ∈ V` holds. -/
def Good (V : ValuationSubring (FunField k)) (l : k) : Prop :=
  ι (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1) ∉ V ∧
    ι (MvPolynomial.X 1) / ι (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1) ∈ V

lemma iota_C (c : k) : ι (MvPolynomial.C c) = algebraMap k (FunField k) c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma val_const {V : ValuationSubring (FunField k)} (hk : ∀ c : k, algebraMap k (FunField k) c ∈ V)
    {c : k} (hc : c ≠ 0) : V.valuation (algebraMap k (FunField k) c) = 1 := by
  have h0 : algebraMap k (FunField k) c ≠ 0 := (map_ne_zero _).2 hc
  have h1 := (V.valuation_le_one_iff _).2 (hk c)
  have h2 := (V.valuation_le_one_iff _).2 (hk c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  refine le_antisymm h1 ?_
  have h3 : V.valuation (algebraMap k (FunField k) c) ≠ 0 := by
    rwa [Ne, Valuation.zero_iff]
  exact (inv_le_one₀ (zero_lt_iff.mpr h3)).1 h2

lemma not_both_mem {V : ValuationSubring (FunField k)} (hk : ∀ c : k, algebraMap k (FunField k) c ∈ V)
    (hR : ∃ P : Poly2 k, ι P ∉ V) : ι (MvPolynomial.X 0) ∉ V ∨ ι (MvPolynomial.X 1) ∉ V := by
  by_contra h
  push_neg at h
  obtain ⟨P₀, hP₀⟩ := hR
  have hall : ∀ P : Poly2 k, ι P ∈ V := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => rw [iota_C]; exact hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact h.1
      · exact h.2
  exact hP₀ (hall P₀)

/-- **At most one bad `l` per place** (referee-3P F3). -/
theorem bad_subsingleton (V : ValuationSubring (FunField k))
    (hk : ∀ c : k, algebraMap k (FunField k) c ∈ V) (hR : ∃ P : Poly2 k, ι P ∉ V) :
    {l : k | ¬ Good V l}.Subsingleton := by
  set a := ι (MvPolynomial.X 0)
  set b := ι (MvPolynomial.X 1)
  have hsum : ∀ l : k, ι (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1) =
      a + algebraMap k (FunField k) l * b := by
    intro l; rw [map_add, map_mul, iota_C]
  -- sufficient condition for goodness
  have hgood : ∀ l : k, V.valuation b ≤ V.valuation (a + algebraMap k (FunField k) l * b) →
      1 < V.valuation (a + algebraMap k (FunField k) l * b) → Good V l := by
    intro l h1 h2
    refine ⟨?_, ?_⟩
    · rw [hsum, ← V.valuation_le_one_iff]; exact not_le.mpr h2
    · rw [hsum, ← V.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ h1 zero_le'
  intro l₁ hl₁ l₂ hl₂
  by_contra hne
  by_cases hbV : b ∈ V
  · -- `y ∈ V`: then `x ∉ V` and every `l` is good
    have ha : a ∉ V := (not_both_mem hk hR).resolve_right (not_not.mpr hbV)
    apply hl₁
    have hva : 1 < V.valuation a := by rw [← not_le, V.valuation_le_one_iff]; exact ha
    have hvb : V.valuation (algebraMap k (FunField k) l₁ * b) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' ((V.valuation_le_one_iff _).2 (hk l₁)) ((V.valuation_le_one_iff _).2 hbV)
    have he : V.valuation (a + algebraMap k (FunField k) l₁ * b) = V.valuation a :=
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hvb hva)
    refine hgood l₁ ?_ (by rw [he]; exact hva)
    rw [he]
    exact le_trans ((V.valuation_le_one_iff _).2 hbV) hva.le
  · -- `y ∉ V`: a bad `l` has `v(x + l y) < v(y)`; two of them give `v((l₁ − l₂) y) < v(y)`
    have hvb : 1 < V.valuation b := by rw [← not_le, V.valuation_le_one_iff]; exact hbV
    have hbad : ∀ l : k, ¬ Good V l →
        V.valuation (a + algebraMap k (FunField k) l * b) < V.valuation b := by
      intro l hl
      by_contra h
      push_neg at h
      exact hl (hgood l h (lt_of_lt_of_le hvb h))
    have h1 := hbad l₁ hl₁
    have h2 := hbad l₂ hl₂
    have e : (a + algebraMap k (FunField k) l₁ * b) - (a + algebraMap k (FunField k) l₂ * b) =
        algebraMap k (FunField k) (l₁ - l₂) * b := by
      rw [map_sub]; ring
    have h3 : V.valuation (algebraMap k (FunField k) (l₁ - l₂) * b) < V.valuation b := by
      rw [← e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
    rw [map_mul, val_const hk (sub_ne_zero.mpr hne), one_mul] at h3
    exact lt_irrefl _ h3

/-- **A common good shear** for finitely many places `V ⊇ k` with `k[x,y] ⊄ V` (`k` infinite). -/
theorem exists_good [Infinite k] (S : Finset (ValuationSubring (FunField k)))
    (hS : ∀ V ∈ S, (∀ c : k, algebraMap k (FunField k) c ∈ V) ∧ ∃ P : Poly2 k, ι P ∉ V) :
    ∃ l : k, ∀ V ∈ S, Good V l := by
  classical
  have hfin : (⋃ V ∈ (S : Set (ValuationSubring (FunField k))), {l : k | ¬ Good V l}).Finite :=
    Set.Finite.biUnion S.finite_toSet
      (fun V hV => (bad_subsingleton V (hS V hV).1 (hS V hV).2).finite)
  obtain ⟨l, hl⟩ := hfin.infinite_compl.nonempty
  refine ⟨l, fun V hV => ?_⟩
  by_contra h
  exact hl (Set.mem_biUnion (Finset.mem_coe.mpr hV) h)

end RationalFibre.PR
