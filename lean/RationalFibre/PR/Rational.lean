/-
Lemma PR without normalisation, and its corollary for a generator.

* `lemmaPR`: [k = k̄, char 0] `(F,G)` Keller, `V` a valuation subring of `k(x,y)` with `k(F) ⊂ V` and `G ∉ V`
  (i.e. `V ∈ poleSet F G`).  Then every `f ∈ V` is congruent mod `𝔪_V` to an element of `k(F)`:
  the residue field of every pole place of `G` over `k(F)` is `k(F)` (routeA/RESULT.md §1, claim 1).
  Proof: a shear `x ↦ x + l y` good for `V` (`PR/Linear.lean`) brings `V` into the chart normalisation, then
  `lemmaPR_norm` (`PR/Residue.lean`).
* `pole_place_value`: for any `t ∈ k(x,y)`, either `t ∈ V` and `t ≡ a mod 𝔪_V` with `a ∈ k(F)`, or `t ∉ V` and
  `t⁻¹ ∈ 𝔪_V` (routeA §1, claim 2: a pole place is `t = a`, `a ∈ K`, or `t = ∞`).
-/
import RationalFibre.PR.Residue
import RationalFibre.PR.Linear

namespace RationalFibre.PR

open RationalFibre.Chart

universe u

variable {k : Type u} [Field k]

local notation "ι" => algebraMap (Poly2 k) (FunField k)

/-- **Lemma PR.**  [k = k̄, char 0] `(F,G)` Keller, `k(F) ⊂ V`, `G ∉ V`.  Every `f ∈ V` is congruent modulo
`𝔪_V` to an element of `k(F)`. -/
theorem lemmaPR [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    (V : ValuationSubring (FunField k)) (hV : ∀ w ∈ baseField F, w ∈ V) (hG : ι G ∉ V) :
    ∀ f ∈ V, ∃ φ ∈ baseField F, V.valuation (f - φ) < 1 := by
  have hk : ∀ c : k, algebraMap k (FunField k) c ∈ V := fun c =>
    hV _ ((baseField F).algebraMap_mem c)
  obtain ⟨l, hl⟩ := exists_good {V} (by
    intro W hW
    rw [Finset.mem_singleton] at hW
    subst hW
    exact ⟨hk, G, hG⟩)
  obtain ⟨hx, hyx⟩ := hl V (Finset.mem_singleton_self V)
  set σ := shear l with hσ
  set Θ := extF σ with hΘ
  set V' := V.comap Θ.toRingEquiv.toRingHom with hV'def
  set F' := σ.symm F with hF'
  set G' := σ.symm G with hG'
  have hσF : σ F' = F := σ.apply_symm_apply F
  have hσG : σ G' = G := σ.apply_symm_apply G
  have hK' : IsKeller F' G' := isKeller_shear (-l) hK
  have hV' : ∀ w ∈ baseField F', w ∈ V' := by
    intro w hw
    rw [ValuationSubring.mem_comap]
    show Θ w ∈ V
    have := mem_baseField_map σ hw
    rw [hσF] at this
    exact hV _ this
  have hG'V : ι G' ∉ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ (ι G') ∉ V
    rw [hΘ, extF_algebraMap, hσG]
    exact hG
  have hx' : xF k ∉ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ (ι (MvPolynomial.X 0)) ∉ V
    rw [hΘ, extF_algebraMap, hσ, shear_apply, shearHom_X0]
    exact hx
  have hyx' : yF k / xF k ∈ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ (ι (MvPolynomial.X 1) / ι (MvPolynomial.X 0)) ∈ V
    rw [map_div₀, hΘ, extF_algebraMap, extF_algebraMap, hσ, shear_apply, shear_apply, shearHom_X0,
      shearHom_X1]
    exact hyx
  intro f hf
  have hf' : Θ.symm f ∈ V' := by
    rw [ValuationSubring.mem_comap]
    show Θ (Θ.symm f) ∈ V
    rw [AlgEquiv.apply_symm_apply]
    exact hf
  obtain ⟨φ', hφ', hval⟩ := lemmaPR_norm hK' V' hV' hG'V hx' hyx' _ hf'
  refine ⟨Θ φ', ?_, ?_⟩
  · have := mem_baseField_map σ hφ'
    rwa [hσF] at this
  · rw [hV'def, comap_val_lt_one] at hval
    have e : Θ.toRingEquiv (Θ.symm f - φ') = f - Θ φ' := by
      rw [map_sub]
      show Θ (Θ.symm f) - Θ φ' = f - Θ φ'
      rw [AlgEquiv.apply_symm_apply]
    rw [e] at hval
    exact hval

/-- **Pole places are rational** (routeA §1, claim 2): at a pole place `V` of `G` over `k(F)`, any `t` is either
`≡ a mod 𝔪_V` with `a ∈ k(F)`, or has `t⁻¹ ∈ 𝔪_V`. -/
theorem pole_place_value [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    (V : ValuationSubring (FunField k)) (hV : ∀ w ∈ baseField F, w ∈ V) (hG : ι G ∉ V)
    (t : FunField k) :
    (t ∈ V ∧ ∃ a ∈ baseField F, V.valuation (t - a) < 1) ∨
      (t ∉ V ∧ t ≠ 0 ∧ V.valuation t⁻¹ < 1) := by
  by_cases ht : t ∈ V
  · exact Or.inl ⟨ht, lemmaPR hK V hV hG t ht⟩
  · right
    have ht0 : t ≠ 0 := fun h => ht (h ▸ V.zero_mem)
    have h1 : t⁻¹ ∈ V.nonunits := (V.inv_mem_nonunits_iff).2 (Or.inr ht)
    exact ⟨ht, ht0, V.mem_nonunits_iff.1 h1⟩

/-- The same for `V ∈ poleSet F G`. -/
theorem poleSet_value [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    {V : ValuationSubring (FunField k)} (hV : V ∈ poleSet F G) (t : FunField k) :
    (t ∈ V ∧ ∃ a ∈ baseField F, V.valuation (t - a) < 1) ∨
      (t ∉ V ∧ t ≠ 0 ∧ V.valuation t⁻¹ < 1) :=
  pole_place_value hK V hV.1 hV.2 t

end RationalFibre.PR
