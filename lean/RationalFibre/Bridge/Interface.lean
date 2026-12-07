/-
The interface between the Bridge (assembly layer) and the two remaining hand-proved inputs of the rational-fibre
theorem: Lemma PR (pole places are `k(F)`-rational) and Theorem 3P′ (three rational poles ⟹ `deg F ∣ deg G`).
See `lean/INTERFACE.md`. These are `Prop`-valued definitions, not axioms.
-/
import RationalFibre.MainC

namespace RationalFibre

/-- (a) **Lemma PR** (routeA/RESULT.md §1; referee-PR/REPORT.md): at every pole place `V` of `G` over `K = k(F)`
the residue field is `K`: every `f ∈ V` is congruent mod the maximal ideal to some `ψ ∈ k(F)`. -/
def LemmaPRStatement (k : Type*) [Field k] : Prop :=
  ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F →
    ∀ V ∈ poleSet F G, ∀ f ∈ V, ∃ ψ ∈ baseField F, f - ψ ∈ V.nonunits

/-- The only consequence of (a) the Bridge uses: a generator `t` lying in a pole place is congruent to an element
of `k(F)`. -/
def LemmaPRWeak (k : Type*) [Field k] : Prop :=
  ∀ F G : Poly2 k, IsKeller F G → ∀ t : FunField k,
    IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ →
    ∀ V ∈ poleSet F G, t ∈ V → ∃ c ∈ baseField F, t - c ∈ V.nonunits

theorem LemmaPRStatement.weak {k : Type*} [Field k] (h : LemmaPRStatement k) : LemmaPRWeak k :=
  fun F G hK t ht V hV htV => h F G hK ⟨t, ht⟩ V hV t htV

/-- (b) **Theorem 3P′** (routeP/RESULT.md §2; referee-3P/REPORT.md): if `k(F, s) = k(x,y)` and `G` has pole places
over `K` at `s = 0`, `s = 1` and `s = ∞`, then `deg F ∣ deg G`. -/
def Theorem3PStatement (k : Type*) [Field k] : Prop :=
  ∀ F G : Poly2 k, IsKeller F G → ∀ s : FunField k,
    IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, s} = ⊤ →
    (∃ V ∈ poleSet F G, s ∈ V.nonunits) →
    (∃ V ∈ poleSet F G, s - 1 ∈ V.nonunits) →
    (∃ V ∈ poleSet F G, s ∉ V) →
    F.totalDegree ∣ G.totalDegree

end RationalFibre
