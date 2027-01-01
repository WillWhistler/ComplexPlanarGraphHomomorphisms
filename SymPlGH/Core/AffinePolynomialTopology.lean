module

public import SymPlGH.Core.RelativeClosedFinitePartition
public import Mathlib.Topology.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar

/-!
# The point-set affine polynomial topology

Closed sets are exactly the fixed points of `polynomialClosure`.
Polynomial tuple maps are continuous for this topology, and its
topological closure agrees with the algebraic closure. The
topology is an explicit definition rather than a global instance,
avoiding conflict with analytic topologies on number fields.

This topology is useful for translations on matrix unit groups. Its
product topology is generally too coarse to make matrix
multiplication jointly continuous; later component arguments use
separate continuity.
-/

@[expose] public section

namespace SymPlGH

variable {ι κ K : Type*} [Field K]

/-- The Zariski-type topology on `ι → K` whose closed sets are the polynomially closed sets. -/
@[instance_reducible]
noncomputable def affinePolynomialTopology (ι K : Type*)
    [Field K] : TopologicalSpace (ι → K) :=
  TopologicalSpace.ofClosed
    {S : Set (ι → K) | polynomialClosure S = S}
    (by simpa using (polynomialClosure_empty (ι := ι) (K := K)))
    (by
      intro family hfamily
      apply Set.Subset.antisymm
      · intro x hx S hS
        have hSclosed := hfamily hS
        change polynomialClosure S = S at hSclosed
        have hsubset : ⋂₀ family ⊆ S := Set.sInter_subset_of_mem hS
        have hpoint := polynomialClosure_mono hsubset hx
        rwa [hSclosed] at hpoint
      · exact subset_polynomialClosure _)
    (by
      intro S hS T hT
      change polynomialClosure S = S at hS
      change polynomialClosure T = T at hT
      change polynomialClosure (S ∪ T) = S ∪ T
      rw [polynomialClosure_union, hS, hT])

/-- A set is closed in the affine polynomial topology exactly when it equals its polynomial
    closure. -/
theorem isClosed_affinePolynomialTopology_iff
    (S : Set (ι → K)) :
    @IsClosed (ι → K) (affinePolynomialTopology ι K) S ↔
      polynomialClosure S = S := by
  letI : TopologicalSpace (ι → K) := affinePolynomialTopology ι K
  constructor
  · intro h
    have hopen := h.isOpen_compl
    change polynomialClosure (Sᶜ)ᶜ = (Sᶜ)ᶜ at hopen
    simpa only [compl_compl] using hopen
  · intro h
    refine ⟨?_⟩
    change polynomialClosure (Sᶜ)ᶜ = (Sᶜ)ᶜ
    simpa only [compl_compl] using h

/-- The closure in the affine polynomial topology is the polynomial closure. -/
theorem affinePolynomialTopology_closure_eq
    (S : Set (ι → K)) :
    @closure (ι → K) (affinePolynomialTopology ι K) S =
      polynomialClosure S := by
  letI : TopologicalSpace (ι → K) := affinePolynomialTopology ι K
  apply Set.Subset.antisymm
  · apply closure_minimal (subset_polynomialClosure S)
    exact (isClosed_affinePolynomialTopology_iff
      (polynomialClosure S)).mpr (polynomialClosure_idempotent S)
  · have hclosed : polynomialClosure (closure S) = closure S :=
      (isClosed_affinePolynomialTopology_iff (closure S)).mp isClosed_closure
    have hsubset := polynomialClosure_mono (subset_closure : S ⊆ closure S)
    simpa only [hclosed] using hsubset

/-- Polynomial maps are continuous for the affine polynomial topologies. -/
theorem polynomialTupleMap_continuous
    (coordinate : κ → MvPolynomial ι K) :
    @Continuous (ι → K) (κ → K)
      (affinePolynomialTopology ι K)
      (affinePolynomialTopology κ K)
      (polynomialTupleMap coordinate) := by
  letI : TopologicalSpace (ι → K) := affinePolynomialTopology ι K
  letI : TopologicalSpace (κ → K) := affinePolynomialTopology κ K
  apply continuous_iff_isClosed.mpr
  intro T hT
  apply (isClosed_affinePolynomialTopology_iff _).mpr
  apply Set.Subset.antisymm
  · intro x hx
    have himage : polynomialTupleMap coordinate x ∈
        polynomialClosure (polynomialTupleMap coordinate ''
          (polynomialTupleMap coordinate ⁻¹' T)) :=
      polynomialTupleMap_closure_image coordinate _ ⟨x, hx, rfl⟩
    have hsubset : polynomialTupleMap coordinate ''
        (polynomialTupleMap coordinate ⁻¹' T) ⊆ T := by
      rintro y ⟨z, hz, rfl⟩
      exact hz
    have hTclosed : polynomialClosure T = T :=
      (isClosed_affinePolynomialTopology_iff T).mp hT
    have hpoint := polynomialClosure_mono hsubset himage
    rw [hTclosed] at hpoint
    exact hpoint
  · exact subset_polynomialClosure _

end SymPlGH
