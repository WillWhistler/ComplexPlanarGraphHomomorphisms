module

public import SymPlGH.Problem.AllOnesComponentGenerators
public import SymPlGH.Problem.TorusPointPayment
public import SymPlGH.Core.PositiveAffineTorusRelation

/-!
# Oracle queries from a finite roster of unit tables

The source roster lies in the actual family in the all-ones
component. Its saturated Laurent tests suffice for every zero-free
point there. A joint query for those source labels pays each
specified point on their common slice.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Classical Matrix

/-- Under the closure, Hadamard and density hypotheses, there is a finite roster of unit tables
    with values in the all-ones component `Y` restricted to the source set, such that for every
    exponent vector `e` whose torus character has finite order on all roster tables, the character
    `e` equals one on every unit table with values in `Y`. -/
theorem exists_allOnesComponent_unitRoster {X K : Type} [Fintype X] [Field K] [CharZero K]
    [FiniteDimensional ℚ K]
    (F R : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (closed : @IsClosed _ (matrixFrameTopology X K) F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (source : R ⊆ F) (dense : F ⊆ @closure _ (matrixFrameTopology X K) R) :
    let Y := matrixAllOnesComponent F ones
    ∃ (a : ℕ) (roster : Fin a → X × X → Kˣ),
      (∀ l, unitTupleValues (roster l) ∈ matrixCoordinates '' (Y ∩ R)) ∧
      ∀ u : X × X → Kˣ, unitTupleValues u ∈ matrixCoordinates '' Y →
        ∀ e, (∀ l, IsOfFinOrder (torusCharacter e (roster l))) → torusCharacter e u = 1 := by
  intro Y
  let S := unitTuplesIn (matrixCoordinates '' (Y ∩ R))
  obtain ⟨_, _, _, _, read⟩ :=
    exists_finite_hadamard_generators_allOnesComponent F R ones closed hadamard source dense
  obtain ⟨T, tests⟩ := exists_finset_saturated_torus_tests S
  let index : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let roster (l : Fin (Fintype.card T)) : X × X → Kˣ := (index.symm l).val.val
  refine ⟨_, roster, fun l => (index.symm l).val.property, fun u member e torsion => ?_⟩
  apply (read u).mp member
  apply (mem_saturatedTorusLattice S e).mpr
  apply (tests e).mp
  intro x hx
  let choice : T := ⟨x, hx⟩
  have h := torsion (index choice)
  simpa only [roster, index.symm_apply_apply] using h

variable {Q W I : Type} [Fintype I] {q b u dt a : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

end SymPlGH.TwoSorted
