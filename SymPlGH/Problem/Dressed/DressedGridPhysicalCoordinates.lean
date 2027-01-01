module

public import SymPlGH.Problem.Dressed.DressedComponentTensor
public import SymPlGH.Problem.Paid.PaidDressedGridPhaseRoster

/-!
# Uniform numbering of the physical grid fibres

Number the original colours without changing their component and
site labels. Each ordered shore has its own common twin width.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube)
open scoped Classical

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable (G : D.DressedCoreGridFrame)
local notation "Dom" => crossDomains l r

/-- Read the component and cube site on either original shore. -/
def shoreCoordinate : (side : Bool) → Dom (crossCapRoot side) → Fin G.count × Cube G.dimension
  | false => G.leftCoordinate
  | true => G.rightCoordinate

/-- Each physical fibre over the component and site has the same
positive cardinality on the specified shore. -/
theorem exists_shoreGridWidth [Nonempty (Dom 0)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (side : Bool) : ∃ width : ℕ, 0 < width ∧
      ∀ b, Nat.card {x // G.shoreCoordinate side x = b} = width := by
  let i := D.quotientClass (Classical.choice (inferInstance : Nonempty (Dom 0))).val
  obtain ⟨width,positive,fibres⟩ := D.exists_uniform_quotientClass_fibres reduced zeroFree
    (Nat.zero_lt_of_lt i.isLt) notHard (crossCapRoot side)
  let cls : Fin q ≃ Fin G.count × Cube G.dimension := if side then G.rightClass else G.leftClass
  have read (x : Dom (crossCapRoot side)) : G.shoreCoordinate side x = cls (D.quotientClass x.val) := by
    cases side <;> rfl
  refine ⟨width,positive,fun b => ?_⟩
  let e : {x // G.shoreCoordinate side x = b} ≃
      {x : Dom (crossCapRoot side) // D.quotientClass x.val = cls.symm b} :=
    Equiv.subtypeEquivRight (fun x => by rw [read]; exact (cls.eq_symm_apply).symm)
  exact (Nat.card_congr e).trans (fibres (cls.symm b))

/-- Number the common finite fibres, keeping each component and site. -/
def shorePhysicalCoordinates (side : Bool) (width : ℕ)
    (fibres : ∀ b, Nat.card {x // G.shoreCoordinate side x = b} = width) :
    Dom (crossCapRoot side) ≃ Fin G.count × (Fin width × Cube G.dimension) :=
  (((Equiv.sigmaFiberEquiv (G.shoreCoordinate side)).symm.trans
      (Equiv.sigmaEquivProdOfEquiv (fun b => Finite.equivFinOfCardEq (fibres b)))).trans
    (Equiv.prodAssoc _ _ _)).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))

/-- With fibres of constant size `width`, the shore physical coordinates of `x` record its shore
    coordinate in their first and last components. -/
@[simp] theorem shorePhysicalCoordinates_read (side : Bool) (width : ℕ)
    (fibres : ∀ b, Nat.card {x // G.shoreCoordinate side x = b} = width)
    (x : Dom (crossCapRoot side)) :
    let fin := G.shorePhysicalCoordinates side width fibres x
    (fin.1,fin.2.2) = G.shoreCoordinate side x := rfl

/-- The numbered component and site still identify the literal
native proportional-colour class. -/
theorem shoreCoordinate_same_class (side : Bool) (x y : Dom (crossCapRoot side)) :
    D.NativeTwins (crossCapRoot side) x y ↔ G.shoreCoordinate side x = G.shoreCoordinate side y := by
  rw [D.nativeTwins_iff_quotientClass]
  cases side
  · exact G.leftClass.injective.eq_iff.symm
  · exact G.rightClass.injective.eq_iff.symm

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
