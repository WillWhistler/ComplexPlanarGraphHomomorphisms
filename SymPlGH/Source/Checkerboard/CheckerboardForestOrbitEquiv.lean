module

public import SymPlGH.Source.Checkerboard.CheckerboardSourceEdgeNames

/-!
# Active orbit classes and original forest components

The crosswalk maps current orbits into the corresponding original
forest components. Its image is exactly the components represented
by a retained dart.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {code : MapCode} {p : Perm (Fin code.dartCount)}
variable {D : Type*} {q : Perm D} {origin : D → Fin code.dartCount} {selected : Set code.CanonicalEdgeDart}

/-- Components on original vertex or face orbits under the chosen
original edge set. -/
abbrev CheckerboardForestComponent (code : MapCode) (p : Perm (Fin code.dartCount))
    (selected : Set code.CanonicalEdgeDart) :=
  FiniteRelation.ClosureQuotient (NamedEdgeStep (code.checkerboardEdgeSource p) (code.checkerboardEdgeTarget p) selected)

/-- The forest component of the orbit of a flag under `p`. -/
def checkerboardForestClass (code : MapCode) (p : Perm (Fin code.dartCount))
    (selected : Set code.CanonicalEdgeDart) (flag : Fin code.dartCount) :
    code.CheckerboardForestComponent p selected := ⟦(⟦flag⟧ : OrbitQuotient p)⟧

namespace CheckerboardOrbitForest

variable (chart : code.CheckerboardOrbitForest p q origin selected)

/-- The map to original components is an embedding on active orbit
classes. Each active flag is sent to the class of its input flag. -/
def componentEmbedding : OrbitQuotient q ↪ code.CheckerboardForestComponent p selected where
  toFun := Quotient.lift (fun d => code.checkerboardForestClass p selected (origin d))
    (fun x y same => Quotient.sound ((chart.reads x y).mp same))
  inj' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b equal
    apply Quotient.sound
    exact (chart.reads a b).mpr (Quotient.exact equal)

/-- The component embedding sends the class of a flag to the forest class of its origin. -/
@[simp] theorem componentEmbedding_mk (flag : D) :
    chart.componentEmbedding ⟦flag⟧ = code.checkerboardForestClass p selected (origin flag) := rfl

/-- Current orbits are exactly the original forest components
represented by at least one current dart. -/
noncomputable def componentEquiv : OrbitQuotient q ≃
    {component : code.CheckerboardForestComponent p selected //
      ∃ flag : D, code.checkerboardForestClass p selected (origin flag) = component} :=
  Equiv.ofBijective
    (fun orbit => ⟨chart.componentEmbedding orbit,Quotient.inductionOn orbit (fun flag => ⟨flag,rfl⟩)⟩)
    ⟨fun _ _ equal => chart.componentEmbedding.injective (congrArg Subtype.val equal),by
      rintro ⟨component,flag,equal⟩
      exact ⟨⟦flag⟧,Subtype.ext equal⟩⟩

/-- The component equivalence sends an orbit to the forest class of its origin. -/
@[simp] theorem componentEquiv_mk (flag : D) :
    (chart.componentEquiv ⟦flag⟧).val = code.checkerboardForestClass p selected (origin flag) := rfl

end CheckerboardOrbitForest
end SymPlGH.Source.MapCode
