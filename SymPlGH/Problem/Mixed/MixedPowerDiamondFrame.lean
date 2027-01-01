module

public import SymPlGH.Problem.PhysicalOppositeDiamond
public import PlanarHom.PlanarRibbonExistence

/-!
# The four independently powered arms of an opposite diamond

A second source exponent changes the multiplicity of each arm.
The inserted chord keeps its original occurrences, and one retained
outer arc certifies that the two exposed terminals still share a face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical

/-- The four arm bundles surround the original chord. -/
abbrev MixedPowerDiamondEdges (copies : Fin 4 → ℕ) (E : Type) :=
  (Σ i : Fin 4, Fin (copies i)) ⊕ E

/-- Each of the four arms has its own physical multiplicity. -/
def mixedPowerDiamond {I E : Type} (copies : Fin 4 → ℕ) (G : TwoTerminal I E) :
    TwoTerminal (Bool ⊕ I) (MixedPowerDiamondEdges copies E) where
  src
    | .inl e => .inr (.inl (decide (e.1.val % 2 = 1)))
    | .inr e => oppositeDiamondChordVertex (G.src e)
  dst
    | .inl e => .inl (decide (2 ≤ e.1.val))
    | .inr e => oppositeDiamondChordVertex (G.dst e)

private def baseCount {E : Type} (copies : Fin 4 → ℕ) : OppositeDiamondEdges 2 E ⊕ Unit → ℕ
  | .inl (.inl i) => copies i.1
  | _ => 1

private theorem single_arm (i : Fin 4) : oppositeDiamondCopies 2 i = 1 := by
  simp [oppositeDiamondCopies]

private def baseArm (i : Fin 4) : Fin (oppositeDiamondCopies 2 i) :=
  single_arm i ▸ (0 : Fin 1)

private def augmentedEdges {E : Type} (copies : Fin 4 → ℕ) :
    (Σ e : OppositeDiamondEdges 2 E ⊕ Unit, Fin (baseCount copies e)) ≃ (MixedPowerDiamondEdges copies E ⊕ Unit) where
  toFun
    | ⟨.inl (.inl ⟨i,_⟩),j⟩ => .inl (.inl ⟨i,j⟩)
    | ⟨.inl (.inr e),_⟩ => .inl (.inr e)
    | ⟨.inr _,_⟩ => .inr ()
  invFun
    | .inl (.inl ⟨i,j⟩) => ⟨.inl (.inl ⟨i,baseArm i⟩),j⟩
    | .inl (.inr e) => ⟨.inl (.inr e),⟨0,Nat.zero_lt_one⟩⟩
    | .inr _ => ⟨.inr (),⟨0,Nat.zero_lt_one⟩⟩
  left_inv := by
    rintro ⟨((⟨i,k⟩ | e) | extra), j⟩
    · have same : k = baseArm i := by
        have single := single_arm i
        have unique : Subsingleton (Fin (oppositeDiamondCopies 2 i)) := single ▸ (inferInstance : Subsingleton (Fin 1))
        exact unique.elim _ _
      subst k
      rfl
    · have same : j = (⟨0,Nat.zero_lt_one⟩ : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
      cases same
      rfl
    · cases extra
      have same : j = (⟨0,Nat.zero_lt_one⟩ : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
      cases same
      rfl
  right_inv := by rintro ((⟨i,j⟩ | e) | ⟨⟩) <;> rfl

/-- Arming a chord at two separate powers keeps both exposed vertices
on the unbounded face. -/
theorem mixedPowerDiamond_planarEdgeGadget {I E : Type} [Finite I] [Finite E]
    (copies : Fin 4 → ℕ) (G : TwoTerminal I E) (drawing : PlanarEdgeGadget G) :
    PlanarEdgeGadget (mixedPowerDiamond copies G) := by
  let F := expandedOppositeDiamond 2 G
  obtain ⟨D, outside⟩ := expandedOppositeDiamond_planarEdgeGadget 2 G drawing
  have wide : (F.withEdge (.inl false) (.inl true)).Planar := outside.withEdge_planar (by simp)
  have expanded := wide.replicateOccurrences (baseCount copies)
  let iso : IncidenceEquiv
      ((F.withEdge (.inl false) (.inl true)).replicateOccurrences (baseCount copies))
      ((mixedPowerDiamond copies G).withEdge (.inl false) (.inl true)) := {
    vertex := Equiv.refl _
    edge := augmentedEdges copies
    src_eq := by rintro ⟨((⟨i,k⟩ | e) | ⟨⟩), j⟩ <;> rfl
    dst_eq := by rintro ⟨((⟨i,k⟩ | e) | ⟨⟩), j⟩ <;> rfl }
  obtain ⟨augmented⟩ := iso.planar_iff.mp expanded
  obtain ⟨straight,contact⟩ := augmented.withoutAddedEdge_cofacial.exists_straightTerminalDrawing (by simp)
  obtain ⟨normal,box,left,right⟩ := straight.exists_normalizedSlitDrawing (by simp) contact
  exact (stripDrawingOfSlit normal box left right).planarEdgeGadget

end SymPlGH.TwoSorted
