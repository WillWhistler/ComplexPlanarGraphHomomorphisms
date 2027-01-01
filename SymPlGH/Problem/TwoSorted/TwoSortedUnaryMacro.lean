module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroAssembly

/-!
# Number an actual unary as a rooted marked macro

The attaching site is kept as the distinguished root. The other
sites are numbered within their two shores. This preserves the
incident edges, private words, and all the local degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.UnmarkedUnary

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  (U : UnmarkedUnary R side)

/-- The private vertices of a unary on its own shore. -/
abbrev SameSites := {v : U.gadget.OneRootPrivate // shoreSide v.val = side}
/-- The private vertices of a unary on the opposite shore. -/
abbrev OppositeSites := {v : U.gadget.OneRootPrivate // shoreSide v.val = !side}

/-- The number of same-shore private vertices. -/
abbrev sameCount := Fintype.card U.SameSites
/-- The number of opposite-shore private vertices. -/
abbrev oppositeCount := Fintype.card U.OppositeSites

/-- A numbering of the same-shore private vertices. -/
def sameNumber : U.SameSites ≃ Fin U.sameCount := Fintype.equivFin _
/-- A numbering of the opposite-shore private vertices. -/
def oppositeNumber : U.OppositeSites ≃ Fin U.oppositeCount := Fintype.equivFin _

def oppositeComplement :
    {v : U.gadget.OneRootPrivate // ¬ shoreSide v.val = side} ≃ U.OppositeSites :=
  Equiv.subtypeEquivRight (fun v => by cases side <;> cases (shoreSide v.val) <;> simp)

/-- The numbering of all private vertices by shore. -/
def privateNumber : U.gadget.OneRootPrivate ≃ Fin U.sameCount ⊕ Fin U.oppositeCount :=
  (Equiv.sumCompl (fun v : U.gadget.OneRootPrivate => shoreSide v.val = side)).symm.trans
    (U.sameNumber.sumCongr (U.oppositeComplement.trans U.oppositeNumber))

/-- Same-shore private vertices are numbered on the same shore. -/
@[simp] theorem privateNumber_same (v : U.SameSites) :
    U.privateNumber v.val = .inl (U.sameNumber v) := by
  have split :
      (Equiv.sumCompl (fun w : U.gadget.OneRootPrivate => shoreSide w.val = side)).symm v.val = .inl v :=
    Equiv.sumCompl_symm_apply_of_pos (p := fun w : U.gadget.OneRootPrivate => shoreSide w.val = side) v.property
  unfold privateNumber
  rw [Equiv.trans_apply,split]
  rfl

/-- Opposite-shore private vertices are numbered on the opposite shore. -/
@[simp] theorem privateNumber_opposite (v : U.OppositeSites) :
    U.privateNumber v.val = .inr (U.oppositeNumber v) := by
  have apart : ¬ shoreSide v.val.val = side := by rw [v.property]; cases side <;> decide
  have split :
      (Equiv.sumCompl (fun w : U.gadget.OneRootPrivate => shoreSide w.val = side)).symm v.val = .inr ⟨v.val,apart⟩ :=
    Equiv.sumCompl_symm_apply_of_neg (p := fun w : U.gadget.OneRootPrivate => shoreSide w.val = side) apart
  unfold privateNumber
  rw [Equiv.trans_apply,split]
  rfl

private abbrev E := Fin U.gadget.input.graph.val.edges.length
private abbrev RootedVertex := PUnit.{1} ⊕ U.gadget.OneRootPrivate

private def tag : U.RootedVertex → Bool :=
  Sum.elim (fun _ => side) (fun v => shoreSide v.val)

private def marksAt (v : U.gadget.OneRootPrivate) {tag : Bool} (typed : shoreSide v.val = tag) :
    List (ShoreMark P tag) := by
  rcases v with ⟨v,off⟩
  cases tag
  · rcases v with x | y
    · exact U.gadget.input.leftMarks x
    · cases typed
  · rcases v with x | y
    · cases typed
    · exact U.gadget.input.rightMarks y

end SymPlGH.TwoSorted.UnmarkedUnary

namespace SymPlGH.TwoSorted

open PlanarHom.MultiGraph
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} {same opposite : ℕ}

/-- The field of a mark word extends by zero off its declared shore. -/
def supportedShoreWord (P : Presentation l r) (side : Bool)
    (marks : List (ShoreMark P side)) (x : Fin (l+r)) : P.field.K :=
  if typed : shoreSide (finSumFinEquiv.symm x) = side then
    shoreWordValue P side marks ⟨finSumFinEquiv.symm x,typed⟩
  else 0

/-- The weight of a private vertex of a marked macro, from its marks. -/
def MarkedRootedMacro.privateWeight (M : MarkedRootedMacro R side same opposite)
    (v : Fin same ⊕ Fin opposite) : Fin (l+r) → P.field.K :=
  Sum.elim (fun i => supportedShoreWord P side (M.sameMarks i))
    (fun i => supportedShoreWord P (!side) (M.oppositeMarks i)) v

/-- The rooted value of a marked macro at a root colour. -/
def MarkedRootedMacro.rootedValue (M : MarkedRootedMacro R side same opposite)
    (x : Colour l r side) : P.field.K :=
  rootedWeightedValue (M.code.oriented side) (symmetricBlock P.block) M.privateWeight (finSumFinEquiv x.val)

namespace UnmarkedUnary

variable (U : UnmarkedUnary R side)

end UnmarkedUnary

end SymPlGH.TwoSorted
