module

public import SymPlGH.Problem.White.WhiteBigonSuccessorWordDirectory
public import SymPlGH.Problem.AlignedMapMeasuredCuts
public import SymPlGH.Problem.Ordered.OrderedCutDartRows

/-!
# Read the successor directory on the actual subdivided old drawing

The contact order is the order of the original measured gate marks.
It may differ from the order used by the original edge roster.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Kasteleyn

variable {E : Type} {n m : ℕ} (C : OrderedEdgeCuts E) (original : Dart E ≃ Fin n) (contact : Fin m ≃ C.Cut)

/-- Keep the original flags and put the two arms of each actual cut at
its own emitted chronological positions. -/
def chronologicalDart : Dart C.Piece ≃ Fin (n+2*m) :=
  C.armEquiv.symm.trans
    ((Equiv.sumCongr original ((contact.symm.prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))))).trans finSumFinEquiv)

/-- The chronological dart of the original arm of `a` is the original dart of `a`. -/
@[simp] theorem chronologicalDart_original (a : Dart E) :
    (C.chronologicalDart original contact (C.originalArm a)).val = (original a).val := by
  rw [← C.armEquiv_original a]
  simp only [chronologicalDart,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,
    Sum.map_inl,finSumFinEquiv_apply_left,Fin.val_castAdd]

end PlanarHom.MultiGraph.OrderedEdgeCuts

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open PlanarHom MultiGraph Kasteleyn

variable {V E : Type} {A : MultiGraph V E} {code : MapCode} {valid : code.WellFormed}
  (align : EdgeOccurrenceAlignment code valid A)

end SymPlGH.Record
