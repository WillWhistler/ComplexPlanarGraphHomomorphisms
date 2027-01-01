module

public import SymPlGH.Problem.Qrim.QrimPhysicalSiteRanks
public import SymPlGH.Problem.Qrim.QrimMeasuredWireValue

/-!
# Count exactly the private colours and directed paid copies

Each measured active return has two directed crossing copies.
Grouping the actual new column addresses by their row contour
keeps one private variable for every cap tip and transverse pin.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Kasteleyn SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- Keep the two actual directed mouths of every active return. -/
def qrimReturnDartEquiv {E : Type} (active : Finset E) :
    QrimReturnDart active ≃ active × Bool where
  toFun d := (⟨d.val.1,d.property⟩,d.val.2)
  invFun e := ⟨(e.1.val,e.2),e.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace QrimPlacedRows

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

/-- The actual return visits in all the measured words are exactly
the directed retained returns, at the same original dart. -/
def activeReturnVisitEquiv :
    (Σ c : QrimRowComponent G returns column, C.ReturnIndex c) ≃ QrimReturnDart C.activeReturns :=
  Equiv.ofBijective
    (fun i => ⟨C.dart ⟨i.1,i.2.val⟩,C.dart_is_active _ i.2.property⟩)
    ⟨fun i j eq => by
        have same := C.dart_injective (congrArg Subtype.val eq)
        rcases i with ⟨c,⟨i,atRow⟩⟩
        rcases j with ⟨d,⟨j,on_row⟩⟩
        cases same
        rfl,
      fun dart => by
        obtain ⟨visit,atDart⟩ := C.exists_visit_at_return dart
        have head : column (G.dartPair dart.val).2 = false := by
          have returned := (Finset.mem_filter.mp dart.property).1
          rcases dart with ⟨⟨e,side⟩,live⟩
          cases side
          · exact (C.rowEdge e returned).1
          · exact (C.rowEdge e returned).2
        exact ⟨⟨visit.1,⟨visit.2,atDart ▸ head⟩⟩,Subtype.ext atDart⟩⟩

/-- These are the same fresh slots used by the two independently
checked parts of the calculation: the per-component Q cycle and
the numbered shared-vertex chart. -/
def wirePrivateEquiv :
    (Σ c : QrimRowComponent G returns column, C.WirePrivate c) ≃ C.PrivateColumnSite :=
  (Equiv.sigmaSumDistrib (fun c => C.Index c × Bool) (fun c => C.ReturnIndex c × Bool)).trans
    ((Equiv.sigmaProdDistrib (fun c => C.Index c) Bool).symm.sumCongr
      ((Equiv.sigmaProdDistrib (fun c => C.ReturnIndex c) Bool).symm.trans
        (C.activeReturnVisitEquiv.prodCongr (Equiv.refl Bool))))

variable (input : QrimRowsInput) (site : V ↪ ℕ) (number : E ↪ ℕ)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map (realQrimContact (G := G) site number column)))

abbrev QrimExactWidthCounts.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimExactWidthCounts

include read

theorem numberedQrim_dart_count [Fintype E] :
    (issued input).1.1.length = 2 * C.activeReturns.card := by
  have count := Fintype.card_congr (C.numberedQrimDartRank input site number component read)
  rw [Fintype.card_fin] at count
  rw [← count]
  rw [Fintype.card_congr (qrimReturnDartEquiv C.activeReturns),Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe,Nat.mul_comm]

theorem numberedQrim_private_count [Fintype V] [Fintype E] :
    (issued input).2.length = ∑ c : QrimRowComponent G returns column, Fintype.card (C.WirePrivate c) := by
  have count := Fintype.card_congr (C.numberedQrimColumnRank input site number component read)
  have grouped := Fintype.card_congr C.wirePrivateEquiv
  rw [Fintype.card_fin] at count
  rw [← count,← grouped,Fintype.card_sigma]

end QrimPlacedRows

end SymPlGH.TwoSorted
