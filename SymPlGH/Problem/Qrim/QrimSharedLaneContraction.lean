module

public import SymPlGH.Problem.Qrim.QrimSharedBinaryRead
public import SymPlGH.Problem.Qrim.QrimWireLaneProduct
public import SymPlGH.Problem.Qrim.QrimWholeColumnContraction

/-!
# Gather the issued Q entries into the same measured wire cycles

The exterior factors come from the actual base word. The two
crossing factors at each original return add their own Q entry
between the two printed transverse pins before the cycle sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Kasteleyn
open scoped Classical BigOperators


variable {g : MixedCode} {b domains : ℕ} {valid : g.Valid b (domains+2)}
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column)

abbrev G_qrimSharedLaneContraction := g.toMultiGraph valid

private def IsReturnVisit (u : C.Visit) : Prop :=
  column ((G_qrimSharedLaneContraction (valid := valid)).dartPair (C.dart u)).2 = false

private def groupedReturns :
    (Σ c : QrimRowComponent (G_qrimSharedLaneContraction (valid := valid)) returns column, C.ReturnIndex c) ≃
      {u // C.IsReturnVisit u} where
  toFun i := ⟨⟨i.1,i.2.val⟩,i.2.property⟩
  invFun u := ⟨u.val.1,⟨u.val.2,u.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {Y Q K : Type} [CommSemiring K]

/-- The paid transverse entries, with each direction kept separate,
complete the actual exterior Q mask on the printed row cycles. -/
theorem sharedLaneProduct_eq_cycles (mask : Y → Y → K)
    (tag : Y → Q) (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0)
    (old : C.Column → Y) (fresh : C.PrivateColumnSite → Y) :
    (∏ e : C.RimEdge, mask (fresh (C.rimLaneSource e)) (Sum.elim old fresh (C.rimLaneTarget e))) *
      (∏ d : QrimReturnDart C.activeReturns, mask (fresh (.inr (d,false))) (fresh (.inr (d,true)))) =
      ∏ c : QrimRowComponent (G_qrimSharedLaneContraction (valid := valid)) returns column,
        ((qRimEdges (C.wireSites c)).map (fun e =>
          let a := Sum.elim old (fun p => fresh (C.wirePrivateEquiv ⟨c,p⟩))
          mask (a e.1) (a e.2))).prod := by
  let wedge (e : C.RimEdge) := mask (fresh (C.rimLaneSource e)) (Sum.elim old fresh (C.rimLaneTarget e))
  let seam (d : QrimReturnDart C.activeReturns) := mask (fresh (.inr (d,false))) (fresh (.inr (d,true)))
  let bridge (u : C.Visit) :=
    if C.IsReturnVisit u then
      mask (Sum.elim old fresh (C.rimLaneTarget (.inr (u,false))))
        (Sum.elim old fresh (C.rimLaneTarget (.inr (u,true))))
    else 1
  have bridgeAt (u : C.Visit) (h : C.IsReturnVisit u) :
      bridge u = seam ⟨C.dart u,C.dart_is_active u h⟩ := by
    have col : ¬column ((G_qrimSharedLaneContraction (valid := valid)).dartPair (C.dart u)).2 = true := by
      unfold IsReturnVisit at h
      simp [h]
    simp only [bridge,ite_eq_left h,rimLaneTarget,dite_eq_right col,seam,Sum.elim_inr]
  have bridgeOff (u : C.Visit) (h : ¬ C.IsReturnVisit u) : bridge u = 1 := ite_eq_right h
  have bridges : (∏ d, seam d) = ∏ u, bridge u := by
    calc
      _ = ∏ i : {u // C.IsReturnVisit u}, bridge i.val := by
        let scope := C.activeReturnVisitEquiv.symm.trans C.groupedReturns
        refine Fintype.prod_equiv scope _ _ fun d => ?_
        let i := C.activeReturnVisitEquiv.symm d
        have rel : C.activeReturnVisitEquiv i = d := C.activeReturnVisitEquiv.apply_symm_apply d
        exact (congrArg seam rel).symm.trans (bridgeAt (C.groupedReturns i).val (C.groupedReturns i).property).symm
      _ = _ := by
        rw [← Finset.prod_subtype (Finset.univ.filter (C.IsReturnVisit))
          (p := C.IsReturnVisit) (fun u => by simp) bridge,Finset.prod_filter]
        exact Finset.prod_congr rfl fun u _ => by
          by_cases h : C.IsReturnVisit u
          · rw [ite_eq_left h]
          · rw [ite_eq_right h,bridgeOff u h]
  have edges :
      (∏ e : C.RimEdge, wedge e) =
        (∏ u : C.Visit, wedge (.inl u)) *
        (∏ u : C.Visit, wedge (.inr (u,false)) * wedge (.inr (u,true))) := by
    rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
    congr 1
    exact Finset.prod_congr rfl (fun u _ => (Fintype.prod_bool _).trans (mul_comm _ _))
  have atRow (c : QrimRowComponent (G_qrimSharedLaneContraction (valid := valid)) returns column) :
      (∏ i : C.Index c,
        wedge (.inl ⟨c,i⟩) * wedge (.inr (⟨c,i⟩,false)) * wedge (.inr (⟨c,i⟩,true)) * bridge ⟨c,i⟩) =
      C.placedWireLaneProduct c mask old (fun p => fresh (C.wirePrivateEquiv ⟨c,p⟩)) := by
    unfold placedWireLaneProduct
    simp only
    refine Finset.prod_congr rfl fun i _ => ?_
    let u : C.Visit := ⟨c,i⟩
    let atTip (b : Bool) := fresh (.inl (u,b))
    let atFlank (b : Bool) := Sum.elim old fresh (C.rimLaneTarget (.inr (u,b)))
    have wing (b : Bool) : wedge (.inr (u,b)) = mask (atTip b) (atFlank b) := rfl
    have gap : wedge (.inl u) =
        mask (fresh (.inl (u,(C.dart u).2))) (fresh (.inl (C.next u,!(C.dart (C.next u)).2))) := rfl
    rw [gap,wing false,wing true]
    let head := ((G_qrimSharedLaneContraction (valid := valid)).dartPair (C.dart u)).2
    let bound (b : Bool) : C.Column ⊕ C.WirePrivate c :=
      if onCol : column head = true then .inl ⟨head,onCol⟩
      else .inr (.inr (⟨i,Bool.eq_false_of_not_eq_true onCol⟩,b))
    let colour := Sum.elim old (fun p : C.WirePrivate c => fresh (C.wirePrivateEquiv ⟨c,p⟩))
    change _ = mask (fresh (.inl (u,(C.dart u).2))) (fresh (.inl (C.next u,!(C.dart (C.next u)).2))) *
      mask (atTip false) (colour (bound false)) * mask (atTip true) (colour (bound true)) *
      (if column head = true then 1 else mask (colour (bound false)) (colour (bound true)))
    have boundAt (b : Bool) : colour (bound b) = atFlank b := by
      by_cases side : column head = true
      · simp only [bound,colour,atFlank,head,rimLaneTarget,dite_eq_left side,Sum.elim_inl]
      · simp only [bound,colour,atFlank,head,rimLaneTarget,dite_eq_right side,Sum.elim_inr]
        rfl
    rw [boundAt false,boundAt true]
    by_cases side : column head = true
    · have off : ¬ C.IsReturnVisit u := by
        unfold IsReturnVisit
        simp [head,side]
      rw [bridgeOff u off,ite_eq_left side]
    · rw [bridgeAt u (Bool.eq_false_of_not_eq_true side),ite_eq_right side]
      have outside : ¬ column ((g.toMultiGraph valid).dartPair (C.dart u)).2 = true := side
      simp only [atFlank,rimLaneTarget,dite_eq_right outside,seam,Sum.elim_inr]
  change (∏ e, wedge e) * (∏ d, seam d) = _
  rw [edges,bridges]
  calc
    _ = ∏ u : C.Visit, wedge (.inl u) * wedge (.inr (u,false)) * wedge (.inr (u,true)) * bridge u := by
      simp only [Finset.prod_mul_distrib,mul_assoc]
    _ = _ := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl (fun c _ => (atRow c).trans
        (C.placedWireLaneProduct_eq_cycle c tag mask entry old (fun p => fresh (C.wirePrivateEquiv ⟨c,p⟩))))

end SymPlGH.TwoSorted.QrimPlacedRows
