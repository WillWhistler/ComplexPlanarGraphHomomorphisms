module

public import SymPlGH.Problem.Qrim.QrimTypedCouponSum
public import SymPlGH.Problem.Qrim.QrimSharedBinaryRead

/-!
# Sum the literal cut columns of the compiled network

The shared table entries from the two normalized P stems and the
two issued template reads compose around the actual old R label.
The local weighted contraction is then applied at every active
return before changing the original old assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open scoped Classical Matrix BigOperators


variable {g : MixedCode} {b domains l r : ℕ} {valid : g.Valid b (domains+2)} {K : Type} [Field K]
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column)))

local notation "Colour" => Fin (l+r)
local notation "Domain" => crossDomains l r

/-- Read the source's original occurrence label with no rewriting
of its incidence or unary factors. -/
def originalPlacedBinaryLabel (valid : g.Valid b (domains+2)) (e : Fin g.edges.length) : Fin b :=
  ⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩

/-- Eliminate all actual cut variables, retaining the original binary
entries pointwise and the Q terms at both directed paid mouths. -/
theorem compiledQrimCuts_sum (M : Fin b → Matrix Colour Colour K)
    (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (cross maskP maskQ paidP oldReturn : Fin b) (tag : Fin 2) (h : ℕ) (price width : K)
    (widthNonzero : width ≠ 0)
    (normalized : ∀ a b : Domain tag, M paidP a.val b.val = M maskP a.val b.val / width)
    (rowSymmetric : ∀ a b : Domain tag, M maskP a.val b.val = M maskP b.val a.val)
    (columnSymmetric : ∀ i j : Domain (1-tag), M maskQ i.val j.val = M maskQ j.val i.val)
    (paid : ∀ (a : Domain tag) (i : Domain (1-tag)) (b : Domain tag) (j : Domain (1-tag)),
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross maskP maskQ h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
        price * M maskP a.val b.val * M maskQ i.val j.val)
    (left :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M maskP a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      P * R = R)
    (right :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M maskP a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      R * P = R)
    (bearing : ∀ e ∈ returns, originalPlacedBinaryLabel valid e = oldReturn)
    (old : Fin g.vertices → Colour)
    (rowColour : ∀ v, column v = false → old v ∈ Domain tag)
    (q : C.PrivateColumnSite → Domain (1-tag)) :
    let Q (d : QrimReturnDart C.activeReturns) (upper : Bool) := q (.inr (d,upper))
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP maskQ tag
    let H := g.toMultiGraph valid
    (∑ cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag,
      let a := C.sharedOccupiedColours tag old q cut
      (∏ e, C.qrimPlacedClippedFactor paidP M a e) *
        ∏ d : QrimReturnDart C.activeReturns,
          templateSignature (qrimCrossingTemplate cross maskP maskQ tag h domains) M U
            (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h (a ∘ chart.symm) d)) =
      (price * width)^(2 * C.activeReturns.card) *
        (∏ e, M (originalPlacedBinaryLabel valid e) (old (H.src e)) (old (H.dst e))) *
        ∏ d : QrimReturnDart C.activeReturns, M maskQ (Q d false).val (Q d true).val := by
  intro Q chart H
  let E := {e // e ∈ C.activeReturns}
  have canonicalActive :
      Subtype.fintype (fun e : Fin g.edges.length => e ∈ C.activeReturns) =
        Finset.Subtype.fintype C.activeReturns := Subsingleton.elim _ _
  have counted : C.activeReturns ⊆ returns := by
    intro e used
    simp only [activeReturns,Finset.mem_filter] at used
    exact used.1
  let original (e : Fin g.edges.length) := M (originalPlacedBinaryLabel valid e) (old (H.src e)) (old (H.dst e))
  let unaffected := ∏ e : {e // e ∉ C.activeReturns}, original e.val
  let src (e : E) : Domain tag :=
    ⟨old (H.src e.val),rowColour _ (C.rowEdge _ (counted e.property)).1⟩
  let dst (e : E) : Domain tag :=
    ⟨old (H.dst e.val),rowColour _ (C.rowEdge _ (counted e.property)).2⟩
  let pins (e : E) (s : Bool) := (⟨(e.val,s),e.property⟩ : QrimReturnDart C.activeReturns)
  let both (e : E) (cut : Fin 4 → Domain tag) :=
    qrimReturnCrossingEntry M cross maskP maskQ tag h false (cut 0) (cut 1) (Q (pins e true) false)
        (Q (pins e true) true) *
    qrimReturnCrossingEntry M cross maskP maskQ tag h true (cut 2) (cut 3) (Q (pins e false) true)
        (Q (pins e false) false)
  let liveEntry (e : E) (cut : Fin 4 → Domain tag) :=
    qrimCutReturnEntry M cross maskP maskQ oldReturn tag h width (src e) (dst e)
      (Q (pins e true) false) (Q (pins e true) true) (Q (pins e false) false) (Q (pins e false) true) cut
  have originalLive (e : E) : originalPlacedBinaryLabel valid e.val = oldReturn :=
    bearing e.val (counted e.property)
  have atCuts (cut : E → Fin 4 → Domain tag) :
      let a := C.sharedOccupiedColours tag old q cut
      (∏ e, C.qrimPlacedClippedFactor paidP M a e) *
        (∏ d : QrimReturnDart C.activeReturns,
          templateSignature (qrimCrossingTemplate cross maskP maskQ tag h domains) M U
            (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h (a ∘ chart.symm) d)) =
      unaffected * ∏ e : E, liveEntry e (cut e) := by
    intro a
    let clip e := C.qrimPlacedClippedFactor paidP M a e
    change (∏ e, clip e) * _ = _
    rw [C.numberedQrimCoupon_product_atOccupied input component read M U domain cross maskP maskQ paidP tag h old q cut]
    have retained : (∏ e : {e // e ∉ C.activeReturns}, clip e.val) = unaffected :=
      Finset.prod_congr rfl fun e _ => by
        simp only [clip,qrimPlacedClippedFactor,dite_eq_right e.property,original]
        rfl
    have split : (∏ e, clip e) = unaffected * ∏ e : E, clip e.val := by
      calc
        _ = (∏ e : E, clip e.val) * ∏ e : {e // e ∉ C.activeReturns}, clip e.val := by
          have split := (Fintype.prod_subtype_mul_prod_subtype (fun e => e ∈ C.activeReturns) clip).symm
          rw [canonicalActive] at split
          exact split
        _ = _ := by rw [retained,mul_comm]
    rw [split]
    change (unaffected * (∏ e : E, clip e.val)) * (∏ e : E, both e (cut e)) = _
    rw [mul_assoc,← Finset.prod_mul_distrib]
    refine congrArg (unaffected * ·) (Finset.prod_congr rfl (fun e _ => ?_))
    have clipped : clip e.val =
        M paidP (src e).val (cut e 0).val * M oldReturn (cut e 1).val (cut e 2).val *
          M paidP (cut e 3).val (dst e).val := by
      unfold clip qrimPlacedClippedFactor
      rw [dite_eq_left e.property]
      change _ * M (originalPlacedBinaryLabel valid e.val) _ _ * _ = _
      rw [originalLive]
      rfl
    rw [clipped,normalized,normalized]
    unfold both liveEntry qrimCutReturnEntry
    ring
  have core := qrimAllCutReturns_sum M cross maskP maskQ oldReturn tag h price width
    widthNonzero rowSymmetric columnSymmetric paid left right C.activeReturns src dst Q
  dsimp only at core
  have sameChoices :
      @Pi.instFintype E (fun _ => Fin 4 → Domain tag)
        (@Subtype.instDecidableEq (Fin g.edges.length) (· ∈ C.activeReturns) (Classical.decEq _)) _ _ =
      (inferInstance : Fintype (E → Fin 4 → Domain tag)) := Subsingleton.elim _ _
  rw [sameChoices] at core
  change (∑ cut : E → Fin 4 → Domain tag, _) = _
  simp_rw [atCuts]
  rw [← Finset.mul_sum]
  change unaffected * (∑ cut : E → Fin 4 → Domain tag, ∏ e : E, liveEntry e (cut e)) = _
  rw [show (∑ cut : E → Fin 4 → Domain tag, ∏ e : E, liveEntry e (cut e)) = _ from core]
  have allOld :
      unaffected * (∏ e : E, M oldReturn (src e).val (dst e).val) = ∏ e, original e := by
    have onLive : (∏ e : E, M oldReturn (src e).val (dst e).val) = ∏ e : E, original e.val :=
      Finset.prod_congr rfl fun e _ =>
        (congrArg (fun k => M k (old (H.src e.val)) (old (H.dst e.val))) (originalLive e)).symm
    rw [onLive,mul_comm]
    have split := Fintype.prod_subtype_mul_prod_subtype (fun e => e ∈ C.activeReturns) original
    rw [canonicalActive] at split
    exact split
  have paidQ :
      (∏ e : E, M maskQ (Q (pins e true) false).val (Q (pins e true) true).val *
          M maskQ (Q (pins e false) true).val (Q (pins e false) false).val) =
      ∏ d : QrimReturnDart C.activeReturns, M maskQ (Q d false).val (Q d true).val := by
    symm
    calc
      _ = ∏ e : E × Bool, M maskQ (Q ((qrimReturnDartEquiv C.activeReturns).symm e) false).val
          (Q ((qrimReturnDartEquiv C.activeReturns).symm e) true).val := by
        refine Fintype.prod_equiv (qrimReturnDartEquiv C.activeReturns) _ _ (fun d => ?_)
        rw [Equiv.symm_apply_apply]
      _ = _ := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Fintype.prod_bool]
        exact congrArg (M maskQ (Q (pins e true) false).val (Q (pins e true) true).val * ·)
          (columnSymmetric (Q (pins e false) false) (Q (pins e false) true))
  have distribute :
      (∏ e : E, M oldReturn (src e).val (dst e).val *
          M maskQ (Q (pins e true) false).val (Q (pins e true) true).val *
          M maskQ (Q (pins e false) true).val (Q (pins e false) false).val) =
        (∏ e : E, M oldReturn (src e).val (dst e).val) *
        ∏ e : E, M maskQ (Q (pins e true) false).val (Q (pins e true) true).val *
          M maskQ (Q (pins e false) true).val (Q (pins e false) false).val := by
    simp only [Finset.prod_mul_distrib,mul_assoc]
  rw [distribute,paidQ,← allOld]
  ring

end SymPlGH.TwoSorted.QrimPlacedRows
