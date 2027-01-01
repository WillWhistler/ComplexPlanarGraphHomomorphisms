module

public import SymPlGH.Problem.Qrim.QrimSharedAssignments
public import SymPlGH.Problem.Qrim.QrimAllReturnValues
public import SymPlGH.Problem.Qrim.QrimExactWidthCounts

/-!
# Use the occupied P and Q variables on the actual compiled ports

The paid template's signature now reads the two original clipped
row sites and the corresponding transverse Q variables. Pairing
the directions restores the two factors of the common return
contraction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag nativeColourTag_eq_iff)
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

/-- The old vertex assignment is kept; the actual P and Q addresses
use their own occupied domains on the exact base chart. -/
def sharedOccupiedColours (tag : Fin 2) (old : Fin g.vertices → Colour)
    (q : C.PrivateColumnSite → Domain (1-tag))
    (cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag) : C.SharedSite → Colour
  | .inl (.inl v) => old v
  | .inl (.inr p) => (q p).val
  | .inr (e,j) => (cut e j).val

theorem numberedQrimCoupon_signature_atOccupied (M : Fin b → Matrix Colour Colour K)
    (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) (old : Fin g.vertices → Colour)
    (q : C.PrivateColumnSite → Domain (1-tag))
    (cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag)
    (d : QrimReturnDart C.activeReturns) :
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP maskQ tag
    let a := C.sharedOccupiedColours tag old q cut
    let e : {e // e ∈ C.activeReturns} := ⟨d.val.1,d.property⟩
    templateSignature (qrimCrossingTemplate cross maskP maskQ tag h domains) M U
      (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h (a ∘ chart.symm) d) =
      qrimReturnCrossingEntry M cross maskP maskQ tag h false
        (cut e (if d.val.2 then 0 else 2)) (cut e (if d.val.2 then 1 else 3))
        (q (.inr (d,false))) (q (.inr (d,true))) := by
  intro chart a e
  have literal :
      C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h (a ∘ chart.symm) d =
      ![(q (.inr (d,false))).val,(cut e (if d.val.2 then 1 else 3)).val,
        (q (.inr (d,true))).val,(cut e (if d.val.2 then 0 else 2)).val] := by
    funext i
    rw [C.numberedQrimCouponColours_onShared input component read cross maskP maskQ paidP tag h a d i]
    fin_cases i <;> rfl
  rw [literal]
  apply qrimCrossingTemplate_value M U nativeColourTag domain cross maskP maskQ tag h
  intro i
  fin_cases i
  · exact (nativeColourTag_eq_iff _ _).mpr (q (.inr (d,false))).property
  · exact (nativeColourTag_eq_iff _ _).mpr (cut e (if d.val.2 then 1 else 3)).property
  · exact (nativeColourTag_eq_iff _ _).mpr (q (.inr (d,true))).property
  · exact (nativeColourTag_eq_iff _ _).mpr (cut e (if d.val.2 then 0 else 2)).property

/-- Group the actual directed factors by the original retained row
edge. Both loop mouths keep their separate printed assignment. -/
theorem numberedQrimCoupon_product_atOccupied (M : Fin b → Matrix Colour Colour K)
    (U : Fin (domains+2) → Colour → K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) (old : Fin g.vertices → Colour)
    (q : C.PrivateColumnSite → Domain (1-tag))
    (cut : {e // e ∈ C.activeReturns} → Fin 4 → Domain tag) :
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP maskQ tag
    let a := C.sharedOccupiedColours tag old q cut
    let Q (e : {e // e ∈ C.activeReturns}) (direction upper : Bool) := q (.inr (⟨(e.val,direction),e.property⟩,upper))
    (∏ d : QrimReturnDart C.activeReturns,
      templateSignature (qrimCrossingTemplate cross maskP maskQ tag h domains) M U
        (C.numberedQrimCouponColours input component read cross maskP maskQ paidP tag h (a ∘ chart.symm) d)) =
      ∏ e : {e // e ∈ C.activeReturns},
        qrimReturnCrossingEntry M cross maskP maskQ tag h false (cut e 0) (cut e 1) (Q e true false) (Q e true true) *
        qrimReturnCrossingEntry M cross maskP maskQ tag h true (cut e 2) (cut e 3) (Q e false true)
            (Q e false false) := by
  intro chart a Q
  let term (d : QrimReturnDart C.activeReturns) :=
    qrimReturnCrossingEntry M cross maskP maskQ tag h false
      (cut ⟨d.val.1,d.property⟩ (if d.val.2 then 0 else 2))
      (cut ⟨d.val.1,d.property⟩ (if d.val.2 then 1 else 3))
      (q (.inr (d,false))) (q (.inr (d,true)))
  calc
    _ = ∏ d, term d := Finset.prod_congr rfl
      (fun d _ => C.numberedQrimCoupon_signature_atOccupied input component read M U domain
        cross maskP maskQ paidP tag h old q cut d)
    _ = ∏ x : {e // e ∈ C.activeReturns} × Bool, term ((qrimReturnDartEquiv C.activeReturns).symm x) :=
      Fintype.prod_equiv (qrimReturnDartEquiv C.activeReturns) _ _
        (fun d => congrArg term ((qrimReturnDartEquiv C.activeReturns).symm_apply_apply d).symm)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [Fintype.prod_bool]
      rfl

end SymPlGH.TwoSorted.QrimPlacedRows
