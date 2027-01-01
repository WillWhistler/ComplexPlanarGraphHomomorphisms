module

public import SymPlGH.Problem.Qrim.QrimCompiledBoundarySum

/-!
# The exact shared assignment on each compiled paid crossing

The vertex chart splits off the fixed-template interiors.
The remaining numerical assignment reads the original colours,
actual Q variables and the four P variables of every return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical


attribute [local irreducible] numberedQrimNetworkProgram numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

abbrev SharedSite := (V ⊕ C.PrivateColumnSite) ⊕ ({e // e ∈ C.activeReturns} × Fin 4)

/-- The base is the part of the actual drawing remaining before
the paid templates' own interiors have been summed. -/
def placedSharedSite : C.SharedSite → C.BodySite ⊕ C.Tip
  | .inl (.inl v) => .inl (.inl (.inl v))
  | .inl (.inr (.inl tip)) => .inr tip
  | .inl (.inr (.inr (d,upper))) => .inl (.inr (d,.inl (if upper then 1 else 0)))
  | .inr (e,j) => .inl (.inl (.inr (qrimReturnCutAddress A C.activeReturns e.property j)))

variable {n : ℕ} (site : V ≃ Fin n) (number : E ↪ ℕ) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := G) (site.toEmbedding.trans Fin.valEmbedding) number column)))

abbrev QrimSharedAssignments.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimSharedAssignments

def numberedQrimSharedSiteEquiv : C.SharedSite ≃
    Fin (n + (issued input).2.length + 4 * (issued input).1.2.length) :=
  let names := site.toEmbedding.trans Fin.valEmbedding
  let columns := C.numberedQrimColumnRank input names number component read
  let returns := C.numberedQrimReturnRank input names number component read
  let col := (site.sumCongr columns).trans finSumFinEquiv
  let cuts := ((returns.prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm (issued input).1.2.length 4))
  (col.sumCongr cuts).trans finSumFinEquiv

theorem numberedQrimSharedSiteEquiv_atPlaced (s : C.SharedSite) :
    (C.numberedQrimSharedSiteEquiv site number input component read s).val =
      (C.numberedQrimVertexEquiv site number input component read (C.placedSharedSite s)).val := by
  rcases s with (v | (tip | ⟨d,upper⟩)) | ⟨e,j⟩
  · rfl
  · rfl
  · cases upper <;> rfl
  · rfl

/-- The same old two P mouths and two transverse Q pins, before
any of the four template interior variables are added. -/
def numberedQrimSharedCoupon (d : QrimReturnDart C.activeReturns) : Fin 4 → C.SharedSite :=
  let e : {e // e ∈ C.activeReturns} := ⟨d.val.1,d.property⟩
  ![.inl (.inr (.inr (d,false))),.inr (e,if d.val.2 then 1 else 3),
    .inl (.inr (.inr (d,true))),.inr (e,if d.val.2 then 0 else 2)]

theorem numberedQrimSharedCoupon_placed (d : QrimReturnDart C.activeReturns) (i : Fin 4) :
    C.placedSharedSite (C.numberedQrimSharedCoupon d i) = C.crossingVertex d (.inl i) := by
  rcases d with ⟨⟨e,side⟩,live⟩
  cases side <;> fin_cases i <;> rfl

theorem numberedQrimSharedSiteEquiv_coupon_at (d : QrimReturnDart C.activeReturns) (i : Fin 4) :
    (C.numberedQrimSharedSiteEquiv site number input component read (C.numberedQrimSharedCoupon d i)).val =
      (qrimNumberedCrossingPortsProgram.run
        (qrimCouponLayout n (issued input),bodyPortNumber number d.val)).getD i.val 0 := by
  rw [C.numberedQrimSharedSiteEquiv_atPlaced site number input component read,C.numberedQrimSharedCoupon_placed]
  exact C.numberedQrimVertexEquiv_crossingPort site number input component read d i

section MixedCode

variable {g : MixedCode} {b domains : ℕ} {valid : g.Valid b (domains+2)}
  {D' : PlaneDrawing (g.toMultiGraph valid)} {A' : ExactRibbonAtlas D'}
  {returns' : Finset (Fin g.edges.length)} {column' : Fin g.vertices → Bool}
  (P : QrimPlacedRows A' returns' column') (source : QrimRowsInput)
  (comp : {part // part ∈ numberedQrimRowPartsProgram.run source.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns' column')
  (cols : ∀ p, numberedQrimOneContactRowProgram.run (source,p.val) =
    (p.val.headD 0,(P.row (comp p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column')))

abbrev QrimSharedAssignments.network (paidP paidQ : Fin b) (tag : Fin 2) :=
  (numberedQrimNetworkProgram paidP.val paidQ.val tag domains).run
    (g,numberedQrimContactRowsProgram.run source)

theorem shared_count (paidP paidQ : Fin b) (tag : Fin 2) :
    (network (g := g) (domains := domains) source paidP paidQ tag).base.vertices =
      g.vertices + (issued source).2.length + 4 * (issued source).1.2.length := by
  rw [network,numberedQrimNetworkProgram_run]

/-- Reindex exactly the base colours used by the compiled network's
finite assignment sum. The value coordinates are unchanged. -/
def numberedQrimNetworkSiteEquiv (paidP paidQ : Fin b) (tag : Fin 2) :
    P.SharedSite ≃ Fin (network (g := g) (domains := domains) source paidP paidQ tag).base.vertices :=
  (P.numberedQrimSharedSiteEquiv (Equiv.refl _) Fin.valEmbedding source comp cols).trans
    (finCongr (shared_count (g := g) (domains := domains) source paidP paidQ tag).symm)

/-- The exact numeric read of the paid crossing on the common
shared assignment. This exposes both Q variables and both original
P slots, ready for the bounded paid crossing identity. -/
theorem numberedQrimCouponColours_onShared {X : Type} (cross maskP paidQ paidP : Fin b)
    (tag : Fin 2) (h : ℕ) (a : P.SharedSite → X)
    (d : QrimReturnDart P.activeReturns) (i : Fin 4) :
    let chart := P.numberedQrimNetworkSiteEquiv source comp cols paidP paidQ tag
    P.numberedQrimCouponColours source comp cols cross maskP paidQ paidP tag h (a ∘ chart.symm) d i =
      a (P.numberedQrimSharedCoupon d i) := by
  intro chart
  obtain ⟨pin,key,read⟩ := P.numberedQrimCouponColours_at source comp cols cross maskP paidQ paidP
    tag h (a ∘ chart.symm) d i
  have exact : pin = chart (P.numberedQrimSharedCoupon d i) := Fin.ext
    (key.trans (P.numberedQrimSharedSiteEquiv_coupon_at (Equiv.refl _) Fin.valEmbedding source comp cols d i).symm)
  rw [read,exact,Function.comp_apply,chart.symm_apply_apply]

end MixedCode

end SymPlGH.TwoSorted.QrimPlacedRows
