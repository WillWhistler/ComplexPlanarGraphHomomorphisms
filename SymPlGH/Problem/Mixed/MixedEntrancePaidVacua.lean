module

public import SymPlGH.Problem.Mixed.MixedEntrancePaidAtlas
public import SymPlGH.Problem.Entrance.EntranceFoldedVacuumDirectory

/-!
# Carry the born vacuum names with the actual entrance query

The legal mixed atlas supplies the query, exact field scale,
and the two original source names of each completed comparison.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {w count : ℕ}
  (slots : Slot ≃ Fin w) (coupons : Fin count → FixedCoupon original kind)
  (fallback : CompletedEntranceCoupon P)

local notation "Write" => roster.paidEntranceTemplateRowsProgram slots coupons fallback
local notation "Rows" => listBitEncoding foldedOwnerVacuumRowBits
local notation "Legal" => legalPaidEntranceInputBits R (Write)
local notation "Answer" => prodBitEncoding (residueInputBits R) (paidEntranceFieldBits P)

/-- Use one original input for the paid query and its vacuum directory. -/
def entrancePaidQueryWithVacuaProgram :
    Program (List FoldedOwnerVacuumRow × LegalPaidEntranceInput R (Write))
      ((ResidueInput R × P.field.K) × List FoldedOwnerVacuumRow)
      (prodBitEncoding Rows Legal) (prodBitEncoding Answer Rows) := by
  let old := projectFirst Rows Legal
  let ready := projectSecond Rows Legal
  let raw := (Program.identity (entrancePaidRosterInputBits P)).restrictInput
    (predicate := LegalPaidEntranceRoster R (Write))
  let query := (paidEntranceQueryProgram R (Write)).comp ready
  let vacua := (roster.entranceFoldedVacuumDirectoryProgram coupons slots).comp
    (old.fanout (raw.comp ready))
  exact query.fanout vacua

variable {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (width : E × Bool → ℕ)
  {nv ne nh left right : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) (hosts : H ≃ Fin nh)
  (oldNames : EntranceFineLane width ≃ Fin left ⊕ Fin right)
  (label : E → EntranceLabel count kind)
  (arity : ∀ e, (roster.entranceState coupons (label e)).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width (fun e => roster.entranceCompletion coupons (label e)) arity ∘
      mixedEntranceSeam G width (.inl v)))
  (oldScale : V → P.field.K)

local notation "Input" => mixedEntrancePaidAtlasInput A row width vertex edge hosts oldNames roster slots coupons label arity old oldScale
local notation "Print" => OccupiedOwnerVacua.row (ActualCurrentBank.numbering DR.finiteHost)
  (ActualCurrentBank.numbering DL.finiteHost)

end SymPlGH.TwoSorted.NativeSourceOneRoster
