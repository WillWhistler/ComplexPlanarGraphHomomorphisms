module

public import SymPlGH.Problem.Mixed.MixedEntranceContractionWords
public import SymPlGH.Problem.Mixed.MixedEntranceOriginalValue
public import SymPlGH.Problem.Mixed.MixedEntrancePaidAtlas
public import SymPlGH.Problem.Entrance.EntranceOriginalIncidenceColours
public import SymPlGH.Problem.CompletedEntrancePaidRead

/-!
# The single mixed query has the original paid entrance value

Original signed cuts use their two named encodings. An ordinary host
uses the same shared singleton word in both old incidence tables.
After the exact signed comparisons are fired, the host identifies the
same coordinate and introduces no additional field unit.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.NativeOwner
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open scoped Classical Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} [Fintype V] [Fintype E] [Fintype H]
  {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {count : ℕ}
  (coupons : Fin count → FixedCoupon original kind)
  (input output : E → Slot) (same : ∀ e, kind (input e) = kind (output e))

abbrev beforeCut (e : E) := roster.encoding (input e)
abbrev afterCut (e : E) := (roster.comparison (input e) (output e) (same e)).1
abbrev signedWidths (a : E × Bool) : ℕ :=
  if a.2 then (afterCut roster input output same a.1).arity else (beforeCut roster input a.1).arity
abbrev midpointLabel (e : E) : EntranceLabel count kind := .inr ⟨(input e,output e),same e⟩
abbrev MixedEntranceOriginalScalar.placed (e : E) := roster.entranceCompletion coupons (midpointLabel input output same e)
open MixedEntranceOriginalScalar
abbrev MixedEntranceOriginalScalar.shape (e : E) : (roster.entranceState coupons (midpointLabel input output same e)).arity =
    signedWidths roster input output same (e,true)+signedWidths roster input output same (e,false) := rfl

local notation "W" => signedWidths roster input output same
local notation "J" => placed roster coupons input output same
local notation "arity" => shape roster coupons input output same
local notation "before[" e "]" => beforeCut roster input e
local notation "after[" e "]" => afterCut roster input output same e
local notation "Colour" => Fin l ⊕ Fin r
local notation "Pin" => Fin 1 → Colour
local notation "Source[" e "]" => (Fin (before[e]).arity → Colour)
local notation "Target[" e "]" => (Fin (after[e]).arity → Colour)
local notation "Bef" => EntranceWithHosts (fun e => Source[e]) Pin
local notation "Aft" => EntranceWithHosts (fun e => Target[e]) Pin
local notation "Raw" => EntranceWithHosts (fun e => NativeOriginalSegment.Index (original (kind (input e)))) (Fin l)

variable (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G (signedWidths roster input output same) (.inl v))
    (mixedEntranceRailShore A row (signedWidths roster input output same) (placed roster coupons input output same)
      (shape roster coupons input output same) ∘ mixedEntranceSeam G (signedWidths roster input output same) (.inl v)))

/-- The original vertex matrix has precisely the named signed
words and one singleton word at each original physical host end. -/
def mixedEntranceVertexTable (v : V) :
    Matrix ((e : {e : E ⊕ H // G.src e = v}) → Bef e.val)
      ((e : {e : E ⊕ H // G.dst e = v}) → Aft e.val) P.field.K := by
  let outer (x : (e : {e : E ⊕ H // G.src e = v}) → Bef e.val) (e : {e : E ⊕ H // G.src e = v}) :
      Fin (mixedEntranceWidth W (e.val,false)) → Colour := by
    obtain ⟨(e|h),owns⟩ := e
    · exact x ⟨.inl e,owns⟩
    · exact x ⟨.inr h,owns⟩
  let inner (y : (e : {e : E ⊕ H // G.dst e = v}) → Aft e.val) (e : {e : E ⊕ H // G.dst e = v}) :
      Fin (mixedEntranceWidth W (e.val,true)) → Colour := by
    obtain ⟨(e|h),owns⟩ := e
    · exact y ⟨.inl e,owns⟩
    · exact y ⟨.inr h,owns⟩
  exact Matrix.of fun x y => (old v).socketTensor (entranceOldVertexPins (mixedEntranceWidth W) v (outer x) (inner y))

variable [DecidableEq V]

section Query

variable {nv ne nh left right w : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) (hosts : H ≃ Fin nh)
  (oldNames : EntranceFineLane (signedWidths roster input output same) ≃ Fin left ⊕ Fin right)
  (slots : Slot ≃ Fin w) (fallback : CompletedEntranceCoupon P)

local notation "write" => roster.paidEntranceTemplateRowsProgram slots coupons fallback
local notation "numbered" scale => mixedEntrancePaidAtlasInput A row W vertex edge hosts oldNames roster slots coupons
  (midpointLabel input output same) arity old scale

end Query

end SymPlGH.TwoSorted.NativeSourceOneRoster
