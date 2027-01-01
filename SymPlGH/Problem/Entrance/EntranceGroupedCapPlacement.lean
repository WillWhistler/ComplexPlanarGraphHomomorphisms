module

public import SymPlGH.Problem.Entrance.EntranceGroupedCapOrder
public import SymPlGH.Problem.FirstRetainedCap
public import SymPlGH.Problem.Entrance.EntranceOriginalVertexPorts
public import SymPlGH.Problem.Native.NativeRailOrderedTemplate
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.NativeSeam.NativeSeamSocketTypes

/-!
# Place a grouped old vertex on its original measured cap

Recutting the measured circle at the first group keeps the
same strip, cap direction, and marked point for every fine lane.
-/

@[expose] public section

noncomputable section

open PlanarHom MultiGraph PlaneDrawing Kasteleyn Set

namespace PlanarHom.MultiGraph.NumberedRimCapMeasure

end PlanarHom.MultiGraph.NumberedRimCapMeasure

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open scoped Classical BigOperators
open PlanarCounting.Statement (toPlanarHomGraph)

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane}
  (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a))
  (apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip)
  (width : E × Bool → ℕ) (v : V) {n b : ℕ}

set_option quotPrecheck false

abbrev VertexCap (G : MultiGraph V E) (v : V) :=
  {a : Dart (E × Bool) // (G.subdivide.dartPair a).1 = Sum.inl v}

abbrev VertexRow := NumberedRimCapMeasure (plate (Sum.inl v)).chart (outgoingRibbonCap strip (Sum.inl v))

local notation "Cap" => VertexCap G v
local notation "Port" => EntranceSitePort G width (Sum.inl v)

theorem coarse_count {J : Type*} (coarse : Fin n × Fin b ≃ J) : n*b = Nat.card J :=
  (Nat.card_fin (n*b)).symm.trans (Nat.card_congr (finProdFinEquiv.symm.trans coarse))

/-- The flattened coarse word retains precisely the named
coarse caps of each block. -/
def groupedCapLabels {J : Type*} (coarse : Fin n × Fin b ≃ J) : Fin (Nat.card J) ≃ J :=
  (finCongr (coarse_count coarse).symm).trans (finProdFinEquiv.symm.trans coarse)

private abbrev capNumber {J : Type*} (coarse : Fin n × Fin b ≃ J) : Fin (n*b) ≃ Fin (Nat.card J) :=
  finCongr (coarse_count coarse)

variable (coarse : Fin n × Fin b ≃ VertexCap G v)
abbrev cellWidth (coarse : Fin n × Fin b ≃ VertexCap G v) (j : Fin n) (k : Fin b) :=
  width (coarse (j,k)).val.1

private abbrev rimWidth (r : VertexRow strip v) (i : Fin (Nat.card (VertexCap G v))) :=
  width (r.label i).val.1

variable (r : VertexRow strip v) (equal : r.label = groupedCapLabels coarse)

include equal in
private theorem readCap (a : Fin (n*b)) : r.label (capNumber coarse a) = coarse (finProdFinEquiv.symm a) := by
  rw [equal]
  exact congrArg (coarse ∘ finProdFinEquiv.symm) ((capNumber coarse).symm_apply_apply a)

private def rankRim :
    Fin (∑ a : Fin (n*b), (cellWidth width v coarse) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) ≃
      Fin (∑ i, (rimWidth strip width v r) i) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr (capNumber coarse) (fun a =>
    finCongr (congrArg (fun cap : Cap => width cap.val.1)
      (readCap strip v coarse r equal a).symm))).trans finSigmaFinEquiv)

variable {l q : ℕ} {P : Presentation l q} {R : ResiduePalette P}
  (local_width : Fin n → ℕ) (fits : ∀ j, local_width j = ∑ k, (cellWidth width v coarse) j k)

abbrev LocalPort (local_width : Fin n → ℕ) := Σ j : Fin n, Fin (local_width j)
variable {side : LocalPort local_width → Bool} (old : NativeOrderedRailPiece R (LocalPort local_width) side)

include coarse equal fits in
private def fineRank : LocalPort local_width ≃ Fin (∑ i, (rimWidth strip width v r) i) := by
  let block (j : Fin n) := ∑ k, (cellWidth width v coarse) j k
  let group : LocalPort local_width ≃ (Σ j : Fin n, Fin (block j)) := Equiv.sigmaCongrRight fun j => finCongr (fits j)
  exact group.trans (finSigmaFinEquiv.trans ((groupedCapRank (cellWidth width v coarse)).trans
    (rankRim strip width v coarse r equal)))

private def exactNames : LocalPort local_width ≃ Port :=
  (fineRank strip width v coarse r equal local_width fits).trans (originalVertexPortOrder strip width v r)

/-- Change the socket names of the measured vertex, preserving
its actual marked graph and ordered physical boundary. -/
def namedOriginalVertexPiece (old : NativeOrderedRailPiece R (LocalPort local_width) side)
    (names : LocalPort local_width ≃ Port) : NativeOrderedRailPiece R Port (side ∘ names.symm) :=
  old.renameSocketType names (fun p => congrArg side (names.symm_apply_apply p))

end SymPlGH.TwoSorted.NativeSourceOneRoster
