module

public import SymPlGH.Core.GaussianPortMajorLexOrder
public import SymPlGH.Problem.Entrance.EntranceOriginalVertexPorts

/-!
# Number grouped fine ports on an original measured cap

Each consecutive block has its own coarse cap fragments, of
possibly different widths. The positions inside each fragment
keep the cap's measured transverse direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set
open scoped Classical BigOperators

variable {n b : ℕ} (w : Fin n → Fin b → ℕ)

abbrev EntranceGroupedCapOrder.blockWidth (i : Fin n) := ∑ j, w i j
open EntranceGroupedCapOrder
abbrev capWidth (i : Fin (n*b)) :=
  w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def groupedCaps :
    (Σ i : Fin n, Fin (blockWidth w i)) ≃ (Σ p : Fin n × Fin b, Fin (w p.1 p.2)) :=
  (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv.symm).trans Equiv.sigmaAssocProd.symm

def flatRank :
    (Σ i : Fin n, Fin (blockWidth w i)) ≃ Fin (∑ a, capWidth w a) :=
  (groupedCaps w).trans ((Equiv.sigmaCongr finProdFinEquiv (fun p =>
    finCongr (congrArg (fun q => w q.1 q.2) (finProdFinEquiv.symm_apply_apply p).symm))).trans finSigmaFinEquiv)

/-- Flatten a block of consecutive caps by their actual
numbered positions, then their measured lane within each cap. -/
def groupedCapRank :
    Fin (∑ i, blockWidth w i) ≃ Fin (∑ a, capWidth w a) :=
  (finSigmaFinEquiv (n := blockWidth w)).symm.trans (flatRank w)

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane}
  (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (width : E × Bool → ℕ) (v : V)
  (row : NumberedRimCapMeasure (plate (Sum.inl v)).chart (outgoingRibbonCap strip (Sum.inl v)))

end SymPlGH.TwoSorted.NativeSourceOneRoster
