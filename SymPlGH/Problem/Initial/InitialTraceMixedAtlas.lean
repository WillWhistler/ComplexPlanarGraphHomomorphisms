module

public import SymPlGH.Problem.Initial.InitialTraceCapOrder
public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTraceRead
public import SymPlGH.Problem.Mixed.MixedEntranceSeams
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketCurrent
public import SymPlGH.Problem.Mixed.MixedTraceLiteralTemplate

/-!
# The actual original black trace on the common measured atlas

Both physical rails at every original black visit occupy their
retained cap. The same paid trace gadget serves the selected and
unopened faces in their original reflected boundary order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (f : CheckerboardNativeFace x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run
      x).val.seed)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "node" => (.inr (.inr f) : V)
local notation "plate" => (Sum.inl (node))
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "degree" => checkerboardNativeFaceWidth graph (run).seed f
local notation "total" => ((degree)*2)
local notation "caps" => initialNativeTraceCoarseCaps graph (run).success (run).seed f
local notation "oldOrder" => (Fin.revPerm.trans finProdFinEquiv.symm : Fin (total) ≃ Fin (degree) × Fin 2)

/-- The original host at a physical trace position, reversing the
complete word of two-rail black visits. -/
def initialNativeTraceHostAt (i : Fin (total)) : PublicBlackDart graph × Fin 2 :=
  let p := (oldOrder) i
  (publicCheckerboardContourSlots graph (run).success (run).seed
    (checkerboardNativeFaceSlot graph (run).seed f p.1),p.2)

private def collapseOne (n : ℕ) : Fin n × Fin 1 ≃ Fin n where
  toFun := Prod.fst
  invFun i := (i,0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

private def traceCaps := (collapseOne (total)).trans (finProdFinEquiv.symm.trans (caps))

/-- Helper `traceMixedAtlasSingletonPorts` of this file. -/
def traceMixedAtlasSingletonPorts (n : ℕ) : Fin n ≃ (Σ _ : Fin n, Fin 1) where
  toFun i := ⟨i,0⟩
  invFun := Sigma.fst
  left_inv _ := rfl
  right_inv := by rintro ⟨i,k⟩; fin_cases k; rfl

variable (cap : ResidueBoundaryGadget D.residuePalette (fun _ : Fin 2 => false))
  (leaf : D.residuePalette.PortCurrent)
  (compensated : ∀ j : Fin 2, D.residuePalette.CurrentNeutral false
    (cap.portCurrent j + (if j = 0 then leaf else -leaf)))

local notation "copy" => nativeFaceWireTrace cap leaf compensated (degree)

/-- Helper `grouped_trace_word` of this file. -/
theorem grouped_trace_word :
    operatorContour (fun _ : Fin (total) => false) (Fin.elim0 : Fin 0 → Bool) =
      (fun _ => false) ∘ (traceMixedAtlasSingletonPorts (total)) := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => j.elim0) i

/-- Helper `groupedTrace` of this file. -/
def groupedTrace : NativeOrderedRailPiece D.residuePalette (Σ _ : Fin (total), Fin 1) (fun _ => false) :=
  nameSockets (copy).gadget (traceMixedAtlasSingletonPorts (total)) (grouped_trace_word D x f)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)
  (signed : ((PublicNegativeEdge x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool) × Bool) → ℕ)

local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) signed
local notation "Ports" => EntranceSitePort (G) (Width) (plate)
local notation "old" => groupedTrace D x f cap leaf compensated

private theorem oneAt (j : Fin (total)) (k : Fin 1) :
    (Width) ((traceCaps D x f) (j,k)).val.1 = 1 := by
  change (Width) ((caps) (finProdFinEquiv.symm j)).val.1 = 1
  rw [initialNativeTraceCoarseCaps_name]
  rfl

private theorem fit (j : Fin (total)) : (1 : ℕ) = ∑ k : Fin 1, (Width) ((traceCaps D x f) (j,k)).val.1 := by
  rw [Fin.sum_univ_one,oneAt]

local notation "piece[" names "]" => namedOriginalVertexPiece (width := (Width)) (v := (node))
  (local_width := (fun _ : Fin (total) => 1)) (old) names

variable (target : MixedEntranceRail (H := PublicBlackDart x.val.val.val.val.graph × Fin 2) signed → Bool)

open scoped BigOperators

local notation "hostAt[" j "," k "]" => (publicCheckerboardContourSlots graph (run).success (run).seed
  (checkerboardNativeFaceSlot graph (run).seed f j), k)

end SymPlGH.Record
