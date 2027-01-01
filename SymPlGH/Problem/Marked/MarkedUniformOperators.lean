module

public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions
public import PlanarHom.PlaneDrawingEdgeless

/-!
# Neutral operators on one repeated shore

Parallel and serial placement preserve the actual neutral cuts.
The uniform words can be reassociated or reindexed by an equality
of lengths without moving any marked incidence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open scoped Classical

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
local notation "Colour" => Fin l ⊕ Fin r

namespace MarkedRectangularOperator

/-- A placed map whose prescribed currents are zero exposes only
neutral ports, on both ordered intervals. -/
theorem hasNeutralPorts_of_zeroCurrents {u : Fin a → Bool} {v : Fin b → Bool}
    (G : MarkedRectangularOperator R u v (fun _ => 0) (fun _ => 0)) : G.gadget.HasNeutralPorts := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [add_zero, operatorContour, Fin.append_left, Function.comp_apply, Fin.rev_rev] using G.entry j.rev
  · simpa only [sub_zero, operatorContour, Fin.append_right] using G.exit j

end MarkedRectangularOperator

/-- The same native shore occurs at every port of both cuts. -/
abbrev UniformNeutralMarkedOperator (R : ResiduePalette P) (side : Bool) (a b : ℕ) :=
  MarkedRectangularOperator R (fun _ : Fin a => side) (fun _ : Fin b => side) (fun _ => 0) (fun _ => 0)

namespace UniformNeutralMarkedOperator

variable {side : Bool}

theorem MarkedUniformOperators.appendConstant {X : Type*} (s : X) :
    Fin.append (fun _ : Fin a => s) (fun _ : Fin b => s) = fun _ => s := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
open MarkedUniformOperators

def retypeParallel {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (input : u = fun _ => side) (output : v = fun _ => side)
    (entry : p = fun _ => 0) (exit : q = fun _ => 0) :
    UniformNeutralMarkedOperator R side a b := by
  subst u v p q
  exact G

private theorem table_retypeParallel {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (input : u = fun _ => side) (output : v = fun _ => side)
    (entry : p = fun _ => 0) (exit : q = fun _ => 0) :
    (retypeParallel G input output entry exit).table = G.table := by
  subst u v p q
  rfl

/-- Put two native maps side by side on the same shore. -/
def parallel (G : UniformNeutralMarkedOperator R side a b) (H : UniformNeutralMarkedOperator R side c d) :
    UniformNeutralMarkedOperator R side (a+c) (b+d) :=
  retypeParallel (MarkedRectangularOperator.parallel G H) (appendConstant side) (appendConstant side)
    (appendConstant 0) (appendConstant 0)

/-- The table of a parallel composite is the Kronecker product of the tables. -/
theorem table_parallel (G : UniformNeutralMarkedOperator R side a b) (H : UniformNeutralMarkedOperator R side c d)
    (x₀ : Fin a → Colour) (x₁ : Fin c → Colour) (y₀ : Fin b → Colour) (y₁ : Fin d → Colour) :
    (parallel G H).table (Fin.append y₀ y₁) (Fin.append x₀ x₁) =
      G.table y₀ x₀ * H.table y₁ x₁ := by
  rw [parallel, table_retypeParallel]
  exact MarkedRectangularOperator.table_parallel G H x₀ x₁ y₀ y₁

/-- Change the expressions for the two lengths of the same cuts. -/
def castArity (G : UniformNeutralMarkedOperator R side a b) (ha : c = a) (hb : d = b) :
    UniformNeutralMarkedOperator R side c d := by
  subst c d
  exact G

/-- Casting a uniform neutral marked operator along equalities of its arities leaves its table
    unchanged up to reindexing the inputs and outputs. -/
theorem table_castArity (G : UniformNeutralMarkedOperator R side a b) (ha : c = a) (hb : d = b)
    (y : Fin d → Colour) (x : Fin c → Colour) :
    (G.castArity ha hb).table y x = G.table (y ∘ Fin.cast hb.symm) (x ∘ Fin.cast ha.symm) := by
  subst c d
  rfl

def emptyUniformCode : GraphCode := ⟨0, 0, []⟩

def emptyUniformInput : PlaneInput := by
  have valid : emptyUniformCode.Valid := fun e => Fin.elim0 e
  let _ : IsEmpty (Fin emptyUniformCode.edges.length) := by dsimp [emptyUniformCode]; infer_instance
  exact ⟨emptyUniformCode, valid, fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges (toPlanarHomGraph (emptyUniformCode.toGraph valid)))⟩

/-- The zero-port unit uses the empty marked graph. -/
def empty (R : ResiduePalette P) (side : Bool) : UniformNeutralMarkedOperator R side 0 0 where
  gadget :=
    { input := noFieldsInput P emptyUniformInput
      ports := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      typed := fun i => Fin.elim0 i
      ordered := by
        let _ : IsEmpty (Fin (noFieldsInput P emptyUniformInput).graph.val.edges.length) :=
          ⟨fun e => Fin.elim0 e⟩
        refine ⟨PlanarHom.MultiGraph.edgelessDrawing _, ?_, ?_, ?_, ?_⟩
        · rintro (v | v) <;> exact Fin.elim0 v
        · intro e
          exact Fin.elim0 e
        · intro i
          exact Fin.elim0 i
        · intro i
          exact Fin.elim0 i
      legal := ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩ }
  entry := fun i => Fin.elim0 i
  exit := fun i => Fin.elim0 i

@[instance_reducible] private def emptyUniformAssignment (X : Type*) : Unique (Fin 0 → X) :=
  ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩

/-- The empty operator has table one. -/
theorem table_empty (R : ResiduePalette P) (side : Bool) (y x : Fin 0 → Colour) :
    (empty R side).table y x = 1 := by
  let _ := emptyUniformAssignment (Fin l)
  let _ := emptyUniformAssignment (Fin r)
  change (empty R side).gadget.tensor (operatorContour x y) = 1
  rw [ResidueBoundaryGadget.tensor, ite_eq_left (fun i => i.elim0)]
  simp only [FieldedInput.pinnedValue, weightedEdgeTableValue, empty, noFieldsInput,
    emptyUniformInput, emptyUniformCode, List.length_nil]
  change (∑ x : Fin 0 → Fin l, ∑ y : Fin 0 → Fin r, _) = 1
  rw [Fintype.sum_unique (ι := Fin 0 → Fin l), Fintype.sum_unique (ι := Fin 0 → Fin r)]
  change ((∏ _ : Fin 0, _) * (∏ _ : Fin 0, _)) * (∏ _ : Fin 0, _) = 1
  simp only [Fintype.prod_empty, mul_one]

theorem MarkedUniformOperators.uniformContour :
    operatorContour (fun _ : Fin a => side) (fun _ : Fin b => side) = fun _ => side :=
  appendConstant side

/-- Read the actual rectangle as a tensor on its full contour. -/
def contour (G : UniformNeutralMarkedOperator R side a b) :
    ResidueBoundaryGadget R (fun _ : Fin (a+b) => side) :=
  uniformContour ▸ G.gadget

/-- The contour gadget of a uniform neutral marked operator has neutral ports. -/
theorem contour_neutral (G : UniformNeutralMarkedOperator R side a b) :
    G.contour.HasNeutralPorts := by
  intro i
  unfold contour
  rw [ResidueBoundaryGadget.castMarkedWord_current]
  have h := G.hasNeutralPorts_of_zeroCurrents i
  change R.CurrentNeutral (operatorContour (fun _ : Fin a => side) (fun _ : Fin b => side) i)
    (G.gadget.portCurrent i) at h
  simpa only [uniformContour] using h

/-- The contour tensor of a uniform neutral marked operator, evaluated on inputs followed by
    outputs, is the operator table with the input word reversed. -/
theorem contour_tensor_append (G : UniformNeutralMarkedOperator R side a b)
    (input : Fin a → Colour) (output : Fin b → Colour) :
    G.contour.tensor (Fin.append input output) = G.table output (input ∘ Fin.rev) := by
  rw [contour, ResidueBoundaryGadget.castMarkedWord_tensor]
  change G.gadget.tensor (Fin.append input output) =
    G.gadget.tensor (Fin.append ((input ∘ Fin.rev) ∘ Fin.rev) output)
  have rev : (input ∘ Fin.rev) ∘ Fin.rev = input := funext fun i => by
    simp only [Function.comp_apply, Fin.rev_rev]
  rw [rev]

end UniformNeutralMarkedOperator

end SymPlGH.TwoSorted
