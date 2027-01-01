module

public import SymPlGH.Problem.FixedCouponClosedComponents
public import PlanarHom.PlaneDrawingEdgeless

/-!
# The empty closed coupon diagram

The graph has no vertices, occurrences, marks or ports.
Its tensor is the unit of the exact coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {S C K : Type} {Code : S → Type}
  {shore : S → Bool} {coordinates : ∀ s, Code s ↪ C}
  {chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ}
  [Fintype C] [Field K] {embed : K →+* ℂ} {conjugate : K →+* K}
  {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

private def emptyPlaneCode : GraphCode := ⟨0,0,[]⟩

private def emptyPlaneInput : PlaneInput := by
  have valid : emptyPlaneCode.Valid := fun e => Fin.elim0 e
  let _ : IsEmpty (Fin emptyPlaneCode.edges.length) := by dsimp [emptyPlaneCode]; infer_instance
  exact ⟨emptyPlaneCode,valid,fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges (toPlanarHomGraph (emptyPlaneCode.toGraph valid)))⟩

private def emptyMarkedBoundary : ResidueBoundaryGadget D.residuePalette (shore ∘ (Fin.elim0 : Fin 0 → S)) where
  input := noFieldsInput D.presentation emptyPlaneInput
  ports := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  typed i := i.elim0
  ordered := by
    let _ : IsEmpty (Fin (noFieldsInput D.presentation emptyPlaneInput).graph.val.edges.length) :=
      ⟨fun e => Fin.elim0 e⟩
    refine ⟨PlanarHom.MultiGraph.edgelessDrawing _,?_,?_,?_,?_⟩
    · rintro (v | v) <;> exact Fin.elim0 v
    · intro e
      exact Fin.elim0 e
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  legal := ⟨fun v => Fin.elim0 v,fun v => Fin.elim0 v⟩

@[instance_reducible] private def emptyAssignmentUnique (X : Type*) : Unique (Fin 0 → X) :=
  ⟨⟨Fin.elim0⟩,fun _ => funext fun i => i.elim0⟩

/-- The native zero-port unit has the normalized coefficient table one. -/
theorem exists_emptyNativeOrdinaryPlacement :
    Nonempty (NativeOrdinaryWordPlacement D shore coordinates chart embed Fin.elim0 (fun _ => 1)) := by
  refine ⟨{
    gadget := emptyMarkedBoundary
    neutral := fun i => i.elim0
    scale := 1
    live := one_ne_zero
    supported := ?_
    read := ?_ }⟩
  · intro pins outside
    exact (outside ⟨fun i => i.elim0,funext fun i => i.elim0⟩).elim
  · intro pins
    let _ := emptyAssignmentUnique (Fin l)
    let _ := emptyAssignmentUnique (Fin r)
    let _ := emptyAssignmentUnique C
    have native : (emptyMarkedBoundary (D := D) (shore := shore)).tensor pins = 1 := by
      rw [ResidueBoundaryGadget.tensor,ite_eq_left (fun i => i.elim0)]
      simp only [FieldedInput.pinnedValue,weightedEdgeTableValue,emptyMarkedBoundary,noFieldsInput,
        emptyPlaneInput,emptyPlaneCode,List.length_nil]
      change (∑ x : Fin 0 → Fin l, ∑ y : Fin 0 → Fin r, _) = 1
      rw [Fintype.sum_unique (ι := Fin 0 → Fin l),Fintype.sum_unique (ι := Fin 0 → Fin r)]
      change ((∏ _ : Fin 0, _) * (∏ _ : Fin 0, _)) * (∏ _ : Fin 0, _) = 1
      simp only [Fintype.prod_empty,mul_one]
    rw [native,map_one,one_mul,ambientOrdinaryWordRead]
    simp [ordinaryAmbientWordChart]

/-- List the empty diagram as a zero-port coupon in the finite roster. -/
theorem CertifiedOrdinaryRosterAssembly.emptyDiagram
    (listed : (⟨0,fun _ => 1⟩ : OrderedCoupon C K) ∈ roster) :
    CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies one two
      0 Fin.elim0 (fun _ => 1) :=
  .coupon listed exists_emptyNativeOrdinaryPlacement

end SymPlGH.TwoSorted
