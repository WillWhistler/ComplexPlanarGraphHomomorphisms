module

public import SymPlGH.Hardness.Ordinary.MomentBlock
public import SymPlGH.Hardness.Sorted.CyclesFrameClass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block classes from the frame of the block palette

Lemma 37.2 and Theorem 27.1:
the class `R(F ∪ Y)` of the block palette with the points of its frame
(`PlaneClass.ofFrame`). The uniform half point of the frame comes from the
isotropic binary `W(w₀)^{⊗e}`, a strict Ising point of the tied-free frame
(`half_blockPalette`). `BlockAccess C n w₀` collects, for every live cable,
an exact field carrying the palette, the positive tests of the frame
(`chart`, Lemma 31.7) and the Boolean step of Lemma 27.12 at arity four for
the resulting class; they give `BlockClasses` (`blockClasses_of_access`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core SymPlGH
open scoped ComplexConjugate Matrix

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **The access of the block palette** (Lemmas 37.3 and 37.5). -/
def BlockAccess (n : ℕ) (w₀ : ℝ) : Prop :=
  ∀ b : Cable C, Live C n b → ∃ (F : ExactFieldPresentation)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPalette C n b w₀ k →
      ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = k → f l ∈ coeffField F),
    (∀ Q : CubeMatrix C.e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F (blockPalette C n b w₀)) frameZero_ones →
      ∃ (σ : Fin C.e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * PlanarHom.Boolean.tensor σ x y) ∧
    ∀ (m : ℕ) (grp : Fin C.e → Fin m) (frame : TiedBinaryFrame grp F.K)
      (hframe : frame.matrices = frameZero F (blockPalette C n b w₀)),
      FourMatchgate C (PlaneClass.ofFrame F (blockPalette C n b w₀) hS hpal frame hframe)

/-- **The uniform half point** of the frame of the block palette, from the
isotropic binary `W(w₀)^{⊗e}` with `0 < w₀ < 1`. -/
theorem half_blockPalette (n : ℕ) (b : Cable C) {w₀ : ℝ} (hw : 0 < w₀ ∧ w₀ < 1)
    (F : ExactFieldPresentation)
    (hpal : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPalette C n b w₀ k →
      ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = k → f l ∈ coeffField F) :
    uniformHalfIsingKernel F.K C.e ∈
      matrixAllOnesComponent (frameZero F (blockPalette C n b w₀)) frameZero_ones := by
  have hiso : isoTensor C w₀ ∈ blockPalette C n b w₀ 2 := by simp [blockPalette]
  choose T hT using fun x y => hpal hiso [x, y] rfl
  refine uniformHalf_mem_frameZero F _ (Matrix.of fun x y => T x y)
    (mem_frameZero_of_genPal (GenPal.atom hiso) fun x y => (hT x y).symm) (fun _ => w₀)
    (fun _ => hw) fun x y => ?_
  simp only [Matrix.of_apply]
  rw [hT x y, isoTensor_pair]

/-- **The block classes from the access of the block palette.** -/
theorem blockClasses_of_access {n : ℕ} {w₀ : ℝ} (hw : 0 < w₀ ∧ w₀ < 1) (h : BlockAccess C n w₀) :
    BlockClasses C n := by
  intro b hb
  obtain ⟨F, hS, hpal, chart, hmg⟩ := h b hb
  obtain ⟨m, grp, frame, -, hframe⟩ :=
    exists_frame_frameZero F (blockPalette C n b w₀) (half_blockPalette C n b hw F hpal) chart
  refine ⟨Fin m, grp, PlaneClass.ofFrame F (blockPalette C n b w₀) hS hpal frame hframe,
    GenMem.atom (by simp [blockPalette]), GenMem.atom (by simp [blockPalette]), ?_⟩
  exact PlaneClass.normalizedProductForm_of_cut _ (by have := C.one_le_e; omega)
    (cut_binaries _) (by norm_num) (hmg m grp frame hframe)

end SymPlGH.Hardness.Ordinary.Moments
