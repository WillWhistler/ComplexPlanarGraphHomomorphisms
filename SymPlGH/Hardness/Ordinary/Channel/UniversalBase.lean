module

public import SymPlGH.Hardness.Ordinary.Channel.UniversalPalette
public import SymPlGH.Problem.ConjugateClosedExtension
public import SymPlGH.Hardness.Sorted.CyclesTied
public import SymPlGH.Hardness.Sorted.CyclesParity
public import SymPlGH.Hardness.Sorted.CyclesAssemble

/-!
# The class of the universal case and its base access

Section 33, universal case,
and Theorem 27.1. From cube labels with access to a nonhard
host over an exact field closed under conjugation:

* the tied-free frame of the class palette `palU` carries a tied binary
  frame (`CubeLabels.exists_classFrame`: the uniform half point from the
  positive cube `R`, the positive tests from the access of the tied-free
  binaries, which are templates over the labels);
* `CubeLabels.planeClass`: the class `R(palU ∪ Y)` of `PlaneClass.ofFrame`.

The field of the labels is first closed under conjugation
(`CubeLabels.mapField`, `CubeLabels.access_mapField`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open PlanarHom PlanarHom.Boolean SymPlGH SymPlGH.HolantNetwork
open SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles PlanarHom.Complexity.MixedCode
open scoped BigOperators Classical ComplexConjugate

namespace CubeLabels

variable {e : ℕ} {F : ExactFieldPresentation} (P : CubeLabels e F)

/-- The cube labels read in a larger exact field. -/
def mapField {F' : ExactFieldPresentation} (φ : F.K →ₐ[ℚ] F'.K)
    (hφ : ∀ z, F'.complexEmbedding (φ z) = F.complexEmbedding z) : CubeLabels e F' where
  N l x y := φ (P.N l x y)
  g := P.g
  U := P.U
  R := P.R
  g_sq := P.g_sq
  g_real := P.g_real
  U_symm := P.U_symm
  U_diag := P.U_diag
  R_symm := P.R_symm
  one x y := by rw [P.one]; split_ifs <;> simp
  hE x y := by rw [hφ, P.hE]
  hbE x y := by rw [hφ, P.hbE]
  hR x y := by rw [hφ, P.hR]
  ones x y := by rw [P.ones, map_one]

/-- Binary palette access is preserved by mapping the palette along a field embedding compatible
    with the complex embeddings. -/
theorem access_mapField {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) {F' : ExactFieldPresentation}
    (φ : F.K →ₐ[ℚ] F'.K) (hφ : ∀ z, F'.complexEmbedding (φ z) = F.complexEmbedding z)
    (access : BinaryPaletteAccessU host F P.N cubeCharge) :
    BinaryPaletteAccessU host F' (P.mapField φ hφ).N cubeCharge := by
  obtain ⟨query⟩ := access
  exact ⟨query.comp (promiseFieldMapStructuredFiniteQuery undirectedPromise F.planarHomBasis
    F'.planarHomBasis φ P.N cubeCharge)⟩

/-- The values of the class palette lie in the coefficient field. -/
theorem palU_mem_coeffField {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (hf : f ∈ P.palU n)
    (l : List (Cube e)) (hl : l.length = n) : f l ∈ coeffField F := by
  have drawn : Drawn F.complexEmbedding P.lib n f := P.genPal_drawn_palU (GenPal.atom hf)
  obtain ⟨c, T, -, read⟩ := drawn
  obtain ⟨p, rfl⟩ := list_eq_ofFn_of_length hl
  rw [read]
  exact ⟨c * T p, by rw [map_mul]⟩

/-- **The tied binary frame of the class.** -/
theorem exists_classFrame {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (access : BinaryPaletteAccessU host F P.N cubeCharge) {ρ : Fin e → ℝ}
    (strict : ∀ j, 0 < ρ j ∧ ρ j < 1) (dR : ℝ) (hdR : 0 < dR)
    (ising : ∀ x y, P.R x y = dR * tensor ρ x y) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F P.palU := by
  have half := P.half_frameZero strict dR hdR ising
  exact exists_frame_frameZero F P.palU half
    (SymPlGH.Hardness.Sorted.PumpOne.chart_frameZero host notHard F P.palU half
      (P.paletteAccess_frameActual host access))

end CubeLabels

/-- The coefficient field of the conjugation-closed extension is closed
under conjugation. -/
theorem conj_mem_coeffField_conjugateExtension (F₀ : ExactFieldPresentation) :
    ∀ z ∈ coeffField F₀.conjugateExtension, conj z ∈ coeffField F₀.conjugateExtension := by
  rintro _ ⟨x, rfl⟩
  exact ⟨SymPlGH.GHStatement.conjugateClosedExactFieldConj F₀.extensionConstants x,
    SymPlGH.GHStatement.conjugateClosedExactFieldConj_complex F₀.extensionConstants x⟩

/-- The conjugate extension map is compatible with the complex embeddings. -/
theorem conjugateExtensionMap_complex (F₀ : ExactFieldPresentation) (z : F₀.K) :
    F₀.conjugateExtension.complexEmbedding (F₀.conjugateExtensionMap z) = F₀.complexEmbedding z := rfl

namespace CubeLabels

end CubeLabels

end SymPlGH.Hardness.Ordinary.Channel
