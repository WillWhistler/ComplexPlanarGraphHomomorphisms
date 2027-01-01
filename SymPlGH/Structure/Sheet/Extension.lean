module

public import SymPlGH.Structure.Sheet.Presentation
public import SymPlGH.Problem.CommonPresentationField
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Statement.QbarComplexEmbedding
public import Mathlib.RingTheory.Algebraic.Integral
public import SymPlGH.Structure.Sheet.Labels

/-!
# The data of a presentation in an exact field

Section 40 and Lemma 4.3. A presentation of a table with
algebraic entries has algebraic data: the gauges and the core entries are
roots of unity, the scalar is an entry divided by roots of unity, and each
parameter `κ_j` is the ratio of two entries with the same core labels and
words differing in the bit `j` (Lemma 25.2). Finitely many algebraic
numbers lie in one exact field containing the field of the edge, with the
fixed complex embeddings compatible
(`ExactFieldPresentation.exists_extension_of_isAlgebraic`).
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.ExactFieldPresentation

open SymPlGH.Statement (conjugateClosedQbarField conjugateClosedQbarField_mem
  qbarEmbed_surjective_on_algebraic)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.GHStatement (conjugateClosedExactField)

/-- Every value of the fixed complex embedding is algebraic. -/
theorem isAlgebraic_complexEmbedding (F : ExactFieldPresentation) (x : F.K) :
    IsAlgebraic ℚ (F.complexEmbedding x) := by
  have : FiniteDimensional ℚ F.K := LinearEquiv.finiteDimensional F.coordinates.symm
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom F.complexEmbedding.toRatAlgHom

/-- Finitely many algebraic complex numbers lie in one exact field
containing `F`, with compatible complex embeddings. -/
theorem exists_extension_of_isAlgebraic (F : ExactFieldPresentation) {A : Type} [Fintype A]
    (v : A → ℂ) (algebraic : ∀ a, IsAlgebraic ℚ (v a)) :
    ∃ (L : ExactFieldPresentation) (ι : F.K →ₐ[ℚ] L.K) (w : A → L.K),
      (∀ x, L.complexEmbedding (ι x) = F.complexEmbedding x) ∧
        ∀ a, L.complexEmbedding (w a) = v a := by
  classical
  choose root hroot using fun a =>
    qbarEmbed_surjective_on_algebraic qbarComplexEmbedding (v a) (algebraic a)
  let constants : Finset Qbar := F.extensionConstants ∪ Finset.univ.image root
  let L := conjugateClosedExactField constants
  let ι := F.intoGenerated constants Finset.subset_union_left
  let w : A → L.K := fun a => ⟨root a, conjugateClosedQbarField_mem constants _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))⟩
  refine ⟨L, ι, w, fun x => ?_, fun a => hroot a⟩
  change qbarComplexEmbedding (L.intoQbar (ι x)) = qbarComplexEmbedding (F.intoQbar x)
  rw [F.intoGenerated_intoQbar]

end PlanarCounting.Statement.ExactFieldPresentation

namespace SymPlGH.Structure

/-- A root of unity is algebraic. -/
theorem isAlgebraic_of_isOfFinOrder {z : ℂ} (h : IsOfFinOrder z) : IsAlgebraic ℚ z := by
  obtain ⟨n, positive, power⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact IsAlgebraic.of_pow positive (by rw [power]; exact isAlgebraic_one)

/-- The word with the single bit `j`. -/
def unitWord {E : Type} [DecidableEq E] (j : E) : E → Bool := fun i => decide (i = j)

/-- The word factor between zero and a unit word is the axis value. -/
theorem wordFactor_zero_unitWord {E : Type} [Fintype E] [DecidableEq E] (κ : E → ℂ) (j : E) :
    wordFactor κ (fun _ => false) (unitWord j) = κ j := by
  unfold wordFactor unitWord
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The word factor on the zero word is one. -/
theorem wordFactor_zero_zero {E : Type} [Fintype E] (κ : E → ℂ) :
    wordFactor κ (fun _ => false) (fun _ => false) = 1 := by
  simp [wordFactor]

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

namespace GridPresentation

variable (G : GridPresentation A)

/-- When the scale is nonzero, every entry of the presentation is nonzero. -/
theorem entry_ne_zero (x : Fin l) (y : Fin r) (scaleLive : G.scale ≠ 0) :
    G.scale * G.leftPhase x * G.rightPhase y * G.core (G.leftCore x) (G.rightCore y) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero scaleLive (ne_zero_of_isOfFinOrder (G.leftPhase_torsion x)))
    (ne_zero_of_isOfFinOrder (G.rightPhase_torsion y))) (ne_zero_of_isOfFinOrder (G.core_torsion _ _))

/-- The scalar of a presentation of an algebraic table with a row is
algebraic. -/
theorem isAlgebraic_scale (algebraic : ∀ x y, IsAlgebraic ℚ (A x y)) (x0 : Fin l) :
    IsAlgebraic ℚ G.scale := by
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x0) (fun _ => false)
  obtain ⟨y, -, hy⟩ := G.right_onto (G.leftCore x0) (fun _ => false)
  have read := G.entry x y
  rw [hx, hy, wordFactor_zero_zero, mul_one] at read
  have gauges : IsAlgebraic ℚ (G.leftPhase x * G.rightPhase y * G.core (G.leftCore x) (G.rightCore y)) :=
    ((isAlgebraic_of_isOfFinOrder (G.leftPhase_torsion x)).mul
      (isAlgebraic_of_isOfFinOrder (G.rightPhase_torsion y))).mul
      (isAlgebraic_of_isOfFinOrder (G.core_torsion _ _))
  have live : G.leftPhase x * G.rightPhase y * G.core (G.leftCore x) (G.rightCore y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_zero_of_isOfFinOrder (G.leftPhase_torsion x))
      (ne_zero_of_isOfFinOrder (G.rightPhase_torsion y))) (ne_zero_of_isOfFinOrder (G.core_torsion _ _))
  have equal : G.scale = A x y * (G.leftPhase x * G.rightPhase y *
      G.core (G.leftCore x) (G.rightCore y))⁻¹ := by
    rw [read, ← div_eq_mul_inv, eq_div_iff live]
    ring
  rw [equal]
  exact (algebraic x y).mul gauges.inv

/-- Lemma 25.2: each parameter is the ratio of two entries with the same
core labels whose column words differ in its bit only. -/
theorem isAlgebraic_axis (algebraic : ∀ x y, IsAlgebraic ℚ (A x y)) (x0 : Fin l) (j : G.Axis) :
    IsAlgebraic ℚ (G.axis j) := by
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x0) (fun _ => false)
  obtain ⟨y, hyc, hy⟩ := G.right_onto (G.leftCore x0) (fun _ => false)
  obtain ⟨y', hyc', hy'⟩ := G.right_onto (G.leftCore x0) (unitWord j)
  have read := G.entry x y
  have read' := G.entry x y'
  rw [hx, hy, wordFactor_zero_zero, mul_one] at read
  rw [hx, hy', wordFactor_zero_unitWord, hyc'] at read'
  rw [hyc] at read
  have live : A x y ≠ 0 := by
    rw [read]
    have h := G.entry_ne_zero x y G.scale_ne_zero
    rwa [hyc] at h
  have phase : G.rightPhase y ≠ 0 := ne_zero_of_isOfFinOrder (G.rightPhase_torsion y)
  have phase' : G.rightPhase y' ≠ 0 := ne_zero_of_isOfFinOrder (G.rightPhase_torsion y')
  have equal : G.axis j = A x y' * (A x y)⁻¹ * (G.rightPhase y * (G.rightPhase y')⁻¹) := by
    rw [read', read]
    have hs := G.scale_ne_zero
    have hp := ne_zero_of_isOfFinOrder (G.leftPhase_torsion x)
    have hc := ne_zero_of_isOfFinOrder (G.core_torsion (G.leftCore x) (G.leftCore x0))
    field_simp
  rw [equal]
  exact ((algebraic x y').mul (algebraic x y).inv).mul
    ((isAlgebraic_of_isOfFinOrder (G.rightPhase_torsion y)).mul
      (isAlgebraic_of_isOfFinOrder (G.rightPhase_torsion y')).inv)

end GridPresentation

end SymPlGH.Structure
