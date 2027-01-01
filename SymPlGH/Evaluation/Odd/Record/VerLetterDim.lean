module

public import SymPlGH.Evaluation.Odd.Record.VerFrobenius

/-!
# The fibre dimension of a letter is the square of its loop (Section 15)

Lemma 15.17 (on each simple component the positive relative bends are standard and the
contractions are ordinary positive traces; `H_Y = End(S_Y)`; the squared norm of the unit of a vacuum block is its
dimension, so the standardness of the form makes it n Tr).

The standardness lemma read backwards: for a special dagger Frobenius matrix algebra whose counit is an
ordinary trace, the cup is symmetric, so the defect `Σ |S_ab − S_ba|² = 2(‖u‖² − n)` vanishes and the unit has
squared norm the dimension (`unitNorm_of_trace`). In a unitary super fibre the counit is an ordinary trace when
the two positive closures of the Frobenius cup agree (`trace_of_closure`), so the unit of a special dagger
Frobenius object with equal closures has squared norm the fibre dimension (`unitNorm_of_closure`).

For a letter algebra with loop `d` (`LetterFrobenius`), the special pair `(d^{-1/2} μ, d^{1/2} η)` has the
Frobenius cup of `(μ, η)` and a unit of squared norm `d²`; so equal closures of the Frobenius cup of the letter
give `n(X[a]) = d²` (`VWord.letter_dim_of_closure`), the dimension hypothesis of `letterAlgebra`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open _root_.Matrix

namespace SymPlGH.Algebra.SuperStar

open SymPlGH.CopyPartition

variable {n : ℕ} {M : Matrix (Fin n) (Fin n × Fin n) ℂ} {u : Fin n → ℂ}

/-- **A special dagger Frobenius matrix algebra whose counit is an ordinary trace has a unit of squared norm
the dimension** (the converse of the standardness lemma, Theorem 15.11). -/
theorem unitNorm_of_trace (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1)
    (htr : ∀ x y, star u ⬝ᵥ (M *ᵥ vecTensor x y) = star u ⬝ᵥ (M *ᵥ vecTensor y x)) :
    star u ⬝ᵥ u = n := by
  have hcup : ∀ a b, (Mᴴ *ᵥ u) (a, b) = (Mᴴ *ᵥ u) (b, a) := by
    intro a b
    have e : ∀ a b : Fin n, star u ⬝ᵥ (M *ᵥ vecTensor (Pi.single a 1) (Pi.single b 1)) = star ((Mᴴ *ᵥ u) (a, b)) := by
      intro a b
      rw [counit_mulVec_eq, Fintype.sum_eq_single (a, b)]
      · simp [vecTensor]
      · rintro ⟨a', b'⟩ h
        by_cases ha : a' = a
        · have hb : b' ≠ b := fun hb => h (by rw [ha, hb])
          simp [vecTensor, hb]
        · simp [vecTensor, ha]
    have h := htr (Pi.single a 1) (Pi.single b 1)
    rw [e, e] at h
    simpa using congrArg star h
  have hS : ∀ a b, frobSt M u a b = frobSt M u b a := by
    intro a b
    rw [← cup_eq_frobSt, ← cup_eq_frobSt, hcup]
  have h := cup_asymmetry laws
  simp only [hS, sub_self, zero_mul, Finset.sum_const_zero] at h
  have h2 : star u ⬝ᵥ u - n = 0 := by
    have := h.symm
    rwa [mul_eq_zero, or_iff_right (two_ne_zero)] at this
  exact sub_eq_zero.mp h2

end SymPlGH.Algebra.SuperStar

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d) {X : C} {m : X ⊗ X ⟶ X} {η : 𝟙_ C ⟶ X}

/-- **Equal positive closures give a unit of squared norm the fibre dimension** (Section 15). -/
theorem unitNorm_of_closure
    (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hsp : d.adjoint m ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hclos : ∀ f : X ⟶ X, frobeniusCup d m η ≫ (X ◁ f) ≫ d.adjoint (frobeniusCup d m η) =
      frobeniusCup d m η ≫ (f ▷ X) ≫ d.adjoint (frobeniusCup d m η)) :
    star (ω.unitVec η) ⬝ᵥ ω.unitVec η = ω.n X :=
  unitNorm_of_trace (ω.specialDaggerFrobenius_reading m η hassoc hunitL hunitR hsp hfrob)
    (ω.trace_of_closure m η hunitL hunitR hfrob hclos)

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))
  {a : Fin D.G.pieces} {d : ℝ}

/-- **Equal positive closures of the Frobenius cup of a letter algebra** (Lemma 15.17: the positive bends are
standard; Lemma 15.17: the form is the standard trace). -/
def LetterClosure (H : CrossingLaws D) (a : Fin D.G.pieces) : Prop :=
  ∀ f : X H [a] ⟶ X H [a],
    frobeniusCup (rangesDagger H) (letterMul H a) (letterUnit H a) ≫ (X H [a] ◁ f) ≫
        (rangesDagger H).adjoint (frobeniusCup (rangesDagger H) (letterMul H a) (letterUnit H a)) =
      frobeniusCup (rangesDagger H) (letterMul H a) (letterUnit H a) ≫ (f ▷ X H [a]) ≫
        (rangesDagger H).adjoint (frobeniusCup (rangesDagger H) (letterMul H a) (letterUnit H a))

/-- The Frobenius cup of the scaled product and unit equals that of the letter product and unit. -/
theorem frobeniusCup_special (F : LetterFrobenius H a d) :
    frobeniusCup (rangesDagger H) (mS (H := H) a d) (uS (H := H) a d) =
      frobeniusCup (rangesDagger H) (letterMul H a) (letterUnit H a) := by
  unfold frobeniusCup
  rw [adjoint_real_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, sc_mul_sqrt F.pos, one_smul]

end VWord

end SymPlGH.Evaluation.Odd.Record
