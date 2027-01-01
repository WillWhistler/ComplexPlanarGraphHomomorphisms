module

public import SymPlGH.Paper.Section15StepsSymmetryCalculusWords
public import SymPlGH.Paper.Section15StepsSymmetryCDualGrade
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the numbering adjoined to the strings of fine classes

For a code family with a slot resolution, the numberings are the regular reference of the slot resolution:
coordinates `Fin k`, the compressed frame product `m` and its unit (`frameNumM`, `frameNumOne`); at a component `c` of
the fine opening, with the fine code family, they are the numberings of the grade labels (`cutNumM`). The reference is
a special dagger Frobenius algebra in the standard form, so it satisfies the laws of the algebra of the numberings (`frameNumAlg`): associativity, the two
unit laws, and the adjoint of a left or right multiplication by a basis element is the left or right multiplication
by its point adjoint.

A string `L` of fine classes with the numbering adjoined is `𝒩 ⊗ L`: `𝒩` acts from the left by multiplication and
from the right by the right multiplication carried across the letters by the passages of the numbering wire
through them (`frameNumR`, `cutNumR`). This is a right action (`frameNumR_isRAct`): multiplicative in the opposite order and unital since
the passages are unitary, compatible with the adjoint, and commuting with the left action since the passage of each
letter is natural for the product.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
  SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The product of the numberings**: the compressed frame product of the regular reference. -/
abbrev frameNumM : Matrix (Fin k) (Fin k × Fin k) ℂ := F.compMulOf sort R.ι

/-- **The unit of the numberings.** -/
def frameNumOne : Fin k → ℂ := fun i => R.unitCol i ()

/-- The basis vector `δ_n` of the numberings. -/
def frameNumBasis (n : Fin k) : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => if i = n then 1 else 0

theorem frobRight_frameNumBasis (n : Fin k) : frobRight (frameNumM R) (frameNumBasis n) = Rb (frameNumM R) n := by
  ext i j
  simp [frobRight, Rb, frameNumBasis]

theorem leftAction_frameNumBasis (x : Fin k) :
    frobeniusLeftAction (frameNumM R) (frameNumBasis x) = Lb (frameNumM R) x := by
  ext i j
  simp [SymPlGH.Evaluation.Odd.Structure.frobeniusLeftAction_apply, Lb, frameNumBasis]

theorem frobRight_frameExpand (b : Matrix (Fin k) Unit ℂ) :
    frobRight (frameNumM R) b = ∑ j, b j () • Rb (frameNumM R) j := by
  ext i i'
  simp [frobRight, Rb, Matrix.sum_apply, mul_comm]

theorem leftAction_frameExpand (a : Matrix (Fin k) Unit ℂ) :
    frobeniusLeftAction (frameNumM R) a = ∑ j, a j () • Lb (frameNumM R) j := by
  ext i i'
  simp [SymPlGH.Evaluation.Odd.Structure.frobeniusLeftAction_apply, Lb, Matrix.sum_apply, mul_comm]

/-- **The laws of the numberings**: the regular reference is a special dagger Frobenius algebra in the standard
form. -/
def frameNumAlg : NAlg (frameNumM R) (frameNumOne R) where
  assoc x' x n k := R.compMulOf_assoc x' x n k
  runit y' a := by
    rw [← R.compMulOf_mul_unit y' a]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]; rfl
  lunit j i := by
    rw [← R.compMulOf_unit_mul j i]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]; rfl
  sR n j := frobeniusPointAdjoint (frameNumM R) R.unitCol (frameNumBasis n) j ()
  sL x j := frobeniusPointAdjoint (frameNumM R) R.unitCol (frameNumBasis x) j ()
  adjR n := by
    rw [← frobRight_frameNumBasis, R.frobRight_conjTranspose, frobRight_frameExpand]
  adjL x := by
    rw [← leftAction_frameNumBasis, leftAction_conjTranspose R.specialDaggerFrobenius, leftAction_frameExpand]

variable (car : ∀ l : FineLetter, F.Carrier (fineWire d l.1))

/-- **The right action of the numberings on `𝒩 ⊗ L`**: the right multiplication carried across the letters by the
compressed passages of the numbering wire through them. -/
def frameNumR : (L : List FineLetter) → Fin k → Matrix (Fin k × stringWire d L) (Fin k × stringWire d L) ℂ
  | [], n => Rb (frameNumM R) n ⊗ₖ (1 : Matrix (stringWire d []) (stringWire d []) ℂ)
  | l :: L, n => carryAcross (F.compPass (car l) sort R.ι) (frameNumR L n)

/-- **The opened right multiplication on a letter commutes with the left multiplications**: the passage of the
numbering wire through a letter is natural for the product. -/
theorem frame_openedRight_comm (l : FineLetter) (n x : Fin k) :
    ((F.compPass (car l) sort R.ι)ᴴ * ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ Rb (frameNumM R) n) *
        F.compPass (car l) sort R.ι) * (Lb (frameNumM R) x ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) =
      (Lb (frameNumM R) x ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) *
        ((F.compPass (car l) sort R.ι)ᴴ * ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ Rb (frameNumM R) n) *
          F.compPass (car l) sort R.ι) := by
  have laws := R.specialDaggerFrobenius
  have hu := R.compPass_unitary' (car l)
  have passMul := fun y' v x' y'' y => F.compPass_mul (car l) sort R.ι R.iso (R.comm (car l)) R.mulIn y' v x' y y''
  have hT : frobRight (frameNumM R) (frobeniusLeftAction (frameNumM R) (frameNumBasis n) * R.unitCol) =
      Rb (frameNumM R) n := by
    rw [leftAction_unit laws, frobRight_frameNumBasis]
  have e : (F.compPass (car l) sort R.ι)ᴴ * ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ Rb (frameNumM R) n) *
      F.compPass (car l) sort R.ι = openedRight (frameNumM R) R.unitCol (F.compPass (car l) sort R.ι)
        (frobeniusLeftAction (frameNumM R) (frameNumBasis n)) := by
    unfold openedRight
    rw [hT]
  have hx : Lb (frameNumM R) x ∈ regularAlg (frameNumM R) laws := by
    rw [← leftAction_frameNumBasis]
    exact frobeniusLeftAction_intertwines _ _ laws.assoc
  rw [e, openedRight_eq_rightActM hu.1 hu.2 passMul]
  exact (kron_comm_rightActM laws hx _ _).symm

theorem frame_lb_kron_one_eq_liftY {Z Tt : Type} [Fintype Z] [DecidableEq Z] [Fintype Tt] [DecidableEq Tt]
    (x : Fin k) :
    (Lb (frameNumM R) x ⊗ₖ (1 : Matrix (Z × Tt) (Z × Tt) ℂ)) =
      liftY (Lb (frameNumM R) x ⊗ₖ (1 : Matrix Z Z ℂ)) (1 : Matrix Tt Tt ℂ) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [liftY, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hz : z = z' <;> by_cases hu : u = u' <;> simp [hz, hu]

/-- **A map commuting with the left action, carried across a letter, commutes with the left action.** -/
theorem frame_leftLin_carryAcross (l : FineLetter) {Tt : Type} [Fintype Tt] [DecidableEq Tt]
    {A : Matrix (Fin k × Tt) (Fin k × Tt) ℂ} (hA : NumberedCalculus.LeftLin (frameNumM R) A) :
    NumberedCalculus.LeftLin (frameNumM R) (carryAcross (F.compPass (car l) sort R.ι) A) := by
  intro x
  rw [nDecomp (frameNumAlg R) hA, carryAcross_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [carryAcross_kron, frame_lb_kron_one_eq_liftY, liftY_mul, liftY_mul, frame_openedRight_comm, Matrix.mul_one,
    Matrix.one_mul]

/-- **The carried right multiplications are a right action of the numberings** on `𝒩 ⊗ L`. -/
theorem frameNumR_isRAct : ∀ L : List FineLetter, IsRAct (frameNumAlg R) (frameNumR R car L)
  | [] => {
      mul := fun k n => by
        simp only [frameNumR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Rb_mul (frameNumAlg R), nSum_kron,
          Matrix.smul_kronecker]
      left := fun x n => by
        simp only [frameNumR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Lb_Rb (frameNumAlg R)]
      unit := by
        have e : ∑ n, frameNumOne R n • Rb (frameNumM R) n = 1 := by
          ext x' x
          simp only [Matrix.sum_apply, Matrix.smul_apply, Rb, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
          rw [← (frameNumAlg R).runit x' x]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp only [frameNumR, ← Matrix.smul_kronecker, ← nSum_kron, e, Matrix.one_kronecker_one]
      adj := fun n => by
        simp only [frameNumR, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (frameNumAlg R).adjR,
          nSum_kron, Matrix.smul_kronecker] }
  | l :: L => by
    have ih := frameNumR_isRAct L
    have hu := R.compPass_unitary' (car l)
    exact {
      mul := fun k n => by
        show carryAcross (F.compPass (car l) sort R.ι) (frameNumR R car L k) *
          carryAcross (F.compPass (car l) sort R.ι) (frameNumR R car L n) = _
        rw [← carryAcross_mul hu.2, ih.mul, carryAcross_sum]
        simp only [carryAcross_smul]
        rfl
      left := fun x n => frame_leftLin_carryAcross R car l (fun x' => ih.left x' n) x
      unit := by
        show ∑ n, frameNumOne R n • carryAcross (F.compPass (car l) sort R.ι) (frameNumR R car L n) = 1
        simp only [← carryAcross_smul, ← carryAcross_sum, ih.unit]
        exact carryAcross_one hu.1
      adj := fun n => by
        show (carryAcross (F.compPass (car l) sort R.ι) (frameNumR R car L n))ᴴ = _
        rw [carryAcross_conjTranspose, ih.adj, carryAcross_sum]
        simp only [carryAcross_smul]
        rfl }

end Frame

section Cut

variable (c : FineCut d)

/-- **The numberings of the grade labels at a component**: the regular reference of the slot resolution of the
fine code family. -/
abbrev cutNumM : Matrix (Fin c.k) (Fin c.k × Fin c.k) ℂ := frameNumM c.R

/-- The unit of the numberings of the grade labels. -/
abbrev cutNumOne : Fin c.k → ℂ := frameNumOne c.R

/-- The laws of the numberings of the grade labels. -/
abbrev cutNumAlg : NAlg (cutNumM c) (cutNumOne c) := frameNumAlg c.R

/-- **The right action of the numberings of the grade labels on `𝒩 ⊗ L`**, carried across the letters by the
passages `letterPnOn` of the numbering wire through them. -/
abbrev cutNumR (L : List FineLetter) (n : Fin c.k) : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ :=
  frameNumR c.R (fineLetterCarrier d) L n

theorem cutNumR_nil (n : Fin c.k) :
    cutNumR c [] n = Rb (cutNumM c) n ⊗ₖ (1 : Matrix (stringWire d []) (stringWire d []) ℂ) := rfl

theorem cutNumR_cons (l : FineLetter) (L : List FineLetter) (n : Fin c.k) :
    cutNumR c (l :: L) n = carryAcross (letterPnOn c l) (cutNumR c L n) := rfl

theorem cutNumR_isRAct (L : List FineLetter) : IsRAct (cutNumAlg c) (cutNumR c L) :=
  frameNumR_isRAct c.R (fineLetterCarrier d) L

end Cut

end SymPlGH.Paper.Section15Steps
