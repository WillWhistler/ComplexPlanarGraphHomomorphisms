module

public import SymPlGH.Paper.Section15GradeLabelColumns
public import SymPlGH.Paper.Section15StepsSymmetryPassages
public import SymPlGH.Paper.Section15StepsSymmetryCInstanceCross
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

@[expose] public section

/-!
# Lemma 15.27(iii): the passage of the label wire of the grades through itself

The label wire of `𝒜` lies in `F F^∨`; its passage through itself, as an object of grade zero, is the passage of the
string `F F^∨` through itself, letter by letter, compressed to the basis `e_γ` of the labels. The letters of `F F^∨`
pass by the passages of Step 1, a dual letter as the letter (the blocks of the passages being Hermitian); the passage
of the pair `F F` through a strand carries the passage `γ` of the label wire through the strand along the atom chart
(`pass_forward`), and so the passage of the pair through the pair carries the passage of the label wire through the
pair (`MatrixPassNatural.successiveCarrier`, with the interchange of the cables). Compressed to the labels this is the
passage `σ` of the label wire through itself (`gradeLabelCross_eq`), a symmetry fixing the copying tensor.

* `compress_pairCross`: the compression `(B^* ⊗ B^*) c_{FF, FF} (B ⊗ B)` is the passage of the code through itself;
* `stringCross_labelString`: the passage of `F F^∨` through itself, read on pairs;
* `gradeLabelCross_eq`: **the passage of the label wire of `𝒜` through itself is `σ_{b b}`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {Dw K : Type} [Fintype Dw] [DecidableEq Dw] [Fintype K] [DecidableEq K]

/-- **The compression of the passage of a pair through a pair**: if the passage of the pair through a strand
carries the passage `γ` along `B`, then `(B^* ⊗ B^*) c (B ⊗ B)` is the passage of the code through the pair,
compressed by `B`. -/
theorem compress_pairCross (σ : Matrix (Dw × Dw) (Dw × Dw) ℂ) (B : Matrix (Dw × Dw) K ℂ)
    (γ : Matrix (Dw × K) (K × Dw) ℂ) (nat : MatrixPassNatural γ (successiveCablePassage σ σ) B)
    (iso : Bᴴ * B = 1) :
    (Bᴴ ⊗ₖ Bᴴ) * successiveCablePassage (successiveCarrierPassage σ σ) (successiveCarrierPassage σ σ) * (B ⊗ₖ B) =
      restrictProbePassage B (successiveCarrierPassage γ γ) := by
  have N := MatrixPassNatural.successiveCarrier nat nat
  rw [successiveCarrierPassage_successiveCablePassage] at N
  unfold MatrixPassNatural at N
  have e1 : (B ⊗ₖ B) = (B ⊗ₖ (1 : Matrix (Dw × Dw) (Dw × Dw) ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (Bᴴ ⊗ₖ Bᴴ) * ((1 : Matrix (Dw × Dw) (Dw × Dw) ℂ) ⊗ₖ B) = Bᴴ ⊗ₖ (1 : Matrix K K ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, iso]
  rw [e1, ← Matrix.mul_assoc, Matrix.mul_assoc (Bᴴ ⊗ₖ Bᴴ), N, ← Matrix.mul_assoc, e2]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [restrictProbePassage, passageBlock, Matrix.of_apply, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single j1 (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg hx)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_mul]

/-- The passage of a strand through the padded pair, read on the pair. -/
theorem padded_carrier_apply (σ : Matrix (Dw × Dw) (Dw × Dw) ℂ) (x y : Dw) (u : Unit) (a b : Dw) (x' y' : Dw)
    (u' : Unit) :
    successiveCarrierPassage σ (successiveCarrierPassage σ (emptyStrandPass Dw)) ((x, (y, u)), a) (b, (x', (y', u'))) =
      successiveCarrierPassage σ σ ((x, y), a) (b, (x', y')) := by
  simp only [successiveCarrierPassage, successiveCablePassage, passageBlock, Matrix.conjTranspose_apply,
    Matrix.mul_apply, emptyStrandPass, Matrix.of_apply, Fintype.sum_unique, star_sum, star_mul', star_star]
  simp

/-- The passage of a padded pair through a padded pair, read on pairs. -/
theorem padded_cable_apply (σ : Matrix (Dw × Dw) (Dw × Dw) ℂ) (x1 y1 a1 a2 b1 b2 x2 y2 : Dw) :
    successiveCablePassage (successiveCarrierPassage σ (successiveCarrierPassage σ (emptyStrandPass Dw)))
      (successiveCablePassage (successiveCarrierPassage σ (successiveCarrierPassage σ (emptyStrandPass Dw)))
        (Matrix.of fun (p : (Dw × (Dw × Unit)) × Unit) (r : Unit × (Dw × (Dw × Unit))) =>
          if p.1 = r.2 then (1 : ℂ) else 0))
      ((x1, (y1, ())), (a1, (a2, ()))) ((b1, (b2, ())), (x2, (y2, ()))) =
    successiveCablePassage (successiveCarrierPassage σ σ) (successiveCarrierPassage σ σ)
      ((x1, y1), (a1, a2)) ((b1, b2), (x2, y2)) := by
  rw [successiveCablePassage_apply, successiveCablePassage_apply]
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, padded_carrier_apply]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  rw [successiveCablePassage_apply]
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, padded_carrier_apply, Matrix.of_apply]
  congr 1
  simp only [Prod.mk.injEq, and_true, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x2 (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg hx)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

end Abstract

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

variable (d) in
/-- The passage of a letter of the side `b` through the string `F F^∨`, on padded pairs. -/
abbrev labelStrandPass (b : Bool) :
    Matrix ((fineWire d b × (fineWire d b × Unit)) × fineWire d b) (fineWire d b × (fineWire d b × (fineWire d b × Unit)))
      ℂ :=
  successiveCarrierPassage (finePass d b b) (successiveCarrierPassage (finePass d b b) (emptyStrandPass (fineWire d b)))

variable (d) in
/-- The passage of the string `F F^∨` through itself, in the coordinates of its letters. -/
abbrev labelStringCross (b : Bool) :
    Matrix ((fineWire d b × (fineWire d b × Unit)) × (fineWire d b × (fineWire d b × Unit)))
      ((fineWire d b × (fineWire d b × Unit)) × (fineWire d b × (fineWire d b × Unit))) ℂ :=
  stringCross d [(b, false), (b, true)] [(b, false), (b, true)]

/-- **The passage of `F F^∨` through itself**, letter by letter. -/
theorem stringCross_labelString (b : Bool) :
    labelStringCross d b =
      successiveCablePassage (labelStrandPass d b) (successiveCablePassage (labelStrandPass d b)
        (Matrix.of fun (p : (fineWire d b × (fineWire d b × Unit)) × Unit)
          (r : Unit × (fineWire d b × (fineWire d b × Unit))) => if p.1 = r.2 then (1 : ℂ) else 0)) := by
  unfold labelStringCross
  rw [stringCross_cons, stringCross_cons]
  try rfl

/-- **The passage of the label wire of `𝒜` through itself is the passage `σ_{b b}` of the label wire of the grades
through itself** (Lemma 15.27(iii)): `(e^* ⊗ e^*) c_{F F^∨, F F^∨} (e ⊗ e) = σ_{b b}`. -/
theorem gradeLabelCross_eq (b : Bool) :
    ((gradeLabelIso d b)ᴴ ⊗ₖ (gradeLabelIso d b)ᴴ) * labelStringCross d b * (gradeLabelIso d b ⊗ₖ gradeLabelIso d b) = d.codeFamily.cross b b := by
  rw [stringCross_labelString]
  have h1 : ((gradeLabelIso d b)ᴴ ⊗ₖ (gradeLabelIso d b)ᴴ) *
      successiveCablePassage (labelStrandPass d b) (successiveCablePassage (labelStrandPass d b)
        (Matrix.of fun (p : (fineWire d b × (fineWire d b × Unit)) × Unit)
          (r : Unit × (fineWire d b × (fineWire d b × Unit))) => if p.1 = r.2 then (1 : ℂ) else 0)) *
      (gradeLabelIso d b ⊗ₖ gradeLabelIso d b) =
      ((d.B b)ᴴ ⊗ₖ (d.B b)ᴴ) * successiveCablePassage (successiveCarrierPassage (d.exch b b) (d.exch b b))
        (successiveCarrierPassage (d.exch b b) (d.exch b b)) * (d.B b ⊗ₖ d.B b) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fintype.univ_unit, Finset.sum_singleton, gradeLabelIso, Matrix.submatrix_apply, labelPairEquiv,
      Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodPUnit_apply, padded_cable_apply]
    rfl
  have h2 := compress_pairCross (d.exch b b) (d.B b) (d.pass b b) (d.pass_forward b b) (d.B_isometry b)
  exact h1.trans h2

end Fine

end SymPlGH.Paper.Section15Steps
