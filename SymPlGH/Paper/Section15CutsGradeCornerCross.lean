module

public import SymPlGH.Paper.Section15GradeLabelSelfPassage

@[expose] public section

/-!
# Lemma 15.27(iii): the passage of the label wire of the grades of one side through that of the other

The label wire of `𝒜_b` lies in `F_b F_b^∨`. Its passage through the label wire of `𝒜_{b'}`, as an object of grade
zero, is the passage of the string `F_b F_b^∨` through `F_{b'} F_{b'}^∨`, letter by letter, compressed to the bases
`e_γ` of the labels. The passage of the pair `F_b F_b` through a strand of the side `b'` carries the passage `γ` of the
label wire of `b` through the strand along the atom chart (`pass_forward`); compressed to the labels this is the
passage `σ_{b b'}` of the code of `b` through the code of `b'`.

* `compress_pairCross₂`: the compression `(B'^* ⊗ B^*) c_{FF, F'F'} (B ⊗ B')` is the passage of the code through the
  pair, compressed by `B'`;
* `gradeLabelCross_pair`: **the passage of the label wire of `𝒜_b` through that of `𝒜_{b'}` is `σ_{b b'}`**.

Paper: Lemma 15.27(iii); Lemma 15.67(a).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {Ds Dt K K' : Type} [Fintype Ds] [DecidableEq Ds] [Fintype Dt] [DecidableEq Dt] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

/-- **The compression of the passage of a pair through a pair of another strand**: if the passage of the pair `F F`
through a strand `F'` carries the passage `γ` along `B`, then `(B'^* ⊗ B^*) c (B ⊗ B')` is the passage `γ` through the
pair `F' F'`, compressed by `B'`. -/
theorem compress_pairCross₂ (σ : Matrix (Dt × Ds) (Ds × Dt) ℂ) (B : Matrix (Ds × Ds) K ℂ)
    (B' : Matrix (Dt × Dt) K' ℂ) (γ : Matrix (Dt × K) (K × Dt) ℂ)
    (nat : MatrixPassNatural γ (successiveCablePassage σ σ) B) (iso : Bᴴ * B = 1) :
    (B'ᴴ ⊗ₖ Bᴴ) * successiveCablePassage (successiveCarrierPassage σ σ) (successiveCarrierPassage σ σ) *
        (B ⊗ₖ B') = restrictProbePassage B' (successiveCarrierPassage γ γ) := by
  have N := MatrixPassNatural.successiveCarrier nat nat
  rw [successiveCarrierPassage_successiveCablePassage] at N
  unfold MatrixPassNatural at N
  have e1 : (B ⊗ₖ B') = (B ⊗ₖ (1 : Matrix (Dt × Dt) (Dt × Dt) ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ B') := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (B'ᴴ ⊗ₖ Bᴴ) * ((1 : Matrix (Dt × Dt) (Dt × Dt) ℂ) ⊗ₖ B) = B'ᴴ ⊗ₖ (1 : Matrix K K ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, iso]
  rw [e1, ← Matrix.mul_assoc, Matrix.mul_assoc (B'ᴴ ⊗ₖ Bᴴ), N, ← Matrix.mul_assoc, e2]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [restrictProbePassage, passageBlock, Matrix.of_apply, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single j1 (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right_of_eq_false _ _ (eq_false hx))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_mul]

/-- The passage of a strand through a padded pair of another strand, read on the pair. -/
theorem padded_carrier_apply₂ (σ : Matrix (Dt × Ds) (Ds × Dt) ℂ) (x y : Dt) (u : Unit) (a b : Ds) (x' y' : Dt)
    (u' : Unit) :
    successiveCarrierPassage σ (successiveCarrierPassage σ (emptyStrandPass Ds)) ((x, (y, u)), a)
        (b, (x', (y', u'))) =
      successiveCarrierPassage σ σ ((x, y), a) (b, (x', y')) := by
  simp only [successiveCarrierPassage, successiveCablePassage, passageBlock, Matrix.conjTranspose_apply,
    Matrix.mul_apply, emptyStrandPass, Matrix.of_apply, star_sum, star_mul', star_star]
  simp

/-- The passage of a padded pair through a padded pair of another strand, read on pairs. -/
theorem padded_cable_apply₂ (σ : Matrix (Dt × Ds) (Ds × Dt) ℂ) (x1 y1 : Dt) (a1 a2 b1 b2 : Ds) (x2 y2 : Dt) :
    successiveCablePassage (successiveCarrierPassage σ (successiveCarrierPassage σ (emptyStrandPass Ds)))
      (successiveCablePassage (successiveCarrierPassage σ (successiveCarrierPassage σ (emptyStrandPass Ds)))
        (Matrix.of fun (p : (Dt × (Dt × Unit)) × Unit) (r : Unit × (Dt × (Dt × Unit))) =>
          if p.1 = r.2 then (1 : ℂ) else 0))
      ((x1, (y1, ())), (a1, (a2, ()))) ((b1, (b2, ())), (x2, (y2, ()))) =
    successiveCablePassage (successiveCarrierPassage σ σ) (successiveCarrierPassage σ σ)
      ((x1, y1), (a1, a2)) ((b1, b2), (x2, y2)) := by
  rw [successiveCablePassage_apply, successiveCablePassage_apply]
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, padded_carrier_apply₂]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  rw [successiveCablePassage_apply]
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, padded_carrier_apply₂, Matrix.of_apply]
  congr 1
  simp only [Prod.mk.injEq, and_true, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x2 (fun x _ hx => Finset.sum_eq_zero fun _ _ => ite_eq_right_of_eq_false _ _ (eq_false hx))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

end Abstract

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

variable (d) in
/-- The passage of a letter of the side `b` through the string `F_{b'} F_{b'}^∨`, on padded pairs. -/
abbrev labelStrandPass₂ (b b' : Bool) :
    Matrix ((fineWire d b' × (fineWire d b' × Unit)) × fineWire d b)
      (fineWire d b × (fineWire d b' × (fineWire d b' × Unit))) ℂ :=
  successiveCarrierPassage (finePass d b b')
    (successiveCarrierPassage (finePass d b b') (emptyStrandPass (fineWire d b)))

variable (d) in
/-- The passage of the string `F_b F_b^∨` through `F_{b'} F_{b'}^∨`, in the coordinates of its letters. -/
abbrev labelStringCross₂ (b b' : Bool) :
    Matrix ((fineWire d b' × (fineWire d b' × Unit)) × (fineWire d b × (fineWire d b × Unit)))
      ((fineWire d b × (fineWire d b × Unit)) × (fineWire d b' × (fineWire d b' × Unit))) ℂ :=
  stringCross d [(b, false), (b, true)] [(b', false), (b', true)]

/-- **The passage of `F_b F_b^∨` through `F_{b'} F_{b'}^∨`**, letter by letter. -/
theorem stringCross_labelString₂ (b b' : Bool) :
    labelStringCross₂ d b b' =
      successiveCablePassage (labelStrandPass₂ d b b') (successiveCablePassage (labelStrandPass₂ d b b')
        (Matrix.of fun (p : (fineWire d b' × (fineWire d b' × Unit)) × Unit)
          (r : Unit × (fineWire d b' × (fineWire d b' × Unit))) => if p.1 = r.2 then (1 : ℂ) else 0)) := by
  unfold labelStringCross₂
  rw [stringCross_cons, stringCross_cons]
  rfl

/-- **The passage of the label wire of `𝒜_b` through the label wire of `𝒜_{b'}` is the passage `σ_{b b'}` of the
code of `b` through the code of `b'`** (Lemma 15.27(iii)): `(e_{b'}^* ⊗ e_b^*) c_{F_b F_b^∨, F_{b'} F_{b'}^∨}
(e_b ⊗ e_{b'}) = σ_{b b'}`. -/
theorem gradeLabelCross_pair (b b' : Bool) :
    ((gradeLabelIso d b')ᴴ ⊗ₖ (gradeLabelIso d b)ᴴ) * labelStringCross₂ d b b' *
      (gradeLabelIso d b ⊗ₖ gradeLabelIso d b') = d.codeFamily.cross b b' := by
  rw [stringCross_labelString₂]
  have h1 : ((gradeLabelIso d b')ᴴ ⊗ₖ (gradeLabelIso d b)ᴴ) *
      successiveCablePassage (labelStrandPass₂ d b b') (successiveCablePassage (labelStrandPass₂ d b b')
        (Matrix.of fun (p : (fineWire d b' × (fineWire d b' × Unit)) × Unit)
          (r : Unit × (fineWire d b' × (fineWire d b' × Unit))) => if p.1 = r.2 then (1 : ℂ) else 0)) *
      (gradeLabelIso d b ⊗ₖ gradeLabelIso d b') =
      ((d.B b')ᴴ ⊗ₖ (d.B b)ᴴ) * successiveCablePassage (successiveCarrierPassage (d.exch b b') (d.exch b b'))
        (successiveCarrierPassage (d.exch b b') (d.exch b b')) * (d.B b ⊗ₖ d.B b') := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fintype.univ_unit, Finset.sum_singleton, gradeLabelIso, Matrix.submatrix_apply, labelPairEquiv,
      Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodPUnit_apply, padded_cable_apply₂]
    rfl
  have h2 := compress_pairCross₂ (d.exch b b') (d.B b) (d.B b') (d.pass b b') (d.pass_forward b b')
    (d.B_isometry b)
  exact h1.trans h2

end Fine

end SymPlGH.Paper.Section15Steps
