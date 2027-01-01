module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSideCorner
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightOpp
public import SymPlGH.Evaluation.Odd.Structure.CornerCarrier
public import SymPlGH.Evaluation.Odd.Structure.CornerIdentity
public import SymPlGH.Evaluation.Odd.Structure.HostCornerKeep
public import SymPlGH.Evaluation.Odd.Structure.OuterCornerFactor
public import SymPlGH.Evaluation.Odd.Structure.OuterChartCurry
public import SymPlGH.Evaluation.Odd.Fine.CornerActNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner data of the mirror shore (Lemma 15.16)

Lemma 15.16 (the same steps on the other shore: the T-form of Corollary 15.10, the chart `G_R'`, and the source
identification of `W` with `F(V_(R,-1))`; for the second chart `U` is replaced by `U^*`, the source support by `T` and
the field by the normalized `Uw`).

The mirror shore reads the corner of the left shore in the T-form (the class numbering `charts.left` of `Hᵀ` on `T`),
conjugated: the wire is `V_(R,-1)`, whose blocks of `O_L` are the transposes of the opposite transported blocks of the
left charged passage (`R1_falseBlock`) and whose blocks of `O_R` are the blocks of the right charged passage. The
corner of the mirror wire is the conjugate T-form masked source `Ū'_m`, with range projection the conjugate `Z̄_T` of
the T-form corner `Z_T = U' 1_T U'^*`:

* `transportedT_comm`: the transported left blocks commute with `Z_T` (Theorem 15.11, the T-form of
  `transported_corner`), so `O_L` keeps `Ū'_m` on `V_(R,-1)` through the transposes; `O_R` keeps it since `T` is a
  union of right fine row classes (`OddSupportPair.classRefinement`, `commute_conj_mask`): `R1_keep`;
* `R1_pointBlock`, `R1_pointBlock_off`: `O_L` reads its point on `V_(R,-1)` as `Z̄_T` and kills it by its other blocks;
* the class indicator `J_R` of the left fine classes (`fine_rc`, `classIndicatorR_iso`, `fineR_mul_adj_eq_block`,
  `copy_classIndicatorR`, `classIndicatorR_onesCol`), the conjugate chart on the unit (`chartR_unitSlice`);
* the right action `act̄'` and the corner passage `c̄~` at the conjugate left field: the conjugates of the T-form
  identities of the transposed palette (`copy_sourceR`, `cornerRightSquareR`), the curries of the corner against the
  mirror seed read by the chart (`cornerTR_chart`) and kept by the mirror S-host (`cornerTR_keep`);
* `rightCorner : M.rightSide.Corner`; the left square of the compressed action `hΓ_holdsR` and the field `hcpi`,
  `shore_hcpiR`, of the mirror packages.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-! ### The corner of the mirror wire -/

include M in
/-- **The T-form corner** (Theorem 15.11 in the T-form): the transported left blocks `B = U' Q_(J J') U'^*` satisfy
`B Z_T = [J = J'] Z_T = Z_T B`, `Z_T = U'_m U'_m^*`. -/
theorem transportedT_comm (J J' : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ)
        charts.left.chargedPassage) J J' * (charts.left.maskedSource * charts.left.maskedSourceᴴ) =
      (if J = J' then charts.left.maskedSource * charts.left.maskedSourceᴴ else 0) ∧
    (charts.left.maskedSource * charts.left.maskedSourceᴴ) *
        passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ)
          charts.left.chargedPassage) J J' =
      (if J = J' then charts.left.maskedSource * charts.left.maskedSourceᴴ else 0) := by
  have : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.leftSupport).1⟩
  obtain ⟨-, -, -, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have u := normalizedHadamard_unitary _ M.hadamard.transpose
  obtain ⟨-, -, hZh, -, blocks, -⟩ := charts.left.transported_corner charts.leftForm M.hadamard.transpose
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) u.1
  have herm : (passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ)
      charts.left.chargedPassage) J J')ᴴ =
      passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ)
        charts.left.chargedPassage) J J' := by
    have h := lawsQR.herm J J'
    rw [lawsQR.power_one] at h
    exact h
  rw [charts.left.maskedSource_mul_conjTranspose]
  refine ⟨blocks J J', ?_⟩
  have h := congrArg Matrix.conjTranspose (blocks J J')
  rw [Matrix.conjTranspose_mul, herm, hZh] at h
  rw [h]
  split_ifs <;> simp [hZh, -Matrix.transpose_of]

include M in
/-- The conjugate T-form corner is the transpose of the T-form corner. -/
theorem cornerT_conj :
    charts.left.maskedSource.map star * (charts.left.maskedSource.map star)ᴴ =
      (charts.left.maskedSource * charts.left.maskedSourceᴴ)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply, star_star]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- **`O_L` reads its point on `V_(R,-1)` as the conjugate corner** (Lemma 15.16 at the mirror shore):
`B'_(J₀ J₀) = Z̄_T`. -/
theorem R1_pointBlock :
    passageBlock (M.R1.pass false) charts.left.referenceClass charts.left.referenceClass =
      charts.left.maskedSource.map star * (charts.left.maskedSource.map star)ᴴ := by
  have : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.leftSupport).1⟩
  have u := normalizedHadamard_unitary _ M.hadamard.transpose
  obtain ⟨point, -, -, -, -, -⟩ := charts.left.transported_corner charts.leftForm M.hadamard.transpose
    (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) u.1
  rw [M.R1_falseBlock charts.left.referenceClass charts.left.referenceClass, ← transportCodePassage_block,
    M.cornerT_conj, charts.left.maskedSource_mul_conjTranspose, point]

/-- **The other blocks of `O_L` at its point kill the conjugate corner**: `B'_(J J₀) Z̄_T = 0` for `J ≠ J₀`. -/
theorem R1_pointBlock_off (b : (outerCodeFamily _ _ M.hL M.hR).X false) (hb : b ≠ charts.left.referenceClass) :
    passageBlock (M.R1.pass false) b charts.left.referenceClass *
      (charts.left.maskedSource.map star * (charts.left.maskedSource.map star)ᴴ) = 0 := by
  have key : ∀ b' : Fin (Fintype.card (Fin q) / pair.leftSupport.card), b' ≠ charts.left.referenceClass →
      passageBlock (M.R1.pass false) b' charts.left.referenceClass *
        (charts.left.maskedSource.map star * (charts.left.maskedSource.map star)ᴴ) = 0 := by
    intro b' hb'
    rw [M.R1_falseBlock b' charts.left.referenceClass, ← transportCodePassage_block, M.cornerT_conj,
      ← Matrix.transpose_mul, (M.transportedT_comm charts.left.referenceClass b').2, ite_eq_right (Ne.symm hb'),
      Matrix.transpose_zero]
  exact key b hb

/-- **The blocks of both outer codes on `V_(R,-1)` keep the conjugate corner** (Lemma 15.16 at the mirror shore):
those of `O_L` are the transposes of transported left blocks, which commute with `Z_T`; those of `O_R` are the right
charged blocks, which commute with `H^* 1_T H` since `T` is a union of right fine row classes. -/
theorem R1_keep (t : Bool) (a b : (outerCodeFamily _ _ M.hL M.hR).X t) :
    passageBlock (M.R1.pass t) a b * charts.left.maskedSource.map star =
      charts.left.maskedSource.map star *
        ((charts.left.maskedSource.map star)ᴴ * passageBlock (M.R1.pass t) a b * charts.left.maskedSource.map star) := by
  apply keep_of_commute _ (conjMap_isometry _ (charts.left.maskedSource_isometry M.hadamard.transpose))
  rw [M.cornerT_conj]
  cases t
  · have key : ∀ a' b' : Fin (Fintype.card (Fin q) / pair.leftSupport.card),
        passageBlock (M.R1.pass false) a' b' * (charts.left.maskedSource * charts.left.maskedSourceᴴ)ᵀ =
          (charts.left.maskedSource * charts.left.maskedSourceᴴ)ᵀ * passageBlock (M.R1.pass false) a' b' := by
      intro a' b'
      rw [M.R1_falseBlock a' b', ← transportCodePassage_block, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
        (M.transportedT_comm b' a').1, (M.transportedT_comm b' a').2]
    exact key a b
  · obtain ⟨lawsPR, -, -, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
    have union := (pair.classRefinement M.hadamard charts).1
    have comm : passageBlock (M.R1.pass true) a b * ((core D.presentation)ᴴ *
          MaskedHadamardClassNumbering.maskDiagonal (S := pair.leftSupport) * core D.presentation) =
        ((core D.presentation)ᴴ * MaskedHadamardClassNumbering.maskDiagonal (S := pair.leftSupport) *
          core D.presentation) * passageBlock (M.R1.pass true) a b := by
      rw [M.R1_true, lawsPR.power_one]
      exact charts.rightForm.commute_conj_mask M.hadamard pair.leftSupport union a b
    have hZ : (charts.left.maskedSource * charts.left.maskedSourceᴴ)ᵀ =
        (Fintype.card (Fin q) : ℂ)⁻¹ • ((core D.presentation)ᴴ *
          MaskedHadamardClassNumbering.maskDiagonal (S := pair.leftSupport) * core D.presentation) := by
      rw [charts.left.maskedSource_mul_conjTranspose]
      have hs := hadamardClassScale_mul_self (D := Fin q)
      ext i j
      rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [MaskedHadamardClassNumbering.maskDiagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, star_mul',
        hadamardClassScale_adjoint]
      rw [← hs]
      ring
    rw [hZ, Matrix.mul_smul, Matrix.smul_mul, comm]

/-! ### The class indicator, the chart on the unit and the right action -/

/-- **The fine incidence `J_R` as the scaled class indicator** of the left fine classes. -/
theorem fine_rc : Carrier.Hom M.DR M.AR (classIndicator (fun x => (charts.left.row x).2)
    (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))) := by
  have h := M.fineR_hom
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

include M in
/-- The scaled class indicator of the left support is an isometry. -/
theorem classIndicatorR_iso :
    (classIndicator (fun x => (charts.left.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))))ᴴ *
      classIndicator (fun x => (charts.left.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) = 1 := by
  have h := fineIncidence_isometry charts.left
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

/-- **At the mirror shore** (Lemma 15.16, Theorem 15.11): `J_R J_R^* = B^*` for the block `B` at the
copied point of the passage of
`O_L` through `A_R` (the T-form of `OuterOpening.fine_mul_adj_eq_block`). -/
theorem fineR_mul_adj_eq_block :
    classIndicator (fun x => (charts.left.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) *
        (classIndicator (fun x => (charts.left.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))))ᴴ =
      (passageBlock (M.AR.pass false) charts.left.referenceClass charts.left.referenceClass)ᴴ := by
  have hb : passageBlock (M.AR.pass false) charts.left.referenceClass charts.left.referenceClass =
      classIndicator (fun x => (charts.left.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) *
        (classIndicator (fun x => (charts.left.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))))ᴴ := by
    rw [M.AR_false, mul_zero]
    ext y y'
    exact MaskedDoubleHadamardForm.neutralBlock_ref charts.leftForm M.hadamard.transpose y y'
  rw [hb, conjTranspose_mul, conjTranspose_conjTranspose]

include M in
/-- Merging two copies of the left class indicator by the coordinate copy gives a multiple of the
    class indicator. -/
theorem copy_classIndicatorR :
    (coordinateCopy (C := Fin q))ᴴ * (classIndicator (fun x => (charts.left.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) ⊗ₖ
        classIndicator (fun x => (charts.left.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) •
        (classIndicator (fun x => (charts.left.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) *
          (coordinateCopy (C := pair.leftSupport))ᴴ) := by
  have h := copy_fine_fine charts.left
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

include M in
/-- The left class indicator applied to the all-ones column is the class scale times the all-ones
    column. -/
theorem classIndicatorR_onesCol :
    classIndicator (fun x => (charts.left.row x).2)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) * onesCol pair.leftSupport =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) • onesCol (Fin q) := by
  have h := fine_onesCol charts.left
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

/-- The class action is real. -/
theorem classAct_map_star {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (c : Z → Y) :
    (classAct c).map star = classAct c := by
  ext z ⟨y, z'⟩
  rw [Matrix.map_apply, classAct_apply]
  split_ifs <;> simp

/-- The all-ones row has real entries, so it is fixed by entrywise conjugation. -/
theorem onesRow_map_star {Y : Type} [Fintype Y] : (Carrier.onesRow Y).map star = Carrier.onesRow Y := by
  ext u y
  simp [Carrier.onesRow]

include M in
/-- **The conjugate T-form chart on the unit** (Lemma 15.16 at the mirror shore): the conjugate of the T-form
`outerChartL_unitSlice`. -/
theorem chartR_unitSlice :
    outerChartL (core D.presentation)ᴴ (fineIncidence charts.left) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ onesCol (Fin q)) =
      chartUnitScale (Fin q) pair.leftSupport • ((classAct (fun i => (charts.left.row i).2) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ)) * CodeFamily.Carrier.assocMat pair.leftSupport (Fin q) (Fin q) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
          (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ))) := by
  have h := congrArg (Matrix.map · star) (outerChartL_unitSlice charts.left M.hadamard.transpose)
  simp only [starMap_mul, kron_map_star, one_map_star, onesCol_map_star, smul_map_star, chartUnitScale_star,
    classAct_map_star, assocMat_map_star, coordinateCopy_map_star, starMap_conjTranspose, onesRow_map_star,
    outerChartL_map_star _ _ (fineIncidence_real charts.left)] at h
  exact h

/-- The right action of the conjugate T-form on the mirror corner. -/
abbrev actR : Matrix pair.leftSupport (pair.leftSupport × pair.leftSupport) ℂ :=
  (familyAct charts.leftForm.referenceSourceEndInclusion).map star

include M in
/-- **The right action of `A_R` on `V_(R,-1)` restricted to the conjugate corner** (Lemma 15.16 at the mirror shore):
`copy^* (Ū'_m ⊗ J_R) = s Ū'_m act̄'`, the conjugate of the T-form `copy_maskedSource_fine`. -/
theorem copy_sourceR :
    (coordinateCopy (C := Fin q))ᴴ * (charts.left.maskedSource.map star ⊗ₖ
        classIndicator (fun x => (charts.left.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) •
        (charts.left.maskedSource.map star * actR (charts := charts)) := by
  have h := congrArg (Matrix.map · star) (copy_maskedSource_fine charts.leftForm M.hadamard.transpose)
  simp only [starMap_mul, starMap_conjTranspose, coordinateCopy_map_star, kron_map_star,
    fineIncidence_real charts.left, smul_map_star, hadamardClassScale_adjoint] at h
  unfold fineIncidence at h
  rwa [fine_eq_classIndicator] at h

/-! ### The corner passage of the mirror S-host -/

/-- The corner passage of the mirror shore: the conjugate T-form corner passage at the conjugate left field. -/
abbrev cornerPassR : Matrix (pair.leftSupport × pair.leftSupport) (pair.leftSupport × pair.leftSupport) ℂ :=
  (charts.leftForm.chargedFineCrossing (star M.fieldRefL)).map star

/-- **The right square of the mirror corner passage** (Lemma 15.16 at the mirror shore): the conjugate of the
right square of the transposed palette, with the twist `R̄_R`. -/
theorem cornerRightSquareR :
    M.cornerPassR * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ actR (charts := charts)) =
      (actR (charts := charts) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport pair.leftSupport *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (M.family.exchange true true).exchange.map star) *
        (Carrier.assocMat pair.leftSupport pair.leftSupport pair.leftSupport)ᴴ *
        (M.cornerPassR ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport pair.leftSupport := by
  have h : charts.leftForm.chargedFineCrossing (star M.fieldRefL) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ familyAct charts.leftForm.referenceSourceEndInclusion) =
      (familyAct charts.leftForm.referenceSourceEndInclusion ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport pair.leftSupport *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
          restrictProbePassage charts.leftForm.referenceSourceEndInclusion
            (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing M.fieldRefL)))) *
        (Carrier.assocMat pair.leftSupport pair.leftSupport pair.leftSupport)ᴴ *
        (charts.leftForm.chargedFineCrossing (star M.fieldRefL) ⊗ₖ
          (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport pair.leftSupport :=
    M.X.transpose.cornerRightSquare_assoc charts.left charts.leftForm
  rw [← M.family_RR] at h
  have h' := congrArg (Matrix.map · star) h
  simp only [starMap_mul, kron_map_star, one_map_star, assocMat_map_star, starMap_conjTranspose] at h'
  exact h'

/-! ### The curries of the corner against the seed -/

/-- The T-form curries of the corner against the T-form seed. -/
def cornerTT : Matrix (pair.leftSupport × Fin q) pair.leftSupport ℂ :=
  (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ *
    ((charts.left.maskedSource ⊗ₖ M.seedT.map star) * (Carrier.rightUnitorMat pair.leftSupport)ᴴ)

/-- The conjugate T-form seed through the conjugate left masked source: `seedT̄ = ā Ū'_m f_L`. -/
theorem seedT_bar : ∃ a : ℂ,
    M.seedT.map star = star a • (charts.left.maskedSource.map star * seedStateCol M.fieldRefL) := by
  obtain ⟨a, ha⟩ := M.seedT_masked
  refine ⟨a, ?_⟩
  rw [ha, smul_map_star, conjMap_mul]
  congr 2
  ext t u
  simp [seedColL, seedStateCol]

/-- **The T-form chart carries the curries of the corner to `(U'_m ⊗ seedT̄) ρ⁻¹`**. -/
theorem cornerTT_chart :
    outerChartL (core D.presentation)ᵀ (fineIncidence charts.left) * M.cornerTT =
      (charts.left.maskedSource ⊗ₖ M.seedT.map star) * (Carrier.rightUnitorMat pair.leftSupport)ᴴ := by
  obtain ⟨a, hb⟩ := M.seedT_bar
  have hU := charts.left.maskedSource_isometry M.hadamard.transpose
  have hA : (charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
      (charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, conjMap_isometry _ hU,
      Matrix.one_kronecker_one]
  have hK := M.X.transpose.hostChart_coisometry charts.left charts.leftForm
  simp only at hK
  have hiso : (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ *
      outerChartL (core D.presentation)ᵀ (fineIncidence charts.left) = 1 :=
    outerChartL_isometry M.hadamard.transpose (fineIncidence_isometry charts.left)
  have hr := chart_range_of_coisometry _ _ hiso hA hK
  have e : (charts.left.maskedSource ⊗ₖ M.seedT.map star) * (Carrier.rightUnitorMat pair.leftSupport)ᴴ =
      star a • ((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star) *
        (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ seedStateCol M.fieldRefL) *
          (Carrier.rightUnitorMat pair.leftSupport)ᴴ)) := by
    rw [hb, Matrix.kronecker_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  unfold cornerTT
  rw [e, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc _ (charts.left.maskedSource ⊗ₖ
    charts.left.maskedSource.map star), ← Matrix.mul_assoc (outerChartL (core D.presentation)ᵀ
      (fineIncidence charts.left)), hr]

/-- The T-form curries of the corner are a multiple of `K_T^* T_f`, `K_T = (U'_m ⊗ Ū'_m)^* G^T`. -/
theorem cornerTT_eq : ∃ μ : ℂ, M.cornerTT =
    μ • (((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
      outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL) := by
  obtain ⟨a, hb⟩ := M.seedT_bar
  refine ⟨star a, ?_⟩
  unfold cornerTT
  rw [hb, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, ← seedColumns_through,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The T-form S-host keeps the curries of the corner** and acts on them as `c~_T` (Lemma 15.16: the construction on
the transposed palette). -/
theorem cornerTT_keep :
    Carrier.assocMat pair.leftSupport (Fin q) pair.leftSupport *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
          fourCycleS charts.left charts.leftForm M.hadamard.transpose) *
        (Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q))ᴴ *
        ((M.family.exchange true true).exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ M.cornerTT) =
      (M.cornerTT ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        charts.leftForm.chargedFineCrossing (star M.fieldRefL) := by
  obtain ⟨μ, hμ⟩ := M.cornerTT_eq
  have hk : Carrier.assocMat pair.leftSupport (Fin q) pair.leftSupport *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
        fourCycleS charts.left charts.leftForm M.hadamard.transpose) *
      (Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q))ᴴ *
      (restrictProbePassage charts.leftForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing M.fieldRefL))) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ)) *
      Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q) *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
        (((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
          outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL)) =
      ((((charts.left.maskedSource ⊗ₖ charts.left.maskedSource.map star)ᴴ *
          outerChartL (core D.presentation)ᵀ (fineIncidence charts.left))ᴴ * seedColumns M.fieldRefL) ⊗ₖ
        (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        charts.leftForm.chargedFineCrossing (star M.fieldRefL) :=
    M.X.transpose.hostCorner_keep_assoc charts.left charts.leftForm
  rw [M.family_RR, hμ, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.smul_mul]
  congr 1

/-- The mirror curries of the corner are the conjugates of the T-form ones. -/
theorem cornerTT_map_star :
    M.cornerTT.map star = M.rightSide.cornerTOf (charts.left.maskedSource.map star) := by
  unfold cornerTT
  rw [starMap_mul, starMap_conjTranspose, outerChartL_map_star _ _ (fineIncidence_real charts.left), starMap_mul,
    kron_map_star, starMap_conjTranspose, rightUnitorMat_map_star, seedT_map_star]
  rfl

/-- **The conjugate chart carries the mirror curries of the corner to `(Ū'_m ⊗ w̄R) ρ⁻¹`**. -/
theorem cornerTR_chart :
    M.rightSide.g * M.rightSide.cornerTOf (charts.left.maskedSource.map star) =
      (charts.left.maskedSource.map star ⊗ₖ M.rightSide.w.map star) * (Carrier.rightUnitorMat pair.leftSupport)ᴴ := by
  have h := congrArg (Matrix.map · star) M.cornerTT_chart
  simp only [starMap_mul, kron_map_star, starMap_conjTranspose, rightUnitorMat_map_star,
    outerChartL_map_star _ _ (fineIncidence_real charts.left)] at h
  rw [cornerTT_map_star] at h
  rw [seedT_map_star] at h
  exact h

/-- **The mirror S-host keeps the mirror curries of the corner** and acts on them as `c̄~_T` (Lemma 15.16),
the conjugate of `cornerTT_keep`. -/
theorem cornerTR_keep :
    Carrier.assocMat pair.leftSupport (Fin q) pair.leftSupport *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ M.rightSide.sm) *
        (Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q))ᴴ *
        (M.rightSide.r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat pair.leftSupport pair.leftSupport (Fin q) *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
          M.rightSide.cornerTOf (charts.left.maskedSource.map star)) =
      (M.rightSide.cornerTOf (charts.left.maskedSource.map star) ⊗ₖ
        (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * M.cornerPassR := by
  have h := congrArg (Matrix.map · star) M.cornerTT_keep
  simp only [starMap_mul, kron_map_star, one_map_star, assocMat_map_star, starMap_conjTranspose,
    fourCycleS_map_star] at h
  rw [cornerTT_map_star] at h
  exact h

/-! ### The corner data of the mirror shore -/

/-- **The corner data of the mirror shore** (Lemma 15.16): the left fine classes with `J_R`, the conjugate
chart on the unit, the conjugate T-form masked source `Ū'_m`, the conjugate right action `act̄'` and corner passage
`c̄~_T` at the conjugate left field. -/
def rightCorner : M.rightSide.Corner where
  cls := fun x => (charts.left.row x).2
  j_hom := M.fine_rc
  j_iso := M.classIndicatorR_iso
  j_block := M.fineR_mul_adj_eq_block
  j_copy := M.copy_classIndicatorR
  j_ones := M.classIndicatorR_onesCol
  unit_slice := M.chartR_unitSlice
  um := charts.left.maskedSource.map star
  um_iso := conjMap_isometry _ (charts.left.maskedSource_isometry M.hadamard.transpose)
  um_keep := M.R1_keep
  W_pt := M.R1_pointBlock
  W_off := M.R1_pointBlock_off
  act := actR (charts := charts)
  copy_source := M.copy_sourceR
  cm := M.cornerPassR
  cm_square := M.cornerRightSquareR
  ct_chart := M.cornerTR_chart
  ct_keep := M.cornerTR_keep

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR)

/-- **The S-host of the mirror shore commutes with the projection onto `A`** (Lemma 15.16 at the mirror
shore): the field `hcpi` of the mirror packages. -/
theorem shore_hcpiR (hi : O.sort i = false) : M.rightSide.HcPi O hV hp i pDR pAL pR1 pRv pAR hi :=
  M.rightCorner.shore_hcpi O hV hp i pDR pAL pR1 pRv pAR hi

/-- **The left square of the compressed action holds at the mirror shore** (Lemma 15.16). -/
theorem hΓ_holdsR (hi : O.sort i = false) (hcpi : M.rightSide.HcPi O hV hp i pDR pAL pR1 pRv pAR hi)
    (hopp : M.rightSide.OppFixed O hV hp i pDR pAL pR1 pRv hi) :
    M.rightSide.HΓ O hV hp i pDR pAL pR1 pRv pAR hi hcpi :=
  M.rightCorner.hΓ_holds O hV hp i pDR pAL pR1 pRv pAR hi hcpi hopp

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
