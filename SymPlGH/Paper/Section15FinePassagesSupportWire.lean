module

public import SymPlGH.Paper.Section15StepsFine
public import SymPlGH.Evaluation.Odd.Structure.FineCable
public import SymPlGH.Core.MixedProbeCablePoint
public import SymPlGH.Core.MixedProbeCableSpan

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.26 (iii): the passage of a fine wire through the support wire, and the self-passage

At the fine palette of a support pair, with the class chart `C` of the rows on `S` and its form `F`
(`F.columnFactor C.referenceClass = Ψ`, the Hadamard factor of the first form on the coarse class
`S` of columns):

* `Y` is the part of the leg on the support `S`, the wire with the chart
  `K * C.referenceMaskInclusion` at the port current `p` of the flat field `w`;
* `c = F.chargedFineCrossing w` is a realisable unitary passage of `F_L` through `Y` with magic
  arrays of projections, for which `w` is transparent (`fineSupportWire`);
* `ȷ = F.referenceSourceEndInclusion` is, up to the nonzero factor `referenceSourceEndScale`, a
  realisable isometry of `F_L` into `End(Y) = Y ⊗ Y^∨`; on matrix coordinates it is the map
  `v ↦ ∑_φ v_φ (u_φ u_φ^*)` (`fineEndMatrix`), a homomorphism for the entrywise product, where
  `u_φ(s) = |S|^{-1/2} Ψ(φ, s)` (`fineSupportVector`);
* `ĉ = mixedProbePassage c c` is the passage through `End(Y)` made of `c` and its mate:
  `ĉ(e_φ ⊗ Z) = ∑_{φ₁, φ'} π_{φ₁ φ} Z π_{φ₁ φ'} ⊗ e_{φ'}` (`fineEndPass_block`); it is realisable and keeps
  the range of `ȷ`;
* the passage of `F_L` through itself is `(ȷ^* ⊗ 1) ĉ (1 ⊗ ȷ)` (`lemma_15_26_iii`), and the same holds for
  `F_R` at the transposed palette (the second form, the left flat field and the other leg).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

/-! ### The passage through `End(Y)` made of a passage and its mate -/

section EndPass

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **The passage through `End(Y)` that a passage `c` of a label wire through `Y` and its mate
induce.** -/
def fineEndPass (c : Matrix (S × S) (S × S) ℂ) : Matrix ((S × S) × S) (S × (S × S)) ℂ :=
  mixedProbePassage c c

/-- `ĉ(e_φ ⊗ Z) = ∑_{φ₁, φ'} π_{φ₁ φ} Z π_{φ₁ φ'} ⊗ e_{φ'}`, the matrix `Z` read by its entries. -/
theorem fineEndPass_block (c : Matrix (S × S) (S × S) ℂ) (φ φ' : S) (Z : Matrix S S ℂ) :
    passageBlock (fineEndPass c) φ' φ *ᵥ entries Z =
      entries (∑ φ₁, passageBlock c φ₁ φ * Z * passageBlock c φ₁ φ') := by
  rw [fineEndPass, mixedProbePassage_block_mulVec, mixedProbeBlock_apply]

theorem fineEndPass_eq_reverseEnd (c : Matrix (S × S) (S × S) ℂ) :
    reverseEndPassage (checkerboardMatePassage c) = fineEndPass c := by
  rw [reverseEndPassage_eq_mixed, checkerboardMatePassage_mate]
  rfl

end EndPass

/-! ### The homomorphism `ȷ` on matrix coordinates -/

section EndMatrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

/-- **The unit vector `u_φ(s) = |S|^{-1/2} Ψ(φ, s)`** of a fine class `φ` of rows, `Ψ` the factor of
the first form on the coarse class `S`. -/
def fineSupportVector (φ : S) : S → ℂ := fun s => hadamardClassScale S * F.columnFactor C.referenceClass φ s

/-- **The map `ȷ` on matrix coordinates**: `v ↦ ∑_φ v_φ u_φ u_φ^*`. -/
def fineEndMatrix (v : S → ℂ) : Matrix S S ℂ :=
  F.referenceSourceBasis.map star * Matrix.diagonal v * F.referenceSourceBasisᵀ

theorem referenceSourceBasis_dual :
    F.referenceSourceBasisᵀ * F.referenceSourceBasis.map star = 1 ∧
      F.referenceSourceBasis.map star * F.referenceSourceBasisᵀ = 1 := by
  constructor
  · ext i j
    have h := congrFun (congrFun F.referenceSourceBasis_unitary.1 j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.one_apply] at h ⊢
    rw [show (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0 from by by_cases e : i = j <;> simp [e, eq_comm],
      ← h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · ext i j
    have h := congrFun (congrFun F.referenceSourceBasis_unitary.2 j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.one_apply] at h ⊢
    rw [show (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0 from by by_cases e : i = j <;> simp [e, eq_comm],
      ← h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem fineEndMatrix_eq_transpose (v : S → ℂ) :
    fineEndMatrix F v = (F.referenceSourceBasis * Matrix.diagonal v * F.referenceSourceBasisᴴ)ᵀ := by
  ext a b
  rw [fineEndMatrix, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem fineEnd_mulVec (v : S → ℂ) : F.referenceSourceEndInclusion *ᵥ v = entries (fineEndMatrix F v) := by
  rw [F.referenceSourceEndInclusion_mulVec, fineEndMatrix_eq_transpose]

theorem fineEndMatrix_mul (u v : S → ℂ) : fineEndMatrix F (u * v) = fineEndMatrix F u * fineEndMatrix F v := by
  simp only [fineEndMatrix, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (F.referenceSourceBasisᵀ), (referenceSourceBasis_dual F).1, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal u), Matrix.diagonal_mul_diagonal]
  rfl

theorem fineEndMatrix_one : fineEndMatrix F 1 = 1 := by
  rw [fineEndMatrix, show (1 : S → ℂ) = fun _ => 1 from rfl, Matrix.diagonal_one, Matrix.mul_one]
  exact (referenceSourceBasis_dual F).2

theorem fineEndMatrix_single (φ : S) :
    fineEndMatrix F (Pi.single φ 1) = Matrix.vecMulVec (fineSupportVector F φ) (star (fineSupportVector F φ)) := by
  ext a b
  rw [fineEndMatrix, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  rw [Finset.sum_eq_single φ (fun x _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp only [Pi.single_eq_same, mul_one, Matrix.map_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    fineSupportVector, Pi.star_apply, MaskedDoubleHadamardForm.referenceSourceBasis, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, star_mul', star_star, hadamardClassScale_adjoint]

/-- `u_φ` is a unit vector, and the `u_φ` are orthonormal. -/
theorem fineSupportVector_orthonormal (φ φ' : S) :
    star (fineSupportVector F φ) ⬝ᵥ fineSupportVector F φ' = if φ = φ' then 1 else 0 := by
  have h := congrFun (congrFun F.referenceSourceBasis_unitary.1 φ') φ
  rw [Matrix.mul_apply] at h
  have e : star (fineSupportVector F φ) ⬝ᵥ fineSupportVector F φ' =
      ∑ x, star (F.referenceSourceBasis x φ') * F.referenceSourceBasis x φ := by
    simp only [dotProduct, fineSupportVector, Pi.star_apply, MaskedDoubleHadamardForm.referenceSourceBasis,
      Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_mul', star_star, hadamardClassScale_adjoint]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  simp only [Matrix.conjTranspose_apply] at h
  rw [h, Matrix.one_apply]
  by_cases hp : φ = φ' <;> simp [hp, eq_comm]

end EndMatrix

/-! ### The support wire, the passage `c`, the homomorphism `ȷ` and the passage `ĉ` at a fine palette -/

section Palette

variable {q : ℕ}

/-- **The rows through the support wire** (Lemma 15.26 (iii), first two clauses, for `F_L`). At the fine
palette of a support pair, with `w` the flat field on the support `S` and `p` its port current:

* the wire `Y` (chart `JR = K * C.referenceMaskInclusion`, current `p`, of grade `p.2 = 1`) and its dual
  (current `-p`) carry realisable identities;
* `c = F.chargedFineCrossing w` is a realisable unitary passage of `F_L` through `Y` whose entries form magic
  arrays of orthogonal projections, and `w` is transparent to it: `π_{φ' φ} w = [φ = φ'] w`;
* `ȷ = F.referenceSourceEndInclusion` is realisable up to the nonzero factor `referenceSourceEndScale`, an
  isometry, and on matrix coordinates the homomorphism `fineEndMatrix` for the entrywise product, with
  `ȷ(e_φ) = u_φ u_φ^*`, `u_φ(s) = |S|^{-1/2} Ψ(φ, s)` orthonormal;
* the passage `ĉ = fineEndPass c` through `End(Y)` is realisable, acts by
  `ĉ(e_φ ⊗ Z) = ∑_{φ₁, φ'} π_{φ₁ φ} Z π_{φ₁ φ'} ⊗ e_{φ'}`, and keeps the range of `ȷ`. -/
def _root_.SymPlGH.TwoSorted.SupportFinePalette.FineSupportWire {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) : Prop :=
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let V := FR.referenceSourceEndInclusion
    let JL := physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)
    let JR := physicalPinChart (controlEmbedding q q) * CR.referenceMaskInclusion
    let J := orderedProductChart JR JR
    let p : X.palette.PortCurrent := X.placedFieldR.gadget.portCurrent 0
    let cur := fun x : X.palette.PortCurrent => fun _ : Fin 1 => x
    let ls := fun _ : Fin 1 => false
    let rs := fun _ : Fin 1 => true
    -- the wire `Y` and its dual
    p.2 = 1 ∧
    (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank rs rs (cur p) (cur p) JR JR ∧
    (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank rs rs (cur (-p)) (cur (-p)) JR JR ∧
    -- the passage `c` of `F_L` through `Y`
    c ∈ X.palette.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls)
      (Fin.append (cur 0) (cur p)) (Fin.append (cur p) (cur 0)) (orderedProductChart JL JR)
      (orderedProductChart JR JL) ∧
    cᴴ * c = 1 ∧ c * cᴴ = 1 ∧ CheckerboardBlockProjections c ∧
    (∀ φ φ', passageBlock c φ' φ *ᵥ w = if φ' = φ then w else 0) ∧
    (∀ s, star (w s) * w s = 1) ∧
    -- the homomorphism `ȷ`
    MaskedDoubleHadamardForm.referenceSourceEndScale CR ≠ 0 ∧
    MaskedDoubleHadamardForm.referenceSourceEndScale CR • V ∈ X.palette.currentCodeMapBank ls (Fin.append rs rs)
      (cur 0) (Fin.append (cur p) (cur (-p))) JL J ∧
    Vᴴ * V = 1 ∧
    (∀ v, V *ᵥ v = entries (fineEndMatrix FR v)) ∧
    (∀ u v, fineEndMatrix FR (u * v) = fineEndMatrix FR u * fineEndMatrix FR v) ∧
    fineEndMatrix FR 1 = 1 ∧
    (∀ φ, fineEndMatrix FR (Pi.single φ 1) =
      Matrix.vecMulVec (fineSupportVector FR φ) (star (fineSupportVector FR φ))) ∧
    (∀ φ φ', star (fineSupportVector FR φ) ⬝ᵥ fineSupportVector FR φ' = if φ = φ' then 1 else 0) ∧
    -- the passage `ĉ` through `End(Y)`
    fineEndPass c ∈ X.palette.currentCodeMapBank (Fin.append ls (Fin.append rs rs)) (Fin.append (Fin.append rs rs) ls)
      (Fin.append (cur 0) (Fin.append (cur p) (cur (-p)))) (Fin.append (Fin.append (cur p) (cur (-p))) (cur 0))
      (orderedProductChart JL J) (orderedProductChart J JL) ∧
    (∀ φ φ' (Z : Matrix S S ℂ), passageBlock (fineEndPass c) φ' φ *ᵥ entries Z =
      entries (∑ φ₁, passageBlock c φ₁ φ * Z * passageBlock c φ₁ φ')) ∧
    fineEndPass c * ((1 : Matrix S S ℂ) ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix S S ℂ)) * fineEndPass c

set_option maxHeartbeats 3000000 in
/-- **Lemma 15.26 (iii), the support wire, the passage `c`, the homomorphism `ȷ` and the passage `ĉ`** for the
fine classes of rows (`SupportFinePalette.FineSupportWire`). -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.fineSupportWire {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) : X.FineSupportWire CR FR := by
  unfold SupportFinePalette.FineSupportWire
  intro w c V JL JR J p cur ls rs
  obtain ⟨cBlocks, seed, -, cMem⟩ := X.maskedPassage CR FR
  obtain ⟨-, range, cable⟩ := X.fineCable CR FR
  rw [fineEndPass_eq_reverseEnd] at range cable
  have endMat : ∀ v, V *ᵥ v = entries (fineEndMatrix FR v) := fineEnd_mulVec FR
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR, maskL,
    placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩ := X
  subst core
  have flat (s : S) : star (w s) * w s = 1 := by
    apply unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  have wire := R.paid_neutralRightBankIdentity M (Fin.pos CR.anchor.val) power hadamard
  have rIso : JRᴴ * JR = 1 := by
    rw [show JR = physicalPinChart (controlEmbedding q q) * CR.referenceMaskInclusion from rfl,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
      physicalPinChart_isometry, Matrix.one_mul, CR.referenceMaskInclusion_isometry]
  have rReal : JR.map star = JR := by
    ext x i
    simp only [JR, Matrix.map_apply, Matrix.mul_apply, physicalPinChart,
      MaskedHadamardClassNumbering.referenceMaskInclusion, Matrix.of_apply, star_sum, star_mul',
      apply_ite star, star_one, star_zero]
  have placeField := placedFieldR.paid_referenceMaskDiagonal (C := CR) offR wire
  have placeFieldAdj := R.currentCodeMapBank_adjoint M edge left right conj keep placeField
  have phaseIso : (Matrix.diagonal w)ᴴ * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext flat)).trans Matrix.diagonal_one
  have rightWire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs (cur p) (cur p) JR JR := by
    have product := R.currentCodeMapBank_series (by convert rIso) placeFieldAdj placeField
    rw [show Matrix.diagonal w * (Matrix.diagonal w)ᴴ = 1 from
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl S)).mp phaseIso] at product
    exact product
  have negCurrent : -cur p = cur (-p) := funext fun i => Pi.neg_apply (cur p) i
  have rightDual : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs (cur (-p)) (cur (-p)) JR JR := by
    simpa only [rReal, negCurrent] using R.currentCodeMapBank_oneSiteDualWire rightWire
  have grade : p.2 = 1 := by
    change (placedFieldR.gadget.portCurrent 0).2 = 1
    rw [← placedFieldR.gadget.unaryCurrent_right]
    exact neg_injective placedFieldR.compensated
  have split := QL.paid_scaledFineSourceEndInclusion FR hadamard M p grade edge rightWire rightDual
  have tLive : MaskedDoubleHadamardForm.referenceSourceEndScale CR ≠ 0 := by
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos CR.anchor.val).ne'
    intro h
    have h2 := MaskedDoubleHadamardForm.referenceSourceEndScale_sq CR
    rw [h, mul_zero] at h2
    have hD : (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) ≠ 0 := by
      have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨CR.referenceClass⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (div_ne_zero (pow_ne_zero 2 hq) hD) h2.symm
  exact ⟨grade, rightWire, rightDual, cMem, cBlocks.unitary.1, cBlocks.unitary.2, cBlocks,
    fun φ φ' => seed φ' φ, flat, tLive, split, FR.referenceSourceEndInclusion_isometry, endMat,
    fineEndMatrix_mul FR, fineEndMatrix_one FR, fineEndMatrix_single FR, fineSupportVector_orthonormal FR,
    cable, fineEndPass_block c, range⟩

set_option maxHeartbeats 2000000 in
/-- **A fine code datum whose self-passages are the restricted cables**: at the fine palette of a support
pair there is a fine code datum `d` with `R_L = ȷ^* ĉ ȷ` (`restrictProbePassage`) at the flat field on `S`,
and the same for `R_R` at the transposed form and the flat field on `T`. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.exists_fineCodeData_selfPassages
    {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    ∃ d : Evaluation.Odd.Fine.FineCodeData X CR CL,
      finePass d false false = restrictProbePassage FR.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (FR.chargedFineCrossing fun s : S =>
          X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))))) ∧
      finePass d true true = restrictProbePassage FL.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (FL.chargedFineCrossing fun t : T =>
          X.presentation.field.complexEmbedding (X.fieldL (CL.column.symm (CL.referenceClass, t)))))) := by
  rcases X with ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite,
    sLive, tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR,
    maskL, placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩
  subst core
  let X : SupportFinePalette _ S T := ⟨Q, R, rfl, hadamard, common, periodic, M, power, edge, left, right,
    conj, keep, finite, sLive, tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR,
    placedFieldR, offR, unitR, maskL, placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩
  change ∃ d : Evaluation.Odd.Fine.FineCodeData X CR CL,
      finePass d false false = restrictProbePassage FR.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (FR.chargedFineCrossing fun s : S =>
          X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))))) ∧
      finePass d true true = restrictProbePassage FL.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (FL.chargedFineCrossing fun t : T =>
          X.presentation.field.complexEmbedding (X.fieldL (CL.column.symm (CL.referenceClass, t))))))
  have : Nonempty S := sLive.to_subtype
  have : Nonempty T := tLive.to_subtype
  obtain ⟨F, shore, chartL, chartR, blocksL, blocksR, twist, back, real, selfL, selfR⟩ :=
    X.exists_fineFamilyRL CR FR CL FL
  have braid : ∀ i j k, ProbeHalfBraid (F.exchange i j).exchange (F.exchange i k).exchange
      (F.exchange j k).exchange := fun i j k =>
    F.half_braid i j k X.mirror X.edge X.left X.right X.conj X.keep X.finite
  have codes : ∀ i, let pair := orderedProductChart (F.chart i) (F.chart i)
      ∃ E, SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
          (neutralChannelWord (F.shore i)) 0 pair E ∧
        (∀ A, SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
          (neutralChannelWord (F.shore i)) 0 pair A → E * A = E ∧ A * E = E) ∧
        ∃ D : SplitExpectationModel (FineProbeLabel S T i) E,
          (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
            D.commutantChannel ∈ X.palette.currentCodeMapBank (neutralChannelWord (F.shore i))
              (neutralChannelWord (F.shore i)) 0 0 pair pair := by
    intro i
    obtain ⟨E, G, maximal, D, one, sizes, code⟩ := F.exists_uniformCode i (real i) (X.finite _)
    exact ⟨E, G, maximal, D, one, sizes, code⟩
  have states := NativeNeutralProbeFamily.paid_uniformFineStates CR CL F shore chartL chartR
  choose E native common D one sizes code using codes
  have vac := fun i => SupportedAnchoredExpectation.exists_paidVacuum (F.chart i)
    (F.isometry i) (real i) (native i) (D i) (one i) (code i) (states i)
  choose root line vacuumState vacuum using vac
  exact ⟨⟨F, shore, chartL, chartR, real, blocksL, blocksR, twist, back, braid, E, native, common, D, one,
    sizes, code, root, line, vacuum, vacuumState, states⟩, selfL, selfR⟩

/-- **Lemma 15.26 (iii)** (Step 1: the passage of the rows through the support wire, the homomorphism `ȷ`,
and the self-passage). At the fine palette of a support pair, with the class charts `CR` of `H` on `S` and
`CL` of `Hᵀ` on `T` and their forms, there is a fine code datum `d` (so that Lemma 15.26 (i), (ii) apply to
its passages) such that:

* for `F_L`: the part `Y` of the leg on `S`, the realisable passage `c` of `F_L` through `Y` for which the
  flat field `w` is transparent, the realisable isometric homomorphism `ȷ : e_φ ↦ u_φ u_φ^*` of `F_L`, with
  the entrywise product, into `End(Y)`, and the passage `ĉ` through `End(Y)` that `c` and its mate induce
  (`SupportFinePalette.FineSupportWire`); and the passage of `F_L` through itself is
  `(ȷ^* ⊗ 1) ĉ (1 ⊗ ȷ)`;
* the same for `F_R`, at the transposed palette (the second form `Hᵀ`, the flat field of the other side
  and the other leg). -/
theorem lemma_15_26_iii {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    ∃ d : Evaluation.Odd.Fine.FineCodeData X CR CL,
      X.FineSupportWire CR FR ∧
      finePass d false false = (FR.referenceSourceEndInclusion ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
        fineEndPass (FR.chargedFineCrossing fun s : S =>
          X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))) *
        ((1 : Matrix S S ℂ) ⊗ₖ FR.referenceSourceEndInclusion) ∧
      X.transpose.FineSupportWire CL FL ∧
      finePass d true true = (FL.referenceSourceEndInclusion ⊗ₖ (1 : Matrix T T ℂ))ᴴ *
        fineEndPass (FL.chargedFineCrossing fun t : T =>
          X.presentation.field.complexEmbedding (X.fieldL (CL.column.symm (CL.referenceClass, t)))) *
        ((1 : Matrix T T ℂ) ⊗ₖ FL.referenceSourceEndInclusion) := by
  obtain ⟨d, selfL, selfR⟩ := X.exists_fineCodeData_selfPassages CR FR CL FL
  refine ⟨d, X.fineSupportWire CR FR, ?_, X.transpose.fineSupportWire CL FL, ?_⟩
  · rw [selfL, fineEndPass_eq_reverseEnd, restrictProbePassage_eq_compression]
  · rw [selfR, fineEndPass_eq_reverseEnd, restrictProbePassage_eq_compression]

end Palette

end SymPlGH.Paper.Section15Steps
