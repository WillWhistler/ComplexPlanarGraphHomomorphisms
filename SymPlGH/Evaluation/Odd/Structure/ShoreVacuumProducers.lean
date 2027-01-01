module

public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuum
public import SymPlGH.Evaluation.Odd.Structure.FineReference
public import SymPlGH.Evaluation.Odd.Structure.ClassMeanBank
public import SymPlGH.Evaluation.Odd.Fine.JointCableProjection
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections
public import SymPlGH.Evaluation.Odd.Fine.Atoms
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreHostActual
public import SymPlGH.Evaluation.Odd.Structure.ChargeLetterWires
public import SymPlGH.Evaluation.Odd.Structure.FineCopyBank
public import SymPlGH.Evaluation.Odd.Structure.FineTransposePalette
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightSide
public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum of the fine carriers of the two shores is passed by the outer codes (Lemma 15.16)

The cabled passage `t_X : X ⊗ K → K ⊗ X` is an actual unitary, natural for the COPY of `X`; `P_0` is the vacuum
of each fine strand, the class average; the copied points of the codes are transparent through every eligible word,
so the vacuum projections commute with `t`; and an actual projection fixing a vector passed literally commutes with
the actual unitary passages flipping it (Lemma 15.16).

* `SupportFinePalette.jointPassage_comm`: at the fine palette of a support pair, an actual orthogonal projection of
  `D_R` fixing the unit commutes with the joint passage `V` of the two outer codes through `D_R`
  (Lemma 15.16), the cable
  of the literal exchange of `O_L` and of the restriction to `D_R` of the neutral passage of `O_R` (Lemma 13.3).
* `jointPassage_blocks`: a map commuting with such a joint passage commutes with the blocks of the restricted neutral
  passage.
* At the matrices of a support pair: the vacuum of a fine strand of a `FineCodeData` has the laws of
  `Side.Vacuum` other than the passages (`vacuum_laws`), and on the right shore it is passed by both outer codes
  (`rightVacuum_hom`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd (fineIncidence fourCycleS fourCycleS_blocks)
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ}

/-- **Commutation with the joint passage of the outer codes through `D_R`** (Lemma 15.16): at the fine palette of a
support pair, an actual orthogonal projection of `D_R` fixing the unit commutes with the joint passage of the two
outer codes through `D_R`. -/
theorem SupportFinePalette.jointPassage_comm {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) [Nonempty T]
    (Qm : Matrix T T ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Qm ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)))
    (hostIso : (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))ᴴ *
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)) = 1)
    (hostFix : ∀ c c', passageBlock (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        CR.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : T → ℂ)) :
    successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
        (restrictProbePassage ((hadamardClassIncidence :
          Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
          CR.neutralPassage) *
        ((1 : Matrix (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) ℂ) ⊗ₖ Qm) =
      (Qm ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) ℂ)) *
        successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
            CR.neutralPassage) := by
  obtain ⟨Viso, Vcoiso, Vpoint, Vbank⟩ := X.jointFinePassage CR FR CL FL
  obtain ⟨hR, hL⟩ := X.classMean_mem_bank CR CL
  rw [SymPlGH.Evaluation.Odd.Record.rightPinChart_eq] at hR
  rw [SymPlGH.Evaluation.Odd.Record.leftPinChart_swap] at hL
  have codeWire := X.palette.currentCodeMapBank_parallel hL hR
  rw [Matrix.one_kronecker_one, zeroAppend_currents 1 1] at codeWire
  have V0 := Vbank
  rw [zeroAppend_currents 1 1, zeroAppend_currents 2 1, zeroAppend_currents 1 2] at V0
  have jIso : (physicalPinChart (leftColourEmbedding q q) * CL.classInclusion)ᴴ *
      (physicalPinChart (leftColourEmbedding q q) * CL.classInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (leftColourEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul,
      CL.classInclusion_isometry]
  have eIso : (physicalPinChart (controlEmbedding q q) * CR.classInclusion)ᴴ *
      (physicalPinChart (controlEmbedding q q) * CR.classInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (controlEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul,
      CR.classInclusion_isometry]
  have jeIso := orderedProductChart_isometry _ _ jIso eIso
  have hostFlip := probePassage_flip_point _ (fun _ => (1 : ℂ))
    (jointBlock_fix (A' := Fin (Fintype.card (Fin q) / T.card)) _ hostFix)
  have probeFlip := flip_of_point _ _ Vpoint
  have ηne : (fun _ => (1 : ℂ) : T → ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary _))
  have εne : (fun c => columnTensor (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / T.card)) (_ : Unit) =>
      if i = CL.referenceClass then (1 : ℂ) else 0)) (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / S.card))
      (_ : Unit) => if i = CR.referenceClass then (1 : ℂ) else 0)) c ()) ≠ 0 := fun h => by
    have := congrFun h (CL.referenceClass, CR.referenceClass)
    simp [columnTensor_apply] at this
  have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨CR.referenceClass⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / T.card)) := ⟨CL.referenceClass⟩
  exact X.palette.commutes_projection_of_placedAnchoredRange _ _ hostIso jeIso Qm herm idem _ Viso
    (fun _ => 1) _ ηne εne fix hostFlip probeFlip actual codeWire V0 X.mirror X.conj X.keep X.edge X.left
    X.right (X.finite _)

/-- **A map commuting with a joint passage commutes with the blocks of its second passage**: the blocks of the
cable of a literal exchange with `U`, at equal indices of the literal code, are those of `U`. -/
theorem jointPassage_blocks {Y B A' : Type} [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] [Fintype A']
    [DecidableEq A'] [Nonempty A'] (U : Matrix (Y × B) (B × Y) ℂ) (Qm : Matrix Y Y ℂ)
    (h : successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U *
        ((1 : Matrix (A' × B) (A' × B) ℂ) ⊗ₖ Qm) =
      (Qm ⊗ₖ (1 : Matrix (A' × B) (A' × B) ℂ)) * successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U)
    (a b : B) : passageBlock U a b * Qm = Qm * passageBlock U a b := by
  have hb := (matrixCarrierNaturality_iff_block _ _ Qm).mp h (Classical.arbitrary A', a) (Classical.arbitrary A', b)
  rw [passageBlock_successiveCablePassage, coordinateCodeExchange_block] at hb
  simpa only [↓reduceIte, Matrix.one_mul] using hb


/-- **Theorem 15.11 on the passing strand of a placed exchange** (Lemma 15.16): at a fine palette, an actual
orthogonal projection of the passing strand fixing its unit passes an actual unitary exchange with both unit flips:
`E (Q ⊗ 1) = (1 ⊗ Q) E`. -/
theorem SupportFinePalette.exchange_passing_comm {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) {a b : ℕ} {left : Fin a → Bool} {right : Fin b → Bool} {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {J : Matrix (Fin a → Fin q ⊕ Fin q) A ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) B ℂ}
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (E : Matrix (B × A) (A × B) ℂ) (iso : Eᴴ * E = 1) (coiso : E * Eᴴ = 1) (units : ProbeExchangeUnits E)
    (mem : E ∈ X.palette.currentCodeMapBank (Fin.append left right) (Fin.append right left) 0 0
      (orderedProductChart J K) (orderedProductChart K J))
    (Qm : Matrix A A ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Qm ∈ X.palette.currentCodeMapBank left left 0 0 J J)
    (wire : (1 : Matrix B B ℂ) ∈ X.palette.currentCodeMapBank right right 0 0 K K) :
    E * (Qm ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ Qm) * E := by
  have hostFlipE : ∀ x : A → ℂ, E *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * x p.2 := by
    intro x
    funext ⟨u, v⟩
    have h := units.second
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul, ← Finset.sum_mul, h u v]
    simp
  have probeFlipE : ∀ y : B → ℂ, E *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) =
      fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
    intro y
    funext ⟨u, v⟩
    have h := units.first
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul]
    calc ∑ a, ∑ b, E (u, v) (a, b) * y b = ∑ b, (∑ a, E (u, v) (a, b)) * y b := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = ∑ b, (if u = b then 1 else 0) * y b := Finset.sum_congr rfl fun b _ => by rw [h u v b]
      _ = y u := by simp
  have hostFlip : ∀ y : B → ℂ, Eᴴ *ᵥ (fun p => y p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * y p.2 := by
    intro y
    rw [← probeFlipE y, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have probeFlip : ∀ x : A → ℂ, Eᴴ *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * x p.2) =
      fun p => x p.1 * (fun _ => (1 : ℂ)) p.2 := by
    intro x
    rw [← hostFlipE x, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have adj := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep mem
  have ηne : (fun _ => (1 : ℂ) : A → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary _))
  have εne : (fun _ => (1 : ℂ) : B → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary _))
  have h := X.palette.commutes_projection_of_placedAnchoredRange J K jIso kIso Qm herm idem Eᴴ
    (by rw [Matrix.conjTranspose_conjTranspose, coiso]) (fun _ => 1) (fun _ => 1) ηne εne fix hostFlip probeFlip
    actual wire adj X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)
  have h' := FineCodeData.adjoint_comm_of_comm Eᴴ _ _ (by rw [Matrix.conjTranspose_conjTranspose, coiso])
    (by rw [Matrix.conjTranspose_conjTranspose, iso]) h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

/-- The probe exchange units of a passage whose blocks and those of its reversal are magic. -/
theorem probeExchangeUnits_of_blocks {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {E : Matrix (B × A) (A × B) ℂ} (tL : CheckerboardBlockProjections E)
    (tR : CheckerboardBlockProjections (secondProbeExchange E)) : ProbeExchangeUnits E := by
  constructor
  · intro a b c
    simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock] using congrFun₂ (tL.rowSum b) a c
  · intro a b c
    simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock, secondProbeExchange,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] using congrFun₂ (tR.rowSum a) b c

/-- **The four-cycle passes the vacuum of the fine strand on its passing slot** (Theorem 15.11 and
Lemma 15.16: `P_B` passes the
S-host): at a fine palette, an actual orthogonal projection of `D_L` fixing the unit passes the four-cycle
`S : D_L ⊗ A_R → A_R ⊗ D_L`. -/
theorem SupportFinePalette.fourCycle_passing_comm {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (hadamard : H.IsHadamard) [Nonempty S]
    (Qm : Matrix S S ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ (fun _ => 1) = fun _ => 1)
    (jIso : (physicalPinChart (leftColourEmbedding q q) * fineIncidence CR)ᴴ *
      (physicalPinChart (leftColourEmbedding q q) * fineIncidence CR) = 1)
    (actual : Qm ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
      (physicalPinChart (leftColourEmbedding q q) * fineIncidence CR)
      (physicalPinChart (leftColourEmbedding q q) * fineIncidence CR)) :
    fourCycleS CR FR hadamard * (Qm ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Qm) * fourCycleS CR FR hadamard := by
  have : Nonempty (Fin q) := ⟨(Classical.arbitrary S).1⟩
  obtain ⟨tL, tR⟩ := fourCycleS_blocks CR FR hadamard
  have wire := X.right_charge_wire 0
  have charge : PlacedMaskedHadamardForm.rightCyclicCharge X.palette 0 = 0 := by
    simp [PlacedMaskedHadamardForm.rightCyclicCharge]
  rw [charge] at wire
  exact X.exchange_passing_comm jIso (physicalPinChart_isometry (controlEmbedding q q))
      (fourCycleS CR FR hadamard) tL.unitary.1
    tL.unitary.2 (probeExchangeUnits_of_blocks tL tR) (SymPlGH.Evaluation.Odd.Record.fourCycle_fine_mem X CR FR
        hadamard)
    Qm herm idem fix actual wire


/-- **Commutation with the joint passage of the outer codes through `D_L`** (Lemma 15.16): at the fine palette of a
support pair, an actual orthogonal projection of `D_L` fixing the unit commutes with the joint passage of the two
outer codes through `D_L`, read on the transposed palette where the joint passage is placed. -/
theorem SupportFinePalette.jointPassage_comm_left {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) [Nonempty S]
    (Qm : Matrix S S ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Qm ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
      (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
      (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)))
    (hostFix : ∀ c c', passageBlock (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        CL.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : S → ℂ)) :
    successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
        (restrictProbePassage ((hadamardClassIncidence :
          Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
          CL.neutralPassage) *
        ((1 : Matrix (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card))
          (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card)) ℂ) ⊗ₖ Qm) =
      (Qm ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card))
          (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card)) ℂ)) *
        successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
            CL.neutralPassage) := by
  obtain ⟨Viso, Vcoiso, Vpoint, Vbank⟩ := X.jointFinePassage_left CR FR CL FL
  have actT := X.palette.currentCodeMapBank_swapShores actual
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, _, _, _, _, maskR, placedMaskR, readMaskR, _, _, _, _, maskL, placedMaskL, readMaskL, _, _, _,
    _⟩ := X
  subst core
  have periodicT : ∀ a b, Q.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change Q.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : Q.field.complexEmbedding (Q.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      Q.transpose.field.complexEmbedding (Q.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) Q.field.complexEmbedding embedTorsion
    hadamard common maskR placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) Q.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R.transpose.transpose Q.transpose.transpose.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose Q.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  have wireCR : (1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ) ∈
      R.transpose.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
        (physicalPinChart (leftColourEmbedding q q) * CR.classInclusion)
        (physicalPinChart (leftColourEmbedding q q) * CR.classInclusion) :=
    ⟨A.classMean.leftRectangular, A.classMean.scalar⁻¹, inv_ne_zero A.classMean.scalarLive,
      by rw [Matrix.mul_one]; exact A.classMean.leftRectangular_table A.numbering⟩
  have wireCL := B.classMean.identity_mem_currentBank B.numbering
  have codeWire := R.transpose.currentCodeMapBank_parallel wireCR wireCL
  rw [Matrix.one_kronecker_one, zeroAppend_currents 1 1] at codeWire
  have hL := swapPacketChart_leftPin (q := q)
  have chartT : (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)).submatrix
        (fun x => Sum.swap ∘ x) id =
      physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _) := by
    change swapPacketChart _ = _
    rw [swapPacketChart_mul, hL]
  have siteT : (Bool.not ∘ (fun _ : Fin 1 => false)) = (fun _ : Fin 1 => true) := by
    funext i; rfl
  change Qm ∈ R.transpose.currentCodeMapBank _ _ (Prod.swap ∘ (0 : Fin 1 → R.PortCurrent))
    (Prod.swap ∘ (0 : Fin 1 → R.PortCurrent)) _ _ at actT
  rw [siteT] at actT
  change Qm ∈ R.transpose.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)
    0 0 _ _ at actT
  rw [chartT] at actT
  have kfIso : (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))ᴴ *
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (controlEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul]
    exact CR.fineInclusion_isometry
  have jIso : (physicalPinChart (leftColourEmbedding q q) * CR.classInclusion)ᴴ *
      (physicalPinChart (leftColourEmbedding q q) * CR.classInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (leftColourEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul,
      CR.classInclusion_isometry]
  have eIso : (physicalPinChart (controlEmbedding q q) * CL.classInclusion)ᴴ *
      (physicalPinChart (controlEmbedding q q) * CL.classInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (controlEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul,
      CL.classInclusion_isometry]
  have jeIso := orderedProductChart_isometry _ _ jIso eIso
  have V0 := Vbank
  rw [zeroAppend_currents 1 1, zeroAppend_currents 2 1, zeroAppend_currents 1 2] at V0
  have hostFlip := probePassage_flip_point _ (fun _ => (1 : ℂ))
    (jointBlock_fix (A' := Fin (Fintype.card (Fin q) / S.card)) _ hostFix)
  have probeFlip := flip_of_point _ _ Vpoint
  have ηne : (fun _ => (1 : ℂ) : S → ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary _))
  have εne : (fun c => columnTensor (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / S.card)) (_ : Unit) =>
      if i = CR.referenceClass then (1 : ℂ) else 0)) (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / T.card))
      (_ : Unit) => if i = CL.referenceClass then (1 : ℂ) else 0)) c ()) ≠ 0 := fun h => by
    have := congrFun h (CR.referenceClass, CL.referenceClass)
    simp [columnTensor_apply] at this
  have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨CR.referenceClass⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / T.card)) := ⟨CL.referenceClass⟩
  exact R.transpose.commutes_projection_of_placedAnchoredRange _ _ kfIso jeIso Qm herm idem _ Viso
    (fun _ => 1) _ ηne εne fix hostFlip probeFlip actT codeWire V0 M.swapShores conj keep
    (fun a b => edge b a) right left (finiteT _)

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Kronecker Classical

namespace Fine.FineCodeData

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- The vacuum atom fixes the unit column of its strand. -/
theorem vacuumProj_onesCol (i : Bool) :
    d.vacuumProj i * onesCol (FineProbeLabel S T i) = onesCol (FineProbeLabel S T i) := by
  ext x u
  have h := congrFun (d.vacuumProj_fix i) x
  simpa [Matrix.mul_apply, onesCol, Matrix.mulVec, dotProduct] using h

/-- **The rows of the vacuum atom** (Lemma 15.16): `s > 0`, the exposed row `μ (P₀ ⊗ 1) μ^* = 1/s` and the
vacuum row `μ (P₀ ⊗ P₀) μ^* = P₀/s` of the coordinate COPY of the strand. -/
theorem vacuumProj_rows (i : Bool) :
    0 < d.s i ∧
      (coordinateCopy (C := FineProbeLabel S T i))ᴴ *
          (d.vacuumProj i ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) *
          coordinateCopy (C := FineProbeLabel S T i) =
        ((d.s i : ℂ))⁻¹ • (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ∧
      (coordinateCopy (C := FineProbeLabel S T i))ᴴ * (d.vacuumProj i ⊗ₖ d.vacuumProj i) *
          coordinateCopy (C := FineProbeLabel S T i) = ((d.s i : ℂ))⁻¹ • d.vacuumProj i := by
  obtain ⟨_, hpos, _, _, _, _, _, hrest⟩ := d.flatAtoms i
  obtain ⟨hexp, hrow, -⟩ := hrest
  refine ⟨hpos, ?_, ?_⟩
  · have h := hexp (d.root i)
    simp only [Matrix.conjTranspose_conjTranspose] at h
    exact h
  · have h := hrow (d.root i)
    simp only [Matrix.conjTranspose_conjTranspose] at h
    exact h

/-- **The self-passage of a fine strand passes its vacuum** on the passing slot (for Lemma 15.17),
for any fine family with
the charts of the datum. -/
theorem vacuumProj_family_passing (F' : NativeNeutralProbeFamily X.palette (FineProbeLabel S T))
    (hshore : F'.shore = id) (hchart : ∀ i, F'.chart i = d.F.chart i) (i : Bool) :
    (F'.exchange i i).exchange * (d.vacuumProj i ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ⊗ₖ d.vacuumProj i) *
        (F'.exchange i i).exchange := by
  have := d.nonempty i
  have e1 : F'.shore i = d.F.shore i := by rw [hshore, d.shore]
  have actual : d.vacuumProj i ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => F'.shore i)
      (fun _ : Fin 1 => F'.shore i) 0 0 (F'.chart i) (F'.chart i) := by
    rw [e1, hchart]
    exact d.vacuumProj_actual i
  exact X.exchange_passing_comm (F'.isometry i) (F'.isometry i) (F'.exchange i i).exchange
    (F'.exchange i i).iso (F'.exchange i i).coiso (F'.exchange i i).units
    ⟨(F'.exchange i i).placement, (F'.exchange i i).scale, (F'.exchange i i).scaleLive, (F'.exchange i i).read⟩
    (d.vacuumProj i) (d.vacuumProj_hermitian i) (d.vacuumProj_idem i) (d.vacuumProj_fix i) actual (F'.wire i)

end Fine.FineCodeData


/-- **A real projection passed by an exchange is passed by its conjugate.** -/
theorem map_star_comm_of_real {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (E : Matrix (B × A) (A × B) ℂ) (Pm : Matrix A A ℂ) (real : ∀ a b, star (Pm a b) = Pm a b)
    (h : E * (Pm ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ Pm) * E) :
    E.map star * (Pm ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ Pm) * E.map star := by
  ext x y
  have e := congrArg star (congrFun (congrFun h x) y)
  simp only [Matrix.mul_apply, star_sum, star_mul', Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite star,
    star_one, star_zero, real] at e
  simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] using e

namespace Fine.FineCodeData

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- The vacuum atom is real. -/
theorem vacuumProj_real (i : Bool) (a b : FineProbeLabel S T i) : star (d.vacuumProj i a b) = d.vacuumProj i a b := by
  have hh := congrFun (congrFun (d.vacuumProj_hermitian i).eq a) b
  have ht := congrFun (congrFun (d.vacuumProj_transpose i) b) a
  rw [Matrix.conjTranspose_apply] at hh
  rw [Matrix.transpose_apply] at ht
  calc star (d.vacuumProj i a b) = star (d.vacuumProj i b a) := congrArg star ht
    _ = d.vacuumProj i a b := hh

end Fine.FineCodeData

/-- The packet swap of a chart is an involution. -/
theorem swapPacketChart_involutive {n : ℕ} {Y : Type} {q : ℕ} (J : Matrix (Fin n → Fin q ⊕ Fin q) Y ℂ) :
    swapPacketChart (swapPacketChart J) = J := by
  ext x i
  simp only [swapPacketChart, Matrix.submatrix_apply, id]
  congr 1
  funext j
  simp [swapPacketPins]

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)

/-- The charts of the shore family are the charts of the fine family. -/
theorem family_chart_eq : ∀ i, M.family.chart i = d.F.chart i
  | false => M.family_chart.trans d.chartL.symm
  | true => M.family_chartR.trans d.chartR.symm

/-- The vacuum of a fine strand is actual at the chart of the strand. -/
theorem vacuumProj_actual_at (i : Bool) :
    d.vacuumProj i ∈ M.X.palette.currentCodeMapBank (fun _ : Fin 1 => i) (fun _ : Fin 1 => i) 0 0
      (d.F.chart i) (d.F.chart i) := by
  have h := d.vacuumProj_actual i
  rw [d.shore] at h
  exact h

/-- **The outer codes pass the vacuum of `D_L`** (Lemma 15.16). -/
theorem leftVacuum_hom : Carrier.Hom M.DL M.DL (d.vacuumProj false) := by
  have hpass : M.DL.pass false = restrictProbePassage (fineIncidence charts.right) charts.left.neutralPassage := by
    rw [M.DL_false, mul_zero, MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral']
    rfl
  have hostFix : ∀ c c', passageBlock (restrictProbePassage (fineIncidence charts.right)
      charts.left.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) =
      (if c = c' then (fun _ => (1 : ℂ)) else 0 : pair.rightSupport → ℂ) := by
    intro c c'
    rw [← hpass]
    exact block_fix_of_rowUnit (M.DL.pass false) (M.DL.unitary false).2 (M.DL_rowUnit false) c c'
  have actual := M.vacuumProj_actual_at d false
  rw [d.chartL] at actual
  have hcomm := M.X.jointPassage_comm_left charts.right charts.rightForm charts.left charts.leftForm
    (d.vacuumProj false) (d.vacuumProj_hermitian false) (d.vacuumProj_idem false) (d.vacuumProj_fix false)
    actual hostFix
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
  intro t a b
  cases t
  · rw [hpass]
    exact jointPassage_blocks _ _ hcomm a b
  · have hl : passageBlock (M.DL.pass true) a b = if a = b then 1 else 0 := M.leftSide.D_lit a b
    rw [hl]
    split_ifs <;> simp

/-- **The outer codes pass the vacuum of `D_R`** (Lemma 15.16). -/
theorem rightVacuum_hom : Carrier.Hom M.DR M.DR (d.vacuumProj true) := by
  have hpass : M.DR.pass true = restrictProbePassage (fineIncidence charts.left) charts.right.neutralPassage := by
    rw [M.DR_true, MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral']
    rfl
  have hostFix : ∀ c c', passageBlock (restrictProbePassage (fineIncidence charts.left)
      charts.right.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) =
      (if c = c' then (fun _ => (1 : ℂ)) else 0 : pair.leftSupport → ℂ) := by
    intro c c'
    rw [← hpass]
    exact block_fix_of_rowUnit (M.DR.pass true) (M.DR.unitary true).2 (M.DR_rowUnit true) c c'
  have actual := M.vacuumProj_actual_at d true
  rw [d.chartR] at actual
  have hostIso := d.F.isometry true
  rw [d.chartR] at hostIso
  have hcomm := M.X.jointPassage_comm charts.right charts.rightForm charts.left charts.leftForm
    (d.vacuumProj true) (d.vacuumProj_hermitian true) (d.vacuumProj_idem true) (d.vacuumProj_fix true)
    actual hostIso hostFix
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  intro t a b
  cases t
  · have hl : passageBlock (M.DR.pass false) a b = if a = b then 1 else 0 := M.rightSide.D_lit a b
    rw [hl]
    split_ifs <;> simp
  · rw [hpass]
    exact jointPassage_blocks _ _ hcomm a b

/-- **The four-cycle of the left S-host passes the vacuum of `D_L`** (for Lemma 15.17). -/
theorem leftVacuum_sm :
    fourCycleS charts.right charts.rightForm M.hadamard * (d.vacuumProj false ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ d.vacuumProj false) * fourCycleS charts.right charts.rightForm M.hadamard := by
  have jIso := d.F.isometry false
  rw [d.chartL] at jIso
  have actual := M.vacuumProj_actual_at d false
  rw [d.chartL] at actual
  exact M.X.fourCycle_passing_comm charts.right charts.rightForm M.hadamard (d.vacuumProj false)
    (d.vacuumProj_hermitian false) (d.vacuumProj_idem false) (d.vacuumProj_fix false) jIso actual

/-- **The transit of the mirror S-host passes the vacuum of `D_R`** (for Lemma 15.17): the four-cycle of the
T-form on the transposed fine palette passes it, and the transit is its conjugate. -/
theorem rightVacuum_sm :
    transitS charts.left charts.leftForm M.hadamard.transpose *
        (d.vacuumProj true ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ d.vacuumProj true) *
        transitS charts.left charts.leftForm M.hadamard.transpose := by
  have act := M.vacuumProj_actual_at d true
  rw [d.chartR] at act
  have actT := M.X.palette.currentCodeMapBank_swapShores act
  have hC : swapPacketChart (physicalPinChart (controlEmbedding q q)) = physicalPinChart (leftColourEmbedding q q) := by
    rw [← swapPacketChart_leftPin (q := q), swapPacketChart_involutive]
  have chartT : (physicalPinChart (controlEmbedding q q) * fineIncidence charts.left).submatrix
      (fun x => Sum.swap ∘ x) id = physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left := by
    change swapPacketChart _ = _
    rw [swapPacketChart_mul, hC]
  have siteT : (Bool.not ∘ (fun _ : Fin 1 => true)) = (fun _ : Fin 1 => false) := by
    funext i; rfl
  change d.vacuumProj true ∈ M.X.palette.transpose.currentCodeMapBank _ _
    (Prod.swap ∘ (0 : Fin 1 → M.X.palette.PortCurrent)) (Prod.swap ∘ (0 : Fin 1 → M.X.palette.PortCurrent)) _ _ at actT
  rw [siteT] at actT
  change d.vacuumProj true ∈ M.X.palette.transpose.currentCodeMapBank (fun _ : Fin 1 => false)
    (fun _ : Fin 1 => false) 0 0 _ _ at actT
  rw [chartT] at actT
  have hF : (fineIncidence charts.left)ᴴ * fineIncidence charts.left = 1 := by
    have h := d.F.isometry true
    rw [d.chartR, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (controlEmbedding q q))ᴴ, physicalPinChart_isometry,
      Matrix.one_mul] at h
    exact h
  have jIso : (physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left)ᴴ *
      (physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (leftColourEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul]
    exact hF
  have h := M.X.transpose.fourCycle_passing_comm charts.left charts.leftForm M.hadamard.transpose
    (d.vacuumProj true) (d.vacuumProj_hermitian true) (d.vacuumProj_idem true) (d.vacuumProj_fix true) jIso actT
  have hc := map_star_comm_of_real _ _ (d.vacuumProj_real true) h
  rwa [fourCycleS_map_star] at hc

/-- **The self-passage of the right S-host passes the vacuum of `D_R`** (for Lemma 15.17): `R_R` passes it, and the
self-passage of the mirror shore is the conjugate of `R_R`. -/
theorem rightVacuum_r :
    (M.family.exchange true true).exchange.map star *
        (d.vacuumProj true ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ d.vacuumProj true) *
        (M.family.exchange true true).exchange.map star :=
  map_star_comm_of_real _ _ (d.vacuumProj_real true)
    (d.vacuumProj_family_passing M.family M.family_shore (M.family_chart_eq d) true)

/-- **The vacuum of the left fine carrier `D_L`** (Lemma 15.16): the vacuum atom of its maximal
code, passed by the outer codes and by the S-host of the left shore. -/
def leftVacuum : M.leftSide.Vacuum where
  P₀ := d.vacuumProj false
  s := d.s false
  s_pos := (d.vacuumProj_rows false).1
  herm := d.vacuumProj_hermitian false
  idem := d.vacuumProj_idem false
  unit := d.vacuumProj_onesCol false
  exposed := (d.vacuumProj_rows false).2.1
  row := (d.vacuumProj_rows false).2.2
  hom := M.leftVacuum_hom d
  r_pass := d.vacuumProj_family_passing M.family M.family_shore (M.family_chart_eq d) false
  sm_pass := M.leftVacuum_sm d

/-- **The vacuum of the right fine carrier `D_R`** (Lemma 15.16): the vacuum atom of its maximal
code, passed by the outer codes and by the S-host of the mirror shore. -/
def rightVacuum : M.rightSide.Vacuum where
  P₀ := d.vacuumProj true
  s := d.s true
  s_pos := (d.vacuumProj_rows true).1
  herm := d.vacuumProj_hermitian true
  idem := d.vacuumProj_idem true
  unit := d.vacuumProj_onesCol true
  exposed := (d.vacuumProj_rows true).2.1
  row := (d.vacuumProj_rows true).2.2
  hom := M.rightVacuum_hom d
  r_pass := M.rightVacuum_r d
  sm_pass := M.rightVacuum_sm d

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
