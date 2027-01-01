module

public import SymPlGH.Evaluation.Odd.Fine.PairCableProjection
public import SymPlGH.Evaluation.Odd.Structure.FineReference
public import SymPlGH.Evaluation.Odd.Structure.ClassMeanBank
public import SymPlGH.Evaluation.Odd.Structure.FineTransposePalette
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Problem.CurrentCodeMapBankShoreSwap
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 13 for the old passages of a fine strand cabled over a pair (the construction of the lift in
Lemma 15.16)

Lemma 15.16, the construction of the lift (the projection fixes the tensor of the units, which the host and
the old passages pass literally, so Section 13 applies), Lemma 15.16 (the passages of `O_L` and
`O_R` through a fine strand: the literal exchange and the restriction of the neutral passage, cabled into one
actual unitary).

* `jointCable_block`, `cable_blocks_of_joint`: a map of the pair commuting with the cable of the joint passage
  `V` (a literal exchange cabled with `U`) commutes with the blocks of the cable of `U`;
  `literalCable_block`: the blocks of the cable of a literal exchange;
* `flip_of_point`, `cable_hostFlip_of_fix`, `jointBlock_fix`, `block_fix_of_rowUnit`: the unit flips of the
  cables;
* `SupportFinePalette.jointCable_comm`: **at the fine palette of a support pair, an actual orthogonal projection of
  `D_R D_R` fixing the tensor of the units commutes with the cable over the pair of the joint passage of the two
  outer codes through `D_R`** (Lemma 13.3 at the palette, where the joint passage is placed);
* `jointCable_comm`: the same for `D_L D_L`, the strand `D_R` of the transposed fine palette.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  MarkedRectangularOperator
open scoped Kronecker

section JointCable

variable {Y B A' : Type} [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] [Fintype A']
  [DecidableEq A']

/-- The blocks of the cable over a pair of a literal exchange cabled with `U`, at equal indices of the
literal code, are the blocks of the cable of `U`. -/
theorem jointCable_block (U : Matrix (Y × B) (B × Y) ℂ) (c : A') (a b : B) :
    passageBlock (successiveCarrierPassage (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U)
        (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U)) (c, a) (c, b) =
      passageBlock (successiveCarrierPassage U U) a b := by
  rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, Fintype.sum_prod_type]
  simp only [passageBlock_successiveCablePassage, coordinateCodeExchange_block]
  rw [Finset.sum_eq_single c]
  · simp
  · intro h _ hh
    simp [hh, Ne.symm hh]
  · simp

/-- **A map of the pair commuting with the cable of the joint passage commutes with the blocks of the
cable of `U`.** -/
theorem cable_blocks_of_joint [Nonempty A'] (U : Matrix (Y × B) (B × Y) ℂ) (Q : Matrix (Y × Y) (Y × Y) ℂ)
    (h : successiveCarrierPassage (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U)
        (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U) *
        ((1 : Matrix (A' × B) (A' × B) ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix (A' × B) (A' × B) ℂ)) *
        successiveCarrierPassage (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U)
          (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U))
    (a b : B) :
    passageBlock (successiveCarrierPassage U U) a b * Q = Q * passageBlock (successiveCarrierPassage U U) a b := by
  have hb := (matrixCarrierNaturality_iff_block _ _ Q).mp h (Classical.arbitrary A', a)
    (Classical.arbitrary A', b)
  rwa [jointCable_block] at hb

/-- The blocks of the cable of a literal exchange over a pair are the identity at equal indices. -/
theorem literalCable_block (c c' : A') :
    passageBlock (successiveCarrierPassage (coordinateCodeExchange (D := A') (X := Y))
      (coordinateCodeExchange (D := A') (X := Y))) c c' = if c = c' then 1 else 0 := by
  rw [passageBlock_successiveCarrierPassage]
  simp only [coordinateCodeExchange_block]
  rw [Finset.sum_eq_single c']
  · by_cases h : c = c' <;> simp [h]
  · intro e _ he
    simp [he]
  · simp

/-- A passage whose point naturality holds passes the point literally: `T (p ⊗ y) = y ⊗ p`. -/
theorem flip_of_point {A : Type} [Fintype A] [DecidableEq A] (T : Matrix (Y × A) (A × Y) ℂ)
    (p : Matrix A Unit ℂ) (h : MatrixPassNatural unitCarrierPassage T p) (y : Y → ℂ) :
    T *ᵥ (fun r => p r.1 () * y r.2) = fun r => y r.1 * p r.2 () := by
  have hb := (matrixPassNatural_unitPoint_iff T p).mp h
  funext ⟨z, a⟩
  have e := congrArg (fun N => (N *ᵥ y) z) (hb a)
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at e
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at e ⊢
  simp only [passageBlock] at e
  calc ∑ b, ∑ z', T (z, a) (b, z') * (p b () * y z') = ∑ b, p b () * ∑ z', T (z, a) (b, z') * y z' := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z' _ => by ring
    _ = y z * p a () := by rw [e, mul_comm]

/-- The cable over a pair of a passage whose blocks fix the unit of the host passes the tensor of the units
of the pair. -/
theorem cable_hostFlip_of_fix (V : Matrix (Y × A') (A' × Y) ℂ)
    (fix : ∀ c c', passageBlock V c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : Y → ℂ))
    (x : A' → ℂ) :
    successiveCarrierPassage V V *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * x p.2 := by
  refine probePassage_flip_point _ (fun _ => (1 : ℂ)) (fun j i => ?_) x
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  simp only [FineCodeData.kronecker_mulVec_one, fix]
  funext c
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · by_cases h : j = i <;> simp [h]
  · intro e _ he
    simp [he]
  · simp

/-- The blocks of the joint passage of a literal exchange and `U` fix the unit when those of `U` do. -/
theorem jointBlock_fix (U : Matrix (Y × B) (B × Y) ℂ)
    (fix : ∀ c c', passageBlock U c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : Y → ℂ))
    (c c' : A' × B) :
    passageBlock (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) U) c c' *ᵥ
        (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : Y → ℂ) := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨c₁', c₂'⟩ := c'
  rw [passageBlock_successiveCablePassage, coordinateCodeExchange_block, ← Matrix.mulVec_mulVec, fix]
  by_cases h₁ : c₁ = c₁' <;> by_cases h₂ : c₂ = c₂' <;> simp [h₁, h₂]

end JointCable

/-- The blocks of a unitary carrier passage with the carrier row unit fix the unit of the carrier. -/
theorem block_fix_of_rowUnit {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (P : Matrix (Y × U) (U × Y) ℂ) (hcoiso : P * Pᴴ = 1) (row : CarrierRowUnit P) (c c' : U) :
    passageBlock P c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : Y → ℂ) := by
  have v1 : Pᴴ *ᵥ (fun r : Y × U => (if r.2 = c' then (1 : ℂ) else 0)) =
      fun r : U × Y => (if r.1 = c' then (1 : ℂ) else 0) := by
    funext ⟨u, a⟩
    have h := row u c' a
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [passageBlock] at h
    rw [← star_sum, h]
    split_ifs <;> simp_all
  have v2 : P *ᵥ (fun r : U × Y => (if r.1 = c' then (1 : ℂ) else 0)) =
      fun r : Y × U => (if r.2 = c' then (1 : ℂ) else 0) := by
    rw [← v1, Matrix.mulVec_mulVec, hcoiso, Matrix.one_mulVec]
  funext x
  have e := congrFun v2 (x, c)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at e
  rw [Finset.sum_eq_single c' (fun b _ hb => by simp [hb]) (by simp)] at e
  simp only [↓reduceIte] at e
  simp only [passageBlock, Matrix.mulVec, dotProduct, mul_one]
  rw [e]
  split_ifs <;> simp_all


section Palette

open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)

variable {q : ℕ}

/-- The packet swap of the left pin chart is the control pin chart. -/
theorem swapPacketChart_leftPin :
    swapPacketChart (physicalPinChart (leftColourEmbedding q q)) = physicalPinChart (controlEmbedding q q) := by
  let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inl, Sum.inl_injective⟩
  exact swapPacketChart_host colour

/-- The packet swap commutes with right multiplication. -/
theorem swapPacketChart_mul {k n : ℕ} {D X : Type} [Fintype D] (J : Matrix (Fin n → Fin k ⊕ Fin k) D ℂ)
    (F : Matrix D X ℂ) : swapPacketChart (J * F) = swapPacketChart J * F := by
  unfold swapPacketChart
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id]

/-- **Section 13 for the cable over a pair of the old passages of `D_R`** (the construction of the lift in
Lemma 15.16: the host and the old passages pass literally, and Section 13 applies): at the fine palette of a
support pair,
an actual orthogonal projection of `D_R D_R` fixing the tensor of the units commutes with the cable over the
pair of the joint passage of the two outer codes through `D_R` (Lemma 15.16), which is placed on the palette. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.jointCable_comm {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) [Nonempty T]
    (Qm : Matrix (T × T) (T × T) ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Qm ∈ X.palette.currentCodeMapBank (neutralChannelWord true) (neutralChannelWord true) 0 0
      (orderedProductChart (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)))
      (orderedProductChart (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))))
    (wire : (1 : Matrix T T ℂ) ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)
      0 0 (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)))
    (hostFix : ∀ c c', passageBlock (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        CR.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : T → ℂ)) :
    successiveCarrierPassage
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
            CR.neutralPassage))
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
            CR.neutralPassage)) *
        ((1 : Matrix (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) ℂ) ⊗ₖ Qm) =
      (Qm ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) ℂ)) *
        successiveCarrierPassage
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
              CR.neutralPassage))
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
              CR.neutralPassage)) := by
  obtain ⟨Viso, Vcoiso, Vpoint, Vbank⟩ := X.jointFinePassage CR FR CL FL
  obtain ⟨hR, hL⟩ := X.classMean_mem_bank CR CL
  rw [SymPlGH.Evaluation.Odd.Record.rightPinChart_eq] at hR
  rw [SymPlGH.Evaluation.Odd.Record.leftPinChart_swap] at hL
  have codeWire := X.palette.currentCodeMapBank_parallel hL hR
  rw [Matrix.one_kronecker_one, zeroAppend_currents 1 1] at codeWire
  have kfIso : (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))ᴴ *
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (controlEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul]
    exact SymPlGH.Evaluation.Odd.fineIncidence_isometry CL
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
  have kkIso := orderedProductChart_isometry _ _ kfIso kfIso
  have Tact := X.palette.currentCodeMapBank_successiveCarrierPassage jeIso kfIso kfIso Vbank Vbank wire wire
  rw [zeroAppend_currents 1 1, zeroAppend_currents 2 2] at Tact
  have un := successiveCarrierPassage_unitary _ _ Viso Vcoiso Viso Vcoiso
  simp only at un
  have hostFlip := cable_hostFlip_of_fix _ (jointBlock_fix (A' := Fin (Fintype.card (Fin q) / T.card)) _ hostFix)
  have probeFlip := flip_of_point _ _ (MatrixPassNatural.successive_carrier_point Vpoint Vpoint)
  have ηne : (fun _ => (1 : ℂ) : T × T → ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary _, Classical.arbitrary _))
  have εne : (fun c => columnTensor (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / T.card)) (_ : Unit) =>
      if i = CL.referenceClass then (1 : ℂ) else 0)) (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / S.card))
      (_ : Unit) => if i = CR.referenceClass then (1 : ℂ) else 0)) c ()) ≠ 0 := fun h => by
    have := congrFun h (CL.referenceClass, CR.referenceClass)
    simp [columnTensor_apply] at this
  have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨CR.referenceClass⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / T.card)) := ⟨CL.referenceClass⟩
  exact X.palette.commutes_projection_of_placedAnchoredRange _ _ kkIso jeIso Qm herm idem _ un.1
    (fun _ => 1) _ ηne εne fix hostFlip probeFlip actual codeWire Tact X.mirror X.conj X.keep X.edge X.left
    X.right (X.finite _)

/-- **Section 13 for the cable over a pair of the old passages of `D_L`** (the construction of the lift in
Lemma 15.16: the host and the old passages pass literally, and Section 13 applies): at the fine palette of a
support pair,
an actual orthogonal projection of `D_L D_L` fixing the tensor of the units commutes with the cable over the
pair of the joint passage of the two outer codes through `D_L` (Lemma 15.16): `D_L` is the strand `D_R` of the
transposed fine palette, where the joint passage is placed (`SupportFinePalette.jointCable_comm`). -/
theorem jointCable_comm {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) [Nonempty S]
    (Qm : Matrix (S × S) (S × S) ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Qm ∈ X.palette.currentCodeMapBank (neutralChannelWord false) (neutralChannelWord false) 0 0
      (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)))
      (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))))
    (wire : (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
      0 0 (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
      (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)))
    (hostFix : ∀ c c', passageBlock (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        CL.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : S → ℂ)) :
    successiveCarrierPassage
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
            CL.neutralPassage))
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
            CL.neutralPassage)) *
        ((1 : Matrix (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card))
          (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card)) ℂ) ⊗ₖ Qm) =
      (Qm ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card))
          (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card)) ℂ)) *
        successiveCarrierPassage
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
              CL.neutralPassage))
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
              CL.neutralPassage)) := by
  have actT := X.palette.currentCodeMapBank_swapShores actual
  have wireT := X.palette.currentCodeMapBank_swapShores wire
  have hL := swapPacketChart_leftPin (q := q)
  have chartT : (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)).submatrix
        (fun x => Sum.swap ∘ x) id =
      physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _) := by
    change swapPacketChart _ = _
    rw [swapPacketChart_mul, hL]
  have pairChartT : (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))).submatrix
        (fun x => Sum.swap ∘ x) id =
      orderedProductChart (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)) := by
    change swapPacketChart _ = _
    rw [swapPacketChart_product, swapPacketChart_mul, hL]
  have wordT : (Bool.not ∘ neutralChannelWord false : Fin 2 → Bool) = neutralChannelWord true := by
    funext i; fin_cases i <;> rfl
  have siteT : (Bool.not ∘ (fun _ : Fin 1 => false)) = (fun _ : Fin 1 => true) := by
    funext i; rfl
  change Qm ∈ X.palette.transpose.currentCodeMapBank _ _ (Prod.swap ∘ (0 : Fin 2 → X.palette.PortCurrent))
    (Prod.swap ∘ (0 : Fin 2 → X.palette.PortCurrent)) _ _ at actT
  change (1 : Matrix S S ℂ) ∈ X.palette.transpose.currentCodeMapBank _ _
    (Prod.swap ∘ (0 : Fin 1 → X.palette.PortCurrent)) (Prod.swap ∘ (0 : Fin 1 → X.palette.PortCurrent)) _ _ at wireT
  rw [wordT] at actT
  rw [siteT] at wireT
  change Qm ∈ X.transpose.palette.currentCodeMapBank (neutralChannelWord true) (neutralChannelWord true) 0 0
    _ _ at actT
  change (1 : Matrix S S ℂ) ∈ X.transpose.palette.currentCodeMapBank (fun _ : Fin 1 => true)
    (fun _ : Fin 1 => true) 0 0 _ _ at wireT
  rw [pairChartT] at actT
  rw [chartT] at wireT
  exact X.transpose.jointCable_comm CL FL CR FR Qm herm idem fix actT wireT hostFix

end Palette

end SymPlGH.Evaluation.Odd.Fine
