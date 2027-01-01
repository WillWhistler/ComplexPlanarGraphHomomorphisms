module

public import SymPlGH.Problem.Masked.MaskedFineEndPlacement
public import SymPlGH.Problem.Masked.MaskedChargedFineCrossing
public import SymPlGH.Problem.CurrentDoubledProbe
public import SymPlGH.Problem.Marked.MarkedTwoSiteProjectionTransport
public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid
public import SymPlGH.Core.SupportedCarrierWordPassage

/-!
# Restrict the charged endomorphism cable to the fine code

The two signed mask sites remain on the original boundary in the
finite-ray test. Sandwiching the cable with the signed source and
its genuine adjoint pays the neutral fine self-passage in the
original field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix Kronecker

namespace ResiduePalette

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I O : Type} [Fintype I] [Fintype O]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) O ℂ}

private theorem currentCodeMapBank_of_paidScalar {s : P.field.K} (live : s ≠ 0) {T : Matrix O I ℂ}
    (paid : P.field.complexEmbedding s • T ∈ R.currentCodeMapBank u v p q J K) :
    T ∈ R.currentCodeMapBank u v p q J K := by
  obtain ⟨G,t,tLive,read⟩ := paid
  refine ⟨G,t * s,mul_ne_zero tLive live,?_⟩
  simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← map_mul] using read

end ResiduePalette

private theorem physicalPinChart_map_star {I A : Type} [DecidableEq A] (f : I ↪ A) :
    (physicalPinChart f).map star = physicalPinChart f := by
  ext x i
  change star (if x = f i then (1 : ℂ) else 0) = _
  split <;> simp [physicalPinChart, *]

namespace PlacedFineClassProjection

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)
local notation "cur[" x "]" => (fun _ : Fin 1 => (x : R.PortCurrent))
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "D" => Fin (Fintype.card (Fin q) / S.card)

variable {C : MaskedHadamardClassNumbering
  (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S}

/-- The original signed mask supplies a paid unitary fine self-passage.
The placement has ordinary COPY laws on both rails and preserves both units. -/
theorem exists_paidFineSelfPassage (Q : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard (Matrix.of fun a b : Fin q => emb (P.block a b)))
    (M : MarkedMirrorPlacement R) (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (keep : ∀ a, emb (conj a) = star (emb a))
    {maskTable fieldTable : Fin q → P.field.K}
    (mask : PlacedUnaryField R true 0 (maskTable ∘ rightUnaryIndex))
    (readMask : ∀ a, emb (maskTable a) = if a ∈ S then 1 else 0)
    (field : PlacedUnaryField R true (-1) (fieldTable ∘ rightUnaryIndex))
    (off : ∀ a, a ∉ S → fieldTable a = 0)
    (flat : ∀ s : S, let w := emb (fieldTable (C.column.symm (C.referenceClass,s))); star w * w = 1)
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rs rs cur[0] cur[0] K K)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append rs rs) (Fin.append rs rs))).Finite) :
    let JL := L * C.fineInclusion
    let w := fun s : S => emb (fieldTable (C.column.symm (C.referenceClass,s)))
    let T := reverseEndPassage (checkerboardMatePassage (F.chargedFineCrossing w))
    let V := F.referenceSourceEndInclusion
    ∃ X : NativeProbeExchange R emb ls ls JL JL,
      X.exchange = restrictProbePassage V T ∧ CheckerboardBlockProjections X.exchange ∧
      T * ((1 : Matrix S S ℂ) ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix S S ℂ)) * T := by
  intro JL w T V
  let JR := K * C.referenceMaskInclusion
  let J := orderedProductChart JR JR
  let p := field.gadget.portCurrent 0
  let d := Fin.append cur[p] cur[-p]
  let c := F.chargedFineCrossing w
  let W := checkerboardMatePassage c
  let W' := transportCodePassage F.referenceSourceBasisᴴ W
  let I := (1 : Matrix S S ℂ)
  let _ : Nonempty S := ⟨C.anchor⟩
  let _ : Nonempty D := ⟨C.referenceClass⟩
  have lIso : JLᴴ * JL = 1 := by
    rw [show JL = L * C.fineInclusion from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ L, physicalPinChart_isometry, Matrix.one_mul, C.fineInclusion_isometry]
  have rIso : JRᴴ * JR = 1 := by
    rw [show JR = K * C.referenceMaskInclusion from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Kᴴ K, physicalPinChart_isometry, Matrix.one_mul, C.referenceMaskInclusion_isometry]
  have jIso := orderedProductChart_isometry JR JR rIso rIso
  have lReal : JL.map star = JL := by
    change (L * C.fineInclusion).map (starRingEnd ℂ) = L * C.fineInclusion
    rw [Matrix.map_mul, show (L).map (starRingEnd ℂ) = L from physicalPinChart_map_star _]
    congr 1
    ext x i
    change star (if (C.row x).2 = i then hadamardClassScale D else 0) = _
    split <;> simp [MaskedHadamardClassNumbering.fineInclusion, hadamardClassIncidence,
      hadamardClassScale_adjoint, *]
  have rReal : JR.map star = JR := by
    change (K * C.referenceMaskInclusion).map (starRingEnd ℂ) = K * C.referenceMaskInclusion
    rw [Matrix.map_mul, show (K).map (starRingEnd ℂ) = K from physicalPinChart_map_star _]
    congr 1
    ext x i
    simp [MaskedHadamardClassNumbering.referenceMaskInclusion, apply_ite]
  have fineWire : I ∈ R.currentCodeMapBank ls ls cur[0] cur[0] JL JL :=
    ⟨Q.rectangular,Q.scalar⁻¹,inv_ne_zero Q.scalarLive,by simpa only [I, Matrix.mul_one] using Q.rectangular_table⟩
  have placeField := field.paid_referenceMaskDiagonal (C := C) off wire
  have placeFieldAdj := R.currentCodeMapBank_adjoint M edge left right conj keep placeField
  have phaseIso : (Matrix.diagonal w)ᴴ * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext flat)).trans Matrix.diagonal_one
  have rightWire : I ∈ R.currentCodeMapBank rs rs cur[p] cur[p] JR JR := by
    have product := R.currentCodeMapBank_series (by convert rIso) placeFieldAdj placeField
    rw [show Matrix.diagonal w * (Matrix.diagonal w)ᴴ = 1 from
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl S)).mp phaseIso] at product
    exact product
  have negCurrent : -cur[p] = cur[-p] := funext fun i => Pi.neg_apply cur[p] i
  have zeroCurrent : (0 : Fin 1 → R.PortCurrent) = cur[0] := funext fun i => Pi.zero_apply i
  have rightDual : I ∈ R.currentCodeMapBank rs rs cur[-p] cur[-p] JR JR := by
    simpa only [rReal, negCurrent, I] using R.currentCodeMapBank_oneSiteDualWire rightWire
  have cross := Q.paid_chargedFineCrossing F hadamard M power edge left right conj keep mask readMask field off wire
  have cable : T ∈ R.currentCodeMapBank (Fin.append ls (Fin.append rs rs)) (Fin.append (Fin.append rs rs) ls)
      (Fin.append cur[0] d) (Fin.append d cur[0]) (orderedProductChart JL J) (orderedProductChart J JL) := by
    change reverseEndPassage W ∈ _
    rw [reverseEndPassage_eq_mixed, show W = checkerboardMatePassage c from rfl, checkerboardMatePassage_mate]
    have charged : c ∈ R.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls)
        (Fin.append cur[0] cur[p]) (Fin.append cur[p] cur[0])
        (orderedProductChart JL JR) (orderedProductChart JR JL) := cross
    have paid := R.currentCodeMapBank_doubledOneSiteProbe rIso lIso lReal charged rightWire
    simpa only [J, d, rReal, negCurrent, zeroCurrent] using paid
  have grade : p.2 = 1 := by
    change (field.gadget.portCurrent 0).2 = 1
    rw [← field.gadget.unaryCurrent_right]
    exact neg_injective field.compensated
  let t := MaskedDoubleHadamardForm.referenceSourceEndScale C
  let s := (q : P.field.K)^2 / (Fintype.card D : P.field.K)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos C.anchor.val).ne'
  have hD : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have pay : emb s = t * t := by
    rw [MaskedDoubleHadamardForm.referenceSourceEndScale_sq]
    simp only [s, map_div₀, map_pow, map_natCast]
  have live : s ≠ 0 := (map_ne_zero emb).mp (by
    simp only [s, map_div₀, map_pow, map_natCast]
    exact div_ne_zero (pow_ne_zero _ hq) hD)
  have tReal : star t = t := MaskedDoubleHadamardForm.referenceSourceEndScale_star C
  have vi : Vᴴ * V = 1 := F.referenceSourceEndInclusion_isometry
  have split : t • V ∈ R.currentCodeMapBank ls (Fin.append rs rs) cur[0] d JL J :=
    Q.paid_scaledFineSourceEndInclusion F hadamard M p grade edge rightWire rightDual
  have cap := R.currentCodeMapBank_adjoint M edge left right conj keep split
  have endProject := R.currentCodeMapBank_series (by convert lIso) cap split
  have nativeProj : V * Vᴴ ∈ R.currentCodeMapBank (Fin.append rs rs) (Fin.append rs rs) d d J J := by
    apply R.currentCodeMapBank_of_paidScalar live
    simpa only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, tReal, ← pay]
      using endProject
  let η := ChannelProjection.entries (1 : Matrix S S ℂ)ᵀ
  let ε : S → ℂ := fun _ => 1
  have eLive : ε ≠ 0 := fun h => one_ne_zero (congrFun h C.anchor)
  have aLive : η ≠ 0 := by
    intro h
    have z := congrFun h (C.anchor,C.anchor)
    apply one_ne_zero (α := ℂ)
    simpa only [η, ChannelProjection.entries, Matrix.transpose_apply, Matrix.one_apply_eq, Pi.zero_apply] using z
  have unit : V *ᵥ ε = η := F.referenceSourceEndInclusion_unit
  have anchored : (V * Vᴴ) *ᵥ η = η := by
    rw [← unit, Matrix.mulVec_mulVec, Matrix.mul_assoc, vi, Matrix.mul_one]
  have herm : (V * Vᴴ).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have idem : IsIdempotentElem (V * Vᴴ) := by
    change (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ
    rw [Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ, vi, Matrix.one_mul]
  have lawW : CheckerboardBlockProjections W := (F.chargedFineCrossing_blocks w flat).matePassage
  have lawT : CheckerboardBlockProjections T := reverseEndPassage_blocks lawW
  have fixesη (a b : S) : passageBlock T a b *ᵥ η = if a = b then η else 0 := by
    change passageBlock (reverseEndPassage W) a b *ᵥ ChannelProjection.entries Iᵀ = _
    rw [reverseEndPassage_block_mulVec, reverseEndAction_one lawW]
    split <;> rfl
  have preserves := R.commutes_projection_of_finiteTwoSiteRays JL J lIso jIso _ T lawT.unitary.1 herm idem η ε
    aLive eLive anchored (probePassage_flip_point T η fixesη) (probePassage_flip_uniformUnit T lawT.rowSum)
    nativeProj (by simpa only [zeroCurrent] using fineWire) (by simpa only [zeroCurrent] using cable)
    M conj keep edge left right finite
  have stays (a b : S) (v : S → ℂ) : ∃ x : S → ℂ,
      passageBlock T a b *ᵥ (V *ᵥ v) = V *ᵥ x := by
    refine ⟨passageBlock (restrictProbePassage V T) a b *ᵥ v,?_⟩
    rw [Matrix.mulVec_mulVec, restrictProbePassage_block_slide_of_projection T V vi preserves,
      ← Matrix.mulVec_mulVec]
  obtain ⟨stays', same⟩ := F.referenceSourceEndInclusion_restrict W stays
  have lawW' : CheckerboardBlockProjections W' := lawW.transport_unitary F.referenceSourceBasisᴴ
    (by rw [Matrix.conjTranspose_conjTranspose, F.referenceSourceBasis_unitary.2])
    (by rw [Matrix.conjTranspose_conjTranspose, F.referenceSourceBasis_unitary.1])
  have Rlaw := lawT.restrictProbe V vi stays
  have front := R.currentCodeMapBank_series (by convert orderedProductChart_isometry JL J lIso jIso)
    (R.currentCodeMapBank_parallel fineWire split) cable
  have completed := R.currentCodeMapBank_series (by convert orderedProductChart_isometry J JL jIso lIso)
    front (R.currentCodeMapBank_parallel cap fineWire)
  have money : emb s • restrictProbePassage V T ∈ R.currentCodeMapBank
      (Fin.append ls ls) (Fin.append ls ls) (Fin.append cur[0] cur[0]) (Fin.append cur[0] cur[0])
        (orderedProductChart JL JL) (orderedProductChart JL JL) := by
    rw [restrictProbePassage_eq_compression, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simpa only [I, Matrix.conjTranspose_smul, Matrix.kronecker_smul, Matrix.smul_kronecker,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, tReal, ← pay, Matrix.mul_assoc] using completed
  obtain ⟨G,k,kLive,read⟩ := R.currentCodeMapBank_of_paidScalar live money
  let X : NativeProbeExchange R emb ls ls JL JL :=
    { exchange := restrictProbePassage V T
      iso := Rlaw.unitary.1
      coiso := Rlaw.unitary.2
      copyLeft := (matrixPassNatural_copyProduct_iff _).mpr Rlaw.rowProduct
      copyRight := by rw [same]; exact reverseEndCoarsePassage_copyRight W' lawW' stays'
      units := by rw [same]; exact reverseEndCoarsePassage_units W' lawW' stays'
      placement := G.castWordsAndCurrents rfl rfl (by funext i; fin_cases i <;> rfl)
        (by funext i; fin_cases i <;> rfl)
      scale := k
      scaleLive := kLive
      read := by rw [table_castWordsAndCurrents]; exact read }
  exact ⟨X,rfl,Rlaw,preserves⟩

end PlacedFineClassProjection
end SymPlGH.TwoSorted
