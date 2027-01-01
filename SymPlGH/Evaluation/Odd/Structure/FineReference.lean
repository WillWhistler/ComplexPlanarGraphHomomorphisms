module

public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Problem.Masked.MaskedJointFinePassage

/-!
# The old reference passes the fine family (Lemma 15.16)

Let `X = D_L` or `X = D_R`. Through the neutral algebra of the shore of `X`, the passages of `O_L` and
`O_R` restrict to `X`: for the opposite outer code the passage is the literal exchange, and for the own outer
code it is its neutral passage restricted; the cabled passage `t_X` is an actual unitary satisfying
`t_X(I_X ⊗ z_c) = z_c ⊗ I_X` (Lemma 15.16).

At the fine palette of a support pair (`SupportFinePalette`), for `X = D_R` (the fine classes of
the T-form chart): the cable `V` of the literal exchange of `O_L` with `D_R` and of the neutral
passage of `O_R` restricted to `D_R` is unitary, passes the joint copied point `p ⊗ q`, and is paid
in the palette on the ordered cut of the two codes and the fine strand
(`PlacedMaskedHadamardForm.paid_jointFinePassage` of the library, read at the fine palette).
For `X = D_L` (`SupportFinePalette.jointFinePassage_left`) the same holds on the transposed palette
with the two charts exchanged (the shore exchange of Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ}

set_option maxHeartbeats 2000000 in
/-- **(Lemma 15.16) for `X = D_R`** at the fine palette of a support pair, for the class charts of `H`
on `S` and of `Hᵀ` on `T`. -/
theorem SupportFinePalette.jointFinePassage {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    let fine := (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)
    let F := physicalPinChart (controlEmbedding q q) * fine
    let J := physicalPinChart (leftColourEmbedding q q) * CL.classInclusion
    let E := physicalPinChart (controlEmbedding q q) * CR.classInclusion
    let U := restrictProbePassage fine CR.neutralPassage
    let V := successiveCablePassage
      (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T)) U
    let p := Matrix.of (fun (i : Fin (Fintype.card (Fin q) / T.card)) (_ : Unit) =>
      if i = CL.referenceClass then (1 : ℂ) else 0)
    let p' := Matrix.of (fun (i : Fin (Fintype.card (Fin q) / S.card)) (_ : Unit) =>
      if i = CR.referenceClass then (1 : ℂ) else 0)
    let zero := (0 : Fin 1 → X.palette.PortCurrent)
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    MatrixPassNatural unitCarrierPassage V (columnTensor p p') ∧
    V ∈ X.palette.currentCodeMapBank
      (Fin.append (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) (fun _ : Fin 1 => true))
      (Fin.append (fun _ : Fin 1 => true) (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)))
      (Fin.append (Fin.append zero zero) zero) (Fin.append zero (Fin.append zero zero))
      (orderedProductChart (orderedProductChart J E) F) (orderedProductChart F (orderedProductChart J E)) := by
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
  let A : PlacedMaskedHadamardForm R Q.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose Q.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  obtain ⟨G'⟩ := nonempty_placedMaskedReturn (R := R.transpose) commonT periodicT maskL maskT T readMaskL
  obtain ⟨QR⟩ := G'.nonempty_fineClassProjection CL FL hadamard.transpose M.swapShores
    (fun a b => edge b a) right left
  exact A.paid_jointFinePassage B QR common periodic hadamard M edge left right placedMaskR readMaskR
    (finite _)

set_option maxHeartbeats 2000000 in
/-- **(Lemma 15.16) for `X = D_L`** at the fine palette of a support pair, read on the transposed palette
(the shore exchange of Section 15): the mirror of `SupportFinePalette.jointFinePassage`, with the roles
of the two charts exchanged. -/
theorem SupportFinePalette.jointFinePassage_left {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    let fine := (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)
    let F := physicalPinChart (controlEmbedding q q) * fine
    let J := physicalPinChart (leftColourEmbedding q q) * CR.classInclusion
    let E := physicalPinChart (controlEmbedding q q) * CL.classInclusion
    let U := restrictProbePassage fine CL.neutralPassage
    let V := successiveCablePassage
      (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S)) U
    let p := Matrix.of (fun (i : Fin (Fintype.card (Fin q) / S.card)) (_ : Unit) =>
      if i = CR.referenceClass then (1 : ℂ) else 0)
    let p' := Matrix.of (fun (i : Fin (Fintype.card (Fin q) / T.card)) (_ : Unit) =>
      if i = CL.referenceClass then (1 : ℂ) else 0)
    let zero := (0 : Fin 1 → X.palette.transpose.PortCurrent)
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    MatrixPassNatural unitCarrierPassage V (columnTensor p p') ∧
    V ∈ X.palette.transpose.currentCodeMapBank
      (Fin.append (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) (fun _ : Fin 1 => true))
      (Fin.append (fun _ : Fin 1 => true) (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)))
      (Fin.append (Fin.append zero zero) zero) (Fin.append zero (Fin.append zero zero))
      (orderedProductChart (orderedProductChart J E) F) (orderedProductChart F (orderedProductChart J E)) := by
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
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  exact B.paid_jointFinePassage A QL commonT periodicT hadamard.transpose M.swapShores
    (fun a b => edge b a) right left maskT readMaskL (finiteT _)

end SymPlGH.TwoSorted
