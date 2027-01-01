module

public import SymPlGH.Evaluation.Odd.Structure.OuterCodeInputs
public import SymPlGH.Evaluation.Odd.Structure.OuterReaders

@[expose] public section

attribute [local simp] Function.swap

/-!
# The self-passages of both outer codes at a fine palette of a support pair

Theorem 15.11 (the self-passages with both point flips), Section 13 (finitely many codes with unitary self and
mixed passages, at `s = t`).

At a fine palette of a support pair (`SupportFinePalette`) the self-passage of each outer code at its class chart is
a bank member, with no further hypothesis:
* the placed neutral class rectangle of each numbering is supplied by the placed masked Hadamard form of the
  support pair (`PlacedMaskedHadamardForm.nonempty_placedNeutralClassRectangle`);
* the identity of each class chart is a member by Corollary 15.10 (`SupportFinePalette.classMean_mem_bank`);
* the right self-passage is `currentCodeMapBank_rightClassSelfPassage`; the left one is the right statement at the
  transposed palette, read back through the exchange of shores (`currentCodeMapBank_of_transpose`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open scoped Classical Matrix

variable {q : ℕ}

set_option maxHeartbeats 3000000 in
/-- **(for Lemma 15.17), the self-passages at `s = t` for both outer codes**: at a fine palette of a support
pair, the self-passage of
the right outer code at the ordered product of its class charts, and that of the left outer code read through the
exchange of shores, are bank members. -/
theorem SupportFinePalette.outerClassSelfPassages {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    restrictBetweenCurrentCharts CR.classInclusion CR.classInclusion CR.neutralPassage ∈
        X.palette.currentCodeMapBank
          (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
          (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
          (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0) (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0)
          (orderedProductChart (rightPinChart q * CR.classInclusion) (rightPinChart q * CR.classInclusion))
          (orderedProductChart (rightPinChart q * CR.classInclusion) (rightPinChart q * CR.classInclusion)) ∧
      restrictBetweenCurrentCharts CL.classInclusion CL.classInclusion CL.neutralPassage ∈
        X.palette.currentCodeMapBank
          (Bool.not ∘ Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
          (Bool.not ∘ Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
          (Prod.swap ∘ Fin.append (0 : Fin 1 → X.palette.transpose.PortCurrent) 0)
          (Prod.swap ∘ Fin.append (0 : Fin 1 → X.palette.transpose.PortCurrent) 0)
          ((orderedProductChart (rightPinChart q * CL.classInclusion) (rightPinChart q * CL.classInclusion)).submatrix
            (fun x => Sum.swap ∘ x) id)
          ((orderedProductChart (rightPinChart q * CL.classInclusion) (rightPinChart q * CL.classInclusion)).submatrix
            (fun x => Sum.swap ∘ x) id) := by
  obtain ⟨wireR, wireL⟩ := X.classMean_mem_bank CR CL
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
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  refine ⟨currentCodeMapBank_rightClassSelfPassage R CR GA wireR, ?_⟩
  have back : ∀ {n : ℕ} (z : Fin n → Fin q ⊕ Fin q), Sum.swap ∘ (Sum.swap ∘ z) = z := fun z => by
    funext j; simp
  have wireT := ResiduePalette.currentCodeMapBank_swapShores wireL
  have wireT' := R.transpose.currentCodeMapBank_recastCuts (u' := fun _ : Fin 1 => true)
    (v' := fun _ : Fin 1 => true) (p' := 0) (q' := 0)
    (A' := rightPinChart q * CL.classInclusion) (B' := rightPinChart q * CL.classInclusion) wireT rfl rfl
    (by funext j; rfl) (by funext j; rfl) (by funext j; rfl) (by funext j; rfl)
    (Equiv.refl _) (Equiv.refl _)
    (by ext z d; simp [Matrix.submatrix_apply, back]) (by ext z d; simp [Matrix.submatrix_apply, back])
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at wireT'
  exact ResiduePalette.currentCodeMapBank_of_transpose
    (currentCodeMapBank_rightClassSelfPassage R.transpose CL GB wireT')

end SymPlGH.TwoSorted
