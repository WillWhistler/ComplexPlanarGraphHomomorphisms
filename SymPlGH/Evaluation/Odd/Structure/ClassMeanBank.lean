module

public import SymPlGH.Evaluation.Odd.Structure.FinePalette
public import SymPlGH.Problem.Masked.MaskedNeutralSelfPassage
public import SymPlGH.Problem.CurrentCodeMapBankShoreSwap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The class projections of the two outer codes are bank members (Corollary 15.10 and Theorem 15.11)

Corollary 15.10 (`J_L J_L^*` and `J_R J_R^*` are actual projections; the class projection `B_S = U P_S U^*` and
its mirror are actual through the masks of Lemma 15.8) and
Lemma 15.16 (a supported actual map is the restriction of an actual map to the ranges
of actual orthogonal projections at its two ends).

The class mean of each outer code is the table of a placed operator (`PlacedClassMean`), so the
identity of its class space is a member of the code-map bank at the class chart, at one port
(`PlacedClassMean.identity_mem_currentBank`). For the right code this holds at the right shore of the
palette; for the left code the mean is placed at the transposed palette, and the exchange of shores
(`ResiduePalette.currentCodeMapBank_of_transpose`) carries it to the left shore of the palette, the
chart read through the exchange of shore tags.

* `rightPinChart q`: the colour tuples of one right port.
* `SupportFinePalette.classMean_mem_bank`: both memberships at a fine palette.
* `OddSupportPair.classMean_mem_bank_of_cyclic`: both memberships at the local palette of a cyclic
  datum, through the transfer of placed operators of the fine palette.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ}

/-- The chart of one right port: the colour tuple `(inr b)` at `b`. -/
abbrev rightPinChart (q : ℕ) : Matrix (Fin 1 → Fin q ⊕ Fin q) (Fin q) ℂ :=
  physicalPinChart (MarkedRectangularOperator.singleHostNumbering (⟨Sum.inr, Sum.inr_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))

set_option maxHeartbeats 3000000 in
/-- **The class projections of the two outer codes are bank members** at a fine palette: the
identity of the right class space at the right port with the chart `rightPinChart * J_R`, and the
identity of the left class space at the left port with the chart `rightPinChart * J_L` read through
the exchange of shore tags. -/
theorem SupportFinePalette.classMean_mem_bank {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (CL : MaskedHadamardClassNumbering Hᵀ T) :
    (1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ) ∈
        X.palette.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
          (rightPinChart q * CR.classInclusion) (rightPinChart q * CR.classInclusion) ∧
      (1 : Matrix (Fin (Fintype.card (Fin q) / T.card)) (Fin (Fintype.card (Fin q) / T.card)) ℂ) ∈
        X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
          ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id)
          ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id) := by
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
  have hR := A₀.classMean.identity_mem_currentBank CR
  have hL := PlacedClassMean.identity_mem_currentBank (P := Q.transpose) (R := R.transpose)
    (CL : MaskedHadamardClassNumbering
      (Matrix.of fun a b => Q.transpose.field.complexEmbedding (Q.transpose.block a b)) T) B₀.classMean
  exact ⟨hR, ResiduePalette.currentCodeMapBank_of_transpose hL⟩

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

end SymPlGH.Evaluation.Odd
