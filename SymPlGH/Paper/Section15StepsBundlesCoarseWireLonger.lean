module

public import SymPlGH.Paper.Section15StepsBundlesCoarseWire
public import SymPlGH.Paper.Section15StepsBundlesLongerLists

/-!
# Section 15.11, group D10: the range of the lift is kept by the passages of the coarse codes (Lemma 15.57)

The projection `Π` of the lift commutes with the passage of a further list of one number through `X ⊗ H ⊗ M`
(Lemma 15.56, `longer_besidePass_comm`); read through the relabelling `F.Tup ![b] ≃ F.X b`, it commutes with the passage
of the code `b` (`hostPi_beside3_comm`), the hypothesis `hPi` of `bundleCarrier`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.StepsClassChannelAt
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem kron_one_mul_relabel {W C C' : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype C']
    [DecidableEq C'] (A : Matrix W W ℂ) (Q : Matrix (W × C) (C × W) ℂ) (e : C' ≃ C) :
    (A ⊗ₖ (1 : Matrix C' C' ℂ)) * Q.submatrix (Prod.map id e) (Prod.map e id) =
      ((A ⊗ₖ (1 : Matrix C C ℂ)) * Q).submatrix (Prod.map id e) (Prod.map e id) := by
  ext ⟨w, c⟩ ⟨c', w'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Prod.map_apply, id]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single (e c) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem mul_one_kron_relabel {W C C' : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype C']
    [DecidableEq C'] (A : Matrix W W ℂ) (Q : Matrix (W × C) (C × W) ℂ) (e : C' ≃ C) :
    Q.submatrix (Prod.map id e) (Prod.map e id) * ((1 : Matrix C' C' ℂ) ⊗ₖ A) =
      (Q * ((1 : Matrix C C ℂ) ⊗ₖ A)).submatrix (Prod.map id e) (Prod.map e id) := by
  ext ⟨w, c⟩ ⟨c', w'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Prod.map_apply, id]
  rw [Finset.sum_eq_single c' (fun b _ hb => Finset.sum_eq_zero fun y _ => by simp [hb]) (by simp),
    Finset.sum_eq_single (e c') (fun b _ hb => Finset.sum_eq_zero fun y _ => by simp [hb]) (by simp)]
  simp

theorem submatrix_relabel_inj {W C C' : Type} (Q Q' : Matrix (W × C) (C × W) ℂ) (e : C' ≃ C)
    (h : Q.submatrix (Prod.map id e) (Prod.map e id) = Q'.submatrix (Prod.map id e) (Prod.map e id)) : Q = Q' := by
  ext ⟨w, c⟩ ⟨c', w'⟩
  have := congrFun (congrFun h (w, e.symm c)) (e.symm c', w')
  simpa using this

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {n : ℕ} (s : Fin (n + 2) → Bool) {pc : (shoreFamily M).Tup s → ℂ} (c : ℝ)

/-- **`Π` commutes with the passage of the code `b` through `X ⊗ H ⊗ M`** (from Lemma 15.56 with one further number of
the kind `b`). -/
theorem hostPi_beside3_comm (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (b : Bool) :
    (hostPiFull pc c (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).X b) ((shoreFamily M).X b) ℂ)) *
        beside3 ((legHCarrier M s).pass b)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d X.word).pass b) X.incl) ((legMCarrier M s).pass b)) =
      beside3 ((legHCarrier M s).pass b)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d X.word).pass b) X.incl) ((legMCarrier M s).pass b)) *
        ((1 : Matrix ((shoreFamily M).X b) ((shoreFamily M).X b) ℂ) ⊗ₖ hostPiFull pc c (X.pass [])) := by
  have h := longer_besidePass_comm M xfer roots conj keep positive d s ![b] c hpc X
    (GradeZeroRange.keepsAll xfer conj keep _)
  have e := besidePass_one M d s X.incl b (L := X.word)
  rw [show legHPass M s ![b] = successiveCarrierPassage (listRhoPass (shoreFamily M) s
      (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) ![b]))
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) ![b]) from rfl,
    show longerPassN M xfer roots conj keep positive d s ![b] hpc X = successiveCarrierPassage
      (objRhoOf M d X.word X.incl ![b])ᴴ (longPhi (shoreFamily M) s ![b] ((shoreKindCharts M).strCarrier [true]))
      from rfl, e, kron_one_mul_relabel, mul_one_kron_relabel] at h
  exact submatrix_relabel_inj _ _ _ h

end SymPlGH.Paper.Section15Steps
