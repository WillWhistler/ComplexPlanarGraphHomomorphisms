module

public import SymPlGH.Paper.Section15BundlesLabelsActMul

/-!
# Pair actions and reads with different sets of coordinates

In a product of pair actions, the crossing is compressed only on the
first input. The second input can therefore use independent coordinates.
The same holds for passing a read of the first object through such an action.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- Coordinate expansion of the uncompressed product of two pair actions.
Only the first inclusion has to be preserved by the crossing. -/
theorem chartHat_mixed (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (b : Bool)
    {ι : Matrix (stringWire d (pairWord b)) Xo ℂ}
    {Yo : Type} (ι' : Matrix (stringWire d (pairWord b)) Yo ℂ)
    (hx :
      ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ (ι * ιᴴ)) *
          stringCross d (pairWord b) (loopWord b) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) =
        stringCross d (pairWord b) (loopWord b) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)))
    (k : Xo) (x' : Yo) :
    ∑ t, (pairsMul d b * (ι ⊗ₖ ι')) t (k, x') •
        ((loopHat d b (pairSplit d b t).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b t).2) =
      ∑ x, ∑ z, ∑ w', (ι' z x' * (((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ιᴴ) *
          stringCross d (pairWord b) (loopWord b) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)))
          (w', x) (k, (pairSplit d b z).1)) •
        (pairHatAct d b ι x * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2)) := by
  set M := ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ιᴴ) *
    stringCross d (pairWord b) (loopWord b) *
    (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) with hM
  set N := stringCross d (pairWord b) (loopWord b) *
    (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) with hN
  set A : stringWire d (pairWord b) → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
    fun t => (loopHat d b (pairSplit d b t).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b t).2 with hA
  have cross (w' : stringWire d (loopWord b)) (t : stringWire d (pairWord b))
      (c : Xo × stringWire d (loopWord b)) :
      ∑ x, ι t x * M (w', x) c = N (w', t) c := by
    have he : ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ι) * M = N := by
      rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      exact hx
    rw [← he, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  symm
  calc ∑ x, ∑ z, ∑ w', (ι' z x' * M (w', x) (k, (pairSplit d b z).1)) •
          (pairHatAct d b ι x * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2))
      = ∑ x, ∑ z, ∑ w', ∑ t, (ι' z x' * M (w', x) (k, (pairSplit d b z).1) * ι t x) •
          (A t * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2)) := by
        simp only [pairHatAct_eq_coord_sum, Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul, hA]
    _ = ∑ z, ∑ w', ∑ t, (ι' z x' * N (w', t) (k, (pairSplit d b z).1)) •
          (A t * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2)) := by
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_smul, ← cross w' t, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ z, ∑ w', ∑ t, ∑ y, (ι' z x' * N (w', t) (k, (pairSplit d b z).1) *
          (loopMul d b (pairSplit d b y).1 (w', (pairSplit d b t).1) *
            loopMul d b (pairSplit d b y).2 ((pairSplit d b t).2, (pairSplit d b z).2))) • A y := by
        simp only [hA, hat_kron_mul d F G, Finset.smul_sum, smul_smul]
    _ = ∑ y, (∑ z, ∑ w', ∑ t, ι' z x' * N (w', t) (k, (pairSplit d b z).1) *
          (loopMul d b (pairSplit d b y).1 (w', (pairSplit d b t).1) *
            loopMul d b (pairSplit d b y).2 ((pairSplit d b t).2, (pairSplit d b z).2))) • A y := by
        simp only [Finset.sum_smul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        conv_rhs => rw [Finset.sum_comm]
    _ = ∑ y, (pairsMul d b * (ι ⊗ₖ ι')) y (k, x') • A y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [hN, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pairsMul_apply,
          Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        ring

end Hat

section Reads

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- A read of the first lift passes the action of any column of the second
inclusion. The action and its coordinate expansion use just that column. -/
theorem chartRead_mixed (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    (Y : Lifted X) {c : ℝ} (H : HostHyps pc c (X.pass [])) (b : Bool)
    {Yo : Type} [Fintype Yo] (ι' : Matrix (stringWire d (pairWord b)) Yo ℂ)
    (h : Y.Λ.L) (x : X.Xo) (x' : Yo) :
    (liftDualRead Y h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * pairHatAct d b ι' x' =
      ∑ k, ∑ z, ∑ w', (ι' z x' * passageBlock (X.loopCross b) x k w' (pairSplit d b z).1) •
        (((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2) *
          (liftDualRead Y h k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  exact liftDualRead_pairHatAct M xfer roots conj keep positive d lxfer hpc X Y H b
    (Matrix.of fun z _ => ι' z x') h x x

end Reads

end SymPlGH.Paper.Section15Steps
