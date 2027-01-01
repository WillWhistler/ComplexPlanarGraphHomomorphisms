module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGramAlg
public import SymPlGH.Paper.Section15StepsStringPassagesProofGlue

/-!
# Section 15.11, Lemma 15.38 (7f): the cuts of the glued string are commuting projections

At the place `p = γ_𝔯(e_x)` the right action `r(p)` on `𝒩 ⊗ Z` is `∑_c R_{γ_𝔯(e_c)} ⊗ B_{x c}`
(`slotForm`), and two such sums multiply entry by entry in `c`. The entries of the cut after a prefix
commute with the entries of the cut after the whole string, since the entries of one column of a magic
array are orthogonal projections. Hence on `𝒩 ⊗ S 𝒥 S'` the cut `R = l(p) r(p)` of the string and the
cuts `F`, `G` at the two junctions are commuting Hermitian projections, and so is the cut `P` of the
source of `Θ_{S,S'}`.

* `slotForm`, `slotForm_mul`, `adjRight_slotForm`: the sums `∑_c R_{γ_𝔯(e_c)} ⊗ M_c` and their products.
* `adjRight_placeOne_herm`, `adjRight_placeOne_idem`, `returnProj_placeOne_herm`: at a point with the point
  flips.
* `glueF`, `glueG`, `glueR`, `glueSourceCut`: the cuts in the coordinates of `Θ_{S,S'}`;
  `glueF_herm`, …, `glueF_glueG`: their laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section SlotForm

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (r : Fin N) (x0 : F.X (sort r))
  {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- The sum `∑_c R_{γ_𝔯(e_c)} ⊗ M_c` on `𝒩 ⊗ Z`. -/
def slotForm (Mc : F.X (sort r) → Matrix Z Z ℂ) : Matrix (F.Tup sort × Z) (F.Tup sort × Z) ℂ :=
  ∑ c, rightMulM (F.frameMul sort) (slotPoint F sort r c) ⊗ₖ Mc c

theorem rightMulM_slotPoint_mul (c c' : F.X (sort r)) :
    rightMulM (F.frameMul sort) (slotPoint F sort r c) * rightMulM (F.frameMul sort) (slotPoint F sort r c') =
      if c' = c then rightMulM (F.frameMul sort) (slotPoint F sort r c) else 0 := by
  have e := (listRight_mul F sort (slotPoint F sort r c') (slotPoint F sort r c)).symm
  rw [listGamma_mul F sort r c' c] at e
  change listRight F sort (slotPoint F sort r c) * listRight F sort (slotPoint F sort r c') = _
  rw [e]
  split_ifs with h
  · subst h; rfl
  · ext; simp [listRight, rightMulM]

/-- **Two sums multiply entry by entry.** -/
theorem slotForm_mul (Mc Nc : F.X (sort r) → Matrix Z Z ℂ) :
    slotForm sort r Mc * slotForm sort r Nc = slotForm sort r fun c => Mc c * Nc c := by
  simp only [slotForm, Matrix.sum_mul, Matrix.mul_sum]
  have hterm : ∀ c c' : F.X (sort r),
      (rightMulM (F.frameMul sort) (slotPoint F sort r c) ⊗ₖ Mc c) *
          (rightMulM (F.frameMul sort) (slotPoint F sort r c') ⊗ₖ Nc c') =
        if c' = c then rightMulM (F.frameMul sort) (slotPoint F sort r c) ⊗ₖ (Mc c * Nc c) else 0 := by
    intro c c'
    rw [← mul_kronecker_mul, rightMulM_slotPoint_mul]
    split_ifs with h
    · subst h; rfl
    · rw [zero_kronecker]
  simp only [hterm, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem slotForm_comm {Mc Nc : F.X (sort r) → Matrix Z Z ℂ} (h : ∀ c, Mc c * Nc c = Nc c * Mc c) :
    slotForm sort r Mc * slotForm sort r Nc = slotForm sort r Nc * slotForm sort r Mc := by
  rw [slotForm_mul, slotForm_mul]
  congr 1
  funext c
  exact h c

theorem slotForm_idem {Mc : F.X (sort r) → Matrix Z Z ℂ} (h : ∀ c, Mc c * Mc c = Mc c) :
    slotForm sort r Mc * slotForm sort r Mc = slotForm sort r Mc := by
  rw [slotForm_mul]
  congr 1
  funext c
  exact h c

theorem listLeft_kron_slotForm (η : F.Tup sort → ℂ) (Mc : F.X (sort r) → Matrix Z Z ℂ) :
    (listLeft F sort η ⊗ₖ (1 : Matrix Z Z ℂ)) * slotForm sort r Mc =
      slotForm sort r Mc * (listLeft F sort η ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  simp only [slotForm, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  exact listLeft_listRight_comm F sort η _

/-- **The right action at the place as a sum over the entries of the passage.** -/
theorem adjRight_slotForm (P : F.Carrier Z) :
    adjRight F sort P (placeOne F sort r x0) = slotForm sort r fun c => passageBlock (P.pass (sort r)) x0 c := by
  rw [adjRight, FrameChain.rightActM_slotPoint F sort P r x0, slotForm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [((P.magic (sort r)).hermitian x0 c).eq]

theorem slotForm_apply (Mc : F.X (sort r) → Matrix Z Z ℂ) (t t' : F.Tup sort) (z z' : Z) :
    slotForm sort r Mc (t, z) (t', z') =
      ∑ c, rightMulM (F.frameMul sort) (slotPoint F sort r c) t t' * Mc c z z' := by
  simp [slotForm, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- **The entry of the cut after a prefix commutes with the entries of a column of the passage through
the longer string.** -/
theorem block_kron_one_comm (P : F.Carrier Z) (Q : F.Carrier W) (s : Bool) (a h c : F.X s) :
    (passageBlock (P.pass s) a c ⊗ₖ (1 : Matrix W W ℂ)) * passageBlock ((P.tensor Q).pass s) h c =
      passageBlock ((P.tensor Q).pass s) h c * (passageBlock (P.pass s) a c ⊗ₖ (1 : Matrix W W ℂ)) := by
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    (P.magic s).columnProduct c a g, (P.magic s).columnProduct c g a]
  by_cases hag : a = g
  · subst hag; rfl
  · rw [if_neg hag, if_neg (Ne.symm hag)]

theorem block_idem (P : F.Carrier Z) (s : Bool) (a c : F.X s) :
    passageBlock (P.pass s) a c * passageBlock (P.pass s) a c = passageBlock (P.pass s) a c :=
  (P.magic s).idempotent a c

/-- **At a point with the point flips the right action is Hermitian.** -/
theorem adjRight_placeOne_herm (P : F.Carrier Z) (flips : F.PointFlips (sort r) x0) :
    (adjRight F sort P (placeOne F sort r x0))ᴴ = adjRight F sort P (placeOne F sort r x0) := by
  have hL : (listRight F sort (placeOne F sort r x0))ᴴ = listRight F sort (placeOne F sort r x0) := by
    rw [← placeOne_central F sort r x0 flips, placeOne_listLeft F sort r x0 flips, Matrix.diagonal_conjTranspose]
    congr 1
    funext z
    simp only [Pi.star_apply]
    split_ifs <;> simp
  rw [adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, hL, Matrix.mul_assoc]

theorem adjRight_placeOne_idem (P : F.Carrier Z) :
    adjRight F sort P (placeOne F sort r x0) * adjRight F sort P (placeOne F sort r x0) =
      adjRight F sort P (placeOne F sort r x0) := by
  rw [adjRight_slotForm, slotForm_idem]
  intro c
  exact block_idem P (sort r) x0 c

theorem listLeft_placeOne_herm (flips : F.PointFlips (sort r) x0) :
    (listLeft F sort (placeOne F sort r x0))ᴴ = listLeft F sort (placeOne F sort r x0) := by
  rw [placeOne_listLeft F sort r x0 flips, Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem returnProj_placeOne_herm (P : F.Carrier Z) (flips : F.PointFlips (sort r) x0) :
    (returnProj F sort P (placeOne F sort r x0))ᴴ = returnProj F sort P (placeOne F sort r x0) := by
  rw [returnProj, conjTranspose_mul, adjRight_placeOne_herm sort r x0 P flips, adjLeft, conjTranspose_kronecker,
    conjTranspose_one, listLeft_placeOne_herm sort r x0 flips]
  exact (adjLeft_adjRight_comm F sort P _ _).symm

end SlotForm

section Cuts

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (r : Fin N) (x0 : F.X (sort r))
  {Z W V : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  (P : F.Carrier Z) (Q : F.Carrier W) (Q' : F.Carrier V)

theorem slot_cutF_idem :
    slotForm sort r (fun c => (passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) *
        slotForm sort r (fun c => (passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) =
      slotForm sort r (fun c => (passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) := by
  refine slotForm_idem sort r fun c => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, block_idem, Matrix.one_mul, Matrix.one_mul]

theorem slot_cutG_idem :
    slotForm sort r (fun c => passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix V V ℂ)) *
        slotForm sort r (fun c => passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix V V ℂ)) =
      slotForm sort r (fun c => passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix V V ℂ)) := by
  refine slotForm_idem sort r fun c => ?_
  rw [← mul_kronecker_mul, block_idem, Matrix.one_mul]

theorem slot_cutF_cutG :
    slotForm sort r (fun c => (passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) *
        slotForm sort r (fun c => passageBlock ((P.tensor Q).pass (sort r)) x0 c ⊗ₖ (1 : Matrix V V ℂ)) =
      slotForm sort r (fun c => passageBlock ((P.tensor Q).pass (sort r)) x0 c ⊗ₖ (1 : Matrix V V ℂ)) *
        slotForm sort r (fun c => (passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) := by
  refine slotForm_comm sort r fun c => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, block_kron_one_comm]

theorem slot_cutR_cutG :
    slotForm sort r (fun c => passageBlock (((P.tensor Q).tensor Q').pass (sort r)) x0 c) *
        slotForm sort r (fun c => passageBlock ((P.tensor Q).pass (sort r)) x0 c ⊗ₖ (1 : Matrix V V ℂ)) =
      slotForm sort r (fun c => passageBlock ((P.tensor Q).pass (sort r)) x0 c ⊗ₖ (1 : Matrix V V ℂ)) *
        slotForm sort r (fun c => passageBlock (((P.tensor Q).tensor Q').pass (sort r)) x0 c) :=
  slotForm_comm sort r fun c => (block_kron_one_comm (P.tensor Q) Q' (sort r) x0 x0 c).symm

theorem slot_cutR_cutF :
    slotForm sort r (fun c => passageBlock (((P.tensor Q).tensor Q').pass (sort r)) x0 c) *
        slotForm sort r (fun c => (passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) =
      slotForm sort r (fun c => (passageBlock (P.pass (sort r)) x0 c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) *
        slotForm sort r (fun c => passageBlock (((P.tensor Q).tensor Q').pass (sort r)) x0 c) := by
  refine slotForm_comm sort r fun c => ?_
  rw [Carrier.tensor_pass ((P.tensor Q)), passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  exact (block_kron_one_comm P Q (sort r) x0 h c).symm

theorem listLeft_slot_comm (η : F.Tup sort → ℂ) (Mc Nc : F.X (sort r) → Matrix Z Z ℂ)
    (h : slotForm sort r Mc * slotForm sort r Nc = slotForm sort r Nc * slotForm sort r Mc) :
    (listLeft F sort η ⊗ₖ (1 : Matrix Z Z ℂ)) * slotForm sort r Mc * slotForm sort r Nc =
      slotForm sort r Nc * ((listLeft F sort η ⊗ₖ (1 : Matrix Z Z ℂ)) * slotForm sort r Mc) := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, listLeft_kron_slotForm, Matrix.mul_assoc]

end Cuts

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

set_option quotPrecheck false
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "NN" => (outerCodeFamily _ _ M.hL M.hR).Tup (listR k)
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass
local notation "PX" => (shoreKindCharts M).strCarrier (S₀ ++ [b])
local notation "PXJ" => ((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)
local notation "PXJY" => (((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)).tensor
  ((shoreKindCharts M).strCarrier (b' :: S₁))

theorem glueF_slotForm :
    glueF M k r S₀ b b' S₁ = slotForm (listR k) r fun c =>
      (passageBlock ((PX).pass true) charts.right.referenceClass c ⊗ₖ (1 : Matrix JJ JJ ℂ)) ⊗ₖ
        (1 : Matrix YY YY ℂ) := by
  ext ⟨t, ⟨x, j⟩, y⟩ ⟨t', ⟨x', j'⟩, y'⟩
  rw [slotForm_apply, glueF, Matrix.of_apply]
  erw [adjRight_slotForm]
  rw [slotForm_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem glueG_slotForm :
    glueG M k r S₀ b b' S₁ = slotForm (listR k) r fun c =>
      passageBlock ((PXJ).pass true) charts.right.referenceClass c ⊗ₖ (1 : Matrix YY YY ℂ) := by
  ext ⟨t, xj, y⟩ ⟨t', xj', y'⟩
  rw [slotForm_apply, glueG, Matrix.of_apply]
  erw [adjRight_slotForm]
  rw [slotForm_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem glueR_eq :
    glueR M k r S₀ b b' S₁ = (listLeft (OF) (listR k) pR ⊗ₖ (1 : Matrix ((XX × JJ) × YY) ((XX × JJ) × YY) ℂ)) *
      slotForm (listR k) r fun c => passageBlock ((PXJY).pass true) charts.right.referenceClass c := by
  rw [glueR, returnProj]
  erw [adjRight_slotForm]

theorem glueF_herm : (glueF M k r S₀ b b' S₁)ᴴ = glueF M k r S₀ b b' S₁ := by
  have h := adjRight_placeOne_herm (listR k) r charts.right.referenceClass PX M.flipsR
  ext z w
  have e := congrFun (congrFun h (z.1, z.2.1.1)) (w.1, w.2.1.1)
  rw [Matrix.conjTranspose_apply] at e
  simp only [glueF, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', ← e]
  by_cases h1 : z.2.1.2 = w.2.1.2 <;> by_cases h2 : z.2.2 = w.2.2 <;>
    simp [h1, h2, eq_comm]

theorem glueG_herm : (glueG M k r S₀ b b' S₁)ᴴ = glueG M k r S₀ b b' S₁ := by
  have h := adjRight_placeOne_herm (listR k) r charts.right.referenceClass PXJ M.flipsR
  ext z w
  have e := congrFun (congrFun h (z.1, z.2.1)) (w.1, w.2.1)
  rw [Matrix.conjTranspose_apply] at e
  simp only [glueG, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', ← e]
  by_cases h2 : z.2.2 = w.2.2 <;> simp [h2, eq_comm]

theorem glueR_herm : (glueR M k r S₀ b b' S₁)ᴴ = glueR M k r S₀ b b' S₁ := by
  unfold glueR
  exact returnProj_placeOne_herm (F := OF) (listR k) r charts.right.referenceClass _ M.flipsR

theorem returning_placeOne_herm (T : List Bool) :
    (returning (shoreKindCharts M) (listR k) pR T)ᴴ = returning (shoreKindCharts M) (listR k) pR T := by
  unfold returning
  exact returnProj_placeOne_herm (F := OF) (listR k) r charts.right.referenceClass _ M.flipsR

theorem transferProj_herm : (transferProj M k r)ᴴ = transferProj M k r := by
  unfold transferProj
  exact returnProj_placeOne_herm (F := OF) (listR k) r charts.right.referenceClass _ M.flipsR

theorem glueSourceCut_herm : (glueSourceCut M k r S₀ b b' S₁)ᴴ = glueSourceCut M k r S₀ b b' S₁ := by
  rw [glueSourceCut, conjTranspose_kronecker, conjTranspose_kronecker, returning_placeOne_herm, returning_placeOne_herm,
    transferProj_herm]

theorem glueF_idem : glueF M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁ = glueF M k r S₀ b b' S₁ := by
  rw [glueF_slotForm]
  exact slot_cutF_idem (F := OF) (listR k) r charts.right.referenceClass PX

theorem glueG_idem : glueG M k r S₀ b b' S₁ * glueG M k r S₀ b b' S₁ = glueG M k r S₀ b b' S₁ := by
  rw [glueG_slotForm]
  exact slot_cutG_idem (F := OF) (listR k) r charts.right.referenceClass PXJ

theorem glueF_glueG : glueF M k r S₀ b b' S₁ * glueG M k r S₀ b b' S₁ =
    glueG M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁ := by
  rw [glueF_slotForm, glueG_slotForm]
  exact slot_cutF_cutG (F := OF) (listR k) r charts.right.referenceClass PX (M.AL.tensor M.AL)

theorem glueR_glueF : glueR M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁ =
    glueF M k r S₀ b b' S₁ * glueR M k r S₀ b b' S₁ := by
  rw [glueR_eq, glueF_slotForm]
  exact listLeft_slot_comm (F := OF) (listR k) r pR _ _
    (slot_cutR_cutF (F := OF) (listR k) r charts.right.referenceClass PX (M.AL.tensor M.AL)
      ((shoreKindCharts M).strCarrier (b' :: S₁)))

theorem glueR_glueG : glueR M k r S₀ b b' S₁ * glueG M k r S₀ b b' S₁ =
    glueG M k r S₀ b b' S₁ * glueR M k r S₀ b b' S₁ := by
  rw [glueR_eq, glueG_slotForm]
  exact listLeft_slot_comm (F := OF) (listR k) r pR _ _
    (slot_cutR_cutG (F := OF) (listR k) r charts.right.referenceClass PX (M.AL.tensor M.AL)
      ((shoreKindCharts M).strCarrier (b' :: S₁)))

end Corner

end SymPlGH.Paper.Section15Steps
