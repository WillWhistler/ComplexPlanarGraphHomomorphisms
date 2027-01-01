module

public import SymPlGH.Paper.Section15StepsListFullAlgebra
public import SymPlGH.Paper.Section15StepsLiftsShores
public import SymPlGH.Paper.Section15StepsLifts
public import SymPlGH.Paper.Section15DualLegPlaces
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedMergeNatural
public import SymPlGH.Evaluation.Odd.Fine.OpenedPositionProduct

/-!
# Lemma 15.40, first part: every place of a list is full

With a list adjoined, the list algebra `𝒩 = F.Tup sort` acts on `𝒩 ⊗ Y` for a carrier `Y` of the
code family, from the left by `l` (`adjLeft`) and from the right by `r` (`adjRight`, through the
passage of the list wire through `Y`). For a place `c = (𝔩, 𝔯)` with labels `a`, `b`, the place
projection `p_c = γ_𝔩(e_a) γ_𝔯(e_b)` passes `Y` by the products of the blocks of the passages of
the two codes at `a` and at `b`; so the trace of `l(p_c) r(k)` is the trace of such a product times
`Tr R_k = τ(k)`, and that of `r(p_c) l(k)` is the trace of a product of two blocks out of `a` and `b`
times `τ(k)`.

* `framePassage_slotPoint_col`: the passage of a point at a number through `Y`, in columns.
* `trace_place_left`: `Tr(l(p_c) r(k)) = a τ(k)` when every product of a block of the code of `𝔩`
  into `a` with a block of the code of `𝔯` into `b` has the trace `a`.
* `trace_place_right`: `Tr(r(p_c) l(k)) = a τ(k)` when every product of a block of the code of `𝔩`
  out of `a` with a block of the code of `𝔯` out of `b` has the trace `a`.
* `placesFull_shore`: **Lemma 15.40, first part**, at the wires of Part D at the matrices of the
  shores: at a place of the distinguished classes `rsup` and `csup`, on `𝒩 ⊗ V` and on `𝒩 ⊗ Vᵛ`,
  `Tr(l(p_c) r(k)) = m τ(k)` and `Tr(r(p_c) l(k)) = m τ(k)` for every `k`, with
  `m = |S| |T| / q = n / (n_L n_R)` (`placesFull_statement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

section Abstract

variable (F : CodeFamily Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (W : F.Carrier Y)

/-- **A point at a number passes the carrier by the blocks of the code of the number**, in
columns: `P (γ_k(e_a) ⊗ e) = ∑_{a'} B_{a' a} e ⊗ γ_k(e_{a'})`. -/
theorem framePassage_slotPoint_col {N : ℕ} (sort : Fin N → Bool) (k : Fin N) (a : F.X (sort k))
    (e : Matrix Y Unit ℂ) :
    F.framePassage W sort * (listCol F (slotPoint F sort k a) ⊗ₖ e) =
      ∑ a', (passageBlock (W.pass (sort k)) a' a * e) ⊗ₖ listCol F (slotPoint F sort k a') := by
  ext ⟨y₁, v⟩ ⟨⟨⟩, ⟨⟩⟩
  have h : ∀ y₃, ∑ t, F.framePassage W sort (y₁, v) (t, y₃) * slotPoint F sort k a t =
      ∑ a', passageBlock (W.pass (sort k)) a' a y₁ y₃ * slotPoint F sort k a' v := by
    intro y₃
    have e := congrFun (FrameChain.framePassage_elem_slotPoint F W sort y₁ y₃ k a) v
    simp only [Matrix.mulVec, dotProduct, strandBlock, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at e
    exact e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    listCol, Matrix.of_apply]
  calc ∑ t, ∑ y₃, F.framePassage W sort (y₁, v) (t, y₃) * (slotPoint F sort k a t * e y₃ ())
      = ∑ y₃, (∑ t, F.framePassage W sort (y₁, v) (t, y₃) * slotPoint F sort k a t) * e y₃ () := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₃ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [h, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun _ _ => ?_
        ring

/-- The column of a product of the list algebra is the left action of the first column on the
second. -/
theorem listCol_frameProd {N : ℕ} (sort : Fin N → Bool) (x y : F.Tup sort → ℂ) :
    listCol F (F.frameProd sort x y) = frobeniusLeftAction (F.frameMul sort) (listCol F x) * listCol F y := by
  ext z ⟨⟩
  simp only [listCol, Matrix.of_apply, Matrix.mul_apply, frobeniusLeftAction_apply, CodeFamily.frameProd,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- The columns of the points at one number add up to the unit. -/
theorem sum_listCol_slotPoint {n : ℕ} (sort : Fin (n + 2) → Bool) (k : Fin (n + 2)) :
    ∑ a, listCol F (slotPoint F sort k a) = listUnitCol F sort := by
  ext z ⟨⟩
  have e := congrFun (sum_listGamma F sort k) z
  simp only [Finset.sum_apply] at e
  simp only [Matrix.sum_apply, listCol, Matrix.of_apply, listUnitCol]
  exact e

/-- **Every place is full, the first identity**: if every product of a block of the code of `𝔩`
into `a` with a block of the code of `𝔯` into `b` has the trace `c`, then
`Tr(l(p_c) r(k)) = c τ(k)` on `𝒩 ⊗ Y`. -/
theorem trace_place_left {n : ℕ} (sort : Fin (n + 2) → Bool) (l r : Fin (n + 2)) (a : F.X (sort l))
    (b : F.X (sort r)) (c : ℂ)
    (hB : ∀ b₁ b₂, (passageBlock (W.pass (sort l)) b₁ a * passageBlock (W.pass (sort r)) b₂ b).trace = c)
    (k : F.Tup sort → ℂ) :
    (adjLeft (Y := Y) F sort (place F sort l r a b) * adjRight F sort W k).trace =
      c * (listLeft F sort k).trace := by
  have hu := CodeFamily.cablePass_unitary (fun i => W.pass (sort i)) (fun i => W.magic (sort i))
  have passMul := FrameChain.framePassage_productLaw F sort W
  have hz := pass_point_mul (m := F.frameMul sort) passMul
    (framePassage_slotPoint_col F W sort l a) (framePassage_slotPoint_col F W sort r b)
  rw [← listCol_frameProd] at hz
  have laws := list_specialDaggerFrobenius F sort
  have hsum := sum_point_mul (m := F.frameMul sort) laws.leftUnit (sum_listCol_slotPoint F sort l)
    (sum_listCol_slotPoint F sort r)
  rw [adjLeft, listLeft_eq, adjRight_eq_conj, place]
  rw [trace_leftAction_conj passMul hz hu.1]
  simp only [hB]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← frobeniusLeftAction_sum (F.frameMul sort)
    Finset.univ, hsum, show frobeniusLeftAction (F.frameMul sort) (listUnitCol F sort) = 1 from laws.leftUnit,
    Matrix.one_mul, trace_listRight]

/-- **Every place is full, the second identity**: if every product of a block of the code of `𝔩`
out of `a` with a block of the code of `𝔯` out of `b` has the trace `c`, then
`Tr(r(p_c) l(k)) = c τ(k)` on `𝒩 ⊗ Y`. -/
theorem trace_place_right {N : ℕ} (sort : Fin N → Bool) (l r : Fin N) (a : F.X (sort l))
    (b : F.X (sort r)) (c : ℂ)
    (hB : ∀ b₁ b₂, (passageBlock (W.pass (sort l)) a b₁ * passageBlock (W.pass (sort r)) b b₂).trace = c)
    (k : F.Tup sort → ℂ) :
    (adjRight F sort W (place F sort l r a b) * adjLeft (Y := Y) F sort k).trace =
      c * (listLeft F sort k).trace := by
  have herm : ∀ (s : Bool) (x y : F.X s), (passageBlock (W.pass s) x y)ᴴ = passageBlock (W.pass s) x y :=
    fun s x y => ((W.magic s).hermitian x y).eq
  rw [place, adjRight_mul, adjRight, adjRight, listGamma, listGamma,
    FrameChain.rightActM_slotPoint F sort W r b, FrameChain.rightActM_slotPoint F sort W l a]
  simp only [herm]
  rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  have term : ∀ (b₂ : F.X (sort r)) (b₁ : F.X (sort l)),
      ((rightMulM (F.frameMul sort) (slotPoint F sort r b₂) ⊗ₖ passageBlock (W.pass (sort r)) b b₂) *
          (rightMulM (F.frameMul sort) (slotPoint F sort l b₁) ⊗ₖ passageBlock (W.pass (sort l)) a b₁) *
          adjLeft (Y := Y) F sort k).trace =
        c * (rightMulM (F.frameMul sort) (slotPoint F sort r b₂) *
          rightMulM (F.frameMul sort) (slotPoint F sort l b₁) * listLeft F sort k).trace := by
    intro b₂ b₁
    rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
      Matrix.trace_mul_comm (passageBlock (W.pass (sort r)) b b₂), hB, mul_comm]
  simp only [term, ← Finset.mul_sum]
  congr 1
  simp only [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [← rightMulM_sum, ← rightMulM_sum, sum_listGamma, sum_listGamma]
  have hR : rightMulM (F.frameMul sort) (F.frameUnit sort) = 1 := listRight_unit F sort
  rw [hR, Matrix.one_mul, Matrix.one_mul]

end Abstract

/-! ### At the matrices of the shores -/

section Shores

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- The block traces at the distinguished classes, read at numbers of the two kinds. -/
theorem shore_blockTraces (M : pair.ShoreMatrices C finite charts) (s t : Bool) (hs : s = false) (ht : t = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X s) (b : (outerCodeFamily _ _ M.hL M.hR).X t)
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) (W : Bool) :
    (∀ b₁ b₂, (passageBlock (((shoreKindCharts M).legCarrier W).pass s) b₁ a *
        passageBlock (((shoreKindCharts M).legCarrier W).pass t) b₂ b).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) ∧
    (∀ b₁ b₂, (passageBlock (((shoreKindCharts M).legCarrier W).pass s) a b₁ *
        passageBlock (((shoreKindCharts M).legCarrier W).pass t) b b₂).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) := by
  have := M.nonemptyS
  have := M.nonemptyT
  subst hs ht
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  cases W
  · exact ⟨fun b₁ b₂ => by
      rw [Matrix.trace_mul_comm]; exact SymPlGH.Paper.DualLegPlaces.trace_Lv_cellBlocks M b₂ b₁,
      fun b₁ b₂ => SymPlGH.Paper.DualLegPlaces.trace_Lv_cellReaders M b₁ b₂⟩
  · exact ⟨fun b₁ b₂ => by
      rw [Matrix.trace_mul_comm]; exact M.trace_L1_cellBlocks b₂ b₁,
      fun b₁ b₂ => M.trace_L1_cellReaders b₁ b₂⟩

/-- **Lemma 15.40, first part (every place of a list is full)**, at the wires of Part D at the
matrices of the shores: for a list with a number `𝔩` of the left kind and a number `𝔯` of the right
kind and the place `p_c = γ_𝔩(e_{rsup}) γ_𝔯(e_{csup})` of the distinguished classes, on `𝒩 ⊗ V` and on
`𝒩 ⊗ Vᵛ`, `Tr(l(p_c) r(k)) = m τ(k)` and `Tr(r(p_c) l(k)) = m τ(k)` for every `k` of the list algebra,
with `m = |S| |T| / q`. -/
theorem placesFull_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) :
    placesFull_statement (shoreKindCharts M) sort
      (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) := by
  have hne : lnum ≠ rnum := fun h => by rw [h, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun h => hne (Fin.ext h)
    have := lnum.isLt
    have := rnum.isLt
    omega
  intro W k
  obtain ⟨hB, hB'⟩ := shore_blockTraces M (sort lnum) (sort rnum) hl hr a b ha hb W
  exact ⟨trace_place_left _ _ sort lnum rnum a b _ hB k, trace_place_right _ _ sort lnum rnum a b _ hB' k⟩

end Shores

end SymPlGH.Paper.Section15Steps
