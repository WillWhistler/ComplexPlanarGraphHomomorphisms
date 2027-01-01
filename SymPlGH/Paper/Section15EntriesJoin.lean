module

public import SymPlGH.Evaluation.Odd.Record.JoinNodeAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# A join of two neighbouring intervals (the proof of Lemma 15.24, Step 2)

At a member `C` of the phase calculation, at a node `A₁ ++ B₁` of a word of read pieces, take candidates `c_j`
(products `f₁ ⋆ f₂` of the kept vectors of the two halves, spanning all such products) and the actions `W_q` of the
class three-cycles. Write `𝔇` for the corner projection of the node, `B` for the flagged candidates
(`VerificationData.selFam`), `K` for the kernel vectors of the compressed tests (`JoinCore.kvec`) and
`BK` for the kernel family `g_k = ∑_j K_{kj} B_j` (`VerificationData.kerFam`).

* `flagged_basis_join`: the flagged candidates are linearly independent, span the candidates, and their Gram
  matrix `G = B^* B` is positive definite under the complex embedding of the field.
* `kernelFamily_basis_join`: **the columns of `BK` are a basis of the range of `𝔇`**: they are linearly
  independent, right-linear, fixed by `𝔇`, and every `𝔇 X` with `X` right-linear is a combination of them.
* `kernelGram_posDef_join`: **`K^* G K` is the Gram matrix of `BK` and is positive definite**.
* `projected_eq_join`: **`𝔇 p = BK (K^* G K)⁻¹ K^* g` for every candidate `p`**, where `g` is the column of `p`
  in the Gram matrix of all the candidates at the flagged rows.
* `projected_product_join`: the candidate `𝔇₁ a₁ ⋆ 𝔇₂ a₂` is carried to `𝔇 (a₁ ⋆ a₂)`, since the corner of the node
  absorbs the corners of its halves.
* `join_printed`: the four statements together.

Paper: Lemma 15.24, Step 2, the step *A join*.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum SymPlGH.Evaluation.Odd.Record.JoinAlg
  SymPlGH.Evaluation.Odd.Record.JoinCore
open SymPlGH.Evaluation.Odd.Record.PhaseComp
open SymPlGH.Evaluation.Odd.Record.VerificationData (selFam kerFam span_selFam linearIndependent_selFam
  testArr_mulVec_eq_zero_iff gam_eq rhs_eq gtr_sel isUnit_gam classThreeCycles)
open SymPlGH.Evaluation.Odd.Record.VerShared (classAverageOp permOp opCoords chainOn blockAverageOp
  rightLinVec_chainOn)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Positivity of the trace form -/

section Positivity

variable (laws) in
include laws in
/-- **The trace form is positive definite** under the complex embedding of the field: `tr(X^* X)` is a positive
real number for every nonzero `X`. -/
theorem trForm_self_pos {m : Type} [Fintype m] (X : Matrix m (R.Reg × Unit) L.K) (hX : X ≠ 0) :
    0 < L.complexEmbedding (trForm R X X) := by
  classical
  have hc : L.complexEmbedding (trForm R X X) =
      ((X.map L.complexEmbedding)ᴴ * X.map L.complexEmbedding).trace := by
    simp [trForm, Matrix.trace, Matrix.mul_apply, RecordDatum.adj, Matrix.conjTranspose_apply,
      laws.conj_embedding]
  rw [hc]
  have h0 : 0 ≤ ((X.map L.complexEmbedding)ᴴ * X.map L.complexEmbedding).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => star_mul_self_nonneg _
  refine lt_of_le_of_ne h0 fun h => hX ?_
  have h1 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm
  ext i j
  have := congrFun (congrFun h1 i) j
  simpa using this

variable (laws) in
include laws in
/-- **The Gram matrix of a linearly independent family is positive definite** under the complex embedding:
`x^* Γ x` is a positive real number for every nonzero coefficient vector `x`. -/
theorem gramMat_posDef {m : Type} [Fintype m] {k : ℕ} (h : Fin k → Matrix m (R.Reg × Unit) L.K)
    (hli : LinearIndependent L.K h) (x : Fin k → L.K) (hx : x ≠ 0) :
    0 < L.complexEmbedding (∑ i, ∑ j, R.conj (x i) * gramMat R h i j * x j) := by
  have e : ∑ i, ∑ j, R.conj (x i) * gramMat R h i j * x j = trForm R (∑ i, x i • h i) (∑ j, x j • h j) := by
    rw [trForm_sum_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [gramMat, Matrix.of_apply]
    ring
  rw [e]
  refine trForm_self_pos laws _ fun h0 => hx ?_
  funext i
  exact Fintype.linearIndependent_iff.mp hli x h0 i

end Positivity

/-! ## The join -/

section Join

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- The kernel family `BK` is linearly independent: the flagged candidates and the kernel vectors are. -/
theorem linearIndependent_kerFam {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ}
    (c : Fin n → Matrix m (R.Reg × Unit) L.K) (W : Fin q → Matrix m m L.K) :
    LinearIndependent L.K (kerFam c W) := by
  rw [Fintype.linearIndependent_iff]
  intro x hz
  have hz' : ∑ j, (∑ l, x l * kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) l j) • selFam c j = 0 := by
    rw [← hz]
    simp only [kerFam, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hcoef := (Fintype.linearIndependent_iff.mp (linearIndependent_selFam c)) _ hz'
  have hk : ∑ l, x l • kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) l = 0 := by
    funext j
    simpa [Finset.sum_apply] using hcoef j
  exact Fintype.linearIndependent_iff.mp (linearIndependent_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r))) x hk

include laws in
/-- **The flagged candidates** are linearly independent and span the candidates, and their Gram matrix
`G = B^* B` is positive definite under the complex embedding. -/
theorem flagged_basis_join {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K) :
    LinearIndependent L.K (selFam c) ∧
      Submodule.span L.K (Set.range (selFam c)) = Submodule.span L.K (Set.range c) ∧
      ∀ x : Fin (sel₁ (blocksOf R c 1)).length → L.K, x ≠ 0 →
        0 < L.complexEmbedding (∑ i, ∑ j, R.conj (x i) * gramMat R (selFam c) i j * x j) :=
  ⟨linearIndependent_selFam c, span_selFam (laws := laws) c,
    fun x hx => gramMat_posDef laws _ (linearIndependent_selFam c) x hx⟩

/-- The kernel family of the node: right-linear, fixed by the corner projection, spanning the corner. -/
theorem kernelFamily_corner (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r) :
    IsCornerFamily laws (stateMat (A₁ ++ B₁) D) (kerFam c W) := by
  have hnode := node_family hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s (selFam c)
    (fun j => hc _) (fun f₁ h₁ f₂ h₂ => by rw [span_selFam (laws := laws) c]; exact hcs f₁ h₁ f₂ h₂)
    (kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)))
    (fun k => (nodeTests_iff_list (A₁ ++ B₁) cls (selFam c) W hW1 hW2 _).mpr
      ((VerificationData.testMatrix_mulVec_eq_zero_iff (selFam c) W _).mpr ((testArr_mulVec_eq_zero_iff c W _).mp
        (testArr_mulVec_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k))))
    (fun x hx => mem_span_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) x
      ((testArr_mulVec_eq_zero_iff c W x).mpr ((VerificationData.testMatrix_mulVec_eq_zero_iff (selFam c) W x).mp
        ((nodeTests_iff_list (A₁ ++ B₁) cls (selFam c) W hW1 hW2 x).mp hx))))
  exact hnode

/-- **The columns of `BK` are a basis of the range of the corner projection** of the node: the kernel family is
linearly independent, its members are right-linear and fixed by `𝔇`, and every `𝔇 X` with `X` right-linear is a
combination of them. -/
theorem kernelFamily_basis_join (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r) :
    LinearIndependent L.K (kerFam c W) ∧
      (∀ k, R.RightLinVec laws (kerFam c W k) ∧ stateMat (A₁ ++ B₁) D * kerFam c W k = kerFam c W k) ∧
      ∀ X, R.RightLinVec laws X → stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range (kerFam c W)) :=
  ⟨linearIndependent_kerFam c W,
    kernelFamily_corner hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s c hc hcs W hW1 hW2⟩

include laws in
/-- **`K^* G K` is positive definite**: it is the Gram matrix of the kernel family `BK`, and `x^* (K^* G K) x` is a
positive real number for every nonzero `x` under the complex embedding. -/
theorem kernelGram_posDef_join {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ}
    (c : Fin n → Matrix m (R.Reg × Unit) L.K) (W : Fin q → Matrix m m L.K) :
    gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) = gramMat R (kerFam c W) ∧
      IsUnit (gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).det ∧
      ∀ x : Fin (kerSel (blocksOf R c 1) (fun r => blocksOf R c (W r))).length → L.K, x ≠ 0 →
        0 < L.complexEmbedding (∑ i, ∑ j, R.conj (x i) * gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) i j * x j) := by
  refine ⟨gam_eq c W, isUnit_gam (laws := laws) c W, fun x hx => ?_⟩
  rw [gam_eq c W]
  exact gramMat_posDef laws _ (linearIndependent_kerFam c W) x hx

/-- **The right side `K^* g`**: its entry `k` is `∑_j conj(K_{kj}) g_j`, where `g_j = tr(B_j^* p)` is the column of
the candidate `p = c α` in the Gram matrix of all the candidates, at the flagged rows. -/
theorem rhs_eq_gramColumn {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ}
    (c : Fin n → Matrix m (R.Reg × Unit) L.K) (W : Fin q → Matrix m m L.K) (α : Fin n) (k) :
    rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α k =
      ∑ j, R.conj (kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k j) * trForm R (selFam c j) (c α) := by
  simp only [rhs, gtr_sel]

/-- **`𝔇 p = BK (K^* G K)⁻¹ K^* g`** for every candidate `p = c α` of the node, flagged or not: the projection of
`p` is the combination of the kernel family with the coefficients `(K^* G K)⁻¹ K^* g`
(`JoinCore.lam`, with `K^* g` as in `rhs_eq_gramColumn`). -/
theorem projected_eq_join (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r) (α : Fin n) :
    stateMat (A₁ ++ B₁) D * c α =
      ∑ k, ((gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)))⁻¹ *ᵥ
        rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α) k • kerFam c W k := by
  rw [(join_projected hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s c hc hcs W hW1
    hW2).1 α]
  simp only [kerFam, coef, lam, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- **A product of kept vectors is carried to the projection of the product of their ambient vectors**: for
right-linear `a₁`, `a₂`, the corner of the node carries `𝔇₁ a₁ ⋆ 𝔇₂ a₂` to `𝔇 (a₁ ⋆ a₂)`, because the corner
absorbs the joined corner state of its halves. -/
theorem projected_product_join (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (a₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K)
    (a₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K)
    (ha₁ : R.RightLinVec laws a₁) (ha₂ : R.RightLinVec laws a₂) :
    stateMat (A₁ ++ B₁) D * chainOn A₁ B₁ (𝔇₁ * a₁) (𝔇₂ * a₂) = stateMat (A₁ ++ B₁) D * chainOn A₁ B₁ a₁ a₂ := by
  rw [← hjoin a₁ a₂ ha₁ ha₂, ← Matrix.mul_assoc, ← stateMat_wordProd hAL,
    (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).1]

/-- **A join** (Lemma 15.24, Step 2): at a node `A₁ ++ B₁` with candidates `c_j` and the actions `W_q` of the class
three-cycles,
(i) the columns of `BK` are a basis of the range of the corner projection `𝔇`;
(ii) `K^* G K` is the Gram matrix of `BK` and is positive definite;
(iii) `𝔇 p = BK (K^* G K)⁻¹ K^* g` for every candidate `p`, `g` its Gram column at the flagged rows;
(iv) `𝔇 (𝔇₁ a₁ ⋆ 𝔇₂ a₂) = 𝔇 (a₁ ⋆ a₂)` for right-linear `a₁`, `a₂`. -/
theorem join_printed (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r) :
    (LinearIndependent L.K (kerFam c W) ∧
      (∀ k, R.RightLinVec laws (kerFam c W k) ∧ stateMat (A₁ ++ B₁) D * kerFam c W k = kerFam c W k) ∧
      ∀ X, R.RightLinVec laws X → stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range (kerFam c W))) ∧
    (gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) = gramMat R (kerFam c W) ∧
      ∀ x : Fin (kerSel (blocksOf R c 1) (fun r => blocksOf R c (W r))).length → L.K, x ≠ 0 →
        0 < L.complexEmbedding (∑ i, ∑ j, R.conj (x i) * gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) i j * x j)) ∧
    (∀ α, stateMat (A₁ ++ B₁) D * c α =
      ∑ k, ((gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)))⁻¹ *ᵥ
        rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α) k • kerFam c W k) ∧
    (∀ a₁ a₂, R.RightLinVec laws a₁ → R.RightLinVec laws a₂ →
      stateMat (A₁ ++ B₁) D * chainOn A₁ B₁ (𝔇₁ * a₁) (𝔇₂ * a₂) = stateMat (A₁ ++ B₁) D * chainOn A₁ B₁ a₁ a₂) :=
  ⟨kernelFamily_basis_join hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s c hc hcs W hW1 hW2,
    ⟨(kernelGram_posDef_join (laws := laws) c W).1, (kernelGram_posDef_join (laws := laws) c W).2.2⟩,
    projected_eq_join hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s c hc hcs W hW1 hW2,
    fun a₁ a₂ h₁ h₂ => projected_product_join hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin a₁ a₂ h₁ h₂⟩

end Join

end SymPlGH.Paper.Section15
