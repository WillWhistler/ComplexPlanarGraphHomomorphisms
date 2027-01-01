module

public import SymPlGH.Evaluation.Odd.Record.NodeKernel
public import SymPlGH.Evaluation.Odd.Record.JoinTrace
public import SymPlGH.Evaluation.Odd.Record.JoinCore

@[expose] public section

attribute [local simp] Function.swap

/-!
# The family of a join: projected candidates

The proof of Lemma 15.24, Section 15 (with $B$ having independent spanning columns of
$V$ and $G=B^*B$, the kernels of $B^*WB-G$ are intersected, giving an independent column matrix $K$ of
solutions; the projection of $B$ onto the common fixed space is $BK(K^*GK)^{-1}K^*G$; the independent columns
of this product are kept with their original ambient labels, and the retained vectors are projections of
individual ambient columns, by $P P_V=P$), Theorem 15.20 (every saved basis column is one ambient projected
coordinate).

At a node `A ++ B` with candidates `c_j` (chain composites of the families of the halves, spanning all of them)
and the actions `W_q` of the class three-cycles, the computation of `JoinCore` on the blocks of the candidates
returns the blocks of the family `f_s = 𝔇 c_{α_s}` of projected candidates: `𝔇 c_α` has the coefficients
`coef α` over the flagged candidates (`proj_eq_coef`), and the flagged projected candidates form a corner family
of the node (`isCornerFamily_join`). The blocks of every operator on this family are `outBlocks`
(`blocksOf_join`).

* `IsCornerFamily 𝔇 f`: right-linear members fixed by `𝔇`, spanning `𝔇 RL`.
* `blocksOf f X`: the blocks `(f_j^* X f_{j'})(t, t')`, the line indices numbered by `Fintype.equivFin`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement.FieldSolve (Flagged kerVec mulVec_kerVec mem_span_kerVec kerVec_linearIndependent)
open RecordDatum JoinAlg JoinCore
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- **The blocks of a family at an operator**: `(f_j^* X f_{j'})(t, t')`, the indices of the `R` line numbered
by `Fintype.equivFin`. -/
def blocksOf {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) (X : Matrix m m L.K) :
    Blocks L.K (Fintype.card R.Reg) n :=
  fun j j' t t' => (R.adj (f j) * X * f j') ((Fintype.equivFin R.Reg).symm t, ())
    ((Fintype.equivFin R.Reg).symm t', ())

/-- The trace matrix of the blocks of a family under the identity is its Gram matrix. -/
theorem gtr_blocksOf_one {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) :
    gtr (blocksOf R f 1) = gramMat R f := by
  ext j j'
  simp only [gtr, blocksOf, gramMat, trForm, Matrix.of_apply, Matrix.mul_one, Matrix.trace,
    Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Fintype.sum_equiv (Fintype.equivFin R.Reg).symm _ _ fun _ => rfl

/-- **The blocks of combinations** (`adj_sum_mul_sum`). -/
theorem blocksOf_comb {m : Type} [Fintype m] [DecidableEq m] {n k : ℕ} (b : Fin n → Matrix m (R.Reg × Unit) L.K)
    (a : Fin k → Fin n → L.K) (X : Matrix m m L.K) :
    blocksOf R (fun s => ∑ j, a s j • b j) X =
      fun s s' t t' => ∑ j, ∑ j', R.conj (a s j) * a s' j' * blocksOf R b X j j' t t' := by
  funext s s' t t'
  simp only [blocksOf]
  rw [VerificationData.adj_sum_mul_sum (R := R) b X (a s) (a s')]
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

variable {laws : R.Laws}

variable (laws) in
/-- **A family of a corner**: right-linear members fixed by `𝔇` whose span contains `𝔇 RL`. -/
def IsCornerFamily {w : List (Fin R.letters)} {n : ℕ}
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) : Prop :=
  (∀ i, R.RightLinVec laws (f i) ∧ 𝔇 * f i = f i) ∧
    ∀ X, R.RightLinVec laws X → 𝔇 * X ∈ Submodule.span L.K (Set.range f)

section Flags

/-- An index lies in the flagged selection of `M` exactly when it is flagged. -/
theorem mem_flagSel {n : ℕ} (M : Matrix (Fin n) (Fin n) L.K) (j : Fin n) :
    j ∈ flagSel M ↔ Flagged M j := by
  classical
  simp [flagSel]

/-- The flagged selection has no duplicates. -/
theorem flagSel_nodup {n : ℕ} (M : Matrix (Fin n) (Fin n) L.K) : (flagSel M).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

variable (laws) in
include laws in
/-- **The members at the flagged columns of the Gram matrix span the family.** -/
theorem span_flagSel {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (h : Fin n → Matrix m (R.Reg × Unit) L.K)
    (M : Matrix (Fin n) (Fin n) L.K) (hM : M = gramMat R h) :
    Submodule.span L.K (Set.range fun s => h ((flagSel M).get s)) = Submodule.span L.K (Set.range h) := by
  subst hM
  rw [← span_flagged_gram laws h]
  congr 1
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, (mem_flagSel _ _).mp (List.get_mem _ _), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, hj⟩ := List.get_of_mem ((mem_flagSel _ k).mpr hk)
    exact ⟨j, by simp only [hj]⟩

/-- **The members at the flagged columns of the Gram matrix are linearly independent.** -/
theorem linearIndependent_flagSel {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (h : Fin n → Matrix m (R.Reg × Unit) L.K)
    (M : Matrix (Fin n) (Fin n) L.K) (hM : M = gramMat R h) :
    LinearIndependent L.K (fun s => h ((flagSel M).get s)) := by
  subst hM
  have hi := linearIndependent_flagged_gram (R := R) h
  let e : Fin (flagSel (gramMat R h)).length → {k // Flagged (gramMat R h) k} :=
    fun j => ⟨(flagSel (gramMat R h)).get j, (mem_flagSel _ _).mp (List.get_mem _ _)⟩
  have he : Function.Injective e := fun j j' hjj => by
    have := congrArg Subtype.val hjj
    exact (List.Nodup.get_inj_iff (flagSel_nodup _)).mp this
  exact hi.comp e he

end Flags

section Kernel

variable {n q : ℕ}

/-- An index lies in the kernel selection exactly when it is not flagged in the test array. -/
theorem mem_kerSel (G : Blocks L.K (Fintype.card R.Reg) n) (Wt : Fin q → Blocks L.K (Fintype.card R.Reg) n)
    (k : Fin (sel₁ G).length) : k ∈ kerSel G Wt ↔ ¬ Flagged (testArr G Wt) k := by
  classical
  simp [kerSel]

/-- The kernel selection has no duplicates. -/
theorem kerSel_nodup (G : Blocks L.K (Fintype.card R.Reg) n) (Wt : Fin q → Blocks L.K (Fintype.card R.Reg) n) :
    (kerSel G Wt).Nodup := by
  classical
  exact (List.nodup_finRange _).filter _

/-- The kernel vectors solve the tests. -/
theorem testArr_mulVec_kvec (G : Blocks L.K (Fintype.card R.Reg) n) (Wt : Fin q → Blocks L.K (Fintype.card R.Reg) n)
    (k : Fin (kerSel G Wt).length) : testArr G Wt *ᵥ kvec G Wt k = 0 :=
  mulVec_kerVec _ _ ((mem_kerSel G Wt _).mp (List.get_mem _ _))

/-- The kernel vectors span the solutions of the tests. -/
theorem mem_span_kvec (G : Blocks L.K (Fintype.card R.Reg) n) (Wt : Fin q → Blocks L.K (Fintype.card R.Reg) n)
    (x : Fin (sel₁ G).length → L.K) (hx : testArr G Wt *ᵥ x = 0) :
    x ∈ Submodule.span L.K (Set.range (kvec G Wt)) := by
  classical
  rw [mem_span_kerVec (testArr G Wt) x hx]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨i, hi⟩ := List.get_of_mem ((mem_kerSel G Wt k.1).mpr k.2)
  exact ⟨i, by simp only [kvec, hi]⟩

/-- The kernel vectors are linearly independent. -/
theorem linearIndependent_kvec (G : Blocks L.K (Fintype.card R.Reg) n)
    (Wt : Fin q → Blocks L.K (Fintype.card R.Reg) n) : LinearIndependent L.K (kvec G Wt) := by
  have hi := kerVec_linearIndependent (testArr G Wt)
  let e : Fin (kerSel G Wt).length → {k // ¬ Flagged (testArr G Wt) k} :=
    fun k => ⟨(kerSel G Wt).get k, (mem_kerSel G Wt _).mp (List.get_mem _ _)⟩
  have he : Function.Injective e := fun j j' h => by
    have := congrArg Subtype.val h
    exact (List.Nodup.get_inj_iff (kerSel_nodup G Wt)).mp this
  exact hi.comp e he

end Kernel

namespace VerificationData
open VerShared (blockAverageOp chainOn classAverageOp opCoords permOp rightLinVec_chainOn)

variable {V : VerificationData R laws}

/-- The flagged candidates, as a family. -/
abbrev selFam {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K) :
    Fin (sel₁ (blocksOf R c 1)).length → Matrix m (R.Reg × Unit) L.K :=
  fun j => c ((sel₁ (blocksOf R c 1)).get j)

include laws in
/-- The flagged candidates span the candidates. -/
theorem span_selFam {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K) :
    Submodule.span L.K (Set.range (selFam c)) = Submodule.span L.K (Set.range c) :=
  span_flagSel laws c _ (gtr_blocksOf_one c)

/-- The flagged candidates are linearly independent. -/
theorem linearIndependent_selFam {m : Type} [Fintype m] [DecidableEq m] {n : ℕ}
    (c : Fin n → Matrix m (R.Reg × Unit) L.K) : LinearIndependent L.K (selFam c) :=
  linearIndependent_flagSel c _ (gtr_blocksOf_one c)

/-- **The entries of the test matrix of `JoinCore`** at the row `(q, i, t, t')`: the entry
`(c_i^* W_q v − c_i^* v)(t, t')` of the combination `v = ∑ x_j c_j` of the flagged candidates. -/
theorem testArr_mulVec_apply {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) (x : Fin (sel₁ (blocksOf R c 1)).length → L.K)
    (r : Fin q) (i : Fin (sel₁ (blocksOf R c 1)).length) (t t' : Fin (Fintype.card R.Reg)) :
    (testArr (blocksOf R c 1) (fun r => blocksOf R c (W r)) *ᵥ x)
        (rowEquiv q (sel₁ (blocksOf R c 1)).length (Fintype.card R.Reg) (r, i, t, t')) =
      (R.adj (selFam c i) * (W r * ∑ j, x j • selFam c j) - R.adj (selFam c i) * ∑ j, x j • selFam c j)
        ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ()) := by
  simp only [Matrix.mulVec, dotProduct, testArr, Matrix.of_apply, Equiv.symm_apply_apply, blocksOf,
    Matrix.mul_one, Matrix.mul_sum, Matrix.mul_smul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib, Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The test matrix of `JoinCore` has the solutions of the compressed tests as kernel.** -/
theorem testArr_mulVec_eq_zero_iff {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) (x : Fin (sel₁ (blocksOf R c 1)).length → L.K) :
    testArr (blocksOf R c 1) (fun r => blocksOf R c (W r)) *ᵥ x = 0 ↔
      ∀ r i, R.adj (selFam c i) * (W r * ∑ j, x j • selFam c j) = R.adj (selFam c i) * ∑ j, x j • selFam c j := by
  constructor
  · intro h r i
    refine sub_eq_zero.mp ?_
    ext ⟨t, ⟨⟩⟩ ⟨t', ⟨⟩⟩
    have := congrFun h (rowEquiv _ _ _ (r, i, Fintype.equivFin R.Reg t, Fintype.equivFin R.Reg t'))
    rw [testArr_mulVec_apply] at this
    simpa using this
  · intro h
    funext k
    obtain ⟨⟨r, i, t, t'⟩, rfl⟩ := (rowEquiv q (sel₁ (blocksOf R c 1)).length (Fintype.card R.Reg)).surjective k
    rw [testArr_mulVec_apply, h r i, sub_self]
    rfl

/-- The kernel family: `g_k = ∑_j K_{kj} c_{σ j}` over the flagged candidates. -/
abbrev kerFam {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) :
    Fin (kerSel (blocksOf R c 1) (fun r => blocksOf R c (W r))).length → Matrix m (R.Reg × Unit) L.K :=
  fun k => ∑ j, kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k j • selFam c j

/-- Entry `(j, j')` of the trace matrix of the blocks under the identity is the trace form of members `j` and `j'`. -/
theorem gtr_sel {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (j j' : Fin n) : gtr (blocksOf R c 1) j j' = trForm R (c j) (c j') := by
  rw [gtr_blocksOf_one]
  rfl

/-- **The Gram of the kernel family is `Γ`.** -/
theorem gam_eq {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) :
    gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) = gramMat R (kerFam c W) := by
  ext k l
  simp only [gam, gramMat, Matrix.of_apply, kerFam, trForm_sum_sum, gtr_sel]

/-- **The right side of the projection is the pairing with the kernel family.** -/
theorem rhs_eq {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) (α : Fin n) (k) :
    rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α k = trForm R (kerFam c W k) (c α) := by
  simp only [rhs, kerFam, trForm_sum_left, gtr_sel]

include laws in
/-- **The Gram of the kernel family is invertible**: the flagged candidates and the kernel vectors are
linearly independent and the trace form is anisotropic. -/
theorem isUnit_gam {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) : IsUnit (gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit, gam_eq]
  have h0 : ∀ x, gramMat R (kerFam c W) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hz : ∑ l, x l • kerFam c W l = 0 := by
      refine trForm_self_eq_zero laws _ ?_
      rw [trForm_sum_left]
      refine Finset.sum_eq_zero fun k _ => ?_
      have := congrFun hx k
      simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply] at this
      rw [trForm_sum_right, show ∑ l, x l * trForm R (kerFam c W k) (kerFam c W l) = 0 by
        rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _, mul_zero]
    have hz' : ∑ j, (∑ l, x l * kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) l j) • selFam c j = 0 := by
      rw [← hz]
      simp only [kerFam, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have hcoef := (Fintype.linearIndependent_iff.mp (linearIndependent_selFam c)) _ hz'
    have hk : ∑ l, x l • kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) l = 0 := by
      funext j
      simpa [Finset.sum_apply] using hcoef j
    funext i
    exact Fintype.linearIndependent_iff.mp (linearIndependent_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r))) x hk i
  intro x y hxy
  have := h0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
  exact sub_eq_zero.mp this

/-- **The projected candidates** (Lemma 15.24; the projection of `B` onto the common fixed
space is `BK(K^*GK)^{-1}K^*G`): at a node `A ++ B` with candidates `c_j` (chain composites of the families of the
halves spanning all of them) and the actions `W_q` of the class three-cycles, the projection `𝔇 c_α` of every
candidate is the combination of the flagged candidates with the coefficients `coef α` computed from the blocks of the
Gram and of the tests; the flagged projected candidates form a corner family of the node. -/
theorem join_projected (hM : V.ActMul) (hA : V.ActAdj) (A B : List (Fin V.pieces)) {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A B f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A B f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] (A ++ B), S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) →
      ∃ r, V.stateMat (A ++ B) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : V.NMor [] (A ++ B),
      S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) ∧ V.stateMat (A ++ B) S = W r) :
    (∀ α, V.stateMat (A ++ B) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j) ∧
    IsCornerFamily laws (V.stateMat (A ++ B) D) (fun s => V.stateMat (A ++ B) D *
      c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) := by
  have hcRL : ∀ j, R.RightLinVec laws (c j) := fun j => by
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [e]
    exact rightLinVec_chainOn A B (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1
  have hadj : R.adj (V.stateMat (A ++ B) D) = (V.stateMat (A ++ B) D) := stateMat_corner_adj hA cls hcls D hD
  have hidem : (V.stateMat (A ++ B) D) * (V.stateMat (A ++ B) D) = (V.stateMat (A ++ B) D) := stateMat_corner_idem hM cls hcls D hD
  -- the kernel family of the flagged candidates
  have hnode := node_family hM hA A B cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s (selFam c)
    (fun j => hc _) (fun f₁ h₁ f₂ h₂ => by rw [span_selFam (laws := laws) c]; exact hcs f₁ h₁ f₂ h₂)
    (kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)))
    (fun k => (nodeTests_iff_list (A ++ B) cls (selFam c) W hW1 hW2 _).mpr
      ((testMatrix_mulVec_eq_zero_iff (selFam c) W _).mpr ((testArr_mulVec_eq_zero_iff c W _).mp
        (testArr_mulVec_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k))))
    (fun x hx => mem_span_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) x ((testArr_mulVec_eq_zero_iff c W x).mpr
      ((testMatrix_mulVec_eq_zero_iff (selFam c) W x).mp
        ((nodeTests_iff_list (A ++ B) cls (selFam c) W hW1 hW2 x).mp hx))))
  obtain ⟨hgfix, hgspan⟩ := hnode
  -- the projection of each candidate
  have hproj : ∀ α, (V.stateMat (A ++ B) D) * c α = ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j := by
    intro α
    have hsolve : gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) *ᵥ lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α = rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α := by
      simp only [lam]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gam (laws := laws) c W), Matrix.one_mulVec]
    have hp := eq_proj_of_gram laws (V.stateMat (A ++ B) D) hadj (kerFam c W) (fun k => (hgfix k).2) (c α) (hgspan _ (hcRL α))
      (lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α) (fun i => by
        have := congrFun hsolve i
        rw [gam_eq] at this
        rw [← rhs_eq c W α i, ← this]
        rfl)
    rw [← hp]
    simp only [kerFam, coef, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨hproj, ⟨fun s => ⟨rightLinVec_stateMat_mul D (hcRL _), by rw [← Matrix.mul_assoc, hidem]⟩, ?_⟩⟩
  -- spanning
  have hgram : hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) = gramMat R (fun α => (V.stateMat (A ++ B) D) * c α) := by
    ext α β
    simp only [JoinCore.hgram, gramMat, Matrix.of_apply, hproj, trForm_sum_sum, gtr_sel]
  intro X hX
  have hspan := span_flagSel laws (fun α => (V.stateMat (A ++ B) D) * c α) _ hgram
  change (V.stateMat (A ++ B) D) * X ∈ Submodule.span L.K (Set.range fun s => (fun α => (V.stateMat (A ++ B) D) * c α) ((flagSel (JoinCore.hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)))).get s))
  rw [hspan]
  refine (Submodule.span_le.mpr ?_) (hgspan X hX)
  rintro _ ⟨k, rfl⟩
  change kerFam c W k ∈ _
  rw [show kerFam c W k = V.stateMat (A ++ B) D * kerFam c W k from ((hgfix k).2).symm]
  simp only [kerFam, Matrix.mul_sum, Matrix.mul_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **The blocks of the family of a join** (Lemma 15.24; the product is sandwiched with the
stored inclusions of the child bases on both sides): on the flagged projected candidates the blocks of an operator `X`
are `outBlocks` of the candidate blocks of `X`. -/
theorem blocksOf_join {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) (𝔇 : Matrix m m L.K)
    (hproj : ∀ α, 𝔇 * c α = ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j)
    (X : Matrix m m L.K) :
    blocksOf R (fun s => 𝔇 * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) X =
      outBlocks R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) (blocksOf R c X) := by
  simp only [hproj]
  rw [blocksOf_comb]
  rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
