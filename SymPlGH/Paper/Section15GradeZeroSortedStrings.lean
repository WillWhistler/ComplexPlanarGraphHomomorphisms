module

public import SymPlGH.Paper.Section15GradeZeroSwapProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, letters of both sides: strings whose letters of `F_R` come first

For a string `X_R X_L`, the letters of `F_R` first, the wire is the product of the wires of the two parts
(`appendSplit`), the passage through `T` is the passage of `X_L` followed by that of `X_R` (`stringPass_append_blocks`),
and the part of grade zero is the product of the parts of the two strings (`gradeZeroProj_sorted`): the projection of
the side `R` is that of `X_R` beside the identity, the later letters of `F_L` not being read; the projection of the side
`L` is the identity beside that of `X_L`, its numbered parts of total grade zero being carried across each earlier letter
of `F_R` (`sideZeroProj_cons_other`). So (15.neutral) for the two parts gives (15.neutral) for the string
(`neutral_sorted`).

* `appendSplit`, `stringPass_append_blocks`, `neutral_kron`.
* `sideZeroProj_of_none`, `sideZeroProj_cons_other`, `sideZeroProj_append_left`, `sideZeroProj_append_right`.
* `gradeZeroProj_sorted`, `neutral_sorted`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Product

variable {Tw X₁ X₂ : Type} [Fintype Tw] [DecidableEq Tw] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

theorem pass_mulVec_pair {Xs : Type} [Fintype Xs] [DecidableEq Xs] (c : Matrix (Tw × Xs) (Xs × Tw) ℂ) (x : Xs → ℂ)
    (v : Tw → ℂ) (t : Tw) (x' : Xs) :
    (c *ᵥ fun r => x r.1 * v r.2) (t, x') = ∑ y, x y * (passageBlock c x' y *ᵥ v) t := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passageBlock, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t' _ => ?_
  ring

/-- (15.neutral) read on the columns of `P`. -/
theorem neutral_cols {Xs : Type} [Fintype Xs] [DecidableEq Xs] {P : Matrix Xs Xs ℂ} (hP : P * P = P)
    {c : Matrix (Tw × Xs) (Xs × Tw) ℂ} {v : Tw → ℂ} (h : NeutralRelation P c v) :
    ∃ U : Matrix Xs Xs ℂ, U * P = P * U ∧ Uᴴ * U * P = P ∧
      ∀ x' z, ∑ y, P y z • (passageBlock c x' y *ᵥ v) = (U * P) x' z • v := by
  obtain ⟨U, h1, h2, h3⟩ := h
  refine ⟨U, h1, h2, fun x' z => ?_⟩
  have hx : P *ᵥ (fun y => P y z) = fun y => P y z := by
    funext y
    have := congrFun (congrFun hP y) z
    rw [Matrix.mul_apply] at this
    rw [Matrix.mulVec, dotProduct, ← this]
  have e := h3 _ hx
  have et : ∀ t, ∑ y, P y z * (passageBlock c x' y *ᵥ v) t = v t * (U *ᵥ fun y => P y z) x' :=
    fun t => (pass_mulVec_pair c (fun y => P y z) v t x').symm.trans (congrFun e (t, x'))
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [et t]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  ring

theorem neutral_of_cols {Xs : Type} [Fintype Xs] [DecidableEq Xs] {P : Matrix Xs Xs ℂ}
    {c : Matrix (Tw × Xs) (Xs × Tw) ℂ} {v : Tw → ℂ} (U : Matrix Xs Xs ℂ) (h1 : U * P = P * U) (h2 : Uᴴ * U * P = P)
    (h3 : ∀ x' z, ∑ y, P y z • (passageBlock c x' y *ᵥ v) = (U * P) x' z • v) : NeutralRelation P c v := by
  refine ⟨U, h1, h2, fun x hx => ?_⟩
  funext ⟨t, x'⟩
  rw [pass_mulVec_pair]
  have ex : ∀ y, x y = ∑ z, P y z * x z := fun y => by
    have := congrFun hx y
    rw [Matrix.mulVec, dotProduct] at this
    exact this.symm
  calc ∑ y, x y * (passageBlock c x' y *ᵥ v) t = ∑ z, x z * (∑ y, P y z • (passageBlock c x' y *ᵥ v)) t := by
        rw [show (∑ y, x y * (passageBlock c x' y *ᵥ v) t) = ∑ y, (∑ z, P y z * x z) * (passageBlock c x' y *ᵥ v) t from
          Finset.sum_congr rfl fun y _ => by rw [← ex y]]
        simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ z, x z * ((U * P) x' z * v t) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h3]
        rfl
    _ = v t * (U *ᵥ x) x' := by
        conv_rhs => rw [← hx]
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- **(15.neutral) for a product of two parts**, passed one after the other. -/
theorem neutral_kron {P₁ : Matrix X₁ X₁ ℂ} {P₂ : Matrix X₂ X₂ ℂ} (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂)
    {c₁ : Matrix (Tw × X₁) (X₁ × Tw) ℂ} {c₂ : Matrix (Tw × X₂) (X₂ × Tw) ℂ} {v : Tw → ℂ}
    (h₁ : NeutralRelation P₁ c₁ v) (h₂ : NeutralRelation P₂ c₂ v) :
    NeutralRelation (P₁ ⊗ₖ P₂) (successiveCablePassage c₁ c₂) v := by
  obtain ⟨U₁, a₁, b₁, e₁⟩ := neutral_cols hP₁ h₁
  obtain ⟨U₂, a₂, b₂, e₂⟩ := neutral_cols hP₂ h₂
  refine neutral_of_cols (U₁ ⊗ₖ U₂) ?_ ?_ fun x' z => ?_
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, a₁, a₂]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, b₁, b₂]
  · rw [Fintype.sum_prod_type]
    calc ∑ y₁, ∑ y₂, (P₁ ⊗ₖ P₂) (y₁, y₂) z • (passageBlock (successiveCablePassage c₁ c₂) x' (y₁, y₂) *ᵥ v)
        = ∑ y₁, P₁ y₁ z.1 • (passageBlock c₁ x'.1 y₁ *ᵥ ∑ y₂, P₂ y₂ z.2 • (passageBlock c₂ x'.2 y₂ *ᵥ v)) := by
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Matrix.mulVec_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [passageBlock_successiveCablePassage, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, smul_smul,
            kroneckerMap_apply]
      _ = ∑ y₁, P₁ y₁ z.1 • (passageBlock c₁ x'.1 y₁ *ᵥ ((U₂ * P₂) x'.2 z.2 • v)) := by rw [e₂]
      _ = (U₂ * P₂) x'.2 z.2 • ∑ y₁, P₁ y₁ z.1 • (passageBlock c₁ x'.1 y₁ *ᵥ v) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Matrix.mulVec_smul, smul_smul, smul_smul, mul_comm]
      _ = (U₂ * P₂) x'.2 z.2 • ((U₁ * P₁) x'.1 z.1 • v) := by rw [e₁]
      _ = ((U₁ ⊗ₖ U₂) * (P₁ ⊗ₖ P₂)) x' z • v := by
          rw [← Matrix.mul_kronecker_mul, kroneckerMap_apply, smul_smul, mul_comm]

end Product

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **The wire of a concatenation is the product of the wires.** -/
def appendSplit : (A B : List FineLetter) → stringWire d (A ++ B) ≃ stringWire d A × stringWire d B
  | [], B => (Equiv.punitProd (stringWire d B)).symm
  | a :: A, B => ((Equiv.refl (fineWire d a.1)).prodCongr (appendSplit A B)).trans
      (Equiv.prodAssoc (fineWire d a.1) (stringWire d A) (stringWire d B)).symm

variable {d}

theorem stringPass_nil_blockOf {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (a a' : stringWire d []) :
    passageBlock (stringPass d c []) a a' = 1 := by
  ext t t'
  simp [stringPass, passageBlock, Matrix.one_apply]

/-- **The passage of a concatenation**: its entries are the products of the entries of the two parts. -/
theorem stringPass_append_blocks {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (B : List FineLetter) :
    ∀ (A : List FineLetter) (r r' : stringWire d (A ++ B)),
      passageBlock (stringPass d c (A ++ B)) r r' =
        passageBlock (stringPass d c A) (appendSplit d A B r).1 (appendSplit d A B r').1 *
          passageBlock (stringPass d c B) (appendSplit d A B r).2 (appendSplit d A B r').2
  | [], r, r' => by
    rw [stringPass_nil_blockOf c (appendSplit d [] B r).1 (appendSplit d [] B r').1, Matrix.one_mul]
    rfl
  | a :: A, ⟨u, r⟩, ⟨u', r'⟩ => by
    show passageBlock (letterPass d c a) u u' * passageBlock (stringPass d c (A ++ B)) r r' =
      (passageBlock (letterPass d c a) u u' * passageBlock (stringPass d c A) (appendSplit d A B r).1
        (appendSplit d A B r').1) * passageBlock (stringPass d c B) (appendSplit d A B r).2 (appendSplit d A B r').2
    rw [stringPass_append_blocks c B A r r', Matrix.mul_assoc]

/-- The permutation matrix of the split. -/
def splitMat (A B : List FineLetter) : Matrix (stringWire d A × stringWire d B) (stringWire d (A ++ B)) ℂ :=
  (1 : Matrix (stringWire d A × stringWire d B) (stringWire d A × stringWire d B) ℂ).submatrix (Equiv.refl _)
    (appendSplit d A B)

theorem splitMat_unitary (A B : List FineLetter) :
    (splitMat (d := d) A B)ᴴ * splitMat A B = 1 ∧ splitMat (d := d) A B * (splitMat A B)ᴴ = 1 := by
  unfold splitMat
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.mul_one]
  constructor <;> rw [Matrix.submatrix_one_equiv]

theorem splitMat_conj (A B : List FineLetter) (M : Matrix (stringWire d A × stringWire d B)
    (stringWire d A × stringWire d B) ℂ) :
    splitMat (d := d) A B * M.submatrix (appendSplit d A B) (appendSplit d A B) * (splitMat A B)ᴴ = M := by
  unfold splitMat
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]
  ext; rfl

theorem splitMat_natural {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (A B : List FineLetter) :
    MatrixPassNatural (stringPass d c (A ++ B)) (successiveCablePassage (stringPass d c A) (stringPass d c B))
      (splitMat A B) := by
  rw [matrixPassNatural_iff_block]
  intro v u
  simp only [splitMat, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (appendSplit d A B u) (fun w _ hw => by simp [hw]) (by simp)]
  rw [Finset.sum_eq_single ((appendSplit d A B).symm v) (fun w _ hw => by
    have : v ≠ appendSplit d A B w := fun h => hw (by rw [h, Equiv.symm_apply_apply])
    simp [this]) (by simp)]
  simp only [Equiv.apply_symm_apply, if_true, one_smul]
  rw [stringPass_append_blocks, Equiv.apply_symm_apply]
  rfl

/-! ### The projections of a sorted string -/

theorem readWordOn_none (Lf : List FineLetter) (b : Bool) : ∀ (C : List FineLetter) (off : ℕ), (∀ l ∈ C, l.1 ≠ b) →
    readWordOn d Lf b C off = []
  | [], _, _ => rfl
  | l :: C, off, h => by
    unfold readWordOn
    rw [if_neg (h l (List.mem_cons_self ..))]
    exact readWordOn_none Lf b C (off + 1) fun m hm => h m (List.mem_cons_of_mem _ hm)

/-- **A string without letters of a side has the projection `1` of that side.** -/
theorem sideZeroProj_of_none (b : Bool) (L : List FineLetter) (h : ∀ l ∈ L, l.1 ≠ b) : sideZeroProj d b L = 1 := by
  rw [sideZeroProj_eq_labelExpOn]
  unfold sideWordOn
  rw [readWordOn_none L b L 0 h]
  simp [labelExp]

theorem carry_kron_p (c : FineCut d) (b du : Bool) {T : Type} [Fintype T] [DecidableEq T] (M : Matrix T T ℂ) :
    carryAcross (letterPnOn c (b, du)) ((c.V * c.Vᴴ) ⊗ₖ M) =
      (c.V * c.Vᴴ) ⊗ₖ ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ M) := by
  rw [carryAcross_kron, (letterShiftAt_all c b du).passV]
  ext ⟨k, z, u⟩ ⟨k', z', u'⟩
  simp [liftY, kroneckerMap_apply, mul_assoc]

/-- **A letter of the other side in front** (the sum of total grade zero carried across it): the projection of the
side `b` of `l X` is `1 ⊗ P_b(X)`. -/
theorem sideZeroProj_cons_other (b : Bool) (l : FineLetter) (hl : l.1 ≠ b) (L : List FineLetter) :
    sideZeroProj d b (l :: L) = (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ sideZeroProj d b L := by
  obtain ⟨c⟩ := FineCut.nonempty d
  obtain ⟨b', du⟩ := l
  apply kron_cancel c
  have e1 : cutPk c ((b', du) :: L) * numPartsOn c b ((b', du) :: L) 0 =
      carryAcross (letterPnOn c (b', du)) (cutPk c L * numPartsOn c b L 0) := by
    rw [numPartsOn_cons_other c b (b', du) hl L 0, ← carry_cutPkOn c (b', du) L]
    exact (carryAcross_mul (letterPnOn_unitary c (b', du)).2 _ _).symm
  rw [← pN, e1, pN, carry_kron_p]
  rfl

/-- A map of the first part beside the identity of the second. -/
def leftMap (A B : List FineLetter) (M : Matrix (stringWire d A) (stringWire d A) ℂ) :
    Matrix (stringWire d (A ++ B)) (stringWire d (A ++ B)) ℂ :=
  (M ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix (appendSplit d A B) (appendSplit d A B)

theorem leftMap_mul (A B : List FineLetter) (M N : Matrix (stringWire d A) (stringWire d A) ℂ) :
    leftMap A B (M * N) = leftMap A B M * leftMap A B N := by
  unfold leftMap
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem leftMap_add (A B : List FineLetter) (M N : Matrix (stringWire d A) (stringWire d A) ℂ) :
    leftMap A B (M + N) = leftMap A B M + leftMap A B N := by
  unfold leftMap
  rw [Matrix.add_kronecker]
  rfl

theorem leftMap_smul (A B : List FineLetter) (a : ℂ) (M : Matrix (stringWire d A) (stringWire d A) ℂ) :
    leftMap A B (a • M) = a • leftMap A B M := by
  unfold leftMap
  rw [Matrix.smul_kronecker]
  rfl

theorem leftMap_one (A B : List FineLetter) : leftMap (d := d) A B 1 = 1 := by
  unfold leftMap
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem leftMap_sum (A B : List FineLetter) {ι : Type} (s : Finset ι) (M : ι → Matrix (stringWire d A) (stringWire d A) ℂ) :
    leftMap A B (∑ i ∈ s, M i) = ∑ i ∈ s, leftMap A B (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := leftMap_smul (d := d) A B 0 0
    rwa [zero_smul, zero_smul] at this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftMap_add, ih]

theorem one_ite_split (A B : List FineLetter) (r r' : stringWire d (A ++ B)) :
    (if (appendSplit d A B r).1 = (appendSplit d A B r').1 then (1 : ℂ) else 0) *
        (if (appendSplit d A B r).2 = (appendSplit d A B r').2 then 1 else 0) = if r = r' then 1 else 0 := by
  have key : ((appendSplit d A B r).1 = (appendSplit d A B r').1 ∧ (appendSplit d A B r).2 = (appendSplit d A B r').2) ↔
      r = r' := by rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  by_cases h1 : (appendSplit d A B r).1 = (appendSplit d A B r').1 <;>
    by_cases h2 : (appendSplit d A B r).2 = (appendSplit d A B r').2 <;> simp_all

/-- **The labels of the first part of a concatenation**, read on the whole string. -/
theorem placeRead_append_left (B : List FineLetter) : ∀ (A : List FineLetter) (i : ℕ), i < A.length →
    ∀ (b : Bool) (x : Fin (fineCount d b)), placeRead d (A ++ B) i b x = leftMap A B (placeRead d A i b x)
  | [], i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | a :: A, 0, _, b, x => by
    ext ⟨u, r⟩ ⟨u', r'⟩
    show (letterRead d a b x ⊗ₖ (1 : Matrix (stringWire d (A ++ B)) (stringWire d (A ++ B)) ℂ)) (u, r) (u', r') =
      ((letterRead d a b x ⊗ₖ (1 : Matrix (stringWire d A) (stringWire d A) ℂ)) ⊗ₖ
        (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) ((u, (appendSplit d A B r).1), (appendSplit d A B r).2)
        ((u', (appendSplit d A B r').1), (appendSplit d A B r').2)
    simp only [kroneckerMap_apply, Matrix.one_apply]
    rw [mul_assoc, one_ite_split]
  | a :: A, i + 1, hi, b, x => by
    have ih := fun y => placeRead_append_left B A i (by simp at hi; omega) b y
    ext ⟨u, r⟩ ⟨u', r'⟩
    show (∑ y, (passageBlock (labelCross d a b) y x)ᴴ ⊗ₖ placeRead d (A ++ B) i b y) (u, r) (u', r') =
      ((∑ y, (passageBlock (labelCross d a b) y x)ᴴ ⊗ₖ placeRead d A i b y) ⊗ₖ
        (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) ((u, (appendSplit d A B r).1), (appendSplit d A B r).2)
        ((u', (appendSplit d A B r').1), (appendSplit d A B r').2)
    simp only [ih, leftMap, Matrix.sum_apply, kroneckerMap_apply, Matrix.submatrix_apply, Finset.sum_mul, mul_assoc]

theorem readWordOn_append_left (A B : List FineLetter) (b : Bool) : ∀ (C : List FineLetter) (off : ℕ),
    (∀ j < C.length, ∀ x : Fin (fineCount d b), placeRead d (A ++ B) (off + j) b x = leftMap A B (placeRead d A (off + j) b x)) →
    readWordOn d (A ++ B) b C off = (readWordOn d A b C off).map fun e => (e.1, fun x => leftMap A B (e.2 x))
  | [], _, _ => rfl
  | l :: C, off, hex => by
    have ih := readWordOn_append_left A B b C (off + 1) (fun j hj x => by
      have := hex (j + 1) (by simp; omega) x
      rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    unfold readWordOn
    split_ifs
    · rw [List.map_cons, ih]
      congr 2
      funext x
      have := hex 0 (by simp) x
      rwa [Nat.add_zero] at this
    · exact ih

section LabelExp

variable {κ Y Y' : Type} [Fintype κ] [DecidableEq κ] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The contraction of the tables commutes with a unital homomorphism** applied to the label matrices. -/
theorem labelExp_hom (ϑ : κ → κ → κ → ℂ) (z₀ : κ) (Ψ : Matrix Y Y ℂ → Matrix Y' Y' ℂ)
    (hmul : ∀ M N, Ψ (M * N) = Ψ M * Ψ N) (hsum : ∀ (s : Finset κ) (M : κ → Matrix Y Y ℂ), Ψ (∑ i ∈ s, M i) = ∑ i ∈ s, Ψ (M i))
    (hsmul : ∀ (a : ℂ) M, Ψ (a • M) = a • Ψ M) :
    ∀ (w : List (Bool × (κ → Matrix Y Y ℂ))) (ρ : κ → ℂ) (M : Matrix Y Y ℂ),
      labelExp ϑ z₀ (w.map fun e => (e.1, fun x => Ψ (e.2 x))) ρ (Ψ M) = Ψ (labelExp ϑ z₀ w ρ M)
  | [], ρ, M => by simp only [List.map_nil, labelExp, hsmul]
  | e :: w, ρ, M => by
    simp only [List.map_cons, labelExp]
    rw [hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hmul, labelExp_hom ϑ z₀ Ψ hmul hsum hsmul w]

end LabelExp

/-- **Letters of the other side at the end** are not read: the projection of the side `b` of `X Y` is `P_b(X) ⊗ 1`. -/
theorem sideZeroProj_append_right (b : Bool) (A B : List FineLetter) (hB : ∀ l ∈ B, l.1 ≠ b) :
    sideZeroProj d b (A ++ B) = leftMap A B (sideZeroProj d b A) := by
  rw [sideZeroProj_eq_labelExpOn, sideZeroProj_eq_labelExpOn]
  unfold sideWordOn
  rw [readWordOn_append_split, readWordOn_none (A ++ B) b B _ hB, List.append_nil,
    readWordOn_append_left A B b A 0 (fun j hj x => placeRead_append_left B A (0 + j) (by omega) b x),
    ← leftMap_one A B]
  exact labelExp_hom _ _ (leftMap A B) (leftMap_mul A B) (leftMap_sum A B) (leftMap_smul A B) _ _ _

/-- **Letters of the other side in front**: the projection of the side `b` of `X Y` is `1 ⊗ P_b(Y)`. -/
theorem sideZeroProj_append_left (b : Bool) (B : List FineLetter) : ∀ A : List FineLetter, (∀ l ∈ A, l.1 ≠ b) →
    sideZeroProj d b (A ++ B) = ((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ sideZeroProj d b B).submatrix
      (appendSplit d A B) (appendSplit d A B)
  | [], _ => by
    ext r r'
    show sideZeroProj d b B r r' = (1 : Matrix Unit Unit ℂ) () () * sideZeroProj d b B r r'
    rw [Matrix.one_apply_eq, one_mul]
  | a :: A, hA => by
    have ih := sideZeroProj_append_left b B A fun l hl => hA l (List.mem_cons_of_mem _ hl)
    have h1 := sideZeroProj_cons_other (d := d) b a (hA a (List.mem_cons_self ..)) (A ++ B)
    change sideZeroProj d b (a :: (A ++ B)) = _
    rw [h1, ih]
    ext ⟨u, r⟩ ⟨u', r'⟩
    show (1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) u u' *
        ((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ sideZeroProj d b B) (appendSplit d A B r)
          (appendSplit d A B r') =
      ((1 : Matrix (fineWire d a.1 × stringWire d A) (fineWire d a.1 × stringWire d A) ℂ) ⊗ₖ sideZeroProj d b B)
        ((u, (appendSplit d A B r).1), (appendSplit d A B r).2) ((u', (appendSplit d A B r').1), (appendSplit d A B r').2)
    simp only [kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : u = u' <;> by_cases h2 : (appendSplit d A B r).1 = (appendSplit d A B r').1 <;> simp [h1, h2]

/-- **The part of grade zero of a string whose letters of `F_R` come first** is the product of the parts of the two
strings. -/
theorem gradeZeroProj_sorted (A B : List FineLetter) (hA : ∀ l ∈ A, l.1 = true) (hB : ∀ l ∈ B, l.1 = false) :
    gradeZeroProj d (A ++ B) =
      (gradeZeroProj d A ⊗ₖ gradeZeroProj d B).submatrix (appendSplit d A B) (appendSplit d A B) := by
  have hA' : ∀ l ∈ A, l.1 ≠ false := fun l hl => by rw [hA l hl]; decide
  have hB' : ∀ l ∈ B, l.1 ≠ true := fun l hl => by rw [hB l hl]; decide
  unfold gradeZeroProj
  rw [sideZeroProj_append_left false B A hA', sideZeroProj_append_right true A B hB',
    sideZeroProj_of_none false A hA', sideZeroProj_of_none true B hB', Matrix.one_mul, Matrix.mul_one]
  unfold leftMap
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **(15.neutral) for a string whose letters of `F_R` come first**, from (15.neutral) for strings of one side. -/
theorem neutral_sorted {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (v : Tw → ℂ)
    (one : ∀ (b : Bool) (L : List FineLetter), (∀ l ∈ L, l.1 = b) →
      NeutralRelation (gradeZeroProj d L) (stringPass d c L) v)
    (A B : List FineLetter) (hA : ∀ l ∈ A, l.1 = true) (hB : ∀ l ∈ B, l.1 = false) :
    NeutralRelation (gradeZeroProj d (A ++ B)) (stringPass d c (A ++ B)) v := by
  refine neutral_of_intertwine (splitMat_unitary A B).1 (splitMat_unitary A B).2 (splitMat_natural c A B) ?_
  rw [gradeZeroProj_sorted A B hA hB, splitMat_conj]
  exact neutral_kron (gradeZeroProj_idem d A) (gradeZeroProj_idem d B) (one true A hA) (one false B hB)

end SymPlGH.Paper.Section15Steps
