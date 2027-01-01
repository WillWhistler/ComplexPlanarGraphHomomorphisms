module

public import SymPlGH.Paper.Section15GradeZeroRealisableTables
public import SymPlGH.Paper.Section15GradeZeroNumberedSums

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.29: the labels read on a string, and the running contraction

* `labelReadMat`: a family `B(x)` of matrices of a wire indexed by the labels of a side, as one map from the
  label wire beside the wire to the wire, `e_x ⊗ v ↦ B(x) v`.
* `placeRead_map`: **the label of a letter of the side `b` read on a string is realisable**: at the head the
  reader (on a dual letter after `dualTable`), at a later place the label wire led across the first letter
  by its passage.
* `runMat`, `runMat_map`: the running contraction of a word of label families, `K_[] = e₀^* ⊗ 1` and
  `K_{(du, B) :: w} = K_w (1 ⊗ B) (t_du ⊗ 1)`, realisable when every family of the word is.
* `labelExp_eq_runMat`: the contraction of the tables along the word is read off the running contraction,
  `labelExp ϑ 0 w ρ M = Σ_z ρ(z) K_w[z] M`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- A family of matrices of a wire indexed by the labels of a side, as one map `e_x ⊗ v ↦ B(x) v`. -/
def labelReadMat {κ Y : Type} (B : κ → Matrix Y Y ℂ) : Matrix Y (κ × Y) ℂ :=
  Matrix.of fun y p => B p.1 y p.2

theorem labelCross_eq (l : FineLetter) (b : Bool) : labelCross d l b = d.pass b l.1 := by
  unfold labelCross
  split_ifs
  · exact labelPassDual_pass l.1 b
  · rfl

theorem placeRead_map (b : Bool) : ∀ (L : List FineLetter) (i : ℕ), (∃ du, L[i]? = some (b, du)) →
    BankMap ((BankWire.code d b).tens (BankWire.string d L)) (BankWire.string d L)
      (labelReadMat (placeRead d L i b))
  | [], _, h => by
    obtain ⟨du, h⟩ := h
    simp at h
  | (c, du) :: L, 0, h => by
    obtain ⟨du', h⟩ := h
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl := letterRead_self d (c, du) 
    simp only at hl
    cases du
    · have k := ((readerM_map d c).tens (BankMap.id (BankWire.string d L))).assocIn
      refine k.congr ?_
      ext ⟨y, w⟩ ⟨x, y', w'⟩
      show fineLabel d c x y y' * (1 : Matrix (stringWire d L) (stringWire d L) ℂ) w w' =
        letterRead d (c, false) c x y y' * (1 : Matrix (stringWire d L) (stringWire d L) ℂ) w w'
      rw [hl]
      rfl
    · have k := ((((dualTable_map d c).tens (BankMap.id (BankWire.fine d c))).comp (readerM_map d c)).tens
        (BankMap.id (BankWire.string d L))).assocIn
      refine k.congr ?_
      ext ⟨y, w⟩ ⟨x, y', w'⟩
      show (readerM d c * (dualTable d c ⊗ₖ (1 : Matrix (fineWire d c) (fineWire d c) ℂ))) y (x, y') *
          (1 : Matrix (stringWire d L) (stringWire d L) ℂ) w w' =
        letterRead d (c, true) c x y y' * (1 : Matrix (stringWire d L) (stringWire d L) ℂ) w w'
      rw [hl]
      congr 1
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, readerM,
        dualTable, Matrix.of_apply, dualHead, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_true,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | (c, du) :: L, i + 1, h => by
    obtain ⟨du', h⟩ := h
    simp only [List.getElem?_cons_succ] at h
    have ih := placeRead_map b L i ⟨du', h⟩
    have g := (((pass_map d b c).tens (BankMap.id (BankWire.string d L))).assocOut.comp
      ((BankMap.id (BankWire.fine d c)).tens ih)).assocIn
    refine g.congr ?_
    ext ⟨f, w⟩ ⟨x, f', w'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, labelReadMat, Matrix.of_apply,
      _root_.id]
    show _ = (∑ y, (passageBlock (labelCross d (c, du) b) y x)ᴴ ⊗ₖ placeRead d L i b y) (f, w) (f', w')
    rw [labelCross_eq]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, passageBlock, pass_star,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single f (fun x1 _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

section Running

variable (b : Bool) (W : BankWire X)

/-- **The running contraction of a word of label families** on a wire `W`, the running label at the
input: `K_[] = e₀^* ⊗ 1`, `K_{(du, B) :: w} = K_w (1 ⊗ B) (t_du ⊗ 1)`. -/
def runMat : List (Bool × (Fin (fineCount d b) → Matrix W.T W.T ℂ)) → Matrix W.T (Fin (fineCount d b) × W.T) ℂ
  | [] => (1 : Matrix W.T W.T ℂ).submatrix _root_.id (Equiv.punitProd W.T) * (labelRow d b ⊗ₖ (1 : Matrix W.T W.T ℂ))
  | e :: w => runMat w * ((1 : Matrix (Fin (fineCount d b)) (Fin (fineCount d b)) ℂ) ⊗ₖ labelReadMat e.2) *
      (runTableMap d b e.1 ⊗ₖ (1 : Matrix W.T W.T ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm _root_.id

/-- The block of the running contraction at the running label `z`. -/
def runBlk (w : List (Bool × (Fin (fineCount d b) → Matrix W.T W.T ℂ))) (z : Fin (fineCount d b)) :
    Matrix W.T W.T ℂ :=
  Matrix.of fun y y' => runMat d b W w y (z, y')

theorem runMat_map : ∀ w : List (Bool × (Fin (fineCount d b) → Matrix W.T W.T ℂ)),
    (∀ e ∈ w, BankMap ((BankWire.code d b).tens W) W (labelReadMat e.2)) →
    BankMap ((BankWire.code d b).tens W) W (runMat d b W w)
  | [], _ => ((labelRow_map d b).tens (BankMap.id W)).comp (BankMap.id W).unitInL
  | e :: w, hw => by
    have ih := runMat_map w fun e' he' => hw e' (List.mem_cons_of_mem e he')
    have t := ((runTableMap_map d b e.1).tens (BankMap.id W)).assocOut
    exact t.comp (((BankMap.id (BankWire.code d b)).tens (hw e List.mem_cons_self)).comp ih)

theorem runBlk_nil (z : Fin (fineCount d b)) :
    runBlk d b W [] z = if z = fineZero d b then 1 else 0 := by
  ext y y'
  simp only [runBlk, runMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, labelRow, Fintype.univ_unit,
    Finset.sum_singleton]
  by_cases hz : z = fineZero d b <;> simp [hz, Matrix.one_apply, Equiv.punitProd]

theorem runBlk_cons (e : Bool × (Fin (fineCount d b) → Matrix W.T W.T ℂ))
    (w : List (Bool × (Fin (fineCount d b) → Matrix W.T W.T ℂ))) (z : Fin (fineCount d b)) :
    runBlk d b W (e :: w) z = ∑ x, ∑ g, runTableMap d b e.1 (g, x) z • (runBlk d b W w g * e.2 x) := by
  ext y y'
  simp only [runBlk, runMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, labelReadMat, Equiv.prodAssoc_symm_apply, _root_.id,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c₁ _ => mul_comm _ _

/-- **The contraction of the tables along a word is read off the running contraction.** -/
theorem labelExp_eq_runBlk : ∀ (w : List (Bool × (Fin (fineCount d b) → Matrix W.T W.T ℂ)))
    (ρ : Fin (fineCount d b) → ℂ) (M : Matrix W.T W.T ℂ),
    labelExp (fun a b' e => gradeTable d b a b' e) (fineZero d b) w ρ M = ∑ z, ρ z • (runBlk d b W w z * M)
  | [], ρ, M => by
    simp only [runBlk_nil, ite_mul, one_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  | e :: w, ρ, M => by
    show ∑ x, labelExp _ _ w (MagicUnitary.runOne _ _ (e.1, x) ρ) (e.2 x * M) = _
    simp only [labelExp_eq_runBlk w, runBlk_cons, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc,
      Matrix.mul_assoc, MagicUnitary.runOne, Finset.sum_smul, smul_smul, runTableMap_apply]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

end Running

end SymPlGH.Paper.Section15Steps
