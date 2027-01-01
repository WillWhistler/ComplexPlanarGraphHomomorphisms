module

public import SymPlGH.Evaluation.Odd.Record.MoritaWords
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.LiftedLetters

/-!
# Selected words along transport segments

Lemma 14.34 (along a strand from its start a
continuation keeps the position, two selections at one piece multiply by `Θ_iΘ_j = [i = j]Θ_i`,
and at a branch with the list `h` only the position `h_c(i)` survives on the output side),
Lemmas 14.24 and 13.27, Lemma 13.19.

The transported readers of a selected word (`selProj`) are, letter by letter, the reader of the
first letter followed by the selection of the rest after passing the reference past the first
letter (`selProj_cons`: `firstOn Θ_i * passOn c_a S`). A passed operator `c^{-1}(I ⊗ S)c` with `S`
commuting with left multiplication is a matrix of right actions of the reference on the first
letter (`passOn_apply`), so it commutes with every map that is right-linear on the first letter
(`firstOn_passOn_comm`). Hence:

* the transported readers commute with left multiplication (`selProj_leftLinear`) and with the right
  action of the word (`selProj_rightLin`), and are idempotent (`selProj_idem`);
* `α_h` conjugates the selection at the positions `i` into the selection at `h(i)`
  (`selProj_slotAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- `T ⊗ I_W` on `R ⊗ Y ⊗ W`, for `T` on `R ⊗ Y`. -/
def firstOn (T : Matrix (Λ × Y) (Λ × Y) 𝕜) (W : Type) [DecidableEq W] :
    Matrix (Λ × (Y × W)) (Λ × (Y × W)) 𝕜 :=
  Matrix.of fun p q => T (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- **The passed operator** `(c_Y^{-1} ⊗ I)(I_Y ⊗ S)(c_Y ⊗ I)` on `R ⊗ Y ⊗ W`, for `S` on `R ⊗ W`. -/
def passOn (P : RefPassage Λ Y 𝕜) (S : Matrix (Λ × W) (Λ × W) 𝕜) :
    Matrix (Λ × (Y × W)) (Λ × (Y × W)) 𝕜 :=
  passFirstInv P W * onSecond Y S * passFirst P W

omit [DecidableEq Λ] [DecidableEq Y] in
/-- The first-factor extension is multiplicative. -/
theorem firstOn_mul (T T' : Matrix (Λ × Y) (Λ × Y) 𝕜) :
    firstOn T W * firstOn T' W = firstOn (T * T') W := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp only [firstOn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- The inverse first-factor passage undoes the passage. -/
theorem passFirstInv_mul (P : RefPassage Λ Y 𝕜) : passFirstInv P W * passFirst P W = 1 := by
  ext ⟨u, y, w⟩ ⟨u₁, y₁, w₁⟩
  have h := congrFun (congrFun P.cinv_c (u, y)) (u₁, y₁)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
  simp only [passFirst, passFirstInv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  by_cases hw : w = w₁
  · subst hw
    simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← h]
  · simp [hw]

/-- The passage of a map is multiplicative. -/
theorem passOn_mul (P : RefPassage Λ Y 𝕜) (S S' : Matrix (Λ × W) (Λ × W) 𝕜) :
    passOn P S * passOn P S' = passOn P (S * S') := by
  unfold passOn
  rw [show passFirstInv P W * onSecond Y S * passFirst P W *
      (passFirstInv P W * onSecond Y S' * passFirst P W) =
      passFirstInv P W * onSecond Y S * (passFirst P W * passFirstInv P W) * onSecond Y S' *
        passFirst P W by simp only [Matrix.mul_assoc],
    passFirst_mul_inv, Matrix.mul_one, Matrix.mul_assoc (passFirstInv P W), onSecond_mul]

/-- The passage of the identity is the identity. -/
theorem passOn_one (P : RefPassage Λ Y 𝕜) : passOn P (1 : Matrix (Λ × W) (Λ × W) 𝕜) = 1 := by
  have h : onSecond Y (1 : Matrix (Λ × W) (Λ × W) 𝕜) = 1 := by
    ext ⟨y, p⟩ ⟨y', q⟩
    simp only [onSecond, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y = y' <;> simp [hy]
  rw [passOn, h, Matrix.mul_one, passFirstInv_mul]

/-- A passed operator in coordinates. -/
theorem passOn_apply_sum (P : RefPassage Λ Y 𝕜) (S : Matrix (Λ × W) (Λ × W) 𝕜) (i : Λ) (y : Y) (w : W) (b : Λ)
    (z : Y) (w' : W) :
    passOn P S (i, (y, w)) (b, (z, w')) =
      ∑ y₁, ∑ s, ∑ t, P.cinv (i, y) (y₁, s) * S (s, w) (t, w') * P.c (y₁, t) (b, z) := by
  simp only [passOn, passFirstInv, onSecond, passFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype W] in
/-- Renumbering both factors of the word of `T ⊗ I_W`. -/
theorem firstOn_submatrix_prod {Y' W' : Type} [DecidableEq W'] (T : Matrix (Λ × Y) (Λ × Y) 𝕜) (eY : Y' ≃ Y)
    (eW : W' ≃ W) :
    (firstOn T W).submatrix (Prod.map id (eY.prodCongr eW)) (Prod.map id (eY.prodCongr eW)) =
      firstOn (T.submatrix (Prod.map id eY) (Prod.map id eY)) W' := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp [firstOn, eW.injective.eq_iff]

/-- Renumbering both factors of the word of a passed operator. -/
theorem passOn_submatrix_prod {Y' W' : Type} [Fintype Y'] [DecidableEq Y'] [Fintype W'] [DecidableEq W']
    (P : RefPassage Λ Y 𝕜) (S : Matrix (Λ × W) (Λ × W) 𝕜) (eY : Y' ≃ Y) (eW : W' ≃ W) :
    (passOn P S).submatrix (Prod.map id (eY.prodCongr eW)) (Prod.map id (eY.prodCongr eW)) =
      passOn (P.reindex eY) (S.submatrix (Prod.map id eW) (Prod.map id eW)) := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp only [Matrix.submatrix_apply, Prod.map, id_eq, Equiv.prodCongr_apply]
  rw [passOn_apply_sum, passOn_apply_sum]
  exact (Fintype.sum_equiv eY _ _ fun _ => rfl).symm

omit [Fintype Λ] [DecidableEq Λ] [Fintype W] in
/-- `N ⊗ I` on a renumbered factor. -/
theorem kron_one_submatrix {W' : Type} [DecidableEq W'] (e : W' ≃ W) (N : Matrix Λ Λ 𝕜) :
    (N ⊗ₖ (1 : Matrix W' W' 𝕜)) = (N ⊗ₖ (1 : Matrix W W 𝕜)).submatrix (Prod.map id e) (Prod.map id e) := by
  ext ⟨i, w⟩ ⟨j, x⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

variable {R}

/-- **An operator commuting with left multiplication is a matrix of right multiplications**:
`S(t ⊗ w) = ∑_{w'} t σ(w', w) ⊗ w'`, `σ(w', w)` its entry at `1 ⊗ w`. -/
theorem eq_rightMul_of_leftLinear {laws : R.Laws} {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) (i : R.Reg) (w' : W) (b : R.Reg)
    (w : W) :
    S (i, w') (b, w) =
      rightMulR (R.regAlgebra laws) (fun t => ∑ u, R.unit u * S (t, w') (u, w)) i b := by
  have h : ∀ u, R.unit u * ((leftMulR (R.regAlgebra laws) (Pi.single b 1) ⊗ₖ (1 : Matrix W W L.K)) * S)
      (i, w') (u, w) = R.unit u * (S * (leftMulR (R.regAlgebra laws) (Pi.single b 1) ⊗ₖ
        (1 : Matrix W W L.K))) (i, w') (u, w) := by
    intro u; rw [hS]
  have hsum := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => h u
  simp only [kron_one_mul_apply'', mul_kron_one_apply', leftMulR_single, regAlgebra] at hsum
  have lhs : ∑ u, R.unit u * ∑ q, S (i, w') (q, w) * R.mul q (b, u) = S (i, w') (b, w) := by
    rw [sum_mul_sum_swap']
    calc ∑ q, ∑ u, R.unit u * (S (i, w') (q, w) * R.mul q (b, u))
          = ∑ q, S (i, w') (q, w) * ∑ u, R.unit u * R.mul q (b, u) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = S (i, w') (b, w) := by
            simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
  rw [← lhs, ← hsum]
  simp only [rightMulR, regAlgebra, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A passed operator is a matrix of right actions on the first letter.** -/
theorem passOn_apply {laws : R.Laws} (P : RefPassage R.Reg Y L.K)
    {S : Matrix (R.Reg × W) (R.Reg × W) L.K} (i : R.Reg) (y : Y) (w' : W) (b : R.Reg) (z : Y) (w : W)
    (σ : R.Reg → L.K) (hσ : ∀ s t, S (s, w') (t, w) = rightMulR (R.regAlgebra laws) σ s t) :
    passOn P S (i, (y, w')) (b, (z, w)) = passRightAct (R.regAlgebra laws) P σ (i, y) (b, z) := by
  rw [rightAct_apply]
  simp only [passOn, passFirstInv, onSecond, passFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hσ,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]

/-- **Right-linear maps on the first letter commute with passed operators.** -/
theorem firstOn_passOn_comm {laws : R.Laws} (P : RefPassage R.Reg Y L.K)
    {T : Matrix (R.Reg × Y) (R.Reg × Y) L.K}
    (hT : RightLin (R.regAlgebra laws) P P T) {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) :
    firstOn T W * passOn P S = passOn P S * firstOn T W := by
  ext ⟨i, y, w'⟩ ⟨b, z, w⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : R.Reg → L.K, ∀ s t, S (s, w') (t, w) = rightMulR (R.regAlgebra laws) σ s t :=
    ⟨_, fun s t => R.eq_rightMul_of_leftLinear hS s w' t w⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, firstOn, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [R.passOn_apply P _ _ _ _ _ _ σ hσ]
  have h := congrFun (congrFun (hT σ) (i, y)) (b, z)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h
  exact h

/-! ## The transported readers -/

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

omit [Fintype Y] [Fintype W] in
/-- `N ⊗ 1` on `Y × W` is the first-factor extension of `N ⊗ 1` on `Y`. -/
theorem kron_one_eq_firstOn (N : Matrix R.Reg R.Reg L.K) :
    (N ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) = firstOn (N ⊗ₖ (1 : Matrix Y Y L.K)) W := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp only [firstOn, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y = z <;> by_cases hw : w = x <;> simp [hy, hw]

/-- The passage of one letter as the reindexed passage of the one-letter word. -/
theorem refPassage_c_eq (laws : R.Laws) (a : Fin R.letters) :
    (R.refPassage laws a).c = (wordPassage (R.refPassage laws) [a]).c.submatrix
      (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.refl R.Reg))
      (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.prodPUnit _).symm) := by
  ext ⟨y, v⟩ ⟨u, z⟩
  rw [Matrix.submatrix_apply, wordPassage_c]
  simp [wordC, Matrix.of_apply]

/-- The inverse passage of a letter is its passage reindexed. -/
theorem refPassage_cinv_eq (laws : R.Laws) (a : Fin R.letters) :
    (R.refPassage laws a).cinv = (wordPassage (R.refPassage laws) [a]).cinv.submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.prodPUnit _).symm)
      (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.refl R.Reg)) := by
  ext ⟨u, z⟩ ⟨y, v⟩
  rw [Matrix.submatrix_apply, wordPassage_cinv]
  simp [wordCinv, Matrix.of_apply]

/-- **The readers are right-linear on their letter.** -/
theorem reader_rightLin_letter (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    RightLin (R.regAlgebra laws) (R.refPassage laws a) (R.refPassage laws a) (R.reader a i) := by
  have hY : ∀ z, passRightAct (R.regAlgebra laws) (R.refPassage laws a) z =
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) [a]) z).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.prodPUnit _).symm)
        (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.prodPUnit _).symm) :=
    fun z => passRightAct_reindex _ _ _ _ (R.refPassage_c_eq laws a) (R.refPassage_cinv_eq laws a) z
  have h := RightLin.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm hY hY
    (R.reader_rightLin laws a i)
  have e : (R.wordReader a i).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.prodPUnit _).symm)
      (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.prodPUnit _).symm) = R.reader a i := by
    ext p q; rfl
  rwa [e] at h

/-- The readers commute with left multiplication. -/
theorem reader_leftComm (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a))
    (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *
      R.reader a i = R.reader a i *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) := by
  have h := R.reader_twisted laws a i x
  rw [laws.slotAction_one, Matrix.one_mulVec] at h
  exact h.symm

/-- `selProj` of a nonempty word: the reader of the first letter and the passed selection of the
rest. -/
theorem selProj_cons (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) (rest : SelWord R) :
    selProj R laws (⟨a, i⟩ :: rest) =
      firstOn (R.reader a i) (WordIdx R.letterDim (SelWord.letters rest)) *
        passOn (R.refPassage laws a) (selProj R laws rest) := rfl

/-- **The transported readers commute with left multiplication.** -/
theorem selProj_leftLinear (laws : R.Laws) : ∀ (sw : SelWord R) (x : R.Reg → L.K),
    (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (SelWord.letters sw)) (WordIdx R.letterDim (SelWord.letters sw)) L.K)) *
      selProj R laws sw = selProj R laws sw * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (SelWord.letters sw)) (WordIdx R.letterDim (SelWord.letters sw)) L.K))
  | [], x => by simp [selProj]
  | ⟨a, i⟩ :: rest, x => by
      have hc : firstOn (leftMulR (R.regAlgebra laws) x ⊗ₖ
            (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) (WordIdx R.letterDim (SelWord.letters rest)) *
          passOn (R.refPassage laws a) (selProj R laws rest) =
          passOn (R.refPassage laws a) (selProj R laws rest) *
            firstOn (leftMulR (R.regAlgebra laws) x ⊗ₖ
              (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
              (WordIdx R.letterDim (SelWord.letters rest)) :=
        R.firstOn_passOn_comm _ (fun z => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _
          (R.passLeft_letter laws a) x z) (fun x' => selProj_leftLinear laws rest x')
      have e : (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim (SelWord.letters (⟨a, i⟩ :: rest)))
          (WordIdx R.letterDim (SelWord.letters (⟨a, i⟩ :: rest))) L.K)) =
          firstOn (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
            (WordIdx R.letterDim (SelWord.letters rest)) := R.kron_one_eq_firstOn _
      rw [selProj_cons, e, ← Matrix.mul_assoc, firstOn_mul,
        R.reader_leftComm laws a i x, ← firstOn_mul, Matrix.mul_assoc, hc, ← Matrix.mul_assoc]

/-! ## Transported readers at positions -/

/-- The reader of a letter at a position, zero off the slots of its sort. -/
def readerAt (a : Fin R.letters) (n : ℕ) :
    Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K :=
  if h : n < R.readerCount a then R.reader a ⟨n, h⟩ else 0

/-- The reader at a position is right linear for the passage of its letter. -/
theorem readerAt_rightLin (laws : R.Laws) (a : Fin R.letters) (n : ℕ) :
    RightLin (R.regAlgebra laws) (R.refPassage laws a) (R.refPassage laws a) (R.readerAt a n) := by
  unfold readerAt
  split_ifs with h
  · exact R.reader_rightLin_letter laws a _
  · intro z; simp

/-- The reader at a position commutes with the left action. -/
theorem readerAt_leftComm (laws : R.Laws) (a : Fin R.letters) (n : ℕ) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *
      R.readerAt a n = R.readerAt a n *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) := by
  unfold readerAt
  split_ifs with h
  · exact R.reader_leftComm laws a _ x
  · simp

/-- Readers at different positions are orthogonal idempotents. -/
theorem readerAt_mul (laws : R.Laws) (a : Fin R.letters) (n m : ℕ) :
    R.readerAt a n * R.readerAt a m = if n = m then R.readerAt a n else 0 := by
  unfold readerAt
  by_cases hn : n < R.readerCount a <;> by_cases hm : m < R.readerCount a
  · simp only [hn, hm, ↓reduceDIte, laws.reader_orth]
    by_cases e : n = m
    · subst e; simp
    · simp [e, Fin.ext_iff]
  · simp only [hn, hm, ↓reduceDIte, Matrix.mul_zero]
    split_ifs with e
    · exact absurd (e ▸ hn) hm
    · rfl
  · simp [hn]
  · simp [hn]

variable (R) in
/-- **The transported readers of a word at positions** `p` (position `p k` at the letter `k`):
the reader of the first letter, then the passed selection of the rest. -/
def selAt (laws : R.Laws) : (u : List (Fin R.letters)) → (ℕ → ℕ) →
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K
  | [], _ => 1
  | a :: u, p => firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) *
      passOn (R.refPassage laws a) (selAt laws u fun k => p (k + 1))

/-- The positions of a selected word. -/
def posOf (sw : SelWord R) (k : ℕ) : ℕ := (sw[k]?.map fun s => s.2.val).getD 0

/-- **The transported readers of a selected word are those at its positions.** -/
theorem selProj_eq_selAt (laws : R.Laws) : ∀ sw : SelWord R,
    selProj R laws sw = R.selAt laws (SelWord.letters sw) (R.posOf sw)
  | [] => rfl
  | ⟨a, i⟩ :: rest => by
      rw [selProj_cons]
      change _ = firstOn (R.readerAt a (R.posOf (⟨a, i⟩ :: rest) 0)) _ *
        passOn (R.refPassage laws a) (R.selAt laws (SelWord.letters rest) fun k => R.posOf (⟨a, i⟩ :: rest) (k + 1))
      have h0 : R.readerAt a (R.posOf (⟨a, i⟩ :: rest) 0) = R.reader a i := by
        simp [posOf, readerAt]
      have h1 : (fun k => R.posOf (⟨a, i⟩ :: rest) (k + 1)) = R.posOf rest := by
        funext k; simp [posOf]
      rw [h0, h1, selProj_eq_selAt laws rest]

/-- The selection at positions is left linear. -/
theorem selAt_leftLinear (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (x : R.Reg → L.K),
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      R.selAt laws u p = R.selAt laws u p *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))
  | [], p, x => by simp [selAt]
  | a :: u, p, x => by
      have hc := R.firstOn_passOn_comm (W := WordIdx R.letterDim u) (R.refPassage laws a)
        (T := leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
        (fun z => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_letter laws a) x z)
        (fun x' => selAt_leftLinear laws u (fun k => p (k + 1)) x')
      have e : (leftMulR (R.regAlgebra laws) x ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim (a :: u)) (WordIdx R.letterDim (a :: u)) L.K)) =
          firstOn (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K))
            (WordIdx R.letterDim u) := R.kron_one_eq_firstOn _
      simp only [selAt]
      rw [e, ← Matrix.mul_assoc, firstOn_mul, R.readerAt_leftComm laws a, ← firstOn_mul,
        Matrix.mul_assoc, hc, ← Matrix.mul_assoc]

/-- The selection at positions is right linear for the word passage. -/
theorem selAt_rightLin (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ),
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) u) (R.selAt laws u p)
  | [], p, z => by simp [selAt]
  | a :: u, p, z => by
      have hr : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (a :: u)) z =
          passOn (R.refPassage laws a)
            (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z) :=
        rightAct_cable_eq _ _ _ z
      have hl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z *
            (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) :=
        fun x => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_wordPassage laws _) x z
      simp only [selAt]
      rw [hr, Matrix.mul_assoc, passOn_mul, selAt_rightLin laws u _ z, ← passOn_mul,
        ← Matrix.mul_assoc, R.firstOn_passOn_comm _ (R.readerAt_rightLin laws a _) hl, Matrix.mul_assoc]

/-- Two position functions agree on the letters of a word. -/
def Agree (u : List (Fin R.letters)) (p q : ℕ → ℕ) : Prop := ∀ k < u.length, p k = q k

/-- **Products of transported readers** (`Θ_iΘ_j = [i = j]Θ_i` letter by letter). -/
theorem selAt_mul (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p q : ℕ → ℕ),
    R.selAt laws u p * R.selAt laws u q = by
      classical exact if R.Agree u p q then R.selAt laws u p else 0
  | [], p, q => by simp [selAt, Agree]
  | a :: u, p, q => by
      classical
      simp only [selAt]
      rw [show firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) *
            passOn (R.refPassage laws a) (R.selAt laws u fun k => p (k + 1)) *
          (firstOn (R.readerAt a (q 0)) (WordIdx R.letterDim u) *
            passOn (R.refPassage laws a) (R.selAt laws u fun k => q (k + 1))) =
          firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) *
            (passOn (R.refPassage laws a) (R.selAt laws u fun k => p (k + 1)) *
              firstOn (R.readerAt a (q 0)) (WordIdx R.letterDim u)) *
            passOn (R.refPassage laws a) (R.selAt laws u fun k => q (k + 1)) by
          simp only [Matrix.mul_assoc],
        ← R.firstOn_passOn_comm _ (R.readerAt_rightLin laws a _)
          (fun x => selAt_leftLinear laws u _ x),
        ← Matrix.mul_assoc, firstOn_mul, R.readerAt_mul laws, Matrix.mul_assoc, passOn_mul,
        selAt_mul laws u]
      have hA : R.Agree (a :: u) p q ↔ p 0 = q 0 ∧ R.Agree u (fun k => p (k + 1)) (fun k => q (k + 1)) := by
        constructor
        · intro h
          exact ⟨h 0 (by simp), fun k hk => h (k + 1) (by simp; omega)⟩
        · rintro ⟨h0, h⟩ k hk
          cases k with
          | zero => exact h0
          | succ k => exact h k (by simpa using hk)
      by_cases h0 : p 0 = q 0
      · by_cases h : R.Agree u (fun k => p (k + 1)) (fun k => q (k + 1))
        · simp [h0, h, hA]
        · have hn : ¬ R.Agree (a :: u) p q := fun h' => h (hA.mp h').2
          simp only [h0, h, hn, ↓reduceIte]
          have hz : passOn (R.refPassage laws a)
              (0 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
            ext p q; simp [passOn, onSecond, Matrix.mul_apply]
          rw [hz, Matrix.mul_zero]
      · have hn : ¬ R.Agree (a :: u) p q := fun h' => h0 (hA.mp h').1
        have hz : firstOn (0 : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K)
            (WordIdx R.letterDim u) = 0 := by
          ext p q; simp [firstOn]
        simp only [h0, hn, ↓reduceIte, hz, Matrix.zero_mul]

/-- The selection at positions is idempotent. -/
theorem selAt_idem (laws : R.Laws) (u : List (Fin R.letters)) (p : ℕ → ℕ) :
    R.selAt laws u p * R.selAt laws u p = R.selAt laws u p := by
  classical
  have hA : R.Agree u p p := fun _ _ => rfl
  rw [selAt_mul]
  simp [hA]

/-! ## Slot permutations move the positions -/

/-- The position of a slot moved by `h` on the sort of the letter (unchanged off the slots). -/
def moveAt (h : R.Perms) (a : Fin R.letters) (n : ℕ) : ℕ :=
  if hn : n < R.readerCount a then (R.readerAct h a ⟨n, hn⟩ : Fin (R.readerCount a)).val else n

/-- **Positions moved by a list** along a word (Lemma 13.27). -/
def movePos (h : R.Perms) : List (Fin R.letters) → (ℕ → ℕ) → ℕ → ℕ
  | [], p => p
  | a :: u, p => fun k => match k with
    | 0 => R.moveAt h a (p 0)
    | k + 1 => movePos h u (fun j => p (j + 1)) k

/-- Conjugating the reader at a position by a slot action moves it to the permuted position. -/
theorem readerAt_slotAction (laws : R.Laws) (h : R.Perms) (a : Fin R.letters) (n : ℕ) :
    (R.slotAction h ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) * R.readerAt a n =
      R.readerAt a (R.moveAt h a n) *
        (R.slotAction h ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) := by
  unfold readerAt moveAt
  by_cases hn : n < R.readerCount a
  · simp only [hn, ↓reduceDIte, Fin.is_lt, Fin.eta]
    exact laws.reader_slotAction a ⟨n, hn⟩ h
  · simp [hn]

variable {W : Type} [Fintype W] [DecidableEq W] in
omit [Fintype W] in
/-- The first-factor extension of `1 ⊗ N` is the second-factor action of `N ⊗ 1`. -/
theorem kronFirst_one_kron {Y : Type} [Fintype Y] [DecidableEq Y] (N : Matrix R.Reg R.Reg L.K) :
    kronFirst ((1 : Matrix Y Y L.K) ⊗ₖ N) W = onSecond Y (N ⊗ₖ (1 : Matrix W W L.K)) := by
  ext ⟨y, s, w⟩ ⟨y', t, w'⟩
  simp only [kronFirst, onSecond, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hy : y = y' <;> by_cases hw : w = w' <;> simp [hy, hw]

/-! ## Passages past operators on the first letter -/

section Shapes

variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- `M ⊗ I_W` in the shape of `passFirst`. -/
def passShape (M : Matrix (Y × R.Reg) (R.Reg × Y) L.K) (W : Type) [DecidableEq W] :
    Matrix (Y × (R.Reg × W)) (R.Reg × (Y × W)) L.K :=
  Matrix.of fun p q => M (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

omit [DecidableEq Y] [Fintype V'] [DecidableEq V'] in
/-- The passage shape of `M` times the first-factor extension of `T` is the passage shape of `M T`.
-/
theorem passShape_mul_firstOn (M : Matrix (Y × R.Reg) (R.Reg × Y) L.K) (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    passShape M Y' * firstOn T Y' = passShape (M * T) Y' := by
  ext ⟨y, s, w⟩ ⟨b, z, x⟩
  simp only [passShape, firstOn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

omit [DecidableEq Y] [Fintype V'] [DecidableEq V'] in
/-- The first-factor extension of `K` times the passage shape of `M` is the passage shape of `K M`.
-/
theorem kronFirst_mul_passShape (K : Matrix (Y × R.Reg) (Y × R.Reg) L.K)
    (M : Matrix (Y × R.Reg) (R.Reg × Y) L.K) :
    kronFirst K Y' * passShape M Y' = passShape (K * M) Y' := by
  ext ⟨y, s, w⟩ ⟨b, z, x⟩
  simp only [passShape, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

omit [Fintype V'] [DecidableEq V'] in
/-- The first passage of a word at one lift past an operator on the first factor: conjugated by the passage at
the lift on the other side. -/
theorem passFirst_firstOn_at (PB PF : RefPassage R.Reg Y L.K) (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    passFirst PB Y' * firstOn T Y' = kronFirst (PB.c * T * PF.cinv) Y' * passFirst PF Y' := by
  have eB : passFirst PB Y' = passShape PB.c Y' := rfl
  have eF : passFirst PF Y' = passShape PF.c Y' := rfl
  rw [eB, eF, passShape_mul_firstOn (R := R), kronFirst_mul_passShape (R := R), Matrix.mul_assoc _ PF.cinv,
    PF.cinv_c, Matrix.mul_one]

omit [Fintype V'] [DecidableEq V'] in
/-- The first-factor passage moves the first-factor extension of `T` to that of its conjugate. -/
theorem passFirst_firstOn (P : RefPassage R.Reg Y L.K) (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    passFirst P Y' * firstOn T Y' = kronFirst (P.c * T * P.cinv) Y' * passFirst P Y' :=
  passFirst_firstOn_at (R := R) P P T

omit [Fintype V'] [DecidableEq V'] in
/-- The first-factor passage moves the passage of `S` to the second-factor action of `S`. -/
theorem passFirst_passOn (P : RefPassage R.Reg Y L.K) (S : Matrix (R.Reg × Y') (R.Reg × Y') L.K) :
    passFirst P Y' * passOn P S = onSecond Y S * passFirst P Y' := by
  unfold passOn
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, passFirst_mul_inv, Matrix.one_mul]

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] in
/-- The first-factor extension of `T` times the first-factor action of `M` is that of `T M`. -/
theorem firstOn_mul_onFirst (T : Matrix (R.Reg × V) (R.Reg × V) L.K) (M : Matrix (R.Reg × V) (Y × R.Reg) L.K) :
    firstOn T V' * onFirst M V' = onFirst (T * M) V' := by
  ext ⟨i, v, w⟩ ⟨y, a, x⟩
  simp only [onFirst, firstOn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- An operator conjugated through passages from right-linear maps is of left-multiplication type. -/
theorem comm_rightMul_of_rightLin {laws : R.Laws} (PY : RefPassage R.Reg Y L.K) (PV : RefPassage R.Reg V L.K)
    {M : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hM : RightLin (R.regAlgebra laws) PY PV M) (z : R.Reg → L.K) :
    PV.c * M * PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) =
      ((1 : Matrix V V L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * (PV.c * M * PY.cinv) := by
  have h := hM z
  unfold passRightAct at h
  calc PV.c * M * PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z)
        = PV.c * (M * (PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * PY.c)) *
            PY.cinv := by
          simp only [Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one]
    _ = PV.c * (PV.cinv * ((1 : Matrix V V L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * PV.c * M) *
            PY.cinv := by rw [h]
    _ = _ := by
          simp only [← Matrix.mul_assoc, PV.c_cinv, Matrix.one_mul]

end Shapes

/-! ## Matrices on the reference passing a letter from one lift to another -/

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- **A matrix on the reference passing from one passage to another passes the first passage of a word.** -/
theorem passFirst_twist {PB PF : RefPassage R.Reg Y L.K} {φ : Matrix R.Reg R.Reg L.K}
    (hP : PB.c * (φ ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c) :
    passFirst PB W * firstOn (φ ⊗ₖ (1 : Matrix Y Y L.K)) W =
      onSecond Y (φ ⊗ₖ (1 : Matrix W W L.K)) * passFirst PF W := by
  rw [passFirst_firstOn_at (R := R), hP, Matrix.mul_assoc, PF.c_cinv, Matrix.mul_one, R.kronFirst_one_kron]

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- **A matrix on the reference passing from one passage to another passes a passed operator** (the passage `PF`
of a letter at one lift, `PB` at another). -/
theorem firstOn_twist_passOn {PB PF : RefPassage R.Reg Y L.K} {φ : Matrix R.Reg R.Reg L.K}
    (hP : PB.c * (φ ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c)
    {S S' : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : (φ ⊗ₖ (1 : Matrix W W L.K)) * S = S' * (φ ⊗ₖ (1 : Matrix W W L.K))) :
    firstOn (φ ⊗ₖ (1 : Matrix Y Y L.K)) W * passOn PF S = passOn PB S' * firstOn (φ ⊗ₖ (1 : Matrix Y Y L.K)) W := by
  have hinv : firstOn (φ ⊗ₖ (1 : Matrix Y Y L.K)) W * passFirstInv PF W =
      passFirstInv PB W * onSecond Y (φ ⊗ₖ (1 : Matrix W W L.K)) := by
    calc firstOn (φ ⊗ₖ (1 : Matrix Y Y L.K)) W * passFirstInv PF W
          = passFirstInv PB W * (passFirst PB W * firstOn (φ ⊗ₖ (1 : Matrix Y Y L.K)) W) *
              passFirstInv PF W := by
            rw [← Matrix.mul_assoc (passFirstInv PB W), passFirstInv_mul, Matrix.one_mul]
      _ = _ := by
            rw [R.passFirst_twist hP, Matrix.mul_assoc, Matrix.mul_assoc, passFirst_mul_inv, Matrix.mul_one]
  unfold passOn
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.mul_assoc (passFirstInv PB W), onSecond_mul, hS,
    ← onSecond_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← R.passFirst_twist hP]
  simp only [Matrix.mul_assoc]

end RecordDatum

/-! ## Transported readers at lifts -/

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The reader of an untyped letter at a lift at a position**: the reader of its typed letter. -/
def readerAtL (l : H) (a : Fin n) (k : ℕ) : Matrix (R.Reg × Fin (T.dim a)) (R.Reg × Fin (T.dim a)) L.K :=
  (R.readerAt (T.lo l a) k).submatrix (Prod.map id (T.letterEquiv l a).symm) (Prod.map id (T.letterEquiv l a).symm)

/-- **The transported readers of an untyped word at a lift at positions** (Lemma 14.34 in the labelled frame):
those of its typed word, every letter at its own lift. -/
def selAtL (laws : R.Laws) (u : List (Fin n)) (l : H) (p : ℕ → ℕ) :
    Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) L.K :=
  (R.selAt laws (T.word u l) p).submatrix (Prod.map id (T.wordEquiv u l).symm) (Prod.map id (T.wordEquiv u l).symm)

/-- The lifted selection on the empty word is the identity. -/
theorem selAtL_nil (laws : R.Laws) (l : H) (p : ℕ → ℕ) : T.selAtL laws [] l p = 1 := by
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp [selAtL, word, wordEquiv, RecordDatum.selAt, Matrix.one_apply]

/-- **The transported readers of a word at a lift**: the reader of its first letter at the lift, then the passed
selection of the rest at the lift after the letter. -/
theorem selAtL_cons (laws : R.Laws) (a : Fin n) (u : List (Fin n)) (l : H) (p : ℕ → ℕ) :
    T.selAtL laws (a :: u) l p = firstOn (T.readerAtL l a (p 0)) (WordIdx T.dim u) *
      passOn (T.passage laws l a) (T.selAtL laws u (T.σ a * l) fun k => p (k + 1)) := by
  change ((firstOn (R.readerAt (T.lo l a) (p 0)) (WordIdx R.letterDim (T.word u (T.σ a * l))) *
      passOn (R.refPassage laws (T.lo l a)) (R.selAt laws (T.word u (T.σ a * l)) fun k => p (k + 1))).submatrix
        (⇑((Equiv.refl R.Reg).prodCongr ((T.letterEquiv l a).symm.prodCongr (T.wordEquiv u (T.σ a * l)).symm)))
        (⇑((Equiv.refl R.Reg).prodCongr ((T.letterEquiv l a).symm.prodCongr (T.wordEquiv u (T.σ a * l)).symm)))) = _
  rw [← Matrix.submatrix_mul_equiv _ _ _
    ((Equiv.refl R.Reg).prodCongr ((T.letterEquiv l a).symm.prodCongr (T.wordEquiv u (T.σ a * l)).symm)) _]
  exact congrArg₂ (· * ·) (firstOn_submatrix_prod _ _ _) (passOn_submatrix_prod _ _ _ _)

/-- The transported readers at a lift commute with the right action of the word at the lift. -/
theorem selAtL_rightLin (laws : R.Laws) (u : List (Fin n)) (l : H) (p : ℕ → ℕ) :
    RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) (wordPassageAt T.σ (T.passage laws) u l)
      (T.selAtL laws u l p) := by
  rw [T.wordPassageAt_eq_reindex laws u l]
  exact RightLin.reindex (T.wordEquiv u l).symm (T.wordEquiv u l).symm
    (fun z => passRightAct_reindex _ _ _ _ rfl rfl z) (fun z => passRightAct_reindex _ _ _ _ rfl rfl z)
    (R.selAt_rightLin laws (T.word u l) p)

/-- The transported readers at a lift commute with left multiplication. -/
theorem selAtL_leftLinear (laws : R.Laws) (u : List (Fin n)) (l : H) (p : ℕ → ℕ) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) * T.selAtL laws u l p =
      T.selAtL laws u l p *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
  rw [kron_one_submatrix (T.wordEquiv u l).symm]
  unfold selAtL
  rw [show (Prod.map id ⇑(T.wordEquiv u l).symm : R.Reg × WordIdx T.dim u → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) from rfl, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, R.selAt_leftLinear laws]

/-- The transported readers at a lift are idempotent. -/
theorem selAtL_idem (laws : R.Laws) (u : List (Fin n)) (l : H) (p : ℕ → ℕ) :
    T.selAtL laws u l p * T.selAtL laws u l p = T.selAtL laws u l p := by
  unfold selAtL
  rw [show (Prod.map id ⇑(T.wordEquiv u l).symm : R.Reg × WordIdx T.dim u → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) from rfl, Matrix.submatrix_mul_equiv, R.selAt_idem laws]

/-- Lifted readers at different positions are orthogonal idempotents. -/
theorem readerAtL_mul (laws : R.Laws) (l : H) (a : Fin n) (k m : ℕ) :
    T.readerAtL l a k * T.readerAtL l a m = if k = m then T.readerAtL l a k else 0 := by
  unfold readerAtL
  rw [show (Prod.map id ⇑(T.letterEquiv l a).symm : R.Reg × Fin (T.dim a) → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.letterEquiv l a).symm) from rfl, Matrix.submatrix_mul_equiv,
    R.readerAt_mul laws]
  split_ifs <;> simp

/-- The reader of an untyped letter at a lift at one of its slots is its typed reader there. -/
theorem readerAtL_eq_liftedReader {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (l : H) (a : Fin n) (k : ℕ) (hk : k < readers a) :
    T.readerAtL l a k = (T.liftedReader readers hreaders l a ⟨k, hk⟩).submatrix
      (Prod.map id (Equiv.prodPUnit (Fin (T.dim a))).symm) (Prod.map id (Equiv.prodPUnit (Fin (T.dim a))).symm) := by
  have hk' : k < R.readerCount (T.lo l a) := by rw [hreaders]; exact hk
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [readerAtL, liftedReader, RecordDatum.readerAt, hk', ↓reduceDIte, Matrix.submatrix_apply, Prod.map,
    id_eq, RecordDatum.wordReader]
  rfl

/-- **The reader of a twisted letter at two lifts** (the reader square of the twist at a position). -/
theorem readerAtL_twist {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
    {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (hR : TwistsReaders A T readers hreaders)
    (b d : H) (a : Fin n) (k : ℕ) :
    (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) * T.readerAtL b a k =
      T.readerAtL d a k * (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) := by
  by_cases hk : k < readers a
  · rw [T.readerAtL_eq_liftedReader hreaders b a k hk, T.readerAtL_eq_liftedReader hreaders d a k hk,
      kron_one_submatrix (W := WordIdx T.dim [a]) (Equiv.prodPUnit (Fin (T.dim a))).symm,
      show (Prod.map id ⇑(Equiv.prodPUnit (Fin (T.dim a))).symm : R.Reg × Fin (T.dim a) → _) =
        ⇑((Equiv.refl R.Reg).prodCongr (Equiv.prodPUnit (Fin (T.dim a))).symm) from rfl,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hR a b d ⟨k, hk⟩]
  · have hb : ¬ k < R.readerCount (T.lo b a) := by rw [hreaders]; exact hk
    have hd : ¬ k < R.readerCount (T.lo d a) := by rw [hreaders]; exact hk
    simp [readerAtL, RecordDatum.readerAt, hb, hd]

/-- `α_h` moves the reader of a typed letter at a lift to the moved position. -/
theorem readerAtL_slotAction (laws : R.Laws) (h : R.Perms) (l : H) (a : Fin n) (k : ℕ) :
    (R.slotAction h ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) * T.readerAtL l a k =
      T.readerAtL l a (R.moveAt h (T.lo l a) k) *
        (R.slotAction h ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) := by
  rw [kron_one_submatrix (T.letterEquiv l a).symm]
  unfold readerAtL
  rw [show (Prod.map id ⇑(T.letterEquiv l a).symm : R.Reg × Fin (T.dim a) → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.letterEquiv l a).symm) from rfl, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, R.readerAt_slotAction laws]

/-- **A stored list moves the transported readers** (Lemma 13.27, in the
labelled frame): `α_h A_t`, `t = d⁻¹ b`, carries the readers of a word at the lift `b` at the positions `p` to its
readers at the lift `d` at the positions moved by `h` on the sorts of the typed letters at `d`. -/
theorem selAtL_twist {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    {laws : R.Laws} (hT : TwistsLetters A T laws) {readers : Fin n → ℕ}
    {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (hR : TwistsReaders A T readers hreaders)
    (h : R.Perms) (t : H) :
    ∀ (u : List (Fin n)) (b d : H), d⁻¹ * b = t → ∀ p : ℕ → ℕ,
      ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) * T.selAtL laws u b p =
        T.selAtL laws u d (R.movePos h (T.word u d) p) *
          ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))
  | [], b, d, _, p => by rw [T.selAtL_nil, T.selAtL_nil, Matrix.mul_one, Matrix.one_mul]
  | a :: u, b, d, hbd, p => by
      have e : ((R.slotAction h * A t) ⊗ₖ
          (1 : Matrix (WordIdx T.dim (a :: u)) (WordIdx T.dim (a :: u)) L.K)) =
          firstOn ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
            (WordIdx T.dim u) := R.kron_one_eq_firstOn _
      have hread : ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) *
          T.readerAtL b a (p 0) =
          T.readerAtL d a (R.moveAt h (T.lo d a) (p 0)) *
            ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) := by
        rw [← Matrix.mul_one (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K), Matrix.mul_kronecker_mul,
          Matrix.mul_assoc, ← hbd, T.readerAtL_twist hR b d a, ← Matrix.mul_assoc,
          T.readerAtL_slotAction laws h d a, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hpass : (T.passage laws d a).c *
          ((R.slotAction h * A t) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) =
          ((1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K) ⊗ₖ (R.slotAction h * A t)) * (T.passage laws b a).c := by
        have hp := passesAt_twistLetter hT hA a b d h
        rw [hbd] at hp
        exact (passesAt_iff _ _ _).mp hp
      have ih := selAtL_twist hA hT hR h t u (T.σ a * b) (T.σ a * d)
        (by rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, hbd]) fun k => p (k + 1)
      have hm : (fun k => R.movePos h (T.word (a :: u) d) p (k + 1)) =
          R.movePos h (T.word u (T.σ a * d)) (fun k => p (k + 1)) := rfl
      rw [T.selAtL_cons, T.selAtL_cons, e, ← Matrix.mul_assoc, firstOn_mul, hread, ← firstOn_mul,
        Matrix.mul_assoc, R.firstOn_twist_passOn hpass ih, ← Matrix.mul_assoc]
      rfl

/-! ## Maps keeping the selected parts at lifts -/

/-- **A map keeps the selected parts at lifts**: it maps the selected part of its input word at the lift `l` and the
positions `p` into the selected part of its output word at the lift `l'` and the positions `q`. -/
def SelMapL (laws : R.Laws) {u v : List (Fin n)} (X : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (l : H) (p : ℕ → ℕ) (l' : H) (q : ℕ → ℕ) : Prop :=
  T.selAtL laws v l' q * (X * T.selAtL laws u l p) = X * T.selAtL laws u l p

/-- Lifted selection maps compose. -/
theorem SelMapL.comp {laws : R.Laws} {u v w : List (Fin n)}
    {X : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K}
    {X' : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim v) L.K} {l l' l'' : H} {p q r : ℕ → ℕ}
    (h : T.SelMapL laws X l p l' q) (h' : T.SelMapL laws X' l' q l'' r) : T.SelMapL laws (X' * X) l p l'' r := by
  unfold SelMapL at *
  have e : X' * X * T.selAtL laws u l p = X' * T.selAtL laws v l' q * (X * T.selAtL laws u l p) := by
    calc X' * X * T.selAtL laws u l p = X' * (X * T.selAtL laws u l p) := Matrix.mul_assoc _ _ _
      _ = X' * (T.selAtL laws v l' q * (X * T.selAtL laws u l p)) := by rw [h]
      _ = _ := (Matrix.mul_assoc _ _ _).symm
  rw [e, ← Matrix.mul_assoc (T.selAtL laws w l'' r), h']

/-- The identity is a lifted selection map. -/
theorem selMapL_one (laws : R.Laws) (u : List (Fin n)) (l : H) (p : ℕ → ℕ) :
    T.SelMapL laws (1 : Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) L.K) l p l p := by
  unfold SelMapL
  simp only [Matrix.one_mul, selAtL_idem]

/-- **The readers keep the selected parts at a lift**: a reader at `i` with any input position. -/
theorem selMapL_liftedReader (laws : R.Laws) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (l : H) (a : Fin n) (i : Fin (readers a))
    (p q : ℕ → ℕ) (hq : q 0 = i.val) : T.SelMapL laws (T.liftedReader readers hreaders l a i) l p l q := by
  have hsel : ∀ r : ℕ → ℕ, T.selAtL laws [a] l r = firstOn (T.readerAtL l a (r 0)) Unit := by
    intro r
    rw [T.selAtL_cons, T.selAtL_nil, passOn_one, Matrix.mul_one]
  have hw : T.liftedReader readers hreaders l a i = firstOn (T.readerAtL l a (q 0)) Unit := by
    have hi : q 0 < R.readerCount (T.lo l a) := by rw [hreaders, hq]; exact i.isLt
    ext ⟨b, y, ⟨⟩⟩ ⟨c, z, ⟨⟩⟩
    simp only [liftedReader, firstOn, readerAtL, RecordDatum.readerAt, hi, ↓reduceDIte, Matrix.submatrix_apply,
      Matrix.of_apply, Prod.map, id_eq, RecordDatum.wordReader, ite_true, mul_one]
    congr 1
    ext
    simp [hq]
  unfold SelMapL
  rw [hsel, hsel, hw, ← Matrix.mul_assoc, firstOn_mul, T.readerAtL_mul laws]
  simp

end LiftedLetters

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The transported readers of the datum at the trivial lifts -/

/-- The lifted reader of the trivial letters is the reader. -/
theorem readerAtL_trivial (l : Unit) (a : Fin R.letters) (k : ℕ) :
    R.trivialLetters.readerAtL l a k = R.readerAt a k := rfl

/-- **At the trivial lifts the transported readers are those of the datum.** -/
theorem selAtL_trivial (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (l : Unit) (p : ℕ → ℕ),
    R.trivialLetters.selAtL laws u l p = R.selAt laws u p
  | [], l, p => by rw [LiftedLetters.selAtL_nil]; rfl
  | a :: u, l, p => by
      rw [LiftedLetters.selAtL_cons, selAtL_trivial laws u, readerAtL_trivial, trivialLetters_passage]
      rfl

/-- **`α_h` moves the transported readers to the moved positions** (Lemma 13.27: `α_g γ_i = γ_{g(i)}`,
and the passages intertwine `α_g`). -/
theorem selAt_slotAction (laws : R.Laws) (h : R.Perms) (u : List (Fin R.letters)) (p : ℕ → ℕ) :
    (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * R.selAt laws u p =
      R.selAt laws u (R.movePos h u p) *
        (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
  have hx := R.trivialLetters.selAtL_twist (twistLaws_one R) (twistsLetters_trivial (R := R) laws)
    (twistsReaders_trivial (R := R)) h () u () () rfl p
  rw [selAtL_trivial, selAtL_trivial, trivialLetters_word, Matrix.mul_one] at hx
  exact hx

/-! ## Nodes keeping the selected parts -/

variable (R) in
/-- **A map keeps the selected parts**: it maps the selected part of its input word at the positions
`p` into the selected part of its output word at the positions `q`. -/
def SelMap (laws : R.Laws) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p q : ℕ → ℕ) : Prop :=
  R.selAt laws v q * (X * R.selAt laws u p) = X * R.selAt laws u p

/-- At the trivial lifts, keeping the selected parts at lifts is keeping them. -/
theorem selMap_iff_trivial (laws : R.Laws) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p q : ℕ → ℕ) :
    R.SelMap laws X p q ↔ R.trivialLetters.SelMapL laws X () p () q := by
  unfold SelMap LiftedLetters.SelMapL
  rw [selAtL_trivial, selAtL_trivial]

/-- Selection maps compose. -/
theorem SelMap.comp {laws : R.Laws} {u v w : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {X' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K} {p q r : ℕ → ℕ}
    (h : R.SelMap laws X p q) (h' : R.SelMap laws X' q r) : R.SelMap laws (X' * X) p r :=
  (R.selMap_iff_trivial laws _ p r).mpr (LiftedLetters.SelMapL.comp R.trivialLetters
    ((R.selMap_iff_trivial laws X p q).mp h) ((R.selMap_iff_trivial laws X' q r).mp h'))

/-- **Readers keep the selected parts**: a reader at `i` with any input position. -/
theorem selMap_wordReader (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) (p q : ℕ → ℕ)
    (hq : q 0 = i.val) : R.SelMap laws (R.wordReader a i) p q :=
  (R.selMap_iff_trivial laws _ p q).mpr
    (R.trivialLetters.selMapL_liftedReader laws R.readerCount (fun _ _ => rfl) () a i p q hq)

variable (R) in
/-- **A transport**: the map carries the selection at the positions `p` of its input word to the
selection at the positions `q` of its output word (Lemma 14.24: a letter keeps its position through
a gate; Lemma 13.27: across a branch the position moves by the list). -/
def Transports (laws : R.Laws) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p q : ℕ → ℕ) : Prop :=
  X * R.selAt laws u p = R.selAt laws v q * X

/-- A transport is a selection map. -/
theorem Transports.selMap {laws : R.Laws} {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {p q : ℕ → ℕ}
    (h : R.Transports laws X p q) : R.SelMap laws X p q := by
  unfold SelMap
  rw [h, ← Matrix.mul_assoc, selAt_idem]

/-- **Two selections on one strand through a transport are orthogonal unless the positions are
carried** (Lemma 14.34; two selections at one piece multiply by `Θ_iΘ_j = [i = j]Θ_i`). -/
theorem Transports.vanish {laws : R.Laws} {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {p q r : ℕ → ℕ}
    (h : R.Transports laws X p q) (hn : ¬ R.Agree v r q) :
    R.selAt laws v r * X * R.selAt laws u p = 0 := by
  classical
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, selAt_mul]
  simp [hn]

/-- Transports compose. -/
theorem Transports.comp {laws : R.Laws} {u v w : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {X' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K} {p q r : ℕ → ℕ}
    (h : R.Transports laws X p q) (h' : R.Transports laws X' q r) : R.Transports laws (X' * X) p r := by
  unfold Transports at *
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc]

/-! ## The tensor rule keeps the selected parts -/

section TensorSel

variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- **The tensor rule at two lifts keeps the selected parts** (Lemma 14.34 at a tensor node; Lemmas 13.27 and 13.25): if
the first map keeps them from the input positions moved by the stored list `φ` of the second branch, the left word
passed forward by `PF` and back by `PB` with `PB^{-1}(1 ⊗ φ)PF = φ ⊗ 1`, and the second map keeps them, the tensor rule
keeps the concatenated selections. -/
theorem tensorConjAt_sel (laws : R.Laws) (PF PB : RefPassage R.Reg Y L.K) (PV : RefPassage R.Reg V L.K)
    {φ ψ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (hψ : φ * ψ = 1) (hψ' : ψ * φ = 1)
    (hrel : PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c = φ ⊗ₖ (1 : Matrix Y Y L.K))
    {Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} {X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K}
    {Ts Ths : Matrix (R.Reg × Y) (R.Reg × Y) L.K} {Tq : Matrix (R.Reg × V) (R.Reg × V) L.K}
    {St : Matrix (R.Reg × Y') (R.Reg × Y') L.K} {Sq : Matrix (R.Reg × V') (R.Reg × V') L.K}
    (hTs : RightLin (R.regAlgebra laws) PF PF Ts) (hThs : RightLin (R.regAlgebra laws) PB PB Ths)
    (hconj : (φ ⊗ₖ (1 : Matrix Y Y L.K)) * Ts = Ths * (φ ⊗ₖ (1 : Matrix Y Y L.K)))
    (hUf : RightLin (R.regAlgebra laws) PB PV (atUnit (R.regAlgebra laws) Z))
    (hUg : R.TwistedBy laws φ (atUnit (R.regAlgebra laws) X))
    (hSq : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K)) * Sq =
      Sq * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K)))
    (sf : Tq * (atUnit (R.regAlgebra laws) Z * Ths) = atUnit (R.regAlgebra laws) Z * Ths)
    (sg : Sq * (atUnit (R.regAlgebra laws) X * St) = atUnit (R.regAlgebra laws) X * St) :
    (firstOn Tq V' * passOn PV Sq) * (tensorConjAt (R.regAlgebra laws) PF PB Z X * (firstOn Ts Y' * passOn PF St)) =
      tensorConjAt (R.regAlgebra laws) PF PB Z X * (firstOn Ts Y' * passOn PF St) := by
  obtain ⟨Uf, hUfd⟩ : ∃ U, U = atUnit (R.regAlgebra laws) Z := ⟨_, rfl⟩
  obtain ⟨Ug, hUgd⟩ : ∃ U, U = atUnit (R.regAlgebra laws) X := ⟨_, rfl⟩
  rw [← hUfd] at hUf sf
  rw [← hUgd] at hUg sg
  -- `K = c_F T_s c_F^{-1}` is of left-multiplication type
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Y × R.Reg) (Y × R.Reg) L.K, K = PF.c * Ts * PF.cinv := ⟨_, rfl⟩
  have hKc : ∀ z, K * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) =
      ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * K := by
    rw [hK]; exact R.comm_rightMul_of_rightLin PF PF hTs
  have hKw := eq_leftType_of_comm_rightMul (R.regAlgebra laws) hKc
  obtain ⟨w, hwd⟩ : ∃ w : Y → Y → R.Reg → L.K, w = fun v y t => ∑ u, R.unit u * K (v, t) (y, u) :=
    ⟨_, rfl⟩
  have hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * R.mul v (t, s) := by
    intro y' v y s; rw [hwd]; exact hKw y' v y s
  obtain ⟨Kh, hKhd⟩ : ∃ Kh : Matrix (Y × R.Reg) (Y × R.Reg) L.K,
      Kh = Matrix.of fun p q => ∑ t, (φ *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) := ⟨_, rfl⟩
  -- the inverse forward passage through the backward one: `c_F^{-1} = (ψ ⊗ 1) c_B^{-1} (1 ⊗ φ)`
  have hFinv : PF.cinv = (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) := by
    have h1 : (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc PB.cinv, hrel, ← Matrix.mul_kronecker_mul, hψ',
        Matrix.mul_one, Matrix.one_kronecker_one]
    calc PF.cinv = ((ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c) * PF.cinv := by
          rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc _ PF.c, PF.c_cinv, Matrix.mul_one]
  -- `c_B^{-1} K^φ = T_{φ s} c_B^{-1}`
  have hKh : PB.cinv * Kh = Ths * PB.cinv := by
    have hc := R.leftType_conj laws hφ hψ w hw
    rw [← hKhd] at hc
    calc PB.cinv * Kh
          = PB.cinv * (((1 : Matrix Y Y L.K) ⊗ₖ φ) * (PF.c * Ts * PF.cinv) * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
            rw [hc, hK]
      _ = (PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c) * Ts * (PF.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
            simp only [Matrix.mul_assoc]
      _ = Ths * (φ ⊗ₖ (1 : Matrix Y Y L.K)) * (PF.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by rw [hrel, hconj]
      _ = Ths * ((φ ⊗ₖ (1 : Matrix Y Y L.K)) * (ψ ⊗ₖ (1 : Matrix Y Y L.K))) * PB.cinv *
            (((1 : Matrix Y Y L.K) ⊗ₖ φ) * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
            rw [hFinv]; simp only [Matrix.mul_assoc]
      _ = Ths * PB.cinv := by
            simp only [← Matrix.mul_kronecker_mul, hψ, Matrix.one_kronecker_one, Matrix.mul_one]
  -- the tensor rule on the selected input
  have hin : tensorConjAt (R.regAlgebra laws) PF PB Z X * (firstOn Ts Y' * passOn PF St) =
      onFirst (Uf * Ths * PB.cinv) V' * onSecond Y (Ug * St) * passFirst PF Y' := by
    have e1 := passFirst_firstOn (R := R) (Y' := Y') PF Ts
    rw [← hK] at e1
    have e2 := R.onSecond_kronFirst_twistedBy (Y' := Y') hUg w hw
    rw [← hKhd] at e2
    calc tensorConjAt (R.regAlgebra laws) PF PB Z X * (firstOn Ts Y' * passOn PF St)
          = onFirst (Uf * PB.cinv) V' * onSecond Y Ug * (passFirst PF Y' * firstOn Ts Y') *
              passOn PF St := by
            rw [tensorConjAt_eq, ← hUfd, ← hUgd]; simp only [Matrix.mul_assoc]
      _ = onFirst (Uf * PB.cinv) V' * (onSecond Y Ug * kronFirst K Y') *
              (passFirst PF Y' * passOn PF St) := by
            rw [e1]; simp only [Matrix.mul_assoc]
      _ = onFirst (Uf * PB.cinv) V' * (kronFirst Kh V' * onSecond Y Ug) *
              (onSecond Y St * passFirst PF Y') := by
            rw [e2, passFirst_passOn (R := R)]
      _ = onFirst (Uf * PB.cinv * Kh) V' * (onSecond Y Ug * onSecond Y St) * passFirst PF Y' := by
            rw [← R.onFirst_mul_kronFirst]; simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [onSecond_mul, Matrix.mul_assoc Uf, hKh, ← Matrix.mul_assoc]
  -- the selected output commutes past the first factor
  have hM : RightLin (R.regAlgebra laws) PB PV (Uf * Ths) := hUf.mul hThs
  have hTc := R.comm_rightMul_of_rightLin PB PV hM
  have hTw := eq_leftType_of_comm_rightMul (R.regAlgebra laws) hTc
  have hpass : passOn PV Sq * onFirst (Uf * Ths * PB.cinv) V' =
      onFirst (Uf * Ths * PB.cinv) V' * onSecond Y Sq := by
    have e3 := onSecond_kronFirst_comm (V' := V') (R.regAlgebra laws) _ (fun v a y b => hTw v a y b) hSq
    have e4 := passFirst_onFirst (V' := V') PV (PV.c * (Uf * Ths) * PB.cinv)
    have hT' : PV.c * (Uf * Ths * PB.cinv) = PV.c * (Uf * Ths) * PB.cinv := by
      simp only [Matrix.mul_assoc]
    have hT'' : PV.cinv * (PV.c * (Uf * Ths) * PB.cinv) = Uf * Ths * PB.cinv := by
      simp only [← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
    rw [hT''] at e4
    calc passOn PV Sq * onFirst (Uf * Ths * PB.cinv) V'
          = passFirstInv PV V' * onSecond V Sq * (passFirst PV V' * onFirst (Uf * Ths * PB.cinv) V') := by
            unfold passOn; simp only [Matrix.mul_assoc]
      _ = passFirstInv PV V' * (onSecond V Sq * kronFirst (PV.c * (Uf * Ths) * PB.cinv) V') := by
            rw [passFirst_mul_onFirst, hT', Matrix.mul_assoc]
      _ = passFirstInv PV V' * kronFirst (PV.c * (Uf * Ths) * PB.cinv) V' * onSecond Y Sq := by
            rw [e3, ← Matrix.mul_assoc]
      _ = _ := by rw [← e4]
  rw [hin]
  calc firstOn Tq V' * passOn PV Sq *
        (onFirst (Uf * Ths * PB.cinv) V' * onSecond Y (Ug * St) * passFirst PF Y')
        = firstOn Tq V' * (passOn PV Sq * onFirst (Uf * Ths * PB.cinv) V') * onSecond Y (Ug * St) *
            passFirst PF Y' := by simp only [Matrix.mul_assoc]
    _ = firstOn Tq V' * onFirst (Uf * Ths * PB.cinv) V' * (onSecond Y Sq * onSecond Y (Ug * St)) *
            passFirst PF Y' := by rw [hpass]; simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [firstOn_mul_onFirst (R := R), onSecond_mul, sg, ← Matrix.mul_assoc Tq, ← Matrix.mul_assoc Tq,
            Matrix.mul_assoc Tq, sf]

/-- **The tensor rule keeps the selected parts** (Lemma 14.34 at a tensor node; Lemma 13.27): if the
first map keeps them from the input positions moved by the list `h` of the second branch, and the
second map keeps them, the tensor rule keeps the concatenated selections. -/
theorem tensorConj_sel (laws : R.Laws) (PY : RefPassage R.Reg Y L.K) (PV : RefPassage R.Reg V L.K)
    (hPY : R.SlotNatural PY) {h : R.Perms}
    {Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} {X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K}
    {Ts Ths : Matrix (R.Reg × Y) (R.Reg × Y) L.K} {Tq : Matrix (R.Reg × V) (R.Reg × V) L.K}
    {St : Matrix (R.Reg × Y') (R.Reg × Y') L.K} {Sq : Matrix (R.Reg × V') (R.Reg × V') L.K}
    (hTs : RightLin (R.regAlgebra laws) PY PY Ts) (hThs : RightLin (R.regAlgebra laws) PY PY Ths)
    (hconj : (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * Ts = Ths * (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)))
    (hUf : RightLin (R.regAlgebra laws) PY PV (atUnit (R.regAlgebra laws) Z))
    (hUg : R.Twisted laws h (atUnit (R.regAlgebra laws) X))
    (hSq : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K)) * Sq =
      Sq * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K)))
    (sf : Tq * (atUnit (R.regAlgebra laws) Z * Ths) = atUnit (R.regAlgebra laws) Z * Ths)
    (sg : Sq * (atUnit (R.regAlgebra laws) X * St) = atUnit (R.regAlgebra laws) X * St) :
    (firstOn Tq V' * passOn PV Sq) * (tensorConj (R.regAlgebra laws) PY Z X * (firstOn Ts Y' * passOn PY St)) =
      tensorConj (R.regAlgebra laws) PY Z X * (firstOn Ts Y' * passOn PY St) := by
  have hrel : PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h) * PY.c = R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K) := by
    rw [← hPY.cinv h, Matrix.mul_assoc, PY.cinv_c, Matrix.mul_one]
  rw [← tensorConjAt_self]
  exact R.tensorConjAt_sel laws PY PY PV (R.slotAction_mul_eq laws h) (ψ := R.slotAction h⁻¹)
    (by rw [← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one])
    (by rw [← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one]) hrel hTs hThs hconj hUf hUg hSq sf sg

end TensorSel

/-! ## Transported readers on a concatenation -/

section Append

variable {Y Y₀ W W₂ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀] [DecidableEq Y₀]
  [Fintype W] [DecidableEq W] [Fintype W₂] [DecidableEq W₂]

/-- The passed operator in coordinates. -/
theorem passOn_apply' (P : RefPassage R.Reg Y L.K) (S : Matrix (R.Reg × W) (R.Reg × W) L.K)
    (i : R.Reg) (y : Y) (w : W) (b : R.Reg) (z : Y) (w' : W) :
    passOn P S (i, (y, w)) (b, (z, w')) =
      ∑ y₁, ∑ s, ∑ t, P.cinv (i, y) (y₁, s) * S (s, w) (t, w') * P.c (y₁, t) (b, z) :=
  passOn_apply_sum P S i y w b z w'

omit [Fintype Y] [DecidableEq Y] [Fintype Y₀] [Fintype W] in
/-- The first-factor extension of a first-factor extension is the first-factor extension over the
product, reindexed. -/
theorem firstOn_firstOn (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    (firstOn (firstOn T Y₀) W).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y₀ W).symm)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y₀ W).symm) = firstOn T (Y₀ × W) := by
  ext ⟨i, y, y₀, w⟩ ⟨b, z, z₀, w'⟩
  simp only [firstOn, Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map, id, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : y₀ = z₀ <;> by_cases h2 : w = w' <;> simp [h1, h2]

/-- The first-factor extension of a passage is the passage of the first-factor extension, reindexed.
-/
theorem firstOn_passOn (P : RefPassage R.Reg Y L.K) (S : Matrix (R.Reg × Y₀) (R.Reg × Y₀) L.K) :
    (firstOn (passOn P S) W).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y₀ W).symm)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y₀ W).symm) = passOn P (firstOn S W) := by
  ext ⟨i, y, y₀, w⟩ ⟨b, z, z₀, w'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodAssoc_symm_apply]
  rw [passOn_apply']
  simp only [firstOn, Matrix.of_apply]
  rw [passOn_apply']
  by_cases h : w = w'
  · simp [h]
  · simp [h]

/-- Five sums in the order `b, c, d, e, f` taken in the order `f, e, b, c, d`. -/
theorem sum_five_comm {β γ δ ε ζ : Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (F : β → γ → δ → ε → ζ → L.K) :
    ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F b c d e f = ∑ f, ∑ e, ∑ b, ∑ c, ∑ d, F b c d e f := by
  calc ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F b c d e f
        = ∑ b, ∑ c, ∑ d, ∑ f, ∑ e, F b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ f, ∑ d, ∑ e, F b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ f, ∑ c, ∑ d, ∑ e, F b c d e f := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ b, ∑ c, ∑ d, ∑ e, F b c d e f := Finset.sum_comm
    _ = ∑ f, ∑ b, ∑ c, ∑ e, ∑ d, F b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ b, ∑ e, ∑ c, ∑ d, F b c d e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ e, ∑ b, ∑ c, ∑ d, F b c d e f := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The passage through a cable is the passage through each factor, reindexed. -/
theorem passOn_cable (P : RefPassage R.Reg Y L.K) (P₀ : RefPassage R.Reg Y₀ L.K)
    (S : Matrix (R.Reg × W) (R.Reg × W) L.K) :
    (passOn (P.cable P₀) S).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y₀ W).symm)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y₀ W).symm) = passOn P (passOn P₀ S) := by
  ext ⟨i, y, y₀, w⟩ ⟨b, z, z₀, w'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodAssoc_symm_apply]
  rw [passOn_apply', passOn_apply']
  simp only [passOn_apply', Fintype.sum_prod_type, RefPassage.cable_c_apply, RefPassage.cable_cinv_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [sum_five_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Y] [DecidableEq Y] [Fintype W] [Fintype W₂] in
/-- The first-factor extension is natural in the second factor. -/
theorem firstOn_reindex (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (e : W₂ ≃ W) :
    (firstOn T W).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl Y) e))
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl Y) e)) = firstOn T W₂ := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp [firstOn, e.injective.eq_iff]

/-- The passage of a map is natural in the second factor. -/
theorem passOn_reindex (P : RefPassage R.Reg Y L.K) (S : Matrix (R.Reg × W) (R.Reg × W) L.K) (e : W₂ ≃ W) :
    (passOn P S).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl Y) e))
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl Y) e)) =
      passOn P (S.submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e)) := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  rw [passOn_apply', passOn_apply']
  rfl

omit [Fintype Y] [Fintype W] in
/-- The first-factor extension of the identity is the identity. -/
theorem firstOn_one : firstOn (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) W = 1 := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp only [firstOn, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = b <;> by_cases h2 : y = z <;> by_cases h3 : w = x <;> simp [h1, h2, h3]

/-- The passage through the trivial passage reads `S` directly. -/
theorem passOn_trivial (S : Matrix (R.Reg × W) (R.Reg × W) L.K) (i : R.Reg) (w : W) (b : R.Reg) (x : W) :
    passOn (RefPassage.trivial R.Reg L.K) S (i, ((), w)) (b, ((), x)) = S (i, w) (b, x) := by
  rw [passOn_apply']
  simp [RefPassage.trivial]

end Append

/-- The positions of a concatenation. -/
def appendPos (u : List (Fin R.letters)) (p p' : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < u.length then p k else p' (k - u.length)

end RecordDatum

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The transported readers at a lift of a concatenation** are the readers of the first word followed by the
readers of the second word, at the lift after the first, passed through the first (Lemma 13.19, taking
successive passages for a word). -/
theorem selAtL_append (laws : R.Laws) : ∀ (u u' : List (Fin n)) (l : H) (p p' : ℕ → ℕ),
    T.selAtL laws (u ++ u') l (R.appendPos (T.word u l) p p') =
      (firstOn (T.selAtL laws u l p) (WordIdx T.dim u') *
        passOn (wordPassageAt T.σ (T.passage laws) u l) (T.selAtL laws u' (wordPerm T.σ u * l) p')).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u'))
  | [], u', l, p, p' => by
      have hp : R.appendPos (T.word [] l) p p' = p' := by funext k; simp [RecordDatum.appendPos, word]
      have hl : wordPerm T.σ [] * l = l := by simp
      rw [hp, hl]
      ext ⟨i, y⟩ ⟨b, z⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
      show T.selAtL laws u' l p' (i, y) (b, z) =
        (firstOn (T.selAtL laws [] l p) (WordIdx T.dim u') *
          passOn (RefPassage.trivial R.Reg L.K) (T.selAtL laws u' l p') : Matrix _ _ L.K) (i, ((), y)) (b, ((), z))
      rw [T.selAtL_nil, firstOn_one, Matrix.one_mul]
      exact (R.passOn_trivial _ i y b z).symm
  | a :: u, u', l, p, p' => by
      have hp0 : R.appendPos (T.word (a :: u) l) p p' 0 = p 0 := by
        change R.appendPos (T.lo l a :: T.word u (T.σ a * l)) p p' 0 = p 0
        simp [RecordDatum.appendPos]
      have hps : (fun k => R.appendPos (T.word (a :: u) l) p p' (k + 1)) =
          R.appendPos (T.word u (T.σ a * l)) (fun k => p (k + 1)) p' := by
        funext k
        change R.appendPos (T.lo l a :: T.word u (T.σ a * l)) p p' (k + 1) = _
        simp only [RecordDatum.appendPos, List.length_cons]
        by_cases hk : k < (T.word u (T.σ a * l)).length
        · simp [hk]
        · simp only [hk, ↓reduceIte, show ¬ (k + 1 < (T.word u (T.σ a * l)).length + 1) by omega]
          congr 1
          omega
      have hl : wordPerm T.σ (a :: u) * l = wordPerm T.σ u * (T.σ a * l) := by rw [wordPerm_cons, mul_assoc]
      have ih := selAtL_append laws u u' (T.σ a * l) (fun k => p (k + 1)) p'
      change T.selAtL laws (a :: (u ++ u')) l (R.appendPos (T.word (a :: u) l) p p') = _
      rw [T.selAtL_cons laws a (u ++ u') l, hp0, hps, ih, T.selAtL_cons laws a u l p, hl]
      set B : R.Reg × (Fin (T.dim a) × WordIdx T.dim (u ++ u')) ≃
          R.Reg × (Fin (T.dim a) × (WordIdx T.dim u × WordIdx T.dim u')) :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u'))
      set A : R.Reg × (Fin (T.dim a) × (WordIdx T.dim u × WordIdx T.dim u')) ≃
          R.Reg × ((Fin (T.dim a) × WordIdx T.dim u) × WordIdx T.dim u') :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm
      have hE : ∀ X : Matrix (R.Reg × ((Fin (T.dim a) × WordIdx T.dim u) × WordIdx T.dim u'))
            (R.Reg × ((Fin (T.dim a) × WordIdx T.dim u) × WordIdx T.dim u')) L.K,
          X.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u')) =
          (X.submatrix A A).submatrix B B := by
        intro X
        rw [Matrix.submatrix_submatrix]
        rfl
      set E₀ : R.Reg × WordIdx T.dim (u ++ u') ≃ R.Reg × (WordIdx T.dim u × WordIdx T.dim u') :=
        Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u')
      have h1 : (firstOn (firstOn (T.readerAtL l a (p 0)) (WordIdx T.dim u)) (WordIdx T.dim u')).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u')) =
          firstOn (T.readerAtL l a (p 0)) (WordIdx T.dim (u ++ u')) := by
        rw [hE, firstOn_firstOn (R := R), firstOn_reindex (R := R)]
      have h2 : (firstOn (passOn (T.passage laws l a) (T.selAtL laws u (T.σ a * l) fun k => p (k + 1)))
            (WordIdx T.dim u')).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u')) =
          passOn (T.passage laws l a)
            ((firstOn (T.selAtL laws u (T.σ a * l) fun k => p (k + 1)) (WordIdx T.dim u')).submatrix E₀ E₀) := by
        rw [hE, firstOn_passOn (R := R), passOn_reindex (R := R)]
      have h3 : (passOn (wordPassageAt T.σ (T.passage laws) (a :: u) l)
            (T.selAtL laws u' (wordPerm T.σ u * (T.σ a * l)) p')).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u')) =
          passOn (T.passage laws l a)
            ((passOn (wordPassageAt T.σ (T.passage laws) u (T.σ a * l))
              (T.selAtL laws u' (wordPerm T.σ u * (T.σ a * l)) p')).submatrix E₀ E₀) := by
        rw [hE]
        change ((passOn ((T.passage laws l a).cable (wordPassageAt T.σ (T.passage laws) u (T.σ a * l)))
          (T.selAtL laws u' (wordPerm T.σ u * (T.σ a * l)) p')).submatrix A A).submatrix B B = _
        rw [passOn_cable (R := R), passOn_reindex (R := R)]
      have hsm : ∀ X Y : Matrix (R.Reg × ((Fin (T.dim a) × WordIdx T.dim u) × WordIdx T.dim u'))
            (R.Reg × ((Fin (T.dim a) × WordIdx T.dim u) × WordIdx T.dim u')) L.K,
          (X * Y).submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u')) =
          X.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u')) *
          Y.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim (a :: u) u')) :=
        fun X Y => (Matrix.submatrix_mul_equiv X Y _ _ _).symm
      have hsm₀ : ∀ X Y : Matrix (R.Reg × (WordIdx T.dim u × WordIdx T.dim u'))
            (R.Reg × (WordIdx T.dim u × WordIdx T.dim u')) L.K,
          X.submatrix E₀ E₀ * Y.submatrix E₀ E₀ = (X * Y).submatrix E₀ E₀ :=
        fun X Y => Matrix.submatrix_mul_equiv X Y _ _ _
      rw [← firstOn_mul, hsm, hsm, h1, h2, h3, Matrix.mul_assoc, passOn_mul, hsm₀]

end LiftedLetters

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The transported readers of a concatenation** are the readers of the first word followed by
the readers of the second word passed through the first (Lemma 13.19, taking successive passages for a
word). -/
theorem selAt_append (laws : R.Laws) (u u' : List (Fin R.letters)) (p p' : ℕ → ℕ) :
    R.selAt laws (u ++ u') (R.appendPos u p p') =
      (firstOn (R.selAt laws u p) (WordIdx R.letterDim u') *
        passOn (wordPassage (R.refPassage laws) u) (R.selAt laws u' p')).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) := by
  have h := R.trivialLetters.selAtL_append laws u u' () p p'
  rw [selAtL_trivial, selAtL_trivial, selAtL_trivial, trivialLetters_word, trivialLetters_wordPassageAt] at h
  exact h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
