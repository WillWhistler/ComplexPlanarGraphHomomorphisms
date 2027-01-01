module

public import SymPlGH.Paper.Section15PairsOfLoopsFineCut
public import SymPlGH.Paper.Section15PairsOfLoopsSideTwo
public import SymPlGH.Paper.Section15LoopsGramCommutative
public import SymPlGH.Evaluation.Odd.Record.FineCutDiagCommT

@[expose] public section

/-!
# Lemma 15.66: the pairs of loops on the carriers of a fine cut, and the laws of their product

At a fine cut `c` of the fine datum `d`, the object `J` of the pairs of loops on the string `𝖢 𝖢` is the range `J′`
of the comparison code on the carriers: the projection `E_J = P₄ (Λ ⊗ Λ)` is the matrix of the range, the product of
pairs is the raw product of the comparison code, and the passage of `𝖢 𝖢` through itself is the passage of a pair of
host letters through a pair. So the laws of the comparison code on the carriers are laws of the product of pairs on
`J`: it is associative on `J`, and the diagonal `δ` of the centre is a central point of `J` whose left product is
unchanged when the product is preceded by the passage of `J` through itself.

* `pairLoopsProj_eq_hJ`: **the projection of the pairs of loops is the range of the comparison code**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- The range `J′` of the comparison code on the carriers, as a matrix. -/
abbrev hJ : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ :=
  PassedCarrier.mat c.cJRange

/-- The total-zero projection of two host letters on the carriers, as a matrix. -/
abbrev hTot : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ :=
  PassedCarrier.mat c.cTotalZero

theorem hJ_eq : hJ c = hTot c * (hLoop c ⊗ₖ hLoop c) := rfl

/-- **The projection of the pairs of loops is the range of the comparison code on the carriers.** -/
theorem pairLoopsProj_eq_hJ :
    pairLoopsProj d true = (hJ c).submatrix (pairCoords d) (pairCoords d) := by
  have hT := gradeZeroProj_pairWord_eq c
  have hΛ := loopProj_eq_cLoop c
  unfold pairLoopsProj loopPairProj
  rw [hT, hΛ, hJ_eq]
  ext a b
  rw [Matrix.mul_apply]
  show _ = ∑ k, hTot c (pairCoords d a) k * (hLoop c ⊗ₖ hLoop c) k (pairCoords d b)
  refine Fintype.sum_equiv (pairCoords d) _ _ fun k => ?_
  rfl

/-! ### Reindexing products -/

theorem sub_kron_map {A B C D A' C' : Type} (M : Matrix A C ℂ) (N : Matrix B D ℂ) (f : A' → A) (g : C' → C)
    {B' D' : Type} (f' : B' → B) (g' : D' → D) :
    (M ⊗ₖ N).submatrix (Prod.map f f') (Prod.map g g') = M.submatrix f g ⊗ₖ N.submatrix f' g' := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rfl

theorem prodMap_eq_prodCongr {A B A' B' : Type} (e : A ≃ A') (f : B ≃ B') :
    Prod.map ⇑e ⇑f = ⇑(e.prodCongr f) := rfl

/-! ### The laws of the comparison code on the carriers, read on `𝖢 𝖢` -/

/-- **The product of pairs keeps `J`**: `E_J v (E_J ⊗ E_J) = v (E_J ⊗ E_J)`. -/
theorem pairsMul_keeps_pairLoops :
    pairLoopsProj d true * pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have h0 := congrArg PassedCarrier.mat c.cJUncutRange_pairMul
  simp only [PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom] at h0
  have h : hJ c * hPairMul c * (hJ c ⊗ₖ hJ c) = hPairMul c * (hJ c ⊗ₖ hJ c) := h0
  rw [pairLoopsProj_eq_hJ c, pairsMul_eq_cPairMulRaw c, ← sub_kron_map, prodMap_eq_prodCongr,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/-- **The passage of `𝖢 𝖢` through itself keeps `J ⊗ J`**: `c (E_J ⊗ E_J) = (E_J ⊗ E_J) c`. -/
theorem stringCross_pairWord_keeps :
    stringCross d (pairWord true) (pairWord true) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) * stringCross d (pairWord true) (pairWord true) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have h0 := congrArg PassedCarrier.mat c.cJRange_pairCross
  simp only [PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom] at h0
  have h : hPairCross c * (hJ c ⊗ₖ hJ c) = (hJ c ⊗ₖ hJ c) * hPairCross c := h0
  rw [pairLoopsProj_eq_hJ c, stringCross_pairWord_eq_cPairCross c, ← sub_kron_map, prodMap_eq_prodCongr,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/-- Associativity of a product from the matrix identity `M (M ⊗ 1) = M (1 ⊗ M) α`, entrywise. -/
theorem assoc_entries {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n (n × n) ℂ)
    (h : M * (M ⊗ₖ (1 : Matrix n n ℂ)) = M * ((1 : Matrix n n ℂ) ⊗ₖ M) * Coord.permMatrix (Equiv.prodAssoc n n n))
    (o x y z : n) : ∑ k, M o (k, z) * M k (x, y) = ∑ k, M o (x, k) * M k (y, z) := by
  rw [Coord.mul_permMatrix] at h
  have e := congrFun (congrFun h o) ((x, y), z)
  rw [Matrix.submatrix_apply] at e
  simp only [id, Equiv.prodAssoc_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply] at e
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  rw [e, Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg hb) (by simp)]
  simp

/-- The product of pairs cut to `J`. -/
abbrev pairsMulE : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true) × stringWire d (pairWord true)) ℂ :=
  pairLoopsProj d true * pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true)

/-- The raw product of the comparison code cut to its range on the carriers. -/
abbrev hMulJ : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    ((FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ×
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)) ℂ :=
  hJ c * hPairMul c * (hJ c ⊗ₖ hJ c)

theorem pairsMulE_eq : pairsMulE (d := d) = (hMulJ c).submatrix (pairCoords d)
    (Prod.map (pairCoords d) (pairCoords d)) := by
  rw [pairsMulE, pairLoopsProj_eq_hJ c, pairsMul_eq_cPairMulRaw c, ← sub_kron_map, prodMap_eq_prodCongr,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem cJMul_mat : PassedCarrier.mat c.cJMul = ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) • hMulJ c := rfl

theorem cJMul_scale_ne : ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ≠ 0 := by
  have hk : (c.vacuum.k : ℂ) * c.vacuum.k' = 1 := c.vacuum.k_mul
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr c.vacuum.V.dB_pos.ne') (pow_ne_zero 2 ?_)
  intro h0
  rw [h0, zero_mul] at hk
  exact zero_ne_one hk

/-- **The product of pairs is associative on `J`.** -/
theorem pairsMulJ_assoc (o x y z : stringWire d (pairWord true)) :
    ∑ k, pairsMulE (d := d) o (k, z) * pairsMulE (d := d) k (x, y) =
      ∑ k, pairsMulE (d := d) o (x, k) * pairsMulE (d := d) k (y, z) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have h0 := congrArg PassedCarrier.mat c.cJMul_assoc
  simp only [PassedCarrier.mat_comp, PassedCarrier.mat_whiskerRight, PassedCarrier.mat_whiskerLeft,
    PassedCarrier.mat_associator_hom, cJMul_mat] at h0
  have hs := cJMul_scale_ne c
  set s := ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)
  have h : hMulJ c * (hMulJ c ⊗ₖ (1 : Matrix _ _ ℂ)) =
      hMulJ c * ((1 : Matrix _ _ ℂ) ⊗ₖ hMulJ c) * Coord.permMatrix (Equiv.prodAssoc _ _ _) := by
    have h1 : (s • hMulJ c) * ((s • hMulJ c) ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
        (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ)) =
        (s • hMulJ c) * ((1 : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
          (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ) ⊗ₖ (s • hMulJ c)) *
          Coord.permMatrix (Equiv.prodAssoc _ _ _) := h0
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    exact smul_right_injective _ (mul_ne_zero hs hs) h1
  have e := assoc_entries (hMulJ c) h (pairCoords d o) (pairCoords d x) (pairCoords d y) (pairCoords d z)
  rw [pairsMulE_eq c]
  refine (Fintype.sum_equiv (pairCoords d) _ _ fun k => rfl).trans (e.trans ?_)
  exact (Fintype.sum_equiv (pairCoords d) _ _ fun k => rfl).symm

/-! ### The diagonal of the centre -/

theorem leftPoint_apply {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n (n × n) ℂ) (δ : Matrix n Unit ℂ)
    (o x : n) :
    (M * (δ ⊗ₖ (1 : Matrix n n ℂ)) * Coord.permMatrix (Equiv.punitProd n).symm) o x = ∑ k, M o (k, x) * δ k () := by
  rw [Coord.mul_permMatrix, Matrix.submatrix_apply]
  simp only [id, Equiv.punitProd_symm_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rightPoint_apply {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n (n × n) ℂ) (δ : Matrix n Unit ℂ)
    (o x : n) :
    (M * ((1 : Matrix n n ℂ) ⊗ₖ δ) * Coord.permMatrix (Equiv.prodPUnit n).symm) o x = ∑ k, M o (x, k) * δ k () := by
  rw [Coord.mul_permMatrix, Matrix.submatrix_apply]
  simp only [id, Equiv.prodPUnit_symm_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp

/-- The diagonal of the centre on the carriers, as a column. -/
abbrev hDiag : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) Unit ℂ :=
  PassedCarrier.mat c.cJDiag

/-- The diagonal of the centre, on `𝖢 𝖢`. -/
def pairDiag (k : stringWire d (pairWord true)) : ℂ := hDiag c (pairCoords d k) ()

/-- **The diagonal is central for the product of pairs on `J`.** -/
theorem pairDiag_central (o x : stringWire d (pairWord true)) :
    ∑ k, pairsMulE (d := d) o (k, x) * pairDiag c k = ∑ k, pairsMulE (d := d) o (x, k) * pairDiag c k := by
  have h0 := congrArg PassedCarrier.mat c.cJDiag_central
  have h1 : (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) • hMulJ c) * (hDiag c ⊗ₖ
      (1 : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
        (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ)) * Coord.permMatrix (Equiv.punitProd _).symm =
      (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) • hMulJ c) * ((1 : Matrix (FineCodeData.HostLabel S T ×
        FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ) ⊗ₖ hDiag c) *
        Coord.permMatrix (Equiv.prodPUnit _).symm := h0
  simp only [Matrix.smul_mul] at h1
  have h2 := smul_right_injective _ (cJMul_scale_ne c) h1
  have e := congrFun (congrFun h2 (pairCoords d o)) (pairCoords d x)
  rw [leftPoint_apply, rightPoint_apply] at e
  rw [pairsMulE_eq c]
  refine (Fintype.sum_equiv (pairCoords d) _ _ fun k => rfl).trans (e.trans ?_)
  exact (Fintype.sum_equiv (pairCoords d) _ _ fun k => rfl).symm

/-- **The diagonal lies in `J`.** -/
theorem pairDiag_mem (o : stringWire d (pairWord true)) :
    ∑ k, pairLoopsProj d true o k * pairDiag c k = pairDiag c o := by
  have h0 : hJ c * hDiag c = hDiag c := congrArg PassedCarrier.mat c.cJDiag_range
  have e := congrFun (congrFun h0 (pairCoords d o)) ()
  rw [Matrix.mul_apply] at e
  rw [pairLoopsProj_eq_hJ c]
  exact (Fintype.sum_equiv (pairCoords d) _ _ fun k => rfl).trans e

theorem pairLoopsProj_ne_zero : pairLoopsProj d true ≠ 0 := by
  intro h0
  have h := (pairLoopsProj_spec d true).2.2.2.2
  rw [h0, Matrix.zero_mulVec] at h
  exact stringOnes_ne' d (pairWord true) h.symm

/-- The unit of the comparison code on the carriers, as a column. -/
abbrev hJUnit : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) Unit ℂ :=
  PassedCarrier.mat c.cJUnit

/-- **The diagonal is nonzero.** -/
theorem pairDiag_ne_zero : pairDiag c ≠ 0 := by
  intro h0
  have hD : ∀ j, hDiag c j () = 0 := by
    intro a
    have e := congrFun h0 ((pairCoords d).symm a)
    simp only [pairDiag, Equiv.apply_symm_apply, Pi.zero_apply] at e
    exact e
  have hU0 : ∀ k, hJUnit c k () = 0 := by
    intro k
    have hU := congrFun (congrFun (congrArg PassedCarrier.mat c.cJDiag_unit) k) ()
    refine hU.trans ?_
    rw [PassedCarrier.mat_comp]
    erw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by
      have e : PassedCarrier.mat c.cJDiag j () = 0 := hD j
      exact mul_eq_zero_of_right _ e
  have h1 : (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) • hMulJ c) * (hJUnit c ⊗ₖ
      (1 : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
        (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ)) * Coord.permMatrix (Equiv.punitProd _).symm =
      hJ c := congrArg PassedCarrier.mat c.cJUnit_mul
  apply pairLoopsProj_ne_zero (d := d)
  rw [pairLoopsProj_eq_hJ c]
  ext a b
  rw [Matrix.submatrix_apply, ← h1, leftPoint_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [hU0 k, mul_zero]

/-! ### The diagonal ideal is braided commutative -/

/-- The left product by a point after a map into the pairs, entrywise. -/
def pointSum {n m : Type} [Fintype n] (T : Matrix n (n × n) ℂ) (δ : n → ℂ) (Y : Matrix n m ℂ) (o : n) (r : m) : ℂ :=
  ∑ k, ∑ w, T o (k, w) * δ k * Y w r

theorem pointSum_apply {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] (T : Matrix n (n × n) ℂ)
    (δ : Matrix n Unit ℂ) (Y : Matrix n m ℂ) (o : n) (r : m) :
    (T * (δ ⊗ₖ (1 : Matrix n n ℂ)) * Coord.permMatrix (Equiv.punitProd n).symm * Y) o r =
      pointSum T (fun k => δ k ()) Y o r := by
  rw [Matrix.mul_apply, pointSum]
  simp only [leftPoint_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **A cut that fixes the point and the map can be removed.** -/
theorem pointSum_cut {n m : Type} [Fintype n] [DecidableEq n] (T : Matrix n (n × n) ℂ) (J : Matrix n n ℂ)
    (δ : n → ℂ) (Y : Matrix n m ℂ) (hδ : ∀ k', ∑ k, J k' k * δ k = δ k') (hY : J * Y = Y) (o : n) (r : m) :
    pointSum (T * (J ⊗ₖ J)) δ Y o r = pointSum T δ Y o r := by
  have hY' : ∀ w' r, ∑ w, J w' w * Y w r = Y w' r := fun w' r => by
    rw [← congrFun (congrFun hY w') r, Matrix.mul_apply]
  have hT : ∀ k w, (T * (J ⊗ₖ J)) o (k, w) = ∑ k', ∑ w', T o (k', w') * (J k' k * J w' w) := by
    intro k w
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  unfold pointSum
  simp only [hT, Finset.sum_mul]
  calc ∑ k, ∑ w, ∑ k', ∑ w', T o (k', w') * (J k' k * J w' w) * δ k * Y w r
      = ∑ k', ∑ w', ∑ k, ∑ w, T o (k', w') * (J k' k * J w' w) * δ k * Y w r := by
        rw [show (∑ k, ∑ w, ∑ k', ∑ w', T o (k', w') * (J k' k * J w' w) * δ k * Y w r) =
            ∑ k, ∑ k', ∑ w, ∑ w', T o (k', w') * (J k' k * J w' w) * δ k * Y w r from
          Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [show (∑ k, ∑ w, ∑ w', T o (k', w') * (J k' k * J w' w) * δ k * Y w r) =
            ∑ k, ∑ w', ∑ w, T o (k', w') * (J k' k * J w' w) * δ k * Y w r from
          Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ k', ∑ w', T o (k', w') * ((∑ k, J k' k * δ k) * (∑ w, J w' w * Y w r)) := by
        refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = ∑ k', ∑ w', T o (k', w') * δ k' * Y w' r := by
        refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun w' _ => ?_
        rw [hδ, hY', mul_assoc]

/-- The insertion of the diagonal on the carriers, as a matrix. -/
abbrev hDiagMul : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ :=
  PassedCarrier.mat c.cJDiagMul

/-- The raw product with the compressed cable on the carriers, as a matrix. -/
abbrev hPairMulT : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    ((FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ×
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)) ℂ :=
  PassedCarrier.mat c.cPairMulRawT

/-- **The diagonal ideal is braided commutative, on the carriers**, read as a point sum. -/
theorem cPointSum_cross (o : FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    (r : (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ×
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)) :
    pointSum (hPairMul c) (fun k => hDiag c k ()) (hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c)) o r =
      pointSum (hPairMul c) (fun k => hDiag c k ()) (hPairMul c * (hJ c ⊗ₖ hJ c)) o r := by
  have ha : hDiagMul c * hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c) =
      hDiagMul c * hPairMul c * (hJ c ⊗ₖ hJ c) := congrArg PassedCarrier.mat c.cJRange_pairCross_jDiagMul
  have hb : hPairMulT c * (hDiag c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ)) * Coord.permMatrix (Equiv.punitProd _).symm =
      hDiagMul c := congrArg PassedCarrier.mat c.cJDiag_pairMulRawT
  have hc : hPairMulT c * (hJ c ⊗ₖ hJ c) = hPairMul c * (hJ c ⊗ₖ hJ c) :=
    congrArg PassedCarrier.mat c.cJRange_pairMulRawT
  have h5 : hJ c * hPairMul c * (hJ c ⊗ₖ hJ c) = hPairMul c * (hJ c ⊗ₖ hJ c) := by
    have h0 := congrArg PassedCarrier.mat c.cJUncutRange_pairMul
    simp only [PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom] at h0
    exact h0
  have h6 : hPairCross c * (hJ c ⊗ₖ hJ c) = (hJ c ⊗ₖ hJ c) * hPairCross c := by
    have h0 := congrArg PassedCarrier.mat c.cJRange_pairCross
    simp only [PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom] at h0
    exact h0
  have hδ : ∀ k', ∑ k, hJ c k' k * hDiag c k () = hDiag c k' () := by
    intro k'
    have h0 : hJ c * hDiag c = hDiag c := congrArg PassedCarrier.mat c.cJDiag_range
    rw [← congrFun (congrFun h0 k') (), Matrix.mul_apply]
  have hY : ∀ Y : Matrix _ ((FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ×
      (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)) ℂ, hJ c * Y = Y →
      (hDiagMul c * Y) o r = pointSum (hPairMul c) (fun k => hDiag c k ()) Y o r := by
    intro Y hJY
    rw [← hb, pointSum_apply, ← pointSum_cut _ (hJ c) _ Y hδ hJY, hc, pointSum_cut _ (hJ c) _ Y hδ hJY]
  have hY₁ : hJ c * (hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c)) = hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c) := by
    calc hJ c * (hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c))
        = (hJ c * hPairMul c * (hJ c ⊗ₖ hJ c)) * hPairCross c := by
          rw [Matrix.mul_assoc (hPairMul c), h6]; simp only [Matrix.mul_assoc]
      _ = hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c) := by
          rw [h5, Matrix.mul_assoc, ← h6, ← Matrix.mul_assoc]
  have hY₂ : hJ c * (hPairMul c * (hJ c ⊗ₖ hJ c)) = hPairMul c * (hJ c ⊗ₖ hJ c) := by
    rw [← Matrix.mul_assoc, h5]
  rw [← hY _ hY₁, ← hY _ hY₂]
  simp only [← Matrix.mul_assoc]
  rw [ha]

theorem pointSum_submatrix {n N m M : Type} [Fintype n] [Fintype N] (σ : n ≃ N) (τ : m → M)
    (T : Matrix N (N × N) ℂ) (δ : N → ℂ) (Y : Matrix N M ℂ) (o : n) (r : m) :
    pointSum (T.submatrix σ (Prod.map σ σ)) (fun k => δ (σ k)) (Y.submatrix σ τ) o r = pointSum T δ Y (σ o) (τ r) := by
  unfold pointSum
  simp only [Matrix.submatrix_apply, Prod.map]
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact σ.sum_comp (fun w => T (σ o) (σ k, w) * δ (σ k) * Y w (τ r))

/-- **The diagonal ideal is braided commutative on `J`**: the left product by the diagonal of the product of pairs
is the same after the passage of `𝖢 𝖢` through itself on `J ⊗ J`. -/
theorem pointSum_cross (o : stringWire d (pairWord true))
    (r : stringWire d (pairWord true) × stringWire d (pairWord true)) :
    pointSum (pairsMul d true) (pairDiag c)
        (pairsMul d true * stringCross d (pairWord true) (pairWord true) *
          (pairLoopsProj d true ⊗ₖ pairLoopsProj d true)) o r =
      pointSum (pairsMul d true) (pairDiag c) (pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true)) o r := by
  have e := cPointSum_cross c (pairCoords d o) (Prod.map (pairCoords d) (pairCoords d) r)
  have h1 : pairsMul d true * stringCross d (pairWord true) (pairWord true) *
      (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      (hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c)).submatrix (pairCoords d)
        (Prod.map (pairCoords d) (pairCoords d)) := by
    rw [pairsMul_eq_cPairMulRaw c, stringCross_pairWord_eq_cPairCross c, pairLoopsProj_eq_hJ c, ← sub_kron_map,
      prodMap_eq_prodCongr, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have h2 : pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      (hPairMul c * (hJ c ⊗ₖ hJ c)).submatrix (pairCoords d) (Prod.map (pairCoords d) (pairCoords d)) := by
    rw [pairsMul_eq_cPairMulRaw c, pairLoopsProj_eq_hJ c, ← sub_kron_map, prodMap_eq_prodCongr,
      Matrix.submatrix_mul_equiv]
  rw [h1, h2, pairsMul_eq_cPairMulRaw c]
  have hd : pairDiag c = fun k => (fun k' => hDiag c k' ()) (pairCoords d k) := rfl
  have k1 := pointSum_submatrix (pairCoords d) (Prod.map (pairCoords d) (pairCoords d)) (hPairMul c)
    (fun k => hDiag c k ()) (hPairMul c * hPairCross c * (hJ c ⊗ₖ hJ c)) o r
  have k2 := pointSum_submatrix (pairCoords d) (Prod.map (pairCoords d) (pairCoords d)) (hPairMul c)
    (fun k => hDiag c k ()) (hPairMul c * (hJ c ⊗ₖ hJ c)) o r
  rw [hd]
  exact k1.trans (e.trans k2.symm)

/-! ### The left product by a central point -/

section CentralPoint

variable {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) (m : Matrix n (n × n) ℂ) (δ : n → ℂ)

/-- The left product by a point. -/
def pointMul : Matrix n n ℂ := Matrix.of fun o x => ∑ k, m o (k, x) * δ k

variable {P m δ}

theorem mul_kron_right_apply (hmP : m * (P ⊗ₖ P) = m) (hP : P * P = P) (o k x : n) :
    ∑ y, m o (k, y) * P y x = m o (k, x) := by
  have h : m * ((1 : Matrix n n ℂ) ⊗ₖ P) = m := by
    rw [← hmP, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP]
  rw [← congrFun (congrFun h o) (k, x), Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun a _ ha => Finset.sum_eq_zero fun y _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
  simp [Matrix.kroneckerMap_apply]

theorem mul_kron_left_apply (hmP : m * (P ⊗ₖ P) = m) (hP : P * P = P) (o x y : n) :
    ∑ a, m o (a, y) * P a x = m o (x, y) := by
  have h : m * (P ⊗ₖ (1 : Matrix n n ℂ)) = m := by
    rw [← hmP, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP]
  rw [← congrFun (congrFun h o) (x, y), Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem pointMul_proj (hmP : m * (P ⊗ₖ P) = m) (hP : P * P = P) : pointMul m δ * P = pointMul m δ := by
  ext o x
  simp only [pointMul, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_kron_right_apply hmP hP o k x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem proj_pointMul (hPm : P * m = m) : P * pointMul m δ = pointMul m δ := by
  ext o x
  simp only [pointMul, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← congrFun (congrFun hPm o) (k, x), Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

variable (hassoc : ∀ o x y z, ∑ k, m o (k, z) * m k (x, y) = ∑ k, m o (x, k) * m k (y, z))
include hassoc

theorem pointMul_mul_right (hmP : m * (P ⊗ₖ P) = m) (hP : P * P = P) :
    pointMul m δ * m = m * (pointMul m δ ⊗ₖ P) := by
  ext o ⟨x, y⟩
  have lhs : (pointMul m δ * m) o (x, y) = ∑ k, δ k * ∑ a, m o (k, a) * m a (x, y) := by
    rw [Matrix.mul_apply]
    simp only [pointMul, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  have rhs : (m * (pointMul m δ ⊗ₖ P)) o (x, y) = ∑ a, m o (a, y) * ∑ k, m a (k, x) * δ k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_kron_right_apply hmP hP o a y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pointMul, Matrix.kroneckerMap_apply, Matrix.of_apply]
    ring
  rw [lhs, rhs]
  have e : ∀ k, ∑ a, m o (k, a) * m a (x, y) = ∑ a, m o (a, y) * m a (k, x) := fun k => (hassoc o k x y).symm
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

theorem pointMul_mul_left (hmP : m * (P ⊗ₖ P) = m) (hP : P * P = P)
    (hcen : ∀ o x, ∑ k, m o (k, x) * δ k = ∑ k, m o (x, k) * δ k) :
    pointMul m δ * m = m * (P ⊗ₖ pointMul m δ) := by
  ext o ⟨x, y⟩
  have lhs : (pointMul m δ * m) o (x, y) = ∑ k, δ k * ∑ a, m o (a, k) * m a (x, y) := by
    rw [Matrix.mul_apply]
    simp only [pointMul, Matrix.of_apply, hcen, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  have rhs : (m * (P ⊗ₖ pointMul m δ)) o (x, y) = ∑ b, m o (x, b) * ∑ k, m b (y, k) * δ k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_kron_left_apply hmP hP o x b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [pointMul, Matrix.kroneckerMap_apply, Matrix.of_apply, hcen b y]
    ring
  rw [lhs, rhs]
  have e : ∀ k, ∑ a, m o (a, k) * m a (x, y) = ∑ a, m o (x, a) * m a (y, k) := fun k => hassoc o x y k
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

end CentralPoint

/-! ### Unit laws as matrix identities -/

section Units

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The insertion `x ↦ u ⊗ x` of a column on the left. -/
def ptInsL (u : Matrix n Unit ℂ) : Matrix (n × n) n ℂ :=
  (u ⊗ₖ (1 : Matrix n n ℂ)) * Coord.permMatrix (Equiv.punitProd n).symm

/-- The insertion `x ↦ x ⊗ u` of a column on the right. -/
def ptInsR (u : Matrix n Unit ℂ) : Matrix (n × n) n ℂ :=
  ((1 : Matrix n n ℂ) ⊗ₖ u) * Coord.permMatrix (Equiv.prodPUnit n).symm

theorem ptInsL_apply (u : Matrix n Unit ℂ) (a b x : n) : ptInsL u (a, b) x = u a () * (if b = x then 1 else 0) := by
  rw [ptInsL, Coord.mul_permMatrix, Matrix.submatrix_apply]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem ptInsR_apply (u : Matrix n Unit ℂ) (a b x : n) : ptInsR u (a, b) x = (if a = x then 1 else 0) * u b () := by
  rw [ptInsR, Coord.mul_permMatrix, Matrix.submatrix_apply]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem kron_ptInsL (A B : Matrix n n ℂ) (u : Matrix n Unit ℂ) : (A ⊗ₖ B) * ptInsL u = ptInsL (A * u) * B := by
  ext ⟨a, b⟩ x
  simp only [ptInsL, Coord.mul_permMatrix, Matrix.submatrix_apply, id, Equiv.punitProd_symm_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique, ite_mul, zero_mul, one_mul, Finset.sum_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem kron_ptInsR (A B : Matrix n n ℂ) (u : Matrix n Unit ℂ) : (A ⊗ₖ B) * ptInsR u = ptInsR (B * u) * A := by
  ext ⟨a, b⟩ x
  simp only [ptInsR, Coord.mul_permMatrix, Matrix.submatrix_apply, id, Equiv.prodPUnit_symm_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique, ite_mul, zero_mul, one_mul, Finset.sum_mul]
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

theorem mul_ptInsL_apply {K : Type} (M : Matrix K (n × n) ℂ) (u : Matrix n Unit ℂ) (o : K) (y : n) :
    (M * ptInsL u) o y = ∑ k, M o (k, y) * u k () := by
  rw [ptInsL, ← Matrix.mul_assoc, Coord.mul_permMatrix, Matrix.submatrix_apply]
  simp only [id, Equiv.punitProd_symm_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mul_ptInsR_apply {K : Type} (M : Matrix K (n × n) ℂ) (u : Matrix n Unit ℂ) (o : K) (y : n) :
    (M * ptInsR u) o y = ∑ k, M o (y, k) * u k () := by
  rw [ptInsR, ← Matrix.mul_assoc, Coord.mul_permMatrix, Matrix.submatrix_apply]
  simp only [id, Equiv.prodPUnit_symm_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp

end Units

/-! ### The unit laws on `J` -/

/-- The column `𝟙` of `𝖢 𝖢`. -/
abbrev pairOnesE : Matrix (stringWire d (pairWord true)) Unit ℂ := Matrix.of fun _ _ => 1

theorem pairLoopsProj_ones : pairLoopsProj d true * pairOnesE (d := d) = pairOnesE := by
  ext k ⟨⟩
  have e := congrFun (pairLoopsProj_spec d true).2.2.2.2 k
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e

theorem pairsMul_ptInsL : pairsMul d true * ptInsL (pairOnesE (d := d)) = 1 := by
  ext o y
  rw [mul_ptInsL_apply]
  simpa [Matrix.one_apply] using pairsMul_left_unit d true o y

theorem pairsMul_ptInsR : pairsMul d true * ptInsR (pairOnesE (d := d)) = 1 := by
  ext o y
  rw [mul_ptInsR_apply]
  simpa [Matrix.one_apply] using pairsMul_right_unit d true o y

theorem pairCross_ptInsL :
    stringCross d (pairWord true) (pairWord true) * ptInsL (pairOnesE (d := d)) = ptInsR (pairOnesE (d := d)) := by
  ext ⟨x', r⟩ x
  rw [mul_ptInsL_apply, ptInsR_apply]
  simp only [Matrix.of_apply, mul_one]
  exact stringCross_passed_ones d _ _ x' r x

theorem pairCross_ptInsR :
    stringCross d (pairWord true) (pairWord true) * ptInsR (pairOnesE (d := d)) = ptInsL (pairOnesE (d := d)) := by
  ext ⟨x', r⟩ x
  rw [mul_ptInsR_apply, ptInsL_apply]
  simp only [Matrix.of_apply, mul_one, one_mul]
  exact stringCross_wire_ones d _ _ x' r x

/-! ### The inputs of the Gram argument -/

/-- The passage of `J` through itself on `𝖢 𝖢`, cut to `J ⊗ J`. -/
abbrev pairCrossJ : Matrix (stringWire d (pairWord true) × stringWire d (pairWord true))
    (stringWire d (pairWord true) × stringWire d (pairWord true)) ℂ :=
  (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) * stringCross d (pairWord true) (pairWord true) *
    (pairLoopsProj d true ⊗ₖ pairLoopsProj d true)

theorem pointMul_mul_apply {n K : Type} [Fintype n] [DecidableEq n] (m : Matrix n (n × n) ℂ) (δ : n → ℂ)
    (Z : Matrix n K ℂ) (o : n) (r : K) : (pointMul m δ * Z) o r = pointSum m δ Z o r := by
  rw [Matrix.mul_apply, pointSum]
  simp only [pointMul, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pointSum_proj_left {n K : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) (v : Matrix n (n × n) ℂ)
    (δ : n → ℂ) (Z : Matrix n K ℂ) (o : n) (r : K) :
    pointSum (P * v) δ Z o r = ∑ a, P o a * pointSum v δ Z a r := by
  unfold pointSum
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [show (∑ k, ∑ w, ∑ a, P o a * v a (k, w) * δ k * Z w r) = ∑ k, ∑ a, ∑ w, P o a * v a (k, w) * δ k * Z w r from
    Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by ring

theorem pairCrossJ_eq : pairsMulE (d := d) * pairCrossJ (d := d) =
    pairsMul d true * stringCross d (pairWord true) (pairWord true) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) := by
  have h5 := pairsMul_keeps_pairLoops (d := d)
  have h6 := stringCross_pairWord_keeps (d := d)
  have hPP : (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      pairLoopsProj d true ⊗ₖ pairLoopsProj d true := by
    rw [← Matrix.mul_kronecker_mul, (pairLoopsProj_spec d true).2.1]
  have hχ : pairCrossJ (d := d) = stringCross d (pairWord true) (pairWord true) *
      (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) := by
    rw [pairCrossJ, Matrix.mul_assoc, h6, ← Matrix.mul_assoc, hPP]
  rw [hχ, pairsMulE, h5, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (pairLoopsProj d true ⊗ₖ pairLoopsProj d true),
    ← h6, Matrix.mul_assoc, hPP, ← Matrix.mul_assoc]

/-- **The left product by the diagonal is unchanged by the passage of `J` through itself.** -/
theorem pointMul_cross :
    pointMul (pairsMulE (d := d)) (pairDiag c) * (pairsMulE (d := d) * pairCrossJ (d := d)) =
      pointMul (pairsMulE (d := d)) (pairDiag c) * pairsMulE (d := d) := by
  have hP := (pairLoopsProj_spec d true).2.1
  have hδ := pairDiag_mem c
  have h5 := pairsMul_keeps_pairLoops (d := d)
  set P := pairLoopsProj d true
  set v := pairsMul d true
  set χ := stringCross d (pairWord true) (pairWord true)
  have hm : pairsMulE (d := d) = P * v * (P ⊗ₖ P) := rfl
  have hZ₁ : P * (v * χ * (P ⊗ₖ P)) = v * χ * (P ⊗ₖ P) := by
    have e := pairCrossJ_eq (d := d)
    rw [← e, hm]
    simp only [← Matrix.mul_assoc, hP]
  have hZ₂ : P * (v * (P ⊗ₖ P)) = v * (P ⊗ₖ P) := by rw [← Matrix.mul_assoc]; exact h5
  ext o r
  rw [pointMul_mul_apply, pointMul_mul_apply, pairCrossJ_eq, hm, h5]
  rw [show v * (P ⊗ₖ P) = P * v * (P ⊗ₖ P) from h5.symm]
  rw [pointSum_cut _ _ _ _ hδ (show P * (v * χ * (P ⊗ₖ P)) = v * χ * (P ⊗ₖ P) from hZ₁)]
  have hZ₃ : P * (P * v * (P ⊗ₖ P)) = P * v * (P ⊗ₖ P) := by simp only [← Matrix.mul_assoc, hP]
  rw [pointSum_cut _ _ _ _ hδ hZ₃, pointSum_proj_left, pointSum_proj_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h5]
  exact congrArg _ (pointSum_cross c a r)

/-! ### The Gram argument on `J` -/

theorem pairsMulJ_ptInsL : pairsMulE (d := d) * ptInsL (pairOnesE (d := d)) = pairLoopsProj d true := by
  have hP := (pairLoopsProj_spec d true).2.1
  rw [pairsMulE]
  simp only [Matrix.mul_assoc]
  rw [kron_ptInsL, pairLoopsProj_ones, ← Matrix.mul_assoc (pairsMul d true), pairsMul_ptInsL, Matrix.one_mul, hP]

theorem pairsMulJ_ptInsR : pairsMulE (d := d) * ptInsR (pairOnesE (d := d)) = pairLoopsProj d true := by
  have hP := (pairLoopsProj_spec d true).2.1
  rw [pairsMulE]
  simp only [Matrix.mul_assoc]
  rw [kron_ptInsR, pairLoopsProj_ones, ← Matrix.mul_assoc (pairsMul d true), pairsMul_ptInsR, Matrix.one_mul, hP]

theorem kron_ptInsL' {n K : Type} [Fintype n] [DecidableEq n] (M : Matrix K (n × n) ℂ) (A B : Matrix n n ℂ)
    (u : Matrix n Unit ℂ) : M * (A ⊗ₖ B) * ptInsL u = M * ptInsL (A * u) * B := by
  rw [Matrix.mul_assoc, kron_ptInsL, Matrix.mul_assoc]

theorem kron_ptInsR' {n K : Type} [Fintype n] [DecidableEq n] (M : Matrix K (n × n) ℂ) (A B : Matrix n n ℂ)
    (u : Matrix n Unit ℂ) : M * (A ⊗ₖ B) * ptInsR u = M * ptInsR (B * u) * A := by
  rw [Matrix.mul_assoc, kron_ptInsR, Matrix.mul_assoc]

theorem pairCrossJ_ptInsL : pairsMulE (d := d) * pairCrossJ (d := d) * ptInsL (pairOnesE (d := d)) =
    pairLoopsProj d true := by
  have hP := (pairLoopsProj_spec d true).2.1
  rw [pairCrossJ]
  simp only [← Matrix.mul_assoc]
  rw [kron_ptInsL', pairLoopsProj_ones, Matrix.mul_assoc _ (stringCross d (pairWord true) (pairWord true)),
    pairCross_ptInsL, kron_ptInsR', pairLoopsProj_ones, pairsMulJ_ptInsR, hP, hP]

theorem pairCrossJ_ptInsR : pairsMulE (d := d) * pairCrossJ (d := d) * ptInsR (pairOnesE (d := d)) =
    pairLoopsProj d true := by
  have hP := (pairLoopsProj_spec d true).2.1
  rw [pairCrossJ]
  simp only [← Matrix.mul_assoc]
  rw [kron_ptInsR', pairLoopsProj_ones, Matrix.mul_assoc _ (stringCross d (pairWord true) (pairWord true)),
    pairCross_ptInsR, kron_ptInsL', pairLoopsProj_ones, pairsMulJ_ptInsL, hP, hP]

theorem pairsMulJ_unit_left (o y : stringWire d (pairWord true)) :
    ∑ k, pairsMulE (d := d) o (k, y) * (fun _ => (1 : ℂ)) k = pairLoopsProj d true o y := by
  have e := congrFun (congrFun (pairsMulJ_ptInsL (d := d)) o) y
  rw [mul_ptInsL_apply] at e
  simpa using e

theorem pairsMulJ_unit_right (o x : stringWire d (pairWord true)) :
    ∑ k, pairsMulE (d := d) o (x, k) * (fun _ => (1 : ℂ)) k = pairLoopsProj d true o x := by
  have e := congrFun (congrFun (pairsMulJ_ptInsR (d := d)) o) x
  rw [mul_ptInsR_apply] at e
  simpa using e

theorem pairCrossJ_unit_left (o y : stringWire d (pairWord true)) :
    ∑ k, (pairsMulE (d := d) * pairCrossJ (d := d)) o (k, y) * (fun _ => (1 : ℂ)) k = pairLoopsProj d true o y := by
  have e := congrFun (congrFun (pairCrossJ_ptInsL (d := d)) o) y
  rw [mul_ptInsL_apply] at e
  simpa using e

theorem pairCrossJ_unit_right (o x : stringWire d (pairWord true)) :
    ∑ k, (pairsMulE (d := d) * pairCrossJ (d := d)) o (x, k) * (fun _ => (1 : ℂ)) k = pairLoopsProj d true o x := by
  have e := congrFun (congrFun (pairCrossJ_ptInsR (d := d)) o) x
  rw [mul_ptInsR_apply] at e
  simpa using e

theorem pointMul_ne_zero : pointMul (pairsMulE (d := d)) (pairDiag c) ≠ 0 := by
  intro h0
  apply pairDiag_ne_zero c
  funext o
  have e : ∑ x, pointMul (pairsMulE (d := d)) (pairDiag c) o x = pairDiag c o := by
    simp only [pointMul, Matrix.of_apply]
    rw [Finset.sum_comm]
    rw [← pairDiag_mem c o]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    have := pairsMulJ_unit_right (d := d) o k
    simp only [mul_one] at this
    rw [this]
  rw [← e, h0]
  simp

/-- **Lemma 15.66 on `J`, from realisable Grams**: the product of pairs on `J` is unchanged when it is preceded by the
passage of `J` through itself, when the four Grams of the argument are realisable. -/
theorem pairsMulJ_cross_of_bankMaps
    (bA : BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      (pairsMulE (d := d) * (pairsMulE (d := d))ᴴ))
    (bB : BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      ((gramBend (gramCup (pairsMulE (d := d)) fun _ => 1) (pairsMulE (d := d) * pairCrossJ (d := d)))ᴴ *
        gramBend (gramCup (pairsMulE (d := d)) fun _ => 1) (pairsMulE (d := d) * pairCrossJ (d := d))))
    (bB₀ : BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      ((gramBend (gramCup (pairsMulE (d := d)) fun _ => 1) (pairsMulE (d := d)))ᴴ *
        gramBend (gramCup (pairsMulE (d := d)) fun _ => 1) (pairsMulE (d := d))))
    (bH : BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      ((gramH (pairLoopsProj d true) (pairsMulE (d := d)) (pairsMulE (d := d) * pairCrossJ (d := d)) fun _ => 1)ᴴ *
        gramH (pairLoopsProj d true) (pairsMulE (d := d)) (pairsMulE (d := d) * pairCrossJ (d := d)) fun _ => 1)) :
    pairsMulE (d := d) * pairCrossJ (d := d) = pairsMulE (d := d) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hspec := pairLoopsProj_spec d true
  have hP : pairLoopsProj d true * pairLoopsProj d true = pairLoopsProj d true := hspec.2.1
  have hPP : (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      pairLoopsProj d true ⊗ₖ pairLoopsProj d true := by rw [← Matrix.mul_kronecker_mul, hP]
  have hmP : pairsMulE (d := d) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) = pairsMulE (d := d) := by
    rw [pairsMulE, Matrix.mul_assoc, hPP]
  have hPm : pairLoopsProj d true * pairsMulE (d := d) = pairsMulE (d := d) := by
    simp only [pairsMulE, ← Matrix.mul_assoc, hP]
  have hcP : pairsMulE (d := d) * pairCrossJ (d := d) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      pairsMulE (d := d) * pairCrossJ (d := d) := by
    rw [pairCrossJ]
    simp only [Matrix.mul_assoc, hPP]
  have hassoc := pairsMulJ_assoc (d := d)
  have hcen := pairDiag_central c
  exact gram_commutative_bankMap d (pairLoopsProj d true) (pairsMulE (d := d)) (pairsMulE (d := d) * pairCrossJ (d := d))
    (fun _ => 1) (pointMul (pairsMulE (d := d)) (pairDiag c)) ⟨hP, hspec.1⟩ hmP hPm pairsMulJ_unit_left
    pairsMulJ_unit_right hassoc hcP pairCrossJ_unit_left pairCrossJ_unit_right (pointMul_ne_zero c)
    (pointMul_proj hmP hP) (proj_pointMul hPm) (pointMul_mul_left hassoc hmP hP hcen)
    (pointMul_mul_right hassoc hmP hP) (pointMul_cross c) bA bB bB₀ bH

/-- **The self-passage law compressed to the range of an isometry**: if `P = ι ι^*` and the product cut to the range
of `P` is unchanged by the passage cut to the range, then the product read on the range, `ι^* v (ι ⊗ ι)`, is unchanged
by the passage read on the range, `(ι^* ⊗ ι^*) c (ι ⊗ ι)`. -/
theorem compress_cross {n K : Type} [Fintype n] [DecidableEq n] [Fintype K] [DecidableEq K]
    (P : Matrix n n ℂ) (v : Matrix n (n × n) ℂ) (χ : Matrix (n × n) (n × n) ℂ) (ι : Matrix n K ℂ)
    (hiso : ιᴴ * ι = 1) (hrange : ι * ιᴴ = P)
    (h : P * v * (P ⊗ₖ P) * ((P ⊗ₖ P) * χ * (P ⊗ₖ P)) = P * v * (P ⊗ₖ P)) (s : ℂ) :
    (s • (ιᴴ * v * (ι ⊗ₖ ι))) * ((ιᴴ ⊗ₖ ιᴴ) * χ * (ι ⊗ₖ ι)) = s • (ιᴴ * v * (ι ⊗ₖ ι)) := by
  have hl : ιᴴ * P = ιᴴ := by rw [← hrange, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have hr : (P ⊗ₖ P) * (ι ⊗ₖ ι) = ι ⊗ₖ ι := by
    rw [← Matrix.mul_kronecker_mul, ← hrange, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have hm : (ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) = P ⊗ₖ P := by rw [← Matrix.mul_kronecker_mul, hrange]
  have key : ιᴴ * (P * v * (P ⊗ₖ P) * ((P ⊗ₖ P) * χ * (P ⊗ₖ P))) * (ι ⊗ₖ ι) =
      ιᴴ * (P * v * (P ⊗ₖ P)) * (ι ⊗ₖ ι) := by rw [h]
  rw [Matrix.smul_mul]
  congr 1
  calc ιᴴ * v * (ι ⊗ₖ ι) * ((ιᴴ ⊗ₖ ιᴴ) * χ * (ι ⊗ₖ ι))
      = ιᴴ * (P * v * (P ⊗ₖ P) * ((P ⊗ₖ P) * χ * (P ⊗ₖ P))) * (ι ⊗ₖ ι) := by
        simp only [Matrix.mul_assoc]
        rw [hr, ← Matrix.mul_assoc (P ⊗ₖ P) (P ⊗ₖ P), show (P ⊗ₖ P) * (P ⊗ₖ P) = P ⊗ₖ P by
          rw [← hm, Matrix.mul_assoc, ← Matrix.mul_assoc (ιᴴ ⊗ₖ ιᴴ), ← Matrix.mul_kronecker_mul, hiso,
            Matrix.one_kronecker_one, Matrix.one_mul]]
        rw [← hm]
        simp only [← Matrix.mul_assoc]
        rw [hl]
    _ = ιᴴ * (P * v * (P ⊗ₖ P)) * (ι ⊗ₖ ι) := key
    _ = ιᴴ * v * (ι ⊗ₖ ι) := by
        simp only [Matrix.mul_assoc]
        rw [hr]
        simp only [← Matrix.mul_assoc]
        rw [hl]

end SymPlGH.Paper.Section15Steps
