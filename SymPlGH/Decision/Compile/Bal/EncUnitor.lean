module

public import SymPlGH.Decision.Compile.Bal.EncComplete
public import SymPlGH.Decision.Compile.Bal.SlotModel
public import SymPlGH.Decision.Compile.Bal.ColsSpec
public import SymPlGH.Decision.Diagram.ColStar

/-!
# The decoded unitor identities of a completed skeleton

Section 43 and Theorem 44.2, completeness direction. The decoded unitor
identities of a letter code `c`, `(Σ_l e_l^† ⊗ L_c(b_l)) P_{0,c} (η̂ ⊗ T) = T` and
`(Σ_l R_c(b_l) ⊗ e_l^†) P_{c,0} (T ⊗ η̂) = T`, hold for every token list `T` with the rows of the letter when the basis
columns are the unit columns, `η̂` holds the traces of the left regular matrices of the reference and the action
slots pass the action checks (`Shape.idOK_lu_of_ev`, `Shape.idOK_ru_of_ev`). At an encoding slot `j` they are the
identities `luId`, `ruId` (`Shape.idOK_luId`, `Shape.idOK_ruId`); at the identity of the letter they are the unit
laws of the projections of a layout in column form (`Shape.idOK_unitPIds`, `Shape.idOK_unitPReq`).

The algebra: the right and left regular matrices send `η̂` to the unit columns (`Shape.regR_eta`, `Shape.regL_eta`),
since `Σ_n τ(L_m L_n L_i) τ(L_n) = τ(L_m (Σ_n τ(L_n) L_n) L_i) = τ(L_m L_i)` (`Shape.sum_cst_trace`); the squares of
the actions of the basis sum to the identity (`Shape.sqLaw_actL`, `Shape.sqLaw_actR`), from the multiplication and
unit checks; so the left side is `Σ_{l,i} (e_l^† e_i) L_c(b_l) L_c(b_i) T = T` (`Shape.lu_value`, `Shape.ru_value`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile RowsTok

local notation "ucol" => SymPlGH.Decision.Even.unitCol

namespace Shape

variable {s : Shape} {A : ℕ → FM}

/-! ### Matrix identities of passing action slots -/

/-- Under the action checks, the trace of the left regular action of `b_l` is the sum of the
    structure constants `c_{l j j}`. -/
theorem trace_regL_eq (hA : s.ActionChecks A) (l : Fin s.kdim) :
    Matrix.trace (s.regL A l) = ∑ j, s.cst A l j j := by
  have e : s.regL A l = s.regL A l * ∑ j, s.regL A j * s.regL A j := by rw [hA.sumSq, Matrix.mul_one]
  conv_lhs => rw [e]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cst, Matrix.mul_assoc]

/-- `Σ_n τ(L_m L_n L_i) τ(L_n) = δ_{mi}`. -/
theorem sum_cst_trace (hA : s.ActionChecks A) (m i : Fin s.kdim) :
    ∑ n, s.cst A m n i * Matrix.trace (s.regL A n) = if m = i then 1 else 0 := by
  have e : ∑ n, s.cst A m n i * Matrix.trace (s.regL A n) =
      Matrix.trace (s.regL A m * (∑ n, Matrix.trace (s.regL A n) • s.regL A n) * s.regL A i) := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  rw [e, sum_trace_regL hA, Matrix.mul_one, hA.orth]

/-- `Σ_n τ(L_m L_i L_n) τ(L_n) = δ_{mi}`. -/
theorem sum_cst_trace' (hA : s.ActionChecks A) (m i : Fin s.kdim) :
    ∑ n, s.cst A m i n * Matrix.trace (s.regL A n) = if m = i then 1 else 0 := by
  have e : ∑ n, s.cst A m i n * Matrix.trace (s.regL A n) =
      Matrix.trace (s.regL A m * s.regL A i * ∑ n, Matrix.trace (s.regL A n) • s.regL A n) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  rw [e, sum_trace_regL hA, Matrix.mul_one, hA.orth]

/-- Under the action checks, the squares of the left actions of a letter on the reference basis sum
    to the identity. -/
theorem sum_sq_letL (hA : s.ActionChecks A) {g : ℕ} (hg : g < s.dims.length) :
    ∑ i, s.letL A g i * s.letL A g i = 1 := by
  calc ∑ i, s.letL A g i * s.letL A g i = ∑ i, ∑ l, s.cst A l i i • s.letL A g l := by
        simp only [(hA.letters g hg).mulL]
    _ = ∑ l, (∑ i, s.cst A l i i) • s.letL A g l := by rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = ∑ l, Matrix.trace (s.regL A l) • s.letL A g l := by simp only [trace_regL_eq hA]
    _ = 1 := (hA.letters g hg).unitL

/-- Under the action checks, the squares of the right actions of a letter on the reference basis
    sum to the identity. -/
theorem sum_sq_letR (hA : s.ActionChecks A) {g : ℕ} (hg : g < s.dims.length) :
    ∑ i, s.letR A g i * s.letR A g i = 1 := by
  calc ∑ i, s.letR A g i * s.letR A g i = ∑ i, ∑ l, s.cst A l i i • s.letR A g l := by
        simp only [(hA.letters g hg).mulR]
    _ = ∑ l, (∑ i, s.cst A l i i) • s.letR A g l := by rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = ∑ l, Matrix.trace (s.regL A l) • s.letR A g l := by simp only [trace_regL_eq hA]
    _ = 1 := (hA.letters g hg).unitR

/-- Under the action checks, the squares of the right regular actions sum to the identity. -/
theorem sum_sq_regR (hA : s.ActionChecks A) : ∑ i, s.regR A i * s.regR A i = 1 := by
  ext m n
  -- `L_i L_m = Σ_p (R_i)_{m p} L_p`
  have hexp : ∀ i : Fin s.kdim, ∑ p, s.regR A i m p • s.regL A p = s.regL A i * s.regL A m := by
    intro i
    conv_rhs => rw [← expand_mem hA (mul_regL_mem hA i m)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hA.regRight]
    congr 1
    simp only [cst, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_cycle (s.regL A p)]
  have hterm : ∀ i : Fin s.kdim, (s.regR A i * s.regR A i) m n =
      Matrix.trace (s.regL A n * (s.regL A i * s.regL A i) * s.regL A m) := by
    intro i
    rw [Matrix.mul_apply]
    have e : ∑ p, s.regR A i m p * s.regR A i p n =
        Matrix.trace (s.regL A n * s.regL A i * ∑ p, s.regR A i m p • s.regL A p) := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hA.regRight i p n]
      simp only [cst]
      rw [Matrix.trace_mul_cycle (s.regL A n)]
    rw [e, hexp i]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sum_apply]
  simp only [hterm]
  rw [← Matrix.trace_sum]
  simp only [← Matrix.mul_sum, ← Matrix.sum_mul]
  rw [hA.sumSq, Matrix.mul_one, hA.orth, Matrix.one_apply]
  simp only [eq_comm]

/-! ### Flat forms -/

/-- **The right regular matrices send `η̂` to the unit columns**: `R_0(b_i) η̂ = e_i`. -/
theorem regR_eta (hA : s.ActionChecks A) {E : FM} (hE : ∀ l < s.kdim, E l 0 = s.trL A l) {i : ℕ}
    (hi : i < s.kdim) : fmul s.kdim s.kdim 1 (s.mat A (s.actRIdx 0 i)) E = ucol s.kdim i := by
  refine Boxed.ext (boxed_fmul _ _ _ _ _) (boxed_ucol _ _) fun m hm b hb => ?_
  obtain rfl : b = 0 := by omega
  have e : ∀ l : Fin s.kdim, s.mat A (s.actRIdx 0 i) m l * E l 0 =
      s.cst A ⟨m, hm⟩ l ⟨i, hi⟩ * Matrix.trace (s.regL A l) := by
    intro l
    rw [hE l l.isLt, ← hA.regRight ⟨i, hi⟩ ⟨m, hm⟩ l]
    simp only [trL, Fin.is_lt, ↓reduceDIte, Fin.eta]
    rfl
  simp only [fmul, hm, Nat.zero_lt_one, and_self, ↓reduceIte]
  rw [Finset.sum_range, Finset.sum_congr rfl fun l _ => e l, sum_cst_trace hA]
  simp [SymPlGH.Decision.Even.unitCol, hm]

/-- **The left regular matrices send `η̂` to the unit columns**: `L_0(b_i) η̂ = e_i`. -/
theorem regL_eta (hA : s.ActionChecks A) {E : FM} (hE : ∀ l < s.kdim, E l 0 = s.trL A l) {i : ℕ}
    (hi : i < s.kdim) : fmul s.kdim s.kdim 1 (s.mat A (s.actLIdx 0 i)) E = ucol s.kdim i := by
  refine Boxed.ext (boxed_fmul _ _ _ _ _) (boxed_ucol _ _) fun m hm b hb => ?_
  obtain rfl : b = 0 := by omega
  have e : ∀ l : Fin s.kdim, s.mat A (s.actLIdx 0 i) m l * E l 0 =
      s.cst A ⟨m, hm⟩ ⟨i, hi⟩ l * Matrix.trace (s.regL A l) := by
    intro l
    rw [hE l l.isLt, ← hA.regLeft ⟨i, hi⟩ ⟨m, hm⟩ l]
    simp only [trL, Fin.is_lt, ↓reduceDIte, Fin.eta]
    rfl
  simp only [fmul, hm, Nat.zero_lt_one, and_self, ↓reduceIte]
  rw [Finset.sum_range, Finset.sum_congr rfl fun l _ => e l, sum_cst_trace' hA]
  simp [SymPlGH.Decision.Even.unitCol, hm]

/-- **The square law of the left actions**: `Σ_i L_c(b_i)² = 1` on every letter code `c`. -/
theorem sqLaw_actL (hA : s.ActionChecks A) {c : ℕ} (hc : c ≤ s.dims.length) :
    ∑ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i))
      (s.mat A (s.actLIdx c i)) = fid (s.cdim c) := by
  have hB : Boxed (s.cdim c) (s.cdim c) (∑ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c)
      (s.mat A (s.actLIdx c i)) (s.mat A (s.actLIdx c i))) := Boxed.sum _ fun i _ => boxed_fmul _ _ _ _ _
  rw [← fbox_of_boxed hB, ← fbox_of_boxed (boxed_fid (s.cdim c)), fbox_eq_iff, fmat_fid, fmat_sum,
    Finset.sum_range]
  simp only [fmat_fmul]
  rcases c with _ | g
  · rw [cdim_zero]
    exact hA.sumSq
  · rw [cdim_succ]
    exact sum_sq_letL hA (by omega)

/-- **The square law of the right actions**: `Σ_i R_c(b_i)² = 1` on every letter code `c`. -/
theorem sqLaw_actR (hA : s.ActionChecks A) {c : ℕ} (hc : c ≤ s.dims.length) :
    ∑ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i))
      (s.mat A (s.actRIdx c i)) = fid (s.cdim c) := by
  have hB : Boxed (s.cdim c) (s.cdim c) (∑ i ∈ Finset.range s.kdim, fmul (s.cdim c) (s.cdim c) (s.cdim c)
      (s.mat A (s.actRIdx c i)) (s.mat A (s.actRIdx c i))) := Boxed.sum _ fun i _ => boxed_fmul _ _ _ _ _
  rw [← fbox_of_boxed hB, ← fbox_of_boxed (boxed_fid (s.cdim c)), fbox_eq_iff, fmat_fid, fmat_sum,
    Finset.sum_range]
  simp only [fmat_fmul]
  rcases c with _ | g
  · rw [cdim_zero]
    exact sum_sq_regR hA
  · rw [cdim_succ]
    exact sum_sq_letR hA (by omega)

/-! ### The values of the unitor tokens -/

/-- An `r × c` matrix tensored with a `1 × 1` scalar matrix is its multiple. -/
theorem fkron_scalar_right {r c : ℕ} (x : ℂ) {L : FM} (hL : Boxed r c L) :
    fkron r c 1 1 L (fbox 1 1 (fun _ _ => x)) = x • L := by
  funext a b
  by_cases h : a < r ∧ b < c
  · simp [fkron, fbox, h, Nat.mod_one, mul_comm]
  · simp [fkron, h, hL a b h]

/-- Left multiplication distributes over a finite sum. -/
theorem fmul_sum_range_right (r m c k : ℕ) (X : FM) (Y : ℕ → FM) :
    fmul r m c X (∑ i ∈ Finset.range k, Y i) = ∑ i ∈ Finset.range k, fmul r m c X (Y i) :=
  SymPlGH.Decision.Diagram.fmul_sum_right r m c X (Finset.range k) Y

/-- **The left unitor value**: `(Σ_l e_l^† ⊗ L_l) (Σ_i R_i ⊗ L_i) (η̂ ⊗ J) = J` when `R_i η̂ = e_i` and
`Σ_i L_i² = 1`. -/
theorem lu_value {k d n : ℕ} (L R : ℕ → FM) (E J : FM) (hR : ∀ i < k, fmul k k 1 (R i) E = ucol k i)
    (hsq : ∑ i ∈ Finset.range k, fmul d d d (L i) (L i) = fid d) (hJ : Boxed d n J) :
    fmul d (k * d) n (fmul d (k * d) (k * d)
      (∑ l ∈ Finset.range k, fkron 1 k d d (fadj k 1 (ucol k l)) (L l))
      (∑ i ∈ Finset.range k, fkron k k d d (R i) (L i))) (fkron k 1 d n E J) = J := by
  have h1 : fmul (k * d) (k * d) n (∑ i ∈ Finset.range k, fkron k k d d (R i) (L i)) (fkron k 1 d n E J) =
      ∑ i ∈ Finset.range k, fkron k 1 d n (ucol k i) (fmul d d n (L i) J) := by
    rw [RowsEnc.fmul_sum_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := fmul_fkron k k 1 d d n (R i) (L i) E J
    rw [Nat.one_mul] at e
    rw [e, hR i (Finset.mem_range.1 hi)]
  have h2 : ∀ i ∈ Finset.range k, fmul d (k * d) n
      (∑ l ∈ Finset.range k, fkron 1 k d d (fadj k 1 (ucol k l)) (L l))
      (fkron k 1 d n (ucol k i) (fmul d d n (L i) J)) = fmul d d n (fmul d d d (L i) (L i)) J := by
    intro i hi
    rw [RowsEnc.fmul_sum_left, Finset.sum_eq_single i]
    · have e := fmul_fkron 1 k 1 d d n (fadj k 1 (ucol k i)) (L i) (ucol k i) (fmul d d n (L i) J)
      simp only [Nat.one_mul] at e
      rw [e, fmul_ucol (Finset.mem_range.1 hi), fkron_scalar _ (boxed_fmul _ _ _ _ _), fmul_assoc]
      simp [SymPlGH.Decision.Even.unitCol, Finset.mem_range.1 hi]
    · intro l hl hli
      have e := fmul_fkron 1 k 1 d d n (fadj k 1 (ucol k l)) (L l) (ucol k i) (fmul d d n (L i) J)
      simp only [Nat.one_mul] at e
      rw [e, fmul_ucol (Finset.mem_range.1 hl), fkron_scalar _ (boxed_fmul _ _ _ _ _)]
      simp [SymPlGH.Decision.Even.unitCol, hli]
    · intro h
      exact absurd hi h
  rw [fmul_assoc, h1, fmul_sum_range_right, Finset.sum_congr rfl h2, ← RowsEnc.fmul_sum_left, hsq,
    fmul_fid_left hJ]

/-- **The right unitor value**: `(Σ_l R_l ⊗ e_l^†) (Σ_i R_i ⊗ L_i) (J ⊗ η̂) = J` when `L_i η̂ = e_i` and
`Σ_i R_i² = 1`. -/
theorem ru_value {k d n : ℕ} (R L : ℕ → FM) (E J : FM) (hL : ∀ i < k, fmul k k 1 (L i) E = ucol k i)
    (hsq : ∑ i ∈ Finset.range k, fmul d d d (R i) (R i) = fid d) (hJ : Boxed d n J) :
    fmul d (d * k) n (fmul d (d * k) (d * k)
      (∑ l ∈ Finset.range k, fkron d d 1 k (R l) (fadj k 1 (ucol k l)))
      (∑ i ∈ Finset.range k, fkron d d k k (R i) (L i))) (fkron d n k 1 J E) = J := by
  have h1 : fmul (d * k) (d * k) n (∑ i ∈ Finset.range k, fkron d d k k (R i) (L i)) (fkron d n k 1 J E) =
      ∑ i ∈ Finset.range k, fkron d n k 1 (fmul d d n (R i) J) (ucol k i) := by
    rw [RowsEnc.fmul_sum_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := fmul_fkron d d n k k 1 (R i) (L i) J E
    rw [Nat.mul_one] at e
    rw [e, hL i (Finset.mem_range.1 hi)]
  have h2 : ∀ i ∈ Finset.range k, fmul d (d * k) n
      (∑ l ∈ Finset.range k, fkron d d 1 k (R l) (fadj k 1 (ucol k l)))
      (fkron d n k 1 (fmul d d n (R i) J) (ucol k i)) = fmul d d n (fmul d d d (R i) (R i)) J := by
    intro i hi
    rw [RowsEnc.fmul_sum_left, Finset.sum_eq_single i]
    · have e := fmul_fkron d d n 1 k 1 (R i) (fadj k 1 (ucol k i)) (fmul d d n (R i) J) (ucol k i)
      simp only [Nat.mul_one] at e
      rw [e, fmul_ucol (Finset.mem_range.1 hi), fkron_scalar_right _ (boxed_fmul _ _ _ _ _), fmul_assoc]
      simp [SymPlGH.Decision.Even.unitCol, Finset.mem_range.1 hi]
    · intro l hl hli
      have e := fmul_fkron d d n 1 k 1 (R l) (fadj k 1 (ucol k l)) (fmul d d n (R i) J) (ucol k i)
      simp only [Nat.mul_one] at e
      rw [e, fmul_ucol (Finset.mem_range.1 hl), fkron_scalar_right _ (boxed_fmul _ _ _ _ _)]
      simp [SymPlGH.Decision.Even.unitCol, hli]
    · intro h
      exact absurd hi h
  rw [fmul_assoc, h1, fmul_sum_range_right, Finset.sum_congr rfl h2, ← RowsEnc.fmul_sum_left, hsq,
    fmul_fid_left hJ]

/-! ### The unitor identities -/

/-- **A decoded left unitor identity holds** (Rows (U)) at a letter code `c` for a token list `T` with the rows of
the letter, `(Σ_l e_l^† ⊗ L_c(b_l)) P_{0,c} (η̂ ⊗ T) = T`, when the basis columns are the unit columns, the slot `η̂`
holds the traces of the left regular matrices of the reference, and the action slots pass the action checks and
have the sizes of their letters. -/
theorem idOK_lu_of_ev (hk : 0 < s.kdim) (hAc : s.ActionChecks A) {bas : List ℕ}
    (hb : RowsEnc.BasisOK (s := s) (A := A) bas) {eta c : ℕ} (h0 : RowsEnc.ActSz s 0)
    (hc : RowsEnc.ActSz s c) (hcl : c ≤ s.dims.length)
    (heta : s.rows eta = s.kdim ∧ s.cols eta = 1 ∧ ∀ i < s.kdim, s.mat A eta i 0 = s.trL A i)
    {T : List MTok} {n : ℕ} {J : FM} (hT : Ev (s.mat A) s.rows s.cols T (s.cdim c, n, J))
    (hJ : Boxed (s.cdim c) n J) :
    s.IdOK A (RowsEnc.lactTok s.view bas c ++ projTok s.view 0 c ++ [(2, 0, 0)] ++
      ([(0, eta, 0)] ++ T ++ [(3, 0, 0)]) ++ [(2, 0, 0)], T) := by
  have hne : List.range s.kdim ≠ [] := by rw [Ne, List.range_eq_nil]; exact hk.ne'
  have hR0 : ∀ i < s.kdim, Ev (s.mat A) s.rows s.cols [(0, vActR s.view 0 i, 0)]
      (s.kdim, s.kdim, s.mat A (s.actRIdx 0 i)) := fun i hi =>
    ev_sizes (ev_mat _ 0) ((h0 i hi).2.2.1.trans (cdim_zero s)) ((h0 i hi).2.2.2.trans (cdim_zero s))
  have hLc : ∀ i < s.kdim, Ev (s.mat A) s.rows s.cols [(0, vActL s.view c i, 0)]
      (s.cdim c, s.cdim c, s.mat A (s.actLIdx c i)) := fun i hi =>
    ev_sizes (ev_mat _ 0) (hc i hi).1 (hc i hi).2.1
  have hbi : ∀ i < s.kdim, Ev (s.mat A) s.rows s.cols [(0, bas.getD i 0, 0)] (s.kdim, 1, ucol s.kdim i) :=
    fun i hi => ev_congr (ev_mat _ 0) (by rw [(hb i hi).1, (hb i hi).2.1, (hb i hi).2.2])
  have Ea : Ev (s.mat A) s.rows s.cols (RowsEnc.lactTok s.view bas c) (s.cdim c, s.kdim * s.cdim c,
      ∑ l ∈ Finset.range s.kdim, fkron 1 s.kdim (s.cdim c) (s.cdim c) (fadj s.kdim 1 (ucol s.kdim l))
        (s.mat A (s.actLIdx c l))) := by
    unfold RowsEnc.lactTok
    rw [← RowsEnc.list_sum_range]
    refine ev_sumTerms _ _ hne (fun i hi => ?_) (fun i _ => (boxed_fkron _ _ _ _ _ _).mono (Nat.one_mul _) rfl)
    have hi := List.mem_range.1 hi
    exact ev_sizes (ev_kron (ev_adj (hbi i hi) 0 0) (hLc i hi) 0 0) (Nat.one_mul _) rfl
  have Ep : Ev (s.mat A) s.rows s.cols (projTok s.view 0 c) (s.kdim * s.cdim c, s.kdim * s.cdim c,
      ∑ i ∈ Finset.range s.kdim, fkron s.kdim s.kdim (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx 0 i))
        (s.mat A (s.actLIdx c i))) := by
    unfold projTok
    rw [← RowsEnc.list_sum_range]
    refine ev_sumTerms _ _ hne (fun i hi => ?_) (fun i _ => boxed_fkron _ _ _ _ _ _)
    have hi := List.mem_range.1 hi
    exact ev_kron (hR0 i hi) (hLc i hi) 0 0
  have Ee := ev_sizes (ev_kron (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) eta 0)
    heta.1 heta.2.1) hT 0 0) rfl (Nat.one_mul _)
  refine idOK_of_ev (ev_mul (ev_mul Ea Ep 0 0) Ee 0 0) hT ?_
  exact congrArg (fbox _ _) (lu_value _ _ _ _ (fun i hi => regR_eta hAc heta.2.2 hi) (sqLaw_actL hAc hcl) hJ)

/-- **A decoded right unitor identity holds** (Rows (U)) under the hypotheses of `Shape.idOK_lu_of_ev`:
`(Σ_l R_c(b_l) ⊗ e_l^†) P_{c,0} (T ⊗ η̂) = T`. -/
theorem idOK_ru_of_ev (hk : 0 < s.kdim) (hAc : s.ActionChecks A) {bas : List ℕ}
    (hb : RowsEnc.BasisOK (s := s) (A := A) bas) {eta c : ℕ} (h0 : RowsEnc.ActSz s 0)
    (hc : RowsEnc.ActSz s c) (hcl : c ≤ s.dims.length)
    (heta : s.rows eta = s.kdim ∧ s.cols eta = 1 ∧ ∀ i < s.kdim, s.mat A eta i 0 = s.trL A i)
    {T : List MTok} {n : ℕ} {J : FM} (hT : Ev (s.mat A) s.rows s.cols T (s.cdim c, n, J))
    (hJ : Boxed (s.cdim c) n J) :
    s.IdOK A (RowsEnc.ractTok s.view bas c ++ projTok s.view c 0 ++ [(2, 0, 0)] ++
      (T ++ [(0, eta, 0)] ++ [(3, 0, 0)]) ++ [(2, 0, 0)], T) := by
  have hne : List.range s.kdim ≠ [] := by rw [Ne, List.range_eq_nil]; exact hk.ne'
  have hL0 : ∀ i < s.kdim, Ev (s.mat A) s.rows s.cols [(0, vActL s.view 0 i, 0)]
      (s.kdim, s.kdim, s.mat A (s.actLIdx 0 i)) := fun i hi =>
    ev_sizes (ev_mat _ 0) ((h0 i hi).1.trans (cdim_zero s)) ((h0 i hi).2.1.trans (cdim_zero s))
  have hRc : ∀ i < s.kdim, Ev (s.mat A) s.rows s.cols [(0, vActR s.view c i, 0)]
      (s.cdim c, s.cdim c, s.mat A (s.actRIdx c i)) := fun i hi =>
    ev_sizes (ev_mat _ 0) (hc i hi).2.2.1 (hc i hi).2.2.2
  have hbi : ∀ i < s.kdim, Ev (s.mat A) s.rows s.cols [(0, bas.getD i 0, 0)] (s.kdim, 1, ucol s.kdim i) :=
    fun i hi => ev_congr (ev_mat _ 0) (by rw [(hb i hi).1, (hb i hi).2.1, (hb i hi).2.2])
  have Ea : Ev (s.mat A) s.rows s.cols (RowsEnc.ractTok s.view bas c) (s.cdim c, s.cdim c * s.kdim,
      ∑ l ∈ Finset.range s.kdim, fkron (s.cdim c) (s.cdim c) 1 s.kdim (s.mat A (s.actRIdx c l))
        (fadj s.kdim 1 (ucol s.kdim l))) := by
    unfold RowsEnc.ractTok
    rw [← RowsEnc.list_sum_range]
    refine ev_sumTerms _ _ hne (fun i hi => ?_) (fun i _ => (boxed_fkron _ _ _ _ _ _).mono (Nat.mul_one _) rfl)
    have hi := List.mem_range.1 hi
    exact ev_sizes (ev_kron (hRc i hi) (ev_adj (hbi i hi) 0 0) 0 0) (Nat.mul_one _) rfl
  have Ep : Ev (s.mat A) s.rows s.cols (projTok s.view c 0) (s.cdim c * s.kdim, s.cdim c * s.kdim,
      ∑ i ∈ Finset.range s.kdim, fkron (s.cdim c) (s.cdim c) s.kdim s.kdim (s.mat A (s.actRIdx c i))
        (s.mat A (s.actLIdx 0 i))) := by
    unfold projTok
    rw [← RowsEnc.list_sum_range]
    refine ev_sumTerms _ _ hne (fun i hi => ?_) (fun i _ => boxed_fkron _ _ _ _ _ _)
    have hi := List.mem_range.1 hi
    exact ev_kron (hRc i hi) (hL0 i hi) 0 0
  have Ee := ev_sizes (ev_kron hT (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) eta 0)
    heta.1 heta.2.1) 0 0) rfl (Nat.mul_one _)
  refine idOK_of_ev (ev_mul (ev_mul Ea Ep 0 0) Ee 0 0) hT ?_
  exact congrArg (fbox _ _) (ru_value _ _ _ _ (fun i hi => regL_eta hAc heta.2.2 hi) (sqLaw_actR hAc hcl) hJ)

/-- **The decoded left unitor identity holds** at a letter code `c` with an encoding slot `j` of the rows of the
letter. -/
theorem idOK_luId (hk : 0 < s.kdim) (hAc : s.ActionChecks A) {bas : List ℕ}
    (hb : RowsEnc.BasisOK (s := s) (A := A) bas) {eta c j : ℕ} (h0 : RowsEnc.ActSz s 0)
    (hc : RowsEnc.ActSz s c) (hcl : c ≤ s.dims.length)
    (heta : s.rows eta = s.kdim ∧ s.cols eta = 1 ∧ ∀ i < s.kdim, s.mat A eta i 0 = s.trL A i)
    (hjr : s.rows j = s.cdim c) : s.IdOK A (RowsEnc.luId s.view bas eta c j) :=
  idOK_lu_of_ev hk hAc hb h0 hc hcl heta (ev_sizes (ev_mat j 0) hjr rfl) ((RowsEnc.boxed_mat j).mono hjr rfl)

/-- **The decoded right unitor identity holds** at a letter code `c` with an encoding slot `j` of the rows of the
letter. -/
theorem idOK_ruId (hk : 0 < s.kdim) (hAc : s.ActionChecks A) {bas : List ℕ}
    (hb : RowsEnc.BasisOK (s := s) (A := A) bas) {eta c j : ℕ} (h0 : RowsEnc.ActSz s 0)
    (hc : RowsEnc.ActSz s c) (hcl : c ≤ s.dims.length)
    (heta : s.rows eta = s.kdim ∧ s.cols eta = 1 ∧ ∀ i < s.kdim, s.mat A eta i 0 = s.trL A i)
    (hjr : s.rows j = s.cdim c) : s.IdOK A (RowsEnc.ruId s.view bas eta c j) :=
  idOK_ru_of_ev hk hAc hb h0 hc hcl heta (ev_sizes (ev_mat j 0) hjr rfl) ((RowsEnc.boxed_mat j).mono hjr rfl)

/-- **The unit laws of the projection of a letter code hold** (`Cols.unitPIds`): the unitor identities at the
identity of the letter. -/
theorem idOK_unitPIds (hk : 0 < s.kdim) (hAc : s.ActionChecks A) {bas : List ℕ}
    (hb : RowsEnc.BasisOK (s := s) (A := A) bas) {eta c : ℕ} (h0 : RowsEnc.ActSz s 0)
    (hc : RowsEnc.ActSz s c) (hcl : c ≤ s.dims.length)
    (heta : s.rows eta = s.kdim ∧ s.cols eta = 1 ∧ ∀ i < s.kdim, s.mat A eta i 0 = s.trL A i) :
    ∀ e ∈ Cols.unitPIds s bas eta c, s.IdOK A e := by
  intro e he
  simp only [Cols.unitPIds, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact idOK_lu_of_ev hk hAc hb h0 hc hcl heta (ev_id _ 0) (boxed_fid _)
  · exact idOK_ru_of_ev hk hAc hb h0 hc hcl heta (ev_id _ 0) (boxed_fid _)

/-- **The unit laws of the projections hold** (`Cols.unitPReq`) at the reference and at the letters of the columns
of a layout in column form. -/
theorem idOK_unitPReq {lay : Cols.ColsLayout} (hk : 0 < s.kdim) (hAc : s.ActionChecks A)
    (hb : RowsEnc.BasisOK (s := s) (A := A) lay.1.2.2.2.1)
    (heta : s.rows lay.1.1 = s.kdim ∧ s.cols lay.1.1 = 1 ∧ ∀ i < s.kdim, s.mat A lay.1.1 i 0 = s.trL A i)
    (hA : ∀ c ≤ s.dims.length, RowsEnc.ActSz s c) (hcodes : ∀ a ∈ lay.2.1, ∀ c ∈ a.2, c ≤ s.dims.length) :
    ∀ e ∈ Cols.unitPReq s lay, s.IdOK A e := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
  have hcl : c ≤ s.dims.length := by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Nat.zero_le _
    · obtain ⟨a, ha, hca⟩ := List.mem_flatMap.1 hc
      exact hcodes a ha c hca
  exact idOK_unitPIds hk hAc hb (hA 0 (Nat.zero_le _)) (hA c hcl) hcl heta e he

end Shape

end SymPlGH.Decision.Compile.Bal
