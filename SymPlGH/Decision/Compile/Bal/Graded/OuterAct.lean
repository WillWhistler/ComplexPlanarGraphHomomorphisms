module

public import SymPlGH.Decision.Compile.Bal.Graded.Outer
public import SymPlGH.Decision.Compile.Bal.Graded.LetterSem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The action identities of the outer letters

Section 43 for the letters outside the shape of a grading part: the
further identities `outerIds` of an outer letter, with the basis slots the unit columns, the action slots of the
reference of its size and the action slots of the outer letter of the size of the letter, are the checks of that
letter in the shape with the outer letters appended (`letterChecks_of_outerIds`).
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open scoped Matrix

variable {s : Shape} {A : ℕ → FM} {g : GPart}

local notation "Pu" => Pushes (s.mat A) s.rows s.cols

/-- The `1 × 1` matrix of a scalar. -/
def scal1 (a : ℂ) : FM := fun i j => if i = 0 ∧ j = 0 then a else 0

/-- A scalar viewed as a `1 × 1` matrix is boxed to size `1 × 1`. -/
theorem boxed_scal1 (a : ℂ) : Boxed 1 1 (scal1 a) := fun i j h => by
  simp only [scal1]
  split_ifs with h'
  · omega
  · rfl

/-- Multiplying a matrix by the `m`-th unit row and unit column gives its diagonal entry at `m` as
    a `1 × 1` matrix. -/
theorem fmul_row_col {k : ℕ} {F : FM} {m : ℕ} (hm : m < k) :
    fmul 1 k 1 (fmul 1 k k (fbox 1 k (unitRow m)) F) (unitColM m) = scal1 (F m m) := by
  funext a b
  simp only [fmul, fbox, unitRow, unitColM, scal1]
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [Nat.lt_one_iff, and_self, ite_true]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_range.2 hm) h
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_range.2 hm) h
  · split_ifs <;> first | rfl | omega

/-- **The trace tokens push the trace** of a `k × k` matrix, as a `1 × 1` matrix. -/
theorem pushes_traceT (hb : BasisCols s A g) (hk : 0 < s.kdim) {M : List MTok} {F : FM}
    (hM : Pu M (s.kdim, s.kdim, F)) :
    Pu (traceT (ltabOf s g) M) (1, 1, scal1 (Matrix.trace (fmat s.kdim F))) := by
  have hterm : ∀ m < s.kdim, Pu ([(0, (ltabOf s g).eCol m, 0), (4, 0, 0)] ++ M ++
      [(2, 0, 0), (0, (ltabOf s g).eCol m, 0), (2, 0, 0)]) (1, 1, scal1 (F m m)) ∧ Boxed 1 1 (scal1 (F m m)) := by
    intro m hm
    obtain ⟨hr, hc, he⟩ := hb m hm
    have h1 := Pushes.mul (pushes_unitRow hb hm) hM rfl 0 0
    have h2 := Pushes.mul h1 (Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols)
      ((ltabOf s g).eCol m) 0) (by simp only [LTab.eCol, ltabOf]; rw [hr]) 0 0
    simp only [LTab.eCol, ltabOf] at h2
    rw [hc, he, fmul_row_col hm] at h2
    refine ⟨?_, boxed_scal1 _⟩
    have e : [(0, (ltabOf s g).eCol m, 0), (4, 0, 0)] ++ M ++ [(2, 0, 0), (0, (ltabOf s g).eCol m, 0), (2, 0, 0)] =
        [(0, (ltabOf s g).eCol m, 0), (4, 0, 0)] ++ M ++ [(2, 0, 0)] ++ [(0, (ltabOf s g).eCol m, 0)] ++
          [(2, 0, 0)] := by simp
    rw [e]
    exact h2
  have h := pushes_sumTerms (mat := s.mat A) (rows := s.rows) (cols := s.cols) hk hterm
  have e : ∑ m ∈ Finset.range s.kdim, scal1 (F m m) = scal1 (Matrix.trace (fmat s.kdim F)) := by
    funext a b
    simp only [Finset.sum_apply, scal1, Matrix.trace, Matrix.diag, fmat]
    split_ifs with hab
    · rw [Fin.sum_univ_eq_sum_range (fun m => F m m)]
    · simp
  rw [e] at h
  exact h

/-- Equal pushed matrices of the two sides of a holding identity. -/
theorem fmat_eq_of_idHolds {n : ℕ} {a b : List MTok} {F G : FM} (ha : Pu a (n, n, F)) (hb : Pu b (n, n, G))
    (h : IdHolds (s.mat A) s.rows s.cols (a, b)) : fmat n F = fmat n G := by
  obtain ⟨r, c, F', G', h1, h2, h3⟩ := h
  rw [mres_of_pushes ha] at h1
  rw [mres_of_pushes hb] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨-, -, rfl⟩ := h2
  rw [← fmat_fbox, h3, fmat_fbox]

/-- A scalar viewed as a `1 × 1` matrix is that scalar times the identity of size one. -/
theorem scal1_eq (a : ℂ) : scal1 a = a • fid 1 := by
  funext i j
  simp only [scal1, fid, Pi.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · simp

/-- The Kronecker product of a `1 × 1` scalar with a boxed square matrix is the scalar multiple. -/
theorem fkron_scal1 {n : ℕ} {F : FM} (hF : Boxed n n F) (a : ℂ) : fkron 1 1 n n (scal1 a) F = a • F := by
  rw [scal1_eq, fkron_smul_left, fkron_one_left hF]


/-- A scalar times a matrix: the Kronecker product with a `1 × 1` matrix. -/
theorem pushes_scal_kron {a b : List MTok} {x : ℂ} {n : ℕ} {F : FM} (ha : Pu a (1, 1, scal1 x))
    (hb : Pu b (n, n, F)) (hF : Boxed n n F) : Pu (a ++ b ++ [(3, 0, 0)]) (n, n, x • F) := by
  have h := Pushes.kron ha hb 0 0
  rw [Nat.one_mul, fkron_scal1 hF] at h
  exact h

/-- A sum of scalar multiples of matrices. -/
theorem pushes_sumScal {k n : ℕ} (hk : 0 < k) {a b : ℕ → List MTok} {x : ℕ → ℂ} {F : ℕ → FM}
    (ha : ∀ l < k, Pu (a l) (1, 1, scal1 (x l))) (hb : ∀ l < k, Pu (b l) (n, n, F l))
    (hF : ∀ l < k, Boxed n n (F l)) :
    Pu (sumTerms ((List.range k).map fun l => a l ++ b l ++ [(3, 0, 0)]))
      (n, n, ∑ l ∈ Finset.range k, x l • F l) :=
  pushes_sumTerms hk fun l hl => ⟨pushes_scal_kron (ha l hl) (hb l hl) (hF l hl), (hF l hl).smul _⟩

/-- Reading a flat matrix commutes with a finite linear combination over `range k`. -/
theorem fmat_sum_range (n k : ℕ) (x : ℕ → ℂ) (F : ℕ → FM) :
    fmat n (∑ l ∈ Finset.range k, x l • F l) = ∑ l : Fin k, x l • fmat n (F l) := by
  rw [fmat_sum, Finset.sum_range (fun l => fmat n (x l • F l))]
  rfl

/-- The size and the action slots of an outer letter: every left and right action slot of the basis has the size
of the letter. -/
def OuterSizes (s : Shape) (g : GPart) (m : ℕ) : Prop :=
  ∀ i < s.kdim, s.rows ((g.outer.getD m default).2.1.getD i 0) = (g.outer.getD m default).1 ∧
    s.cols ((g.outer.getD m default).2.1.getD i 0) = (g.outer.getD m default).1 ∧
    s.rows ((g.outer.getD m default).2.2.getD i 0) = (g.outer.getD m default).1 ∧
    s.cols ((g.outer.getD m default).2.2.getD i 0) = (g.outer.getD m default).1

/-- A grading part passing `outerOK` either has no outer letters or has its symmetric letters
    listed, literal basis columns, action slot sizes and a nonzero reference; and each outer letter
    passes its own checks. -/
theorem outerOK_parts (h : outerOK s g = true) :
    (g.outer.length = 0 ∨ (s.nsym ≤ s.dims.length ∧ basisLit s g = true ∧ actSizesB s = true ∧ 0 < s.kdim)) ∧
      ∀ m < g.outer.length, OuterSizes s g m := by
  unfold outerOK outerSizesB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨?_, fun m hm i hi => ?_⟩
  · rcases h.1 with h0 | ⟨⟨⟨hns, hb⟩, ha⟩, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hns, hb, ha, hk⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.2 m hm i hi
    exact ⟨h1, h2, h3, h4⟩

/-- The left action entry of the letter table at an outer letter is the listed left action of that
    letter. -/
theorem ltab_aL_outer {m : ℕ} (hm : m < g.outer.length) (i : ℕ) :
    (ltabOf s g).aL (s.dims.length + 1 + m) i = (g.outer.getD m default).2.1.getD i 0 := by
  simp only [LTab.aL, ltabOf]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range]
  rw [show s.dims.length + 1 + m - (s.dims.length + 1) = m by omega]
  have e : (g.outer.map (·.2.1)).getD m [] = (g.outer.getD m default).2.1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm]
    simp
  rw [e]

/-- The right action entry of the letter table at an outer letter is the listed right action of
    that letter. -/
theorem ltab_aR_outer {m : ℕ} (hm : m < g.outer.length) (i : ℕ) :
    (ltabOf s g).aR (s.dims.length + 1 + m) i = (g.outer.getD m default).2.2.getD i 0 := by
  simp only [LTab.aR, ltabOf]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range]
  rw [show s.dims.length + 1 + m - (s.dims.length + 1) = m by omega]
  have e : (g.outer.map (·.2.2)).getD m [] = (g.outer.getD m default).2.2 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm]
    simp
  rw [e]

/-- The letter table gives the `m`-th outer letter its listed dimension. -/
theorem ltab_dimC_outer {m : ℕ} (hm : m < g.outer.length) :
    (ltabOf s g).dimC (s.dims.length + 1 + m) = (g.outer.getD m default).1 := by
  simp only [LTab.dimC, ltabOf]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, show s.dims.length + 1 + m - (s.dims.length + 1) = m by omega]
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm]
  simp

/-- The structure constants `τ(L_l L_i L_j)` of the reference with natural indices. -/
def cstN (s : Shape) (A : ℕ → FM) (l i j : ℕ) : ℂ :=
  Matrix.trace (fmat s.kdim (fmul s.kdim s.kdim s.kdim (fmul s.kdim s.kdim s.kdim (s.mat A (s.actLIdx 0 l))
    (s.mat A (s.actLIdx 0 i))) (s.mat A (s.actLIdx 0 j))))

/-- The action slots of the reference push its regular matrices. -/
theorem pushes_ref (hs : ActSizes s) {i : ℕ} (hi : i < s.kdim) :
    Pu [(0, (ltabOf s g).aL 0 i, 0)] (s.kdim, s.kdim, s.mat A (s.actLIdx 0 i)) := by
  rw [ltab_aL_shape (Nat.zero_le _)]
  have h := Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.actLIdx 0 i) 0
  rw [(hs 0 (Nat.zero_le _) i hi).1, (hs 0 (Nat.zero_le _) i hi).2.1] at h
  simpa [Shape.cdim] using h

/-- **The structure constant tokens push the structure constants.** -/
theorem pushes_cstT (hb : BasisCols s A g) (hk : 0 < s.kdim) (hs : ActSizes s) {l i j : ℕ} (hl : l < s.kdim)
    (hi : i < s.kdim) (hj : j < s.kdim) :
    Pu (cstT (ltabOf s g) l i j) (1, 1, scal1 (cstN s A l i j)) := by
  have h1 := Pushes.mul (pushes_ref (g := g) (A := A) hs hl) (pushes_ref (g := g) (A := A) hs hi) rfl 0 0
  have h2 := Pushes.mul h1 (pushes_ref (g := g) (A := A) hs hj) rfl 0 0
  exact pushes_traceT hb hk h2

/-! ### The members of the action identities -/

section Mem

variable {V : LTab} {c : ℕ}

/-- The multiplicativity identity `L_i L_j = ∑_l c_{lij} L_l` of an outer letter is required. -/
theorem mem_outerIds_mulL {i j : ℕ} (hi : i < V.kd) (hj : j < V.kd) :
    ([(0, V.aL c i, 0)] ++ [(0, V.aL c j, 0)] ++ [(2, 0, 0)],
      sumTerms ((List.range V.kd).map fun l => cstT V l i j ++ [(0, V.aL c l, 0)] ++ [(3, 0, 0)])) ∈
      outerIds V c := by
  simp only [outerIds]
  exact List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

/-- The unit identity of the left action of an outer letter is required. -/
theorem mem_outerIds_unitL :
    (sumTerms ((List.range V.kd).map fun i => traceT V [(0, V.aL 0 i, 0)] ++ [(0, V.aL c i, 0)] ++ [(3, 0, 0)]),
      [(1, V.dimC c, 0)]) ∈ outerIds V c := by
  simp only [outerIds]
  exact List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <| List.mem_singleton.2 rfl

/-- The self-adjointness identity of the left action of an outer letter is required. -/
theorem mem_outerIds_saL {i : ℕ} (hi : i < V.kd) :
    ([(0, V.aL c i, 0)] ++ [(4, 0, 0)], [(0, V.aL c i, 0)]) ∈ outerIds V c := by
  simp only [outerIds]
  exact List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_left _ <| List.mem_append_right _ <| List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- The multiplicativity identity `R_i R_j = ∑_l c_{lji} R_l` of an outer letter is required. -/
theorem mem_outerIds_mulR {i j : ℕ} (hi : i < V.kd) (hj : j < V.kd) :
    ([(0, V.aR c i, 0)] ++ [(0, V.aR c j, 0)] ++ [(2, 0, 0)],
      sumTerms ((List.range V.kd).map fun l => cstT V l j i ++ [(0, V.aR c l, 0)] ++ [(3, 0, 0)])) ∈
      outerIds V c := by
  simp only [outerIds]
  exact List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_right _ <|
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

/-- The unit identity of the right action of an outer letter is required. -/
theorem mem_outerIds_unitR :
    (sumTerms ((List.range V.kd).map fun i => traceT V [(0, V.aL 0 i, 0)] ++ [(0, V.aR c i, 0)] ++ [(3, 0, 0)]),
      [(1, V.dimC c, 0)]) ∈ outerIds V c := by
  simp only [outerIds]
  exact List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <|
    List.mem_singleton.2 rfl

/-- The self-adjointness identity of the right action of an outer letter is required. -/
theorem mem_outerIds_saR {i : ℕ} (hi : i < V.kd) :
    ([(0, V.aR c i, 0)] ++ [(4, 0, 0)], [(0, V.aR c i, 0)]) ∈ outerIds V c := by
  simp only [outerIds]
  exact List.mem_append_left _ <| List.mem_append_right _ <| List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- The commutation identity of the left and right actions of an outer letter is required. -/
theorem mem_outerIds_comm {i j : ℕ} (hi : i < V.kd) (hj : j < V.kd) :
    ([(0, V.aL c i, 0)] ++ [(0, V.aR c j, 0)] ++ [(2, 0, 0)],
      [(0, V.aR c j, 0)] ++ [(0, V.aL c i, 0)] ++ [(2, 0, 0)]) ∈ outerIds V c := by
  simp only [outerIds]
  exact List.mem_append_right _ <|
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

end Mem

/-! ### The checks of an outer letter -/

section Letter

variable {m : ℕ} (hm : m < g.outer.length) (hsz : OuterSizes s g m)

include hm hsz in
/-- The left action slot of an outer letter pushes its matrix, of the size of the letter. -/
theorem pushes_outerL {i : ℕ} (hi : i < s.kdim) :
    Pu [(0, (ltabOf s g).aL (s.dims.length + 1 + m) i, 0)]
      ((g.outer.getD m default).1, (g.outer.getD m default).1, s.mat A ((g.outer.getD m default).2.1.getD i 0)) := by
  rw [ltab_aL_outer hm]
  have h := Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols)
    ((g.outer.getD m default).2.1.getD i 0) 0
  rw [(hsz i hi).1, (hsz i hi).2.1] at h
  exact h

include hm hsz in
/-- The right action slot of an outer letter pushes its matrix, of the size of the letter. -/
theorem pushes_outerR {i : ℕ} (hi : i < s.kdim) :
    Pu [(0, (ltabOf s g).aR (s.dims.length + 1 + m) i, 0)]
      ((g.outer.getD m default).1, (g.outer.getD m default).1, s.mat A ((g.outer.getD m default).2.2.getD i 0)) := by
  rw [ltab_aR_outer hm]
  have h := Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols)
    ((g.outer.getD m default).2.2.getD i 0) 0
  rw [(hsz i hi).2.2.1, (hsz i hi).2.2.2] at h
  exact h

include hm in
/-- The shape extended by the outer letters gives the `m`-th outer letter its listed dimension. -/
theorem withOuter_dim_outer : (s.withOuter g.outer).dim (s.dims.length + m) = (g.outer.getD m default).1 := by
  have := Shape.withOuter_cdim_outer s g.outer hm
  simpa [Shape.cdim, show s.dims.length + 1 + m - 1 = s.dims.length + m by omega,
    show s.dims.length + 1 + m ≠ 0 by omega] using this

include hm in
/-- The left action slots of the `m`-th outer letter in the extended shape are those listed for it. -/
theorem withOuter_actL_outer (i : ℕ) :
    (s.withOuter g.outer).actLIdx (s.dims.length + m + 1) i = (g.outer.getD m default).2.1.getD i 0 := by
  rw [show s.dims.length + m + 1 = s.dims.length + 1 + m by omega]
  exact Shape.withOuter_actLIdx_outer s g.outer hm i

include hm in
/-- The right action slots of the `m`-th outer letter in the extended shape are those listed for
    it. -/
theorem withOuter_actR_outer (i : ℕ) :
    (s.withOuter g.outer).actRIdx (s.dims.length + m + 1) i = (g.outer.getD m default).2.2.getD i 0 := by
  rw [show s.dims.length + m + 1 = s.dims.length + 1 + m by omega]
  exact Shape.withOuter_actRIdx_outer s g.outer hm i

include hm hsz in
/-- **The checks of an outer letter from its action identities** (Section 43 for a bimodule outside the shape): the
self-adjoint unital commuting left and right actions with the structure constants of the reference. -/
theorem letterChecks_of_outerIds (hb : BasisCols s A g) (hk : 0 < s.kdim) (hs : ActSizes s)
    (hid : ∀ e ∈ outerIds (ltabOf s g) (s.dims.length + 1 + m), IdHolds (s.mat A) s.rows s.cols e) :
    (s.withOuter g.outer).LetterChecks A (s.dims.length + m) := by
  set n := (s.withOuter g.outer).dim (s.dims.length + m) with hn
  have hd : (g.outer.getD m default).1 = n := (withOuter_dim_outer hm).symm
  have pL : ∀ i < s.kdim, Pu [(0, (ltabOf s g).aL (s.dims.length + 1 + m) i, 0)]
      (n, n, s.mat A ((s.withOuter g.outer).actLIdx (s.dims.length + m + 1) i)) := fun i hi => by
    have h := pushes_outerL (A := A) hm hsz hi
    rw [hd, ← withOuter_actL_outer hm] at h
    exact h
  have pR : ∀ i < s.kdim, Pu [(0, (ltabOf s g).aR (s.dims.length + 1 + m) i, 0)]
      (n, n, s.mat A ((s.withOuter g.outer).actRIdx (s.dims.length + m + 1) i)) := fun i hi => by
    have h := pushes_outerR (A := A) hm hsz hi
    rw [hd, ← withOuter_actR_outer hm] at h
    exact h
  have bL : ∀ i < s.kdim, Boxed n n (s.mat A ((s.withOuter g.outer).actLIdx (s.dims.length + m + 1) i)) :=
    fun i hi => by
      rw [withOuter_actL_outer hm, Shape.mat, (hsz i hi).1, (hsz i hi).2.1, hd]
      exact boxed_fbox _ _ _
  have bR : ∀ i < s.kdim, Boxed n n (s.mat A ((s.withOuter g.outer).actRIdx (s.dims.length + m + 1) i)) :=
    fun i hi => by
      rw [withOuter_actR_outer hm, Shape.mat, (hsz i hi).2.2.1, (hsz i hi).2.2.2, hd]
      exact boxed_fbox _ _ _
  have hdim : (ltabOf s g).dimC (s.dims.length + 1 + m) = n := by rw [ltab_dimC_outer hm, hd]
  have e1 : Pu [(1, (ltabOf s g).dimC (s.dims.length + 1 + m), 0)] (n, n, fid n) := by
    rw [hdim]; exact Pushes.idm n 0
  have hz := Shape.withOuter_actLIdx s g.outer (Nat.zero_le _)
  refine ⟨fun i j => ?_, ?_, fun i => ?_, fun i j => ?_, ?_, fun i => ?_, fun i j => ?_⟩
  · have h := fmat_eq_of_idHolds (Pushes.mul (pL i i.isLt) (pL j j.isLt) rfl 0 0)
      (pushes_sumScal (a := fun l => cstT (ltabOf s g) l i j)
        (b := fun l => [(0, (ltabOf s g).aL (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_cstT hb hk hs hl i.isLt j.isLt) pL bL)
      (hid _ (mem_outerIds_mulL (V := ltabOf s g) (c := s.dims.length + 1 + m) i.isLt j.isLt))
    rw [fmat_fmul, fmat_sum_range] at h
    simp only [cstN, fmat_fmul] at h
    simp only [Shape.letL, Shape.cst, Shape.regL, hz]
    exact h
  · have h := fmat_eq_of_idHolds
      (pushes_sumScal (a := fun l => traceT (ltabOf s g) [(0, (ltabOf s g).aL 0 l, 0)])
        (b := fun l => [(0, (ltabOf s g).aL (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_traceT hb hk (pushes_ref (g := g) hs hl)) pL bL) e1
      (hid _ (mem_outerIds_unitL (V := ltabOf s g) (c := s.dims.length + 1 + m)))
    rw [fmat_sum_range, fmat_fid] at h
    simp only [Shape.letL, Shape.regL, hz]
    exact h
  · have h := fmat_eq_of_idHolds (Pushes.adj (pL i i.isLt) 0 0) (pL i i.isLt)
      (hid _ (mem_outerIds_saL (V := ltabOf s g) (c := s.dims.length + 1 + m) i.isLt))
    rw [fmat_fadj] at h
    exact h
  · have h := fmat_eq_of_idHolds (Pushes.mul (pR i i.isLt) (pR j j.isLt) rfl 0 0)
      (pushes_sumScal (a := fun l => cstT (ltabOf s g) l j i)
        (b := fun l => [(0, (ltabOf s g).aR (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_cstT hb hk hs hl j.isLt i.isLt) pR bR)
      (hid _ (mem_outerIds_mulR (V := ltabOf s g) (c := s.dims.length + 1 + m) i.isLt j.isLt))
    rw [fmat_fmul, fmat_sum_range] at h
    simp only [cstN, fmat_fmul] at h
    simp only [Shape.letR, Shape.cst, Shape.regL, hz]
    exact h
  · have h := fmat_eq_of_idHolds
      (pushes_sumScal (a := fun l => traceT (ltabOf s g) [(0, (ltabOf s g).aL 0 l, 0)])
        (b := fun l => [(0, (ltabOf s g).aR (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_traceT hb hk (pushes_ref (g := g) hs hl)) pR bR) e1
      (hid _ (mem_outerIds_unitR (V := ltabOf s g) (c := s.dims.length + 1 + m)))
    rw [fmat_sum_range, fmat_fid] at h
    simp only [Shape.letR, Shape.regL, hz]
    exact h
  · have h := fmat_eq_of_idHolds (Pushes.adj (pR i i.isLt) 0 0) (pR i i.isLt)
      (hid _ (mem_outerIds_saR (V := ltabOf s g) (c := s.dims.length + 1 + m) i.isLt))
    rw [fmat_fadj] at h
    exact h
  · have h := fmat_eq_of_idHolds (Pushes.mul (pL i i.isLt) (pR j j.isLt) rfl 0 0)
      (Pushes.mul (pR j j.isLt) (pL i i.isLt) rfl 0 0)
      (hid _ (mem_outerIds_comm (V := ltabOf s g) (c := s.dims.length + 1 + m) i.isLt j.isLt))
    rw [fmat_fmul, fmat_fmul] at h
    exact h

end Letter

/-- **The letter table with outer letters** in a model with the outer facts of the grading part, when the action
slots of the shape and of the outer letters have the sizes of their letters. -/
theorem tabFacts_of {M : Model s A} (hs : ActSizes s) (hO : OuterFacts M g)
    (hsz : ∀ m < g.outer.length, OuterSizes s g m) : TabFacts M g where
  dim c hc := by
    rcases le_or_gt c s.dims.length with h | h
    · rw [ltab_dimC_shape h, M.dim_eq c (Shape.le_ncode h)]
    · obtain ⟨m, rfl⟩ : ∃ m, c = s.dims.length + 1 + m := ⟨c - s.dims.length - 1, by omega⟩
      have hm : m < g.outer.length := by simp only [nO] at hc; omega
      rw [ltab_dimC_outer hm, hO.dim m hm]
  actL c hc i hi := by
    rcases le_or_gt c s.dims.length with h | h
    · exact pushes_actL_shape hs h hi
    · obtain ⟨m, rfl⟩ : ∃ m, c = s.dims.length + 1 + m := ⟨c - s.dims.length - 1, by omega⟩
      have hm : m < g.outer.length := by simp only [nO] at hc; omega
      rw [hO.dim m hm, hO.lact m hm i hi, ← mat_eq_fbox (hsz m hm i hi).1 (hsz m hm i hi).2.1]
      exact pushes_outerL hm (hsz m hm) hi
  actR c hc i hi := by
    rcases le_or_gt c s.dims.length with h | h
    · exact pushes_actR_shape hs h hi
    · obtain ⟨m, rfl⟩ : ∃ m, c = s.dims.length + 1 + m := ⟨c - s.dims.length - 1, by omega⟩
      have hm : m < g.outer.length := by simp only [nO] at hc; omega
      rw [hO.dim m hm, hO.ract m hm i hi, ← mat_eq_fbox (hsz m hm i hi).2.2.1 (hsz m hm i hi).2.2.2]
      exact pushes_outerR hm (hsz m hm) hi
  boxL c hc i hi := by
    rcases le_or_gt c s.dims.length with h | h
    · exact boxed_lact1 (Shape.le_ncode h) hi
    · obtain ⟨m, rfl⟩ : ∃ m, c = s.dims.length + 1 + m := ⟨c - s.dims.length - 1, by omega⟩
      have hm : m < g.outer.length := by simp only [nO] at hc; omega
      rw [hO.lact m hm i hi, hO.dim m hm]
      exact boxed_fbox _ _ _
  boxR c hc i hi := by
    rcases le_or_gt c s.dims.length with h | h
    · exact boxed_ract1 (Shape.le_ncode h) hi
    · obtain ⟨m, rfl⟩ : ∃ m, c = s.dims.length + 1 + m := ⟨c - s.dims.length - 1, by omega⟩
      have hm : m < g.outer.length := by simp only [nO] at hc; omega
      rw [hO.ract m hm i hi, hO.dim m hm]
      exact boxed_fbox _ _ _

end SymPlGH.Decision.Compile.Bal.Graded
