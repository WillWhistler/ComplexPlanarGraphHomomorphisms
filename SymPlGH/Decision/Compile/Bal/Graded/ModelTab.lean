module

public import SymPlGH.Decision.Compile.Bal.Graded.FormsSem
public import SymPlGH.Decision.Compile.Bal.Graded.Checks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letter table of a certificate in a model of its shape

Section 43 (unital commuting actions are checked on every supplied bimodule; the balanced
product and its projections). In a model of a shape (`Model s A`: a flat reading whose letter sizes,
actions and balancing projections are those of the shape), the token forms of the letter table
`ltabOf s g` push what the model reads:

* the projection of a nonempty letter list, `fP_{c l} = Σ_i R_c(b_i) ⊗ L_l(b_i) fP_l`, is pushed by `fPT`
  (`fPT_pushes`): the product of the join projection `P_{c,d}` with the identity and of the identity with
  `fP_l`, by the mixed product rule of Kronecker products;
* the two unitors (`lam_pushes`, `rho_pushes`): the actions of the basis on the first and last letter
  written with the literal unit columns of the reference.

The codes of the letter table are the letters of the shape and the outer letters of the grading part (`nO`).
`TabFacts`: at every code of the table the size of the table is that of the model and the action slots push the
actions of the model; at the letters of the shape this holds in every model whose action slots have the sizes of
their letters (`pushes_actL_shape`, `tabFacts_nil` without outer letters). So the facts `ModelTab` of `FormsSem`
hold, at the objects read by nonempty lists of codes of the table, in every model of the shape with `TabFacts`
whose basis slots are the unit columns (`modelTab_of_model`).
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

/-! ### Sums of flat matrices -/

/-- The flat Kronecker product is additive in its first factor over finite sums. -/
theorem fkron_sum_left (r₁ c₁ r₂ c₂ : ℕ) (k : ℕ) (f : ℕ → FM) (B : FM) :
    fkron r₁ c₁ r₂ c₂ (∑ i ∈ Finset.range k, f i) B = ∑ i ∈ Finset.range k, fkron r₁ c₁ r₂ c₂ (f i) B := by
  induction k with
  | zero => simp [fkron_zero_left]
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, fkron_add_left, ih]

/-- The flat product is additive in its first factor over finite sums. -/
theorem fmul_sum_left (r n c : ℕ) (k : ℕ) (f : ℕ → FM) (B : FM) :
    fmul r n c (∑ i ∈ Finset.range k, f i) B = ∑ i ∈ Finset.range k, fmul r n c (f i) B := by
  induction k with
  | zero => simp [fmul_zero_left]
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, fmul_add_left, ih]

/-- The sum of a mapped range list is the finite sum over the range. -/
theorem listSum_range (k : ℕ) (F : ℕ → FM) : ((List.range k).map F).sum = ∑ i ∈ Finset.range k, F i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### Pushing a sum -/

section Sum

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- Pushing the listed matrices each followed by an addition token adds their sum to the top of the
    stack. -/
theorem pushes_sum_aux {r c : ℕ} {f : ℕ → List MTok} {F : ℕ → FM} :
    ∀ (ts : List ℕ) (G : FM) (st : List (ℕ × ℕ × FM)), Boxed r c G →
      (∀ i ∈ ts, Pushes mat rows cols (f i) (r, c, F i) ∧ Boxed r c (F i)) →
      ((ts.map f).flatMap fun t => t ++ [((5 : ℕ), (0 : ℕ), (0 : ℕ))]).foldl (mstep (fOps mat) rows cols)
        (some ((r, c, G) :: st)) = some ((r, c, G + (ts.map F).sum) :: st)
  | [], G, st, _, _ => by simp
  | i :: ts, G, st, hG, h => by
    obtain ⟨hp, hb⟩ := h i (List.mem_cons_self ..)
    simp only [List.map_cons, List.flatMap_cons, List.foldl_append, List.sum_cons]
    rw [hp ((r, c, G) :: st)]
    have hstep : [((5 : ℕ), (0 : ℕ), (0 : ℕ))].foldl (mstep (fOps mat) rows cols)
        (some ((r, c, F i) :: (r, c, G) :: st)) = some ((r, c, G + F i) :: st) := by
      simp only [List.foldl_cons, List.foldl_nil, mstep, and_self, ite_true, fOps]
      rw [fbox_of_boxed (hG.add hb)]
    rw [hstep, pushes_sum_aux ts (G + F i) st (hG.add hb) fun j hj => h j (List.mem_cons_of_mem _ hj),
      add_assoc]

/-- **A sum of pushing token lists pushes the sum.** -/
theorem pushes_sumTerms {r c : ℕ} {f : ℕ → List MTok} {F : ℕ → FM} {k : ℕ} (hk : 0 < k)
    (h : ∀ i < k, Pushes mat rows cols (f i) (r, c, F i) ∧ Boxed r c (F i)) :
    Pushes mat rows cols (sumTerms ((List.range k).map f)) (r, c, ∑ i ∈ Finset.range k, F i) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro st
  rw [List.range_succ_eq_map, List.map_cons, sumTerms, List.foldl_append, (h 0 (by omega)).1 st,
    List.map_map, ← List.map_map (f := Nat.succ) (g := f)]
  rw [pushes_sum_aux _ (F 0) st (h 0 (by omega)).2 fun j hj => by
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    exact h _ (by simp at hj'; omega)]
  rw [List.map_map, ← listSum_range (k + 1), List.range_succ_eq_map, List.map_cons, List.sum_cons,
    List.map_map]

end Sum

/-! ### The letter table in a model -/

section Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) (g : GPart)

/-- The size facts of the action slots: the left and right action matrices of a letter have its size. -/
def ActSizes (s : Shape) : Prop :=
  ∀ c ≤ s.dims.length, ∀ i < s.kdim, s.rows (s.actLIdx c i) = s.cdim c ∧ s.cols (s.actLIdx c i) = s.cdim c ∧
    s.rows (s.actRIdx c i) = s.cdim c ∧ s.cols (s.actRIdx c i) = s.cdim c

variable {M g}

/-- The letter table of a shape and grading part has the reference dimension of the shape. -/
theorem ltab_kd : (ltabOf s g).kd = s.kdim := rfl

/-- A matrix of the shape listed with `n` rows and `n` columns equals its `n × n` box. -/
theorem mat_eq_fbox {k n : ℕ} (hr : s.rows k = n) (hc : s.cols k = n) : s.mat A k = fbox n n (s.mat A k) := by
  unfold Shape.mat
  rw [hr, hc]
  exact (fbox_of_boxed (boxed_fbox _ _ _)).symm

/-- The left action of a reference coordinate on a single letter is boxed at the letter dimension. -/
theorem boxed_lact1 {c i : ℕ} (hc : c ≤ s.ncode) (hi : i < s.kdim) :
    Boxed (M.r.dim c) (M.r.dim c) (M.r.lact [c] i) := by
  rw [M.lact_one c hc i hi, M.dim_eq c hc]; exact boxed_fbox _ _ _

/-- The right action of a reference coordinate on a single letter is boxed at the letter dimension. -/
theorem boxed_ract1 {c i : ℕ} (hc : c ≤ s.ncode) (hi : i < s.kdim) :
    Boxed (M.r.dim c) (M.r.dim c) (M.r.ract [c] i) := by
  rw [M.ract_one c hc i hi, M.dim_eq c hc]; exact boxed_fbox _ _ _

/-! ### The codes of the letter table -/

/-- Every listed letter code is at most the number of letters `nO s g`. -/
theorem le_nO {c : ℕ} (hc : c ≤ s.dims.length) : c ≤ nO s g := le_trans hc (Nat.le_add_right _ _)

/-- On listed letters, the letter table has the dimensions of the shape. -/
theorem ltab_dimC_shape {c : ℕ} (hc : c ≤ s.dims.length) : (ltabOf s g).dimC c = s.cdim c := by
  simp only [LTab.dimC, ltabOf]
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  rcases c with _ | c
  · simp [Shape.cdim]
  · simp [Shape.cdim, Shape.dim]

/-- On listed letters, the left action slots of the letter table are those of the shape. -/
theorem ltab_aL_shape {c : ℕ} (hc : c ≤ s.dims.length) (i : ℕ) : (ltabOf s g).aL c i = s.actLIdx c i := by
  simp only [LTab.aL, ltabOf, Shape.actLIdx]
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  have e : ((List.range (s.dims.length + 1)).map fun c => s.actL.getD c []).getD c [] = s.actL.getD c [] := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [e]

/-- The right action entry of the letter table is the right action index of the shape. -/
theorem ltab_aR_shape {c : ℕ} (hc : c ≤ s.dims.length) (i : ℕ) : (ltabOf s g).aR c i = s.actRIdx c i := by
  simp only [LTab.aR, ltabOf, Shape.actRIdx]
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  have e : ((List.range (s.dims.length + 1)).map fun c => s.actR.getD c []).getD c [] = s.actR.getD c [] := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [e]

/-- The token of a left action slot pushes the left action on the letter, boxed at the letter
    dimension. -/
theorem pushes_actL_shape (hs : ActSizes s) {c : ℕ} (hc : c ≤ s.dims.length) {i : ℕ} (hi : i < s.kdim) :
    Pushes (s.mat A) s.rows s.cols [(0, (ltabOf s g).aL c i, 0)] (M.r.dim c, M.r.dim c, M.r.lact [c] i) := by
  rw [ltab_aL_shape hc, M.lact_one c (Shape.le_ncode hc) i hi, M.dim_eq c (Shape.le_ncode hc),
    ← mat_eq_fbox (hs c hc i hi).1 (hs c hc i hi).2.1]
  have h := Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.actLIdx c i) 0
  rw [(hs c hc i hi).1, (hs c hc i hi).2.1] at h
  exact h

/-- The token of a right action slot pushes the right action on the letter, boxed at the letter
    dimension. -/
theorem pushes_actR_shape (hs : ActSizes s) {c : ℕ} (hc : c ≤ s.dims.length) {i : ℕ} (hi : i < s.kdim) :
    Pushes (s.mat A) s.rows s.cols [(0, (ltabOf s g).aR c i, 0)] (M.r.dim c, M.r.dim c, M.r.ract [c] i) := by
  rw [ltab_aR_shape hc, M.ract_one c (Shape.le_ncode hc) i hi, M.dim_eq c (Shape.le_ncode hc),
    ← mat_eq_fbox (hs c hc i hi).2.2.1 (hs c hc i hi).2.2.2]
  have h := Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols) (s.actRIdx c i) 0
  rw [(hs c hc i hi).2.2.1, (hs c hc i hi).2.2.2] at h
  exact h

variable (M g) in
/-- **The letter table in a model** (Section 43): at every code of the table (the letters of the shape and the
outer letters of the grading part) the size of the table is the size of the model, and the action slots of the
basis of the reference push the actions of the model, in their boxes. -/
structure TabFacts : Prop where
  dim : ∀ c ≤ nO s g, (ltabOf s g).dimC c = M.r.dim c
  actL : ∀ c ≤ nO s g, ∀ i < s.kdim,
    Pushes (s.mat A) s.rows s.cols [(0, (ltabOf s g).aL c i, 0)] (M.r.dim c, M.r.dim c, M.r.lact [c] i)
  actR : ∀ c ≤ nO s g, ∀ i < s.kdim,
    Pushes (s.mat A) s.rows s.cols [(0, (ltabOf s g).aR c i, 0)] (M.r.dim c, M.r.dim c, M.r.ract [c] i)
  boxL : ∀ c ≤ nO s g, ∀ i < s.kdim, Boxed (M.r.dim c) (M.r.dim c) (M.r.lact [c] i)
  boxR : ∀ c ≤ nO s g, ∀ i < s.kdim, Boxed (M.r.dim c) (M.r.dim c) (M.r.ract [c] i)

/-- The size of a code list in the letter table is its size in the model. -/
theorem ltab_sz (hT : TabFacts M g) (l : List ℕ) (hl : ∀ c ∈ l, c ≤ nO s g) :
    (ltabOf s g).sz l = szL M.r.dim l := by
  unfold LTab.sz szL
  congr 1
  exact List.map_congr_left fun c hc => hT.dim c (hl c hc)

/-- **The join projection** `P_{c,d} = Σ_i R_c(b_i) ⊗ L_d(b_i)` is pushed by its token form. -/
theorem pushes_projJ (hT : TabFacts M g) (hk : 0 < s.kdim) {c d : ℕ} (hc : c ≤ nO s g) (hd : d ≤ nO s g) :
    Pushes (s.mat A) s.rows s.cols ((ltabOf s g).projJ c d)
      (M.r.dim c * M.r.dim d, M.r.dim c * M.r.dim d, ∑ i ∈ Finset.range s.kdim,
        fkron (M.r.dim c) (M.r.dim c) (M.r.dim d) (M.r.dim d) (M.r.ract [c] i) (M.r.lact [d] i)) := by
  unfold LTab.projJ
  rw [ltab_kd]
  exact pushes_sumTerms hk fun i hi =>
    ⟨Pushes.kron (hT.actR c hc i hi) (hT.actL d hd i hi) 0 0, boxed_fkron _ _ _ _ _ _⟩

/-- The right fold of the projection step over a nonempty list gives the projection form with its
    head and sizes. -/
theorem fPT_foldr (V : LTab) : ∀ l : List ℕ, l ≠ [] →
    l.foldr V.fPStep none = some (V.fPT l, l.headI, V.sz l, V.sz l.tail)
  | [], h => absurd rfl h
  | [c], _ => by simp [LTab.fPStep, LTab.fPNew, LTab.fPT, LTab.sz]
  | c :: d :: w, _ => by
    have ih := fPT_foldr V (d :: w) (by simp)
    have e : V.fPT (c :: d :: w) = (V.fPCons c (V.fPT (d :: w), (d :: w).headI, V.sz (d :: w),
        V.sz (d :: w).tail)).1 := by
      rw [LTab.fPT, List.foldr_cons, ih]; rfl
    rw [List.foldr_cons, ih, e]
    simp [LTab.fPStep, LTab.fPCons, LTab.sz]

/-- **The projection of a nonempty list of letters of the shape is pushed by its token form.** -/
theorem fPT_pushes (hT : TabFacts M g) (hk : 0 < s.kdim) :
    ∀ l : List ℕ, l ≠ [] → (∀ c ∈ l, c ≤ nO s g) →
      Pushes (s.mat A) s.rows s.cols ((ltabOf s g).fPT l) (szL M.r.dim l, szL M.r.dim l, M.r.fP l)
  | [], h, _ => absurd rfl h
  | [c], _, hl => by
    have hcn : c ≤ nO s g := hl c (by simp)
    have h := Pushes.idm (mat := s.mat A) (rows := s.rows) (cols := s.cols) ((ltabOf s g).dimC c) 0
    rw [hT.dim c hcn] at h
    have e : (ltabOf s g).fPT [c] = [(1, (ltabOf s g).dimC c, 0)] := by
      simp [LTab.fPT, LTab.fPStep, LTab.fPNew]
    rw [e, hT.dim c hcn, M.fProgram_single]
    simpa [szL] using h
  | c :: d :: w, _, hl => by
    set V := ltabOf s g
    have hc : c ≤ nO s g := hl c (by simp)
    have hd : d ≤ nO s g := hl d (by simp)
    have ih := fPT_pushes hT hk (d :: w) (by simp) fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hst := fPT_foldr V (d :: w) (by simp)
    have e : V.fPT (c :: d :: w) = V.projJ c d ++ [(1, V.sz w, 0), (3, 0, 0), (1, V.dimC c, 0)] ++
        V.fPT (d :: w) ++ [(3, 0, 0), (2, 0, 0)] := by
      simp only [LTab.fPT, List.foldr_cons]
      simp only [List.foldr_cons] at hst
      rw [hst]
      simp [LTab.fPStep, LTab.fPCons, Option.elim]
    rw [e]
    set dc := M.r.dim c
    set dd := M.r.dim d
    set n' := szL M.r.dim w
    set m := szL M.r.dim (d :: w)
    have hm : m = dd * n' := by simp [m, dd, n', szL]
    have hA := Pushes.kron (pushes_projJ (M := M) hT hk hc hd)
      (Pushes.idm (mat := s.mat A) (rows := s.rows) (cols := s.cols) n' 0) 0 0
    have hB := Pushes.kron (Pushes.idm (mat := s.mat A) (rows := s.rows) (cols := s.cols) dc 0) ih 0 0
    have e1 : dc * dd * n' = dc * m := by rw [hm, Nat.mul_assoc]
    simp only at hA hB
    rw [e1] at hA
    have hAB := Pushes.mul hA hB rfl 0 0
    simp only at hAB
    have el : V.projJ c d ++ [(1, V.sz w, 0), (3, 0, 0), (1, V.dimC c, 0)] ++ V.fPT (d :: w) ++
        [((3 : ℕ), (0 : ℕ), (0 : ℕ)), (2, 0, 0)] =
        V.projJ c d ++ [((1 : ℕ), n', (0 : ℕ))] ++ [(3, 0, 0)] ++ ([(1, dc, 0)] ++ V.fPT (d :: w) ++ [(3, 0, 0)]) ++
          [(2, 0, 0)] := by
      rw [ltab_sz (M := M) hT w fun x hx => hl x (by simp [hx]), hT.dim c hc]
      simp
      exact ⟨rfl, rfl⟩
    rw [el]
    have hsz : szL M.r.dim (c :: d :: w) = dc * m := by simp [dc, m, szL]
    rw [hsz]
    convert hAB using 3
    -- the matrix identity
    rw [M.fProgram_cons c (d :: w) (by simp), fkron_sum_left, fmul_sum_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < s.kdim := Finset.mem_range.1 hi
    have hL : M.r.lact (d :: w) i = fkron dd dd n' n' (M.r.lact [d] i) (fid n') := by
      rcases w with _ | ⟨x, w⟩
      · simp only [n', szL, List.map_nil, List.prod_nil]
        exact (fkron_one_right (hT.boxL d hd i hi')).symm
      · exact M.lact_cons d (x :: w) (by simp) i
    rw [hL, ← fkron_assoc, ← hm, fmul_fkron]

end Model

/-! ### The unitors -/

/-- The unit row `e_i^†` of size `k`. -/
def unitRow (i : ℕ) : FM := fun a b => if a = 0 ∧ b = i then 1 else 0

/-- The unit column `e_i` of size `k`. -/
def unitColM (i : ℕ) : FM := fun a b => if a = i ∧ b = 0 then 1 else 0

/-- The adjoint of a unit column is the unit row. -/
theorem fadj_unitCol {k i : ℕ} : fadj k 1 (unitColM i) = fbox 1 k (unitRow i) := by
  funext a b
  simp only [fadj, unitColM, unitRow, fbox]
  split_ifs <;> simp_all

/-- The flat left action matrix `fActL k n L` is the sum over `i < k` of the unit row `i` tensored
    with `L i`. -/
theorem fActL_eq_sum (k n : ℕ) (L : ℕ → FM) :
    fActL k n L = ∑ i ∈ Finset.range k, fkron 1 k n n (fbox 1 k (unitRow i)) (L i) := by
  funext m j
  simp only [fActL, Finset.sum_apply, fkron, fbox, unitRow, one_mul]
  by_cases h : m < n ∧ j < k * n
  · have hjn : j / n < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.2)
    rw [Finset.sum_eq_single (j / n)]
    · simp [h.1, h.2, hjn, Nat.div_eq_of_lt h.1, Nat.mod_eq_of_lt h.1]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.2 hjn) hb
  · simp only [h, ite_false]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    simp

/-- The flat right action matrix `fActR k n R` is the sum over `i < k` of `R i` tensored with the
    unit row `i`. -/
theorem fActR_eq_sum (k n : ℕ) (R : ℕ → FM) :
    fActR k n R = ∑ i ∈ Finset.range k, fkron n n 1 k (R i) (fbox 1 k (unitRow i)) := by
  funext m j
  simp only [fActR, Finset.sum_apply, fkron, fbox, unitRow, mul_one, Nat.div_one, Nat.mod_one]
  by_cases h : m < n ∧ j < n * k
  · have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · have := h.2; rw [hk] at this; omega
      · exact hk
    have hjk : j % k < k := Nat.mod_lt _ hk
    rw [Finset.sum_eq_single (j % k)]
    · simp [h.1, h.2, hjk]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.2 hjk) hb
  · simp only [h, ite_false]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    simp

section Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {g : GPart}

/-- The basis slots hold the literal unit columns of the reference. -/
def BasisCols (s : Shape) (A : ℕ → FM) (g : GPart) : Prop :=
  ∀ i < s.kdim, s.rows (g.basis.getD i 0) = s.kdim ∧ s.cols (g.basis.getD i 0) = 1 ∧
    s.mat A (g.basis.getD i 0) = unitColM i

/-- Under the basis columns, the adjoint of the `i`-th basis column slot pushes the unit row `i`. -/
theorem pushes_unitRow (hb : BasisCols s A g) {i : ℕ} (hi : i < s.kdim) :
    Pushes (s.mat A) s.rows s.cols [(0, (ltabOf s g).eCol i, 0), (4, 0, 0)] (1, s.kdim, fbox 1 s.kdim (unitRow i)) := by
  have h := Pushes.adj (Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols) ((ltabOf s g).eCol i) 0) 0 0
  simp only [LTab.eCol, ltabOf] at h ⊢
  rw [(hb i hi).1, (hb i hi).2.1, (hb i hi).2.2, fadj_unitCol] at h
  exact h

/-- Under the table facts, the left action form on a valid code list pushes the left action of the
    model. -/
theorem pushes_lactT (hT : TabFacts M g) {X : List ℕ} (hX : X ≠ []) (hc : ∀ c ∈ X, c ≤ nO s g) {i : ℕ}
    (hi : i < s.kdim) :
    Pushes (s.mat A) s.rows s.cols ((ltabOf s g).lactT X i) (szL M.r.dim X, szL M.r.dim X, M.r.lact X i) := by
  obtain ⟨h, t, rfl⟩ : ∃ h t, X = h :: t := ⟨X.headI, X.tail, by cases X <;> simp_all⟩
  have hk := Pushes.kron (hT.actL h (hc h (by simp)) i hi)
    (Pushes.idm (mat := s.mat A) (rows := s.rows) (cols := s.cols) ((ltabOf s g).sz t) 0) 0 0
  have it : ∀ x ∈ t, x ≤ nO s g := fun x hx => hc x (by simp [hx])
  rw [ltab_sz (M := M) hT t it] at hk
  have e : szL M.r.dim (h :: t) = M.r.dim h * szL M.r.dim t := by simp [szL]
  rw [e]
  have el : (ltabOf s g).lactT (h :: t) i =
      [(0, (ltabOf s g).aL h i, 0)] ++ [((1 : ℕ), (ltabOf s g).sz t, (0 : ℕ))] ++ [(3, 0, 0)] := rfl
  rw [el, ltab_sz (M := M) hT t it]
  convert hk using 3
  rcases t with _ | ⟨x, t⟩
  · simp only [szL, List.map_nil, List.prod_nil]
    exact (fkron_one_right (hT.boxL h (hc h (by simp)) i hi)).symm
  · exact M.lact_cons h (x :: t) (by simp) i

/-- **The left unitor is pushed by its token form.** -/
theorem lam_pushes (hT : TabFacts M g) (hk : 0 < s.kdim) (hb : BasisCols s A g)
    {X : List ℕ} (hX : X ≠ []) (hc : ∀ c ∈ X, c ≤ nO s g) :
    Pushes (s.mat A) s.rows s.cols ((ltabOf s g).tlam X).2.2 (szL M.r.dim X, szL M.r.dim (0 :: X),
      mL M.r.dim (0 :: X) (0 :: X) X
        (fActL (M.r.dim 0) (szL M.r.dim X) fun i => mL M.r.dim X X X (M.r.lact X i) (M.r.fP X))
        (M.r.fP (0 :: X))) := by
  set n := szL M.r.dim X
  have hd0 : M.r.dim 0 = s.kdim := M.dim_zero
  have hterm : ∀ i < s.kdim, Pushes (s.mat A) s.rows s.cols
      ([(0, (ltabOf s g).eCol i, 0), (4, 0, 0)] ++ (ltabOf s g).lactT X i ++ (ltabOf s g).fPT X ++
        [(2, 0, 0), (3, 0, 0)])
      (1 * n, s.kdim * n, fkron 1 s.kdim n n (fbox 1 s.kdim (unitRow i))
        (fmul n n n (M.r.lact X i) (M.r.fP X))) ∧
      Boxed (1 * n) (s.kdim * n) (fkron 1 s.kdim n n (fbox 1 s.kdim (unitRow i))
        (fmul n n n (M.r.lact X i) (M.r.fP X))) := by
    intro i hi
    have hm := Pushes.mul (pushes_lactT (M := M) hT hX hc hi) (fPT_pushes (M := M) hT hk X hX hc) rfl 0 0
    have hkr := Pushes.kron (pushes_unitRow hb hi) hm 0 0
    have el : [(0, (ltabOf s g).eCol i, 0), (4, 0, 0)] ++ (ltabOf s g).lactT X i ++ (ltabOf s g).fPT X ++
        [((2 : ℕ), (0 : ℕ), (0 : ℕ)), (3, 0, 0)] =
        [(0, (ltabOf s g).eCol i, 0), (4, 0, 0)] ++ ((ltabOf s g).lactT X i ++ (ltabOf s g).fPT X ++
          [(2, 0, 0)]) ++ [(3, 0, 0)] := by simp
    rw [el]
    exact ⟨hkr, boxed_fkron _ _ _ _ _ _⟩
  have hsum := pushes_sumTerms hk hterm
  have hP0 := fPT_pushes (M := M) hT hk (0 :: X) (by simp) (by
    intro c hc'; rcases List.mem_cons.1 hc' with rfl | h
    · exact Nat.zero_le _
    · exact hc c h)
  have hsz0 : szL M.r.dim (0 :: X) = s.kdim * n := by simp [szL, hd0, n]
  rw [hsz0] at hP0
  have hall := Pushes.mul hsum hP0 rfl 0 0
  have el : ((ltabOf s g).tlam X).2.2 = sumTerms ((List.range s.kdim).map fun i =>
      [(0, (ltabOf s g).eCol i, 0), (4, 0, 0)] ++ (ltabOf s g).lactT X i ++ (ltabOf s g).fPT X ++
        [(2, 0, 0), (3, 0, 0)]) ++ (ltabOf s g).fPT (0 :: X) ++ [(2, 0, 0)] := by
    simp only [LTab.tlam, ltab_kd]
  rw [el, hsz0]
  convert hall using 3
  · simp
  · simp only [mL, hsz0, hd0, fActL_eq_sum, one_mul]
    rfl

end Model

section Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {g : GPart}

/-- Dropping the last entry commutes with consing onto a nonempty list. -/
theorem reverse_tail_cons {c : ℕ} {l : List ℕ} (hl : l ≠ []) :
    (c :: l).reverse.tail.reverse = c :: l.reverse.tail.reverse := by
  obtain ⟨x, r, hr⟩ : ∃ x r, l.reverse = x :: r := by
    cases h : l.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hl
    | cons x r => exact ⟨x, r, rfl⟩
  simp [List.reverse_cons, hr]

/-- The last entry of a nonempty list is not changed by consing. -/
theorem reverse_headI_cons {c : ℕ} {l : List ℕ} (hl : l ≠ []) :
    (c :: l).reverse.headI = l.reverse.headI := by
  obtain ⟨x, r, hr⟩ : ∃ x r, l.reverse = x :: r := by
    cases h : l.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hl
    | cons x r => exact ⟨x, r, rfl⟩
  simp [List.reverse_cons, hr]

/-- The size of a nonempty list is the size of its initial part times the dimension of its last
    entry. -/
theorem szL_split (dim : ℕ → ℕ) {X : List ℕ} (hX : X ≠ []) :
    szL dim X = szL dim X.reverse.tail.reverse * dim X.reverse.headI := by
  obtain ⟨x, r, hr⟩ : ∃ x r, X.reverse = x :: r := by
    cases h : X.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hX
    | cons x r => exact ⟨x, r, rfl⟩
  have hX' : X = r.reverse ++ [x] := by
    rw [← List.reverse_reverse X, hr]; simp
  rw [hr, hX']
  simp [szL]

/-- The right action on the last letter of a list is the identity on the others times the action on it. -/
theorem ract_last {i : ℕ} : ∀ X : List ℕ, X ≠ [] →
    (∀ c ∈ X, Boxed (M.r.dim c) (M.r.dim c) (M.r.ract [c] i)) →
    M.r.ract X i = fkron (szL M.r.dim X.reverse.tail.reverse) (szL M.r.dim X.reverse.tail.reverse)
      (M.r.dim X.reverse.headI) (M.r.dim X.reverse.headI) (fid (szL M.r.dim X.reverse.tail.reverse))
      (M.r.ract [X.reverse.headI] i)
  | [], h, _ => absurd rfl h
  | [c], _, hX => by
    simp only [List.reverse_singleton, List.tail_cons, List.reverse_nil, List.headI_cons, szL, List.map_nil,
      List.prod_nil]
    exact (fkron_one_left (hX c (List.mem_singleton_self c))).symm
  | c :: d :: w, _, hX => by
    have ih := ract_last (d :: w) (by simp) fun x hx => hX x (List.mem_cons_of_mem _ hx)
    rw [M.ract_cons c (d :: w) (by simp) i, ih, reverse_tail_cons (by simp : (d :: w) ≠ []),
      reverse_headI_cons (by simp : (d :: w) ≠ []), szL_split M.r.dim (by simp : (d :: w) ≠ []),
      fkron_assoc, fkron_fid]
    simp [szL]

/-- Under the table facts, the right action form on a valid code list pushes the right action of
    the model. -/
theorem pushes_ractT (hT : TabFacts M g) {X : List ℕ} (hX : X ≠ []) (hc : ∀ c ∈ X, c ≤ nO s g) {i : ℕ}
    (hi : i < s.kdim) :
    Pushes (s.mat A) s.rows s.cols ((ltabOf s g).ractT X i) (szL M.r.dim X, szL M.r.dim X, M.r.ract X i) := by
  have hlast : X.reverse.headI ∈ X := by
    obtain ⟨x, r, hr⟩ : ∃ x r, X.reverse = x :: r := by
      cases h : X.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hX
      | cons x r => exact ⟨x, r, rfl⟩
    rw [hr]; simp only [List.headI_cons]
    have : x ∈ X.reverse := by rw [hr]; exact List.mem_cons_self ..
    exact List.mem_reverse.1 this
  have hk := Pushes.kron (Pushes.idm (mat := s.mat A) (rows := s.rows) (cols := s.cols)
    ((ltabOf s g).sz X.reverse.tail.reverse) 0) (hT.actR _ (hc _ hlast) i hi) 0 0
  have it : ∀ x ∈ X.reverse.tail.reverse, x ≤ nO s g := fun x hx =>
    hc x (List.mem_reverse.1 (List.mem_of_mem_tail (List.mem_reverse.1 hx)))
  rw [ltab_sz (M := M) hT _ it] at hk
  have hsplit := szL_split M.r.dim hX
  have el : (ltabOf s g).ractT X i = [((1 : ℕ), (ltabOf s g).sz X.reverse.tail.reverse, (0 : ℕ))] ++
      [(0, (ltabOf s g).aR X.reverse.headI i, 0)] ++ [(3, 0, 0)] := rfl
  rw [el, ltab_sz (M := M) hT _ it, hsplit, ract_last X hX fun c hc' => hT.boxR c (hc c hc') i hi]
  exact hk

/-- **The right unitor is pushed by its token form.** -/
theorem rho_pushes (hT : TabFacts M g) (hk : 0 < s.kdim) (hb : BasisCols s A g)
    {X : List ℕ} (hX : X ≠ []) (hc : ∀ c ∈ X, c ≤ nO s g) :
    Pushes (s.mat A) s.rows s.cols ((ltabOf s g).trho X).2.2 (szL M.r.dim X, szL M.r.dim (X ++ [0]),
      mL M.r.dim (X ++ [0]) (X ++ [0]) X
        (fActR (M.r.dim 0) (szL M.r.dim X) fun i => mL M.r.dim X X X (M.r.ract X i) (M.r.fP X))
        (M.r.fP (X ++ [0]))) := by
  set n := szL M.r.dim X
  have hd0 : M.r.dim 0 = s.kdim := M.dim_zero
  have hterm : ∀ i < s.kdim, Pushes (s.mat A) s.rows s.cols
      ((ltabOf s g).ractT X i ++ (ltabOf s g).fPT X ++
        [(2, 0, 0), (0, (ltabOf s g).eCol i, 0), (4, 0, 0), (3, 0, 0)])
      (n * 1, n * s.kdim, fkron n n 1 s.kdim (fmul n n n (M.r.ract X i) (M.r.fP X))
        (fbox 1 s.kdim (unitRow i))) ∧
      Boxed (n * 1) (n * s.kdim) (fkron n n 1 s.kdim (fmul n n n (M.r.ract X i) (M.r.fP X))
        (fbox 1 s.kdim (unitRow i))) := by
    intro i hi
    have hm := Pushes.mul (pushes_ractT (M := M) hT hX hc hi) (fPT_pushes (M := M) hT hk X hX hc) rfl 0 0
    have hkr := Pushes.kron hm (pushes_unitRow hb hi) 0 0
    have el : (ltabOf s g).ractT X i ++ (ltabOf s g).fPT X ++
        [((2 : ℕ), (0 : ℕ), (0 : ℕ)), (0, (ltabOf s g).eCol i, 0), (4, 0, 0), (3, 0, 0)] =
        ((ltabOf s g).ractT X i ++ (ltabOf s g).fPT X ++ [(2, 0, 0)]) ++
          [(0, (ltabOf s g).eCol i, 0), (4, 0, 0)] ++ [(3, 0, 0)] := by simp
    rw [el]
    exact ⟨hkr, boxed_fkron _ _ _ _ _ _⟩
  have hsum := pushes_sumTerms hk hterm
  have hP0 := fPT_pushes (M := M) hT hk (X ++ [0]) (by simp) (by
    intro c hc'; rcases List.mem_append.1 hc' with h | h
    · exact hc c h
    · simp at h; omega)
  have hsz0 : szL M.r.dim (X ++ [0]) = n * s.kdim := by simp [szL, hd0, n]
  rw [hsz0] at hP0
  have hall := Pushes.mul hsum hP0 rfl 0 0
  have el : ((ltabOf s g).trho X).2.2 = sumTerms ((List.range s.kdim).map fun i =>
      (ltabOf s g).ractT X i ++ (ltabOf s g).fPT X ++
        [(2, 0, 0), (0, (ltabOf s g).eCol i, 0), (4, 0, 0), (3, 0, 0)]) ++ (ltabOf s g).fPT (X ++ [0]) ++
        [(2, 0, 0)] := by
    simp only [LTab.trho, ltab_kd]
  rw [el, hsz0]
  convert hall using 3
  · simp
  · simp only [mL, hsz0, hd0, fActR_eq_sum, mul_one]
    rfl

end Model

/-- A shape passing `actSizesB` has the action slot sizes `ActSizes`. -/
theorem actSizes_of {s : Shape} (h : actSizesB s = true) : ActSizes s := by
  intro c hc i hi
  simp only [actSizesB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h c (by omega) i hi
  exact ⟨h1, h2, h3, h4⟩

/-- A grading part passing `basisLit` at a shape with literal entries has the basis columns
    `BasisCols`. -/
theorem basisCols_of {s : Shape} {A : ℕ → FM} {g : GPart} {L : List ℝ} (hb : basisLit s g = true)
    (hl : s.Lits L A) : BasisCols s A g := by
  intro i hi
  simp only [basisLit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hb
  obtain ⟨⟨hr, hc⟩, he⟩ := hb.2 i hi
  have hlit : s.litOf (g.basis.getD i 0) = some (unitCol s.kdim i) := Encodable.encode_injective he
  refine ⟨hr, hc, ?_⟩
  funext a b
  simp only [Shape.mat, fbox, unitColM, hr, hc]
  by_cases hab : a < s.kdim ∧ b < 1
  · simp only [hab.1, hab.2, and_self, ite_true]
    rw [(hl _ _ hlit a (by rw [hr]; exact hab.1) b (by rw [hc]; exact hab.2)).2]
    have hb0 : b = 0 := by omega
    subst hb0
    simp [Shape.lnum, unitCol, List.getD_eq_getElem?_getD, hab.1]
    split_ifs <;> simp_all
  · simp only [hab, ite_false]
    split_ifs with h
    · exact absurd ⟨h.1 ▸ hi, by omega⟩ hab
    · rfl

/-- **The facts of the model on the letter table of a certificate** hold in every model of its shape in which the
letter table holds (`TabFacts`), at the objects read by codes of the table, when the basis slots are the unit
columns. -/
theorem modelTab_of_model {s : Shape} {A : ℕ → FM} (M : Model s A) {g : GPart} (hT : TabFacts M g)
    (hk : 0 < s.kdim) (hb : BasisCols s A g) :
    ModelTab M.r (s.mat A) s.rows s.cols (ltabOf s g) (nO s g) where
  unit := M.u_eq
  dim c hc := hT.dim c hc
  proj X hX := fPT_pushes (M := M) hT hk _ hX.1 hX.2
  lam X hX := by
    have h := lam_pushes (M := M) hT hk hb hX.1 hX.2
    rw [M.r.read_leftUnitor, M.r.ol_tensor, M.r.ol_unit, M.u_eq]
    exact h
  rho X hX := by
    have h := rho_pushes (M := M) hT hk hb hX.1 hX.2
    rw [M.r.read_rightUnitor, M.r.ol_tensor, M.r.ol_unit, M.u_eq]
    exact h

end SymPlGH.Decision.Compile.Bal.Graded
