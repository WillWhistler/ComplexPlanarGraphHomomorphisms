module

public import SymPlGH.Decision.Compile.Bal.RowsEnc
public import SymPlGH.Decision.Even.ExtraEntry

/-!
# The decoded unitor identities of a certificate in row form

Section 43 (on **every** supplied bimodule the checks are the two units, `L_aL_b=L_{ab}`,
`R_aR_b=R_{ba}`, `L_aR_b=R_bL_a` and both star identities on the basis) and the word encodings of
`WordDecode` (`WordEnc`: the unitors of the letters and of the empty word intertwine with identities).
In a model of a shape the reading of the left unitor of a letter `c` is the flat left action `K c → c`
cut down by the balancing projection (`FlatCat.read_leftUnitor`); with the literal unit columns `e_i` of
the reference it is `Σ_i e_i^† ⊗ L_c(b_i)` (`fActL_eq_sum`). The identity
`(Σ_i e_i^† ⊗ L_c(b_i)) P_{0,c} (η̂ ⊗ j) = j` between token lists (`luId`) therefore says that the left
unitor of the letter intertwines its encoding `j` with the identity (`lu_of_luId`), and likewise on the
right (`ruId`, `ru_of_ruId`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsEnc

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram RowsTok

local notation "ucol" => SymPlGH.Decision.Even.unitCol

/-! ### Tokens -/

/-- The tokens of the flat left action `Σ_i e_i^† ⊗ L_c(b_i)` with the basis slots `bas`. -/
def lactTok (v : ShapeView) (bas : List ℕ) (c : ℕ) : List MTok :=
  sumTerms ((List.range v.2.2.2.1).map fun i =>
    [(0, bas.getD i 0, 0), (4, 0, 0), (0, vActL v c i, 0), (3, 0, 0)])

/-- The tokens of the flat right action `Σ_i R_c(b_i) ⊗ e_i^†`. -/
def ractTok (v : ShapeView) (bas : List ℕ) (c : ℕ) : List MTok :=
  sumTerms ((List.range v.2.2.2.1).map fun i =>
    [(0, vActR v c i, 0), (0, bas.getD i 0, 0), (4, 0, 0), (3, 0, 0)])

/-- **The decoded left unitor identity** at the code `c` with encoding slot `j`:
`(Σ_i e_i^† ⊗ L_c(b_i)) P_{0,c} (η̂ ⊗ j) = j`. -/
def luId (v : ShapeView) (bas : List ℕ) (eta c j : ℕ) : List MTok × List MTok :=
  (lactTok v bas c ++ projTok v 0 c ++ [(2, 0, 0)] ++ ([(0, eta, 0)] ++ [(0, j, 0)] ++ [(3, 0, 0)]) ++
    [(2, 0, 0)], [(0, j, 0)])

/-- **The decoded right unitor identity**: `(Σ_i R_c(b_i) ⊗ e_i^†) P_{c,0} (j ⊗ η̂) = j`. -/
def ruId (v : ShapeView) (bas : List ℕ) (eta c j : ℕ) : List MTok × List MTok :=
  (ractTok v bas c ++ projTok v c 0 ++ [(2, 0, 0)] ++ ([(0, j, 0)] ++ [(0, eta, 0)] ++ [(3, 0, 0)]) ++
    [(2, 0, 0)], [(0, j, 0)])

/-! ### Flat actions as sums -/

/-- The flat left action matrix is the sum over `i < k` of the adjoint unit column `i` tensored
    with `Lf i`. -/
theorem fActL_eq_sum (k n : ℕ) (Lf : ℕ → FM) :
    fActL k n Lf = ∑ i ∈ Finset.range k, fkron 1 k n n (fadj k 1 (ucol k i)) (Lf i) := by
  funext m j
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [fActL, fkron, fadj, SymPlGH.Decision.Even.unitCol, one_mul]
  by_cases h : m < n ∧ j < k * n
  · have hjk : j / n < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.2)
    simp only [h, and_self, ↓reduceIte, Nat.div_eq_of_lt h.1, Nat.mod_eq_of_lt h.1, Nat.lt_one_iff]
    rw [Finset.sum_eq_single (j / n)]
    · simp [hjk]
    · intro b _ hb; simp; intro _ e; exact absurd e.symm hb
    · intro hb; exact absurd (Finset.mem_range.2 hjk) hb
  · simp only [h, ↓reduceIte, Finset.sum_const_zero]

/-- The flat right action matrix is the sum over `i < k` of `Rf i` tensored with the adjoint unit
    column `i`. -/
theorem fActR_eq_sum (k n : ℕ) (Rf : ℕ → FM) :
    fActR k n Rf = ∑ i ∈ Finset.range k, fkron n n 1 k (Rf i) (fadj k 1 (ucol k i)) := by
  funext m j
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [fActR, fkron, fadj, SymPlGH.Decision.Even.unitCol, mul_one]
  by_cases h : m < n ∧ j < n * k
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hjk : j % k < k := Nat.mod_lt _ hk
    simp only [h, and_self, ↓reduceIte, Nat.div_one, Nat.mod_one, Nat.lt_one_iff]
    rw [Finset.sum_eq_single (j % k)]
    · simp [hjk]
    · intro b _ hb; simp; intro _ e; exact absurd e.symm hb
    · intro hb; exact absurd (Finset.mem_range.2 hjk) hb
  · simp only [h, ↓reduceIte, Finset.sum_const_zero]

/-! ### The unitor identities in a model -/

section Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

local notation "v" => s.view
local notation "ev" => Ev (s.mat A) s.rows s.cols
local notation "dm" => M.r.dim

/-- The unit letter has the reference dimension. -/
alias dim_zero := SymPlGH.Decision.Compile.Bal.Model.dim_zero

/-- The left action of a reference coordinate on a single letter is boxed at the letter dimension. -/
theorem boxed_lact {c i : ℕ} (hc : c ≤ s.ncode) (hi : i < s.kdim) : Boxed (dm c) (dm c) (M.r.lact [c] i) := by
  rw [M.lact_one _ hc _ hi, M.dim_eq _ hc]; exact boxed_fbox _ _ _

/-- The right action of a reference coordinate on a single letter is boxed at the letter dimension. -/
theorem boxed_ract {c i : ℕ} (hc : c ≤ s.ncode) (hi : i < s.kdim) : Boxed (dm c) (dm c) (M.r.ract [c] i) := by
  rw [M.ract_one _ hc _ hi, M.dim_eq _ hc]; exact boxed_fbox _ _ _

/-- The basis slots hold the literal unit columns of the reference. -/
def BasisOK (bas : List ℕ) : Prop :=
  ∀ i < s.kdim, s.mat A (bas.getD i 0) = ucol s.kdim i ∧ s.rows (bas.getD i 0) = s.kdim ∧
    s.cols (bas.getD i 0) = 1

/-- For a nonzero reference with literal basis columns, the left action token expression evaluates
    to the left action of the model. -/
theorem lactTok_ev (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) {c : ℕ} (hc : ActSz s c)
    (hcn : c ≤ s.ncode) :
    ev (lactTok v bas c) (dm c, s.kdim * dm c,
      ∑ i ∈ Finset.range s.kdim, fkron 1 s.kdim (dm c) (dm c) (fadj s.kdim 1 (ucol s.kdim i))
        (M.r.lact [c] i)) := by
  unfold lactTok
  rw [← list_sum_range]
  refine ev_sumTerms _ _ (by rw [Ne, List.range_eq_nil]; exact hk.ne') (fun i hi => ?_)
    (fun i _ => (boxed_fkron _ _ _ _ _ _).mono (Nat.one_mul _) rfl)
  have hi' := List.mem_range.1 hi
  obtain ⟨hm, hr, hcl⟩ := hb i hi'
  have h1 := ev_kron (ev_adj (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (bas.getD i 0) 0) 0 0)
    (ev_mat (vActL v c i) 0) 0 0
  have e3 : s.rows (vActL v c i) = dm c := by rw [M.dim_eq _ hcn]; exact (hc i hi').1
  have e4 : s.cols (vActL v c i) = dm c := by rw [M.dim_eq _ hcn]; exact (hc i hi').2.1
  refine ev_congr h1 ?_
  rw [hm, hr, hcl, e3, e4, ← lact_eqc M hc hcn hi', Nat.one_mul]

/-- For a nonzero reference with literal basis columns, the right action token expression evaluates
    to the right action of the model. -/
theorem ractTok_ev (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) {c : ℕ} (hc : ActSz s c)
    (hcn : c ≤ s.ncode) :
    ev (ractTok v bas c) (dm c, dm c * s.kdim,
      ∑ i ∈ Finset.range s.kdim, fkron (dm c) (dm c) 1 s.kdim (M.r.ract [c] i)
        (fadj s.kdim 1 (ucol s.kdim i))) := by
  unfold ractTok
  rw [← list_sum_range]
  refine ev_sumTerms _ _ (by rw [Ne, List.range_eq_nil]; exact hk.ne') (fun i hi => ?_)
    (fun i _ => (boxed_fkron _ _ _ _ _ _).mono (Nat.mul_one _) rfl)
  have hi' := List.mem_range.1 hi
  obtain ⟨hm, hr, hcl⟩ := hb i hi'
  have h1 := ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (vActR v c i) 0)
    (ev_adj (ev_mat (bas.getD i 0) 0) 0 0) 0 0
  have e1 : s.rows (vActR v c i) = dm c := by rw [M.dim_eq _ hcn]; exact (hc i hi').2.2.1
  have e2 : s.cols (vActR v c i) = dm c := by rw [M.dim_eq _ hcn]; exact (hc i hi').2.2.2
  refine ev_congr h1 ?_
  rw [hm, hr, hcl, e1, e2, ← ract_eqc M hc hcn hi', Nat.mul_one]

/-- **The decoded left unitor identity in the model**: the left unitor of an object with the letter list
`[c]` intertwines the encoding `j` with the identity. -/
theorem lu_of_luId (hEx : s.Extra A) (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas)
    {eta c j n : ℕ} (h0 : ActSz s 0) (hc : ActSz s c) (hcn : c ≤ s.ncode) (her : s.rows eta = s.kdim)
    (hec : s.cols eta = 1) (hjr : s.rows j = dm c) (hjc : s.cols j = n) (hid : luId v bas eta c j ∈ s.extra)
    {X : M.C} (hX : M.r.ol X = [c]) :
    fmul (M.r.osz X) (M.r.osz (𝟙_ M.C ⊗ X)) (1 * n) (M.r.read (λ_ X).hom)
      (tensorEnc M.r (𝟙_ M.C) X 1 n (s.mat A eta) (s.mat A j)) = s.mat A j := by
  have hd0 := dim_zero M
  -- the tokens
  have Ea := lactTok_ev M hk hb hc hcn
  have Ep := ev_sizes (projTok_evc M hk h0 hc (Nat.zero_le _) hcn) (by rw [hd0]) (by rw [hd0])
  have E1 := ev_mul Ea Ep 0 0
  have Ee := ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) eta 0) (ev_mat j 0) 0 0
  rw [her, hec, hjr, hjc] at Ee
  have E := ev_mul E1 Ee 0 0
  have Er := ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) j 0
  rw [hjr, hjc] at Er
  obtain ⟨-, -, hv⟩ := extra_of_ev hEx hid E Er
  have hJ : Boxed (dm c) n (s.mat A j) := by rw [← hjr, ← hjc]; exact boxed_mat j
  rw [fbox_of_boxed (boxed_fmul _ _ _ _ _), Nat.one_mul, fbox_of_boxed hJ] at hv
  refine Eq.trans ?_ hv
  -- the model
  have hol : M.r.ol (𝟙_ M.C ⊗ X) = [0, c] := by rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq, hX]; rfl
  rw [M.r.read_leftUnitor, tensorEnc]
  simp only [mL, FlatCat.osz, hol, hX, M.r.ol_unit, M.u_eq]
  have hidem := fP_idem (r := M.r) (𝟙_ M.C ⊗ X)
  simp only [FlatCat.osz, hol] at hidem
  rw [← fmul_assoc, fmul_assoc _ _ _ _ _ (M.r.fP [0, c]) (M.r.fP [0, c]), hidem]
  simp only [szL_cons, szL_nil, Nat.mul_one, hd0, Nat.one_mul]
  congr 2
  · rw [fActL_eq_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [M.fProgram_single, fmul_fid_right (boxed_lact (c := c) M hcn (Finset.mem_range.1 hi))]
  · rw [M.fProgram_cons _ _ (List.cons_ne_nil _ _)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [M.fProgram_single, szL_cons, szL_nil, Nat.mul_one]
    rw [fmul_fid_right (boxed_ract (c := 0) M (Nat.zero_le _) hi'), fmul_fid_right (boxed_lact (c := c) M hcn hi'),
      hd0]

/-- **The decoded right unitor identity in the model.** -/
theorem ru_of_ruId (hEx : s.Extra A) (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas)
    {eta c j n : ℕ} (h0 : ActSz s 0) (hc : ActSz s c) (hcn : c ≤ s.ncode) (her : s.rows eta = s.kdim)
    (hec : s.cols eta = 1) (hjr : s.rows j = dm c) (hjc : s.cols j = n) (hid : ruId v bas eta c j ∈ s.extra)
    {X : M.C} (hX : M.r.ol X = [c]) :
    fmul (M.r.osz X) (M.r.osz (X ⊗ 𝟙_ M.C)) (n * 1) (M.r.read (ρ_ X).hom)
      (tensorEnc M.r X (𝟙_ M.C) n 1 (s.mat A j) (s.mat A eta)) = s.mat A j := by
  have hd0 := dim_zero M
  have Ea := ractTok_ev M hk hb hc hcn
  have Ep := ev_sizes (projTok_evc M hk hc h0 hcn (Nat.zero_le _)) (by rw [hd0]) (by rw [hd0])
  have E1 := ev_mul Ea Ep 0 0
  have Ee := ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) j 0) (ev_mat eta 0) 0 0
  rw [her, hec, hjr, hjc] at Ee
  have E := ev_mul E1 Ee 0 0
  have Er := ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) j 0
  rw [hjr, hjc] at Er
  obtain ⟨-, -, hv⟩ := extra_of_ev hEx hid E Er
  have hJ : Boxed (dm c) n (s.mat A j) := by rw [← hjr, ← hjc]; exact boxed_mat j
  rw [fbox_of_boxed (boxed_fmul _ _ _ _ _), Nat.mul_one, fbox_of_boxed hJ] at hv
  refine Eq.trans ?_ hv
  have hol : M.r.ol (X ⊗ 𝟙_ M.C) = [c, 0] := by rw [M.r.ol_tensor, M.r.ol_unit, M.u_eq, hX]; rfl
  rw [M.r.read_rightUnitor, tensorEnc]
  simp only [mL, FlatCat.osz, hol, hX, M.r.ol_unit, M.u_eq, List.singleton_append]
  have hidem := fP_idem (r := M.r) (X ⊗ 𝟙_ M.C)
  simp only [FlatCat.osz, hol] at hidem
  rw [← fmul_assoc, fmul_assoc _ _ _ _ _ (M.r.fP [c, 0]) (M.r.fP [c, 0]), hidem]
  simp only [szL_cons, szL_nil, Nat.mul_one, hd0]
  congr 2
  · rw [fActR_eq_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [M.fProgram_single, fmul_fid_right (boxed_ract (c := c) M hcn (Finset.mem_range.1 hi))]
  · rw [M.fProgram_cons _ _ (List.cons_ne_nil _ _)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [M.fProgram_single, szL_cons, szL_nil, Nat.mul_one]
    rw [fmul_fid_right (boxed_ract (c := c) M hcn hi'), fmul_fid_right (boxed_lact (c := 0) M (Nat.zero_le _) hi'),
      hd0]

end Model

end SymPlGH.Decision.Compile.Bal.RowsEnc
