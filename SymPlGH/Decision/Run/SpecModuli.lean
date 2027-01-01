module

public import SymPlGH.Decision.Run.SpecStage

/-!
# The moduli of the specialized entries

Lemma 18.4: after specialization all squared moduli are rational,
and the levels and twin weights are rational. The specialized entry
`i` is a root of unity times `∏_{k ∈ F} F_k^{V k i}`, a positive rational
known from the certificate (`prod_gen_split`). The stage
`specializeStageM` returns, besides the specialized code, these moduli as
pairs of positive integers (`DenotesM`), so that the later steps read levels
and bases exactly, without square roots.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Assembly SymPlGH.Algorithm
  SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog

/-- The modulus at row `x` and column `y` of a list of pairs (default `1/1`). -/
def modAt (m : List (List (ℕ × ℕ))) (x y : ℕ) : ℕ × ℕ := (m.getD x []).getD y (1, 1)

/-- A sheet code with the moduli of its entries. -/
def DenotesM (d : SheetCode × List (List (ℕ × ℕ))) (S : EdgeProblem) : Prop :=
  Denotes d.1 S ∧ ∀ (x : Fin S.rows) (y : Fin S.cols), 0 < (modAt d.2 x y).1 ∧
    0 < (modAt d.2 x y).2 ∧ ‖S.entry x y‖ = ((modAt d.2 x y).1 : ℝ) / (modAt d.2 x y).2

namespace Spec

/-- `∏_{k < n} f k` as a left fold. -/
def prodNat (n : ℕ) (f : ℕ → ℕ) : ℕ := (List.range n).foldl (fun acc k => acc * f k) 1

/-- The computed natural product is the finite product. -/
theorem prodNat_eq (n : ℕ) (f : ℕ → ℕ) : prodNat n f = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [prodNat]
  | succ n ih =>
    simp only [prodNat, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, Finset.prod_range_succ]

/-- The numerator of the modulus of entry `i`. -/
def modNum (c : SheetCode) (cert : Cert) (i : ℕ) : ℕ :=
  prodNat c.size fun k => if cert.2.2.2.getD k false && decide (0 ≤ mget cert.2.2.1 k i) then
    target k ^ (mget cert.2.2.1 k i).natAbs else 1

/-- The denominator of the modulus of entry `i`. -/
def modDen (c : SheetCode) (cert : Cert) (i : ℕ) : ℕ :=
  prodNat c.size fun k => if cert.2.2.2.getD k false && !decide (0 ≤ mget cert.2.2.1 k i) then
    target k ^ (mget cert.2.2.1 k i).natAbs else 1

/-- Every modulus numerator is positive. -/
theorem modNum_pos (c : SheetCode) (cert : Cert) (i : ℕ) : 0 < modNum c cert i := by
  rw [modNum, prodNat_eq]
  refine Finset.prod_pos fun k _ => ?_
  split_ifs
  · exact pow_pos (by have := one_lt_target k; omega) _
  · exact one_pos

/-- Every modulus denominator is positive. -/
theorem modDen_pos (c : SheetCode) (cert : Cert) (i : ℕ) : 0 < modDen c cert i := by
  rw [modDen, prodNat_eq]
  refine Finset.prod_pos fun k _ => ?_
  split_ifs
  · exact pow_pos (by have := one_lt_target k; omega) _
  · exact one_pos

/-- The modulus of an entry is the product of the target primes to the powers of the relation
    matrix. -/
theorem modNum_div (c : SheetCode) (cert : Cert) (i : Fin c.size) :
    (modNum c cert i : ℚ) / modDen c cert i =
      ∏ k ∈ toF c.size cert.2.2.2, ((target k : ℕ) : ℚ) ^ toMat c.size cert.2.2.1 k i := by
  rw [modNum, modDen, prodNat_eq, prodNat_eq]
  push_cast
  rw [← Finset.prod_div_distrib, toF, Finset.prod_filter]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [toMat]
  by_cases hF : cert.2.2.2.getD k false = true
  · simp only [hF, Bool.true_and, ↓reduceIte]
    by_cases hv : 0 ≤ mget cert.2.2.1 k i
    · simp only [hv, decide_true, Bool.not_true, ↓reduceIte, div_one, Bool.false_eq_true]
      rw [← zpow_natCast, Int.natAbs_of_nonneg hv]
    · simp only [hv, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      congr 1
      omega
  · simp only [hF, Bool.false_and, ↓reduceIte, Bool.false_eq_true, div_one]

/-- The moduli of the specialized code. -/
def moduli (c : SheetCode) (cert : Cert) : List (List (ℕ × ℕ)) :=
  (List.range c.rows).map fun x => (List.range c.cols).map fun y =>
    (modNum c cert (x * c.cols + y), modDen c cert (x * c.cols + y))

/-- The modulus of entry `(x, y)` is its numerator and denominator at index `x cols + y`. -/
theorem modAt_moduli (c : SheetCode) (cert : Cert) {x y : ℕ} (hx : x < c.rows) (hy : y < c.cols) :
    modAt (moduli c cert) x y = (modNum c cert (x * c.cols + y), modDen c cert (x * c.cols + y)) := by
  simp [modAt, moduli, List.getD_eq_getElem?_getD, hx, hy]

/-- The modulus of a specialized number. -/
theorem norm_spec {n : ℕ} (z : Fin n → ℂ) (U V : Matrix (Fin n) (Fin n) ℤ)
    (F : Finset (Fin n)) (htor : ∀ k ∉ F, IsOfFinOrder (pw z (Arithmetic.col U k)))
    (i : Fin n) :
    ‖spec z U V F i‖ = ((∏ k ∈ F, ((target k : ℕ) : ℚ) ^ V k i : ℚ) : ℝ) := by
  have h : spec z U V F i = ∏ k, gen z U F k ^ V k i := rfl
  rw [h, prod_gen_split, norm_mul]
  obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_prodC _ _ fun k hk =>
    isOfFinOrder_zpowC (htor k (Finset.mem_filter.1 hk).2) (V k i))
  rw [Complex.norm_eq_one_of_pow_eq_one hp hm.ne', one_mul, Complex.norm_ratCast,
    abs_of_pos (by exact_mod_cast pos_prod_target F _)]

/-- The entries of a code of a zero-free edge are well defined and nonzero. -/
theorem good_of_denotes {c : SheetCode} {S : EdgeProblem} {L : List ℝ}
    (hrows : c.rows = S.rows) (hcols : c.cols = S.cols)
    (hent : ∀ (x : Fin S.rows) (y : Fin S.cols), NumC.Good (envOf L) (c.entry x y) ∧
      S.entry x y = NumC.val (envOf L) (c.entry x y)) (hzf : S.ZeroFree) :
    ∀ i < c.size, NumC.Good (envOf L) (c.z i) ∧ NumC.val (envOf L) (c.z i) ≠ 0 := by
  intro i hi
  have hsize : c.size = S.rows * S.cols := by rw [SheetCode.size, hrows, hcols]
  obtain ⟨p, hp⟩ := (idx S c hsize).surjective ⟨i, hi⟩
  have hc' : 0 < S.cols := Fin.pos p.2
  have hi' : i = p.2 + S.cols * p.1 := by rw [← idx_val S c hsize, hp]
  have h1 : ((p.2 : ℕ) + S.cols * p.1) / S.cols = p.1 := by
    rw [Nat.add_mul_div_left _ _ hc', Nat.div_eq_of_lt p.2.isLt, zero_add]
  have h2 : ((p.2 : ℕ) + S.cols * p.1) % S.cols = p.2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
  have hz : c.z i = c.entry p.1 p.2 := by rw [SheetCode.z, hi', hcols, h1, h2]
  rw [hz]
  obtain ⟨g, v⟩ := hent p.1 p.2
  exact ⟨g, by rw [← v]; exact hzf _ _⟩

/-- **The moduli of the specialized edge.** -/
theorem moduli_step (c : SheetCode) (S : EdgeProblem) (hD : Denotes c S) (hzf : S.ZeroFree)
    (cert : Cert) (hv : valid c cert = true) (T : EdgeProblem) (hT : Denotes (out c cert) T)
    (hr : T.rows = S.rows) (hc : T.cols = S.cols) :
    ∀ (x : Fin T.rows) (y : Fin T.cols), 0 < (modAt (moduli c cert) x y).1 ∧
      0 < (modAt (moduli c cert) x y).2 ∧
      ‖T.entry x y‖ = ((modAt (moduli c cert) x y).1 : ℝ) / (modAt (moduli c cert) x y).2 := by
  obtain ⟨-, hrows, hcols, L, hL, hent⟩ := hD
  obtain ⟨-, -, -, L', hL', hentT⟩ := hT
  have hLL : L' = L := forall₂_describes_unique hL' hL
  subst hLL
  have hgood := good_of_denotes hrows hcols hent hzf
  obtain ⟨-, -, htor⟩ := valid_sound hL hgood cert hv
  intro x y
  have hx : (x : ℕ) < c.rows := by rw [hrows, ← hr]; exact x.isLt
  have hy : (y : ℕ) < c.cols := by rw [hcols, ← hc]; exact y.isLt
  have hi : (x : ℕ) * c.cols + y < c.size := by
    rw [SheetCode.size]
    calc (x : ℕ) * c.cols + y < x * c.cols + c.cols := by omega
      _ = (x + 1) * c.cols := by ring
      _ ≤ c.rows * c.cols := Nat.mul_le_mul_right _ hx
  rw [modAt_moduli c cert hx hy]
  refine ⟨modNum_pos _ _ _, modDen_pos _ _ _, ?_⟩
  have e1 := (hentT x y).2
  have hout : (out c cert).entry x y = specN c cert ((x : ℕ) * c.cols + y) := out_entry c cert hx hy
  rw [hout] at e1
  have e2 := (specN_spec hgood cert ⟨_, hi⟩).2
  rw [e1, e2, norm_spec _ _ _ _ htor]
  have := modNum_div c cert ⟨_, hi⟩
  rw [← this]
  push_cast
  rfl

namespace Prog

/-- `prodNat`. -/
def prodNatE {Γ : List Ty} (n : Expr Γ .nat) (f : Expr (.nat :: Γ) .nat) : Expr Γ .nat :=
  .fold (range n) (.const 1) (natMul v1 f.weaken1)

/-- The program `prodNatE` evaluates to `prodNat (n.eval env) fun k => f.eval (k, env)`. -/
@[simp] theorem eval_prodNatE {Γ : List Ty} (env : Env Γ) (n : Expr Γ .nat)
    (f : Expr (.nat :: Γ) .nat) :
    (prodNatE n f).eval env = prodNat (n.eval env) fun k => f.eval (k, env) := by
  simp [prodNatE, prodNat]

/-- `modNum` and `modDen`. -/
def modP (neg : Bool) : Expr [.prod sheetT (.prod certT .nat)] .nat :=
  prodNatE (sizeE (fst v0))
    (.cond (and (getD (snd (snd (snd (fst (snd v1))))) v0 false)
        (if neg then not (intLe (.const 0) (mgetE (fst (snd (snd (fst (snd v1))))) v0 (snd (snd v1))))
          else intLe (.const 0) (mgetE (fst (snd (snd (fst (snd v1))))) v0 (snd (snd v1)))))
      (natPow (natAdd (natPow (.const 2) (natPow (.const 2) v0)) (.const 1))
        (natAbs (mgetE (fst (snd (snd (fst (snd v1))))) v0 (snd (snd v1)))))
      (.const 1))

set_option linter.unusedSimpArgs false in
/-- `modNum` is computable as a function of the tuple of its arguments. -/
theorem modNum_computable : Computable fun p : SheetCode × Cert × ℕ => modNum p.1 p.2.1 p.2.2 :=
  (computable_closed (modP false) rfl).of_eq fun p => by
    simp only [modP, eval_prodNatE, eval_sizeE, eval_fst, eval_v0, modNum]
    congr 1; funext k
    simp only [eval_cond, eval_and, eval_getD, eval_snd, eval_fst, eval_v1, eval_v0, eval_intLe,
      eval_const, eval_mgetE, eval_natPow, eval_natAdd, eval_natAbs, Bool.false_eq_true,
      ↓reduceIte, target, Nat.fermatNumber]
    by_cases h1 : List.getD p.2.1.2.2.2 k false = true <;>
      by_cases h2 : 0 ≤ mget p.2.1.2.2.1 k p.2.2 <;> simp [h1, h2]

set_option linter.unusedSimpArgs false in
/-- `modDen` is computable as a function of the tuple of its arguments. -/
theorem modDen_computable : Computable fun p : SheetCode × Cert × ℕ => modDen p.1 p.2.1 p.2.2 :=
  (computable_closed (modP true) rfl).of_eq fun p => by
    simp only [modP, eval_prodNatE, eval_sizeE, eval_fst, eval_v0, modDen]
    congr 1; funext k
    simp only [eval_cond, eval_and, eval_getD, eval_snd, eval_fst, eval_v1, eval_v0, eval_intLe,
      eval_not, eval_const, eval_mgetE, eval_natPow, eval_natAdd, eval_natAbs, ↓reduceIte,
      target, Nat.fermatNumber]
    by_cases h1 : List.getD p.2.1.2.2.2 k false = true <;>
      by_cases h2 : 0 ≤ mget p.2.1.2.2.1 k p.2.2 <;> simp [h1, h2]

/-- `moduli`. -/
def moduliP : Expr [.prod sheetT certT] (.list (.list (.prod .nat .nat))) :=
  map (range (fst (fst (snd (fst v0)))))
    (map (range (snd (fst (snd (fst v1)))))
      (.pair
        (fn (σ := .prod sheetT (.prod certT .nat)) _ modNum_computable
          (.pair (fst v2) (.pair (snd v2) (natAdd (natMul v1 (snd (fst (snd (fst v2))))) v0))))
        (fn (σ := .prod sheetT (.prod certT .nat)) _ modDen_computable
          (.pair (fst v2) (.pair (snd v2) (natAdd (natMul v1 (snd (fst (snd (fst v2))))) v0))))))

/-- `moduli` is computable as a function of the tuple of its arguments. -/
theorem moduli_computable : Computable fun p : SheetCode × Cert => moduli p.1 p.2 :=
  (computable_closed moduliP rfl).of_eq fun p => by
    simp [moduliP, moduli, SheetCode.rows, SheetCode.cols]

end Prog

/-- The run of the stage with moduli. -/
noncomputable def runMP : Expr [sheetT] (.option (.prod sheetT (.list (.list (.prod .nat .nat))))) :=
  .let_ (Prog.fn (σ := sheetT) (τ := Prog.certT) choice.run choice.computable v0)
    (some (.pair (Prog.fn (σ := .prod sheetT Prog.certT) _ Prog.out_computable (.pair v1 v0))
      (Prog.fn (σ := .prod sheetT Prog.certT) _ Prog.moduli_computable (.pair v1 v0))))

/-- `some` is computable as a function of the tuple of its arguments. -/
theorem runM_computable :
    Computable fun c : SheetCode => some (out c (choice.run c), moduli c (choice.run c)) :=
  (computable_closed runMP rfl).of_eq fun _ => rfl

end Spec

open Spec in
/-- **The specialization stage with the moduli** (Lemma 18.4). -/
noncomputable def specializeStageM : Stage SheetCode (SheetCode × List (List (ℕ × ℕ))) Denotes
    DenotesM (fun S => S.Inhabited ∧ S.ZeroFree)
    (fun S => S.Inhabited ∧ S.ZeroFree ∧ S.Specialized) where
  run c := some (out c (choice.run c), moduli c (choice.run c))
  computable := runM_computable
  reject _ _ _ _ h := by simp at h
  step c S hD pre d hd := by
    cases hd
    have hv := choice_spec c (adm_of_denotes c S hD pre.2)
    obtain ⟨T, hT, hr, hc, hzf, hsp, htr⟩ := out_step c S hD pre.2 _ hv
    exact ⟨T, ⟨hT, moduli_step c S hD pre.2 _ hv T hT hr hc⟩,
      ⟨⟨by rw [hr]; exact pre.1.1, by rw [hc]; exact pre.1.2⟩, hzf, hsp⟩, htr⟩

end SymPlGH.Decision.Run
