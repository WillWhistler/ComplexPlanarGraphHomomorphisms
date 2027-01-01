module

public import SymPlGH.Decision.Compile.Bal.Univ.ProgOrd

/-!
# Programs for the symbolic parts of the sentence of a spanning prefix

Lemma 43.1, computing the list, and Theorem 45.2. The symbolic given maps
(`tSf_computable`), the symbolic generator tables (`VLf`, `VLf_computable`), the symbolic values of
token lists between two words (`pvT_computable`, equal to `pvS` by `pvS_eq_pvT`) and the symbolic
actions on the coordinates of words (`factT_computable`) are computable.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Compile.Bal.Prog

/-! ### Congruence of symbolic values -/

/-- The symbolic ordinary value of a term depends only on the generator values below the number of
    generators. -/
theorem sov_congr (n : ℕ) (gs : GenL) {VS VS' : ℕ → SM} (h : ∀ k < gs.length, VS k = VS' k) :
    ∀ t : UTm, sov n gs VS t = sov n gs VS' t
  | .id _ => rfl
  | .comp f g => by simp only [sov, sov_congr n gs h f, sov_congr n gs h g]
  | .tensor f g => by simp only [sov, sov_congr n gs h f, sov_congr n gs h g]
  | .adj f => by simp only [sov, sov_congr n gs h f]
  | .assoc _ _ _ => rfl
  | .assocI _ _ _ => rfl
  | .lu _ => rfl
  | .luI _ => rfl
  | .ru _ => rfl
  | .ruI _ => rfl
  | .gen k => by
    simp only [sov]
    split_ifs with hk
    · rw [h k hk]
    · rfl

/-- The symbolic generator table of the reading `i` as a list. -/
def VLf (gs : GenL) (o n i : ℕ) : List SM := (List.range gs.length).map (VS gs o n i)

/-- The symbolic presentation values at the symbolic tables are the token form at the listed
    tables. -/
theorem pvS_eq_pvT (gs : GenL) (X Y : Word Bool) (o n i : ℕ) (l : List ℕ) :
    pvS gs X Y n (VS gs o n i) l = pvT n gs (VLf gs o n i) X Y l := by
  rw [pvT_eq]
  unfold pvS
  rcases decT l with _ | u
  · rfl
  · simp only [Option.bind_some]
    rw [sov_congr n gs (VS' := fun k => (VLf gs o n i).getD k []) (fun k hk => by
      rw [VLf, List.getD_eq_getElem _ _ (by simpa using hk)]; simp) u]

/-! ### Programs -/

variable {Γ : List Ty}

/-- `iT` in a program. -/
def iTE (i g r c : Expr Γ .nat) : Expr Γ .nat := npairE (.const 0) (npairE i (npairE g (npairE r c)))
/-- The program `iTE` evaluates to `iT (i.eval env) (g.eval env) (r.eval env) (c.eval env)`. -/
@[simp] theorem eval_iTE (env : Env Γ) (i g r c : Expr Γ .nat) :
    (iTE i g r c).eval env = iT (i.eval env) (g.eval env) (r.eval env) (c.eval env) := by
  simp [iTE, iT]

/-- `iW` in a program. -/
def iWE (i r c : Expr Γ .nat) : Expr Γ .nat := npairE (.const 1) (npairE i (npairE (.const 0) (npairE r c)))
/-- The program `iWE` evaluates to `iW (i.eval env) (r.eval env) (c.eval env)`. -/
@[simp] theorem eval_iWE (env : Env Γ) (i r c : Expr Γ .nat) :
    (iWE i r c).eval env = iW (i.eval env) (r.eval env) (c.eval env) := by
  simp [iWE, iW]

/-- Arguments of the symbolic given maps: generators, offset, dimension, reading, generator. -/
abbrev tArg : Ty := .prod (.list genT) (.prod .nat (.prod .nat (.prod .nat .nat)))

/-- The symbolic table `tS` is a total computable program. -/
theorem tSf_computable : TComputable tArg smT fun x => tS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  tcomp_of (tabE (snd (wtkE (fst (snd (snd v0))) (fst (snd (getD (fst v0) (snd (snd (snd (snd v0))))
      ([], [], 0))))))
    (snd (wtkE (fst (snd (snd v0))) (fst (getD (fst v0) (snd (snd (snd (snd v0)))) ([], [], 0)))))
    (cpVar (natAdd (fst (snd v2)) (iTE (fst (snd (snd (snd v2)))) (snd (snd (snd (snd v2)))) v1 v0))))
    rfl _ fun x => by
    simp [tS, tabV, wtk_eq, wdat, gtgt, gsrc]

/-- `scup`, `scap`, `sflip` in programs. -/
def scupE (n : Expr Γ .nat) : Expr Γ smT :=
  tabE (natMul n n) (.const 1) (.cond (and (natEq v0 (.const 0)) (natEq (natDiv v1 n.weaken.weaken)
    (natModE v1 n.weaken.weaken))) (.const (CP.int 1)) (.const (CP.int 0)))
/-- The expression for the symbolic cap matrix. -/
def scapE (n : Expr Γ .nat) : Expr Γ smT :=
  tabE (.const 1) (natMul n n) (.cond (and (natEq v1 (.const 0)) (natEq (natDiv v0 n.weaken.weaken)
    (natModE v0 n.weaken.weaken))) (.const (CP.int 1)) (.const (CP.int 0)))
/-- The expression for the symbolic flip matrix. -/
def sflipE (n : Expr Γ .nat) : Expr Γ smT :=
  tabE (natMul n n) (natMul n n) (.cond (and (natEq (natDiv v1 n.weaken.weaken) (natModE v0 n.weaken.weaken))
    (natEq (natModE v1 n.weaken.weaken) (natDiv v0 n.weaken.weaken))) (.const (CP.int 1)) (.const (CP.int 0)))

/-- The program `scupE` evaluates to `scup (n.eval env)`. -/
@[simp] theorem eval_scupE (env : Env Γ) (n : Expr Γ .nat) : (scupE n).eval env = scup (n.eval env) := by
  simp only [scupE, scup, eval_tabE]
  congr 1; funext i j
  simp [Bool.and_eq_true, decide_eq_true_iff]
  split_ifs <;> simp_all

/-- The program `scapE` evaluates to `scap (n.eval env)`. -/
@[simp] theorem eval_scapE (env : Env Γ) (n : Expr Γ .nat) : (scapE n).eval env = scap (n.eval env) := by
  simp only [scapE, scap, eval_tabE]
  congr 1; funext i j
  simp [Bool.and_eq_true, decide_eq_true_iff]
  split_ifs <;> simp_all

/-- The program `sflipE` evaluates to `sflip (n.eval env)`. -/
@[simp] theorem eval_sflipE (env : Env Γ) (n : Expr Γ .nat) : (sflipE n).eval env = sflip (n.eval env) := by
  simp only [sflipE, sflip, eval_tabE]
  congr 1; funext i j
  simp [Bool.and_eq_true, decide_eq_true_iff]

/-- The symbolic generator values are computable. -/
theorem VSf_computable : TComputable tArg smT fun x => VS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  tcomp_of (.let_ (snd (snd (getD (fst v0) (snd (snd (snd (snd v0)))) ([], [], 0))))
    (.cond (natEq v0 (.const 0)) (.comp (σ := tArg) (τ := smT) _ tSf_computable v1)
      (.cond (or (natEq v0 (.const 1)) (natEq v0 (.const 2))) (scupE (fst (snd (snd v1))))
        (.cond (or (natEq v0 (.const 3)) (natEq v0 (.const 4))) (scapE (fst (snd (snd v1))))
          (sflipE (fst (snd (snd v1))))))))
    rfl _ fun x => by
    obtain ⟨gs, o, n, i, g⟩ := x
    rcases h : (gs.getD g ([], [], 0)).2.2 with _ | _ | _ | _ | _ | kd <;>
    · have h' := h
      simp only [List.getD_eq_getElem?_getD] at h'
      simp [VS, gkind, sgval, h, h']

/-- The listed symbolic tables `VLf` are a total computable program. -/
theorem VLf_computable : TComputable (.prod (.list genT) (.prod .nat (.prod .nat .nat))) (.list smT)
    fun x => VLf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of (map (range (length (fst v0))) (.comp (σ := tArg) (τ := smT) _ VSf_computable
    (.pair (fst v1) (.pair (fst (snd v1)) (.pair (fst (snd (snd v1))) (.pair (snd (snd (snd v1))) v0))))))
    rfl _ fun x => by simp [VLf]

/-- Arguments of `pvT`: dimension, generators, table, two word token lists, a token list. -/
abbrev pArg : Ty := .prod parT (.prod (.list .nat) (.prod (.list .nat) (.list .nat)))

/-- The token presentation values `pvT` are a total computable program. -/
theorem pvT_computable : TComputable pArg smT
    fun x => pvT x.1.1 x.1.2.1 x.1.2.2 (wB (decW x.2.1)) (wB (decW x.2.2.1)) x.2.2.2 :=
  tcomp_of (.optCase (.comp (σ := .prod parT (.list .nat)) (τ := vdT) _ otok_computable
      (.pair (fst v0) (snd (snd (snd v0)))))
    (.const [])
    (.cond (and (tokEqE (fst (fst v0)) (fst (wtkE (fst (fst v1)) (fst (snd v1)))))
        (tokEqE (fst (fst (snd v0))) (fst (wtkE (fst (fst v1)) (fst (snd (snd v1)))))))
      (snd (snd v0)) (.const [])))
    rfl _ fun x => by
    obtain ⟨P, u, v, l⟩ := x
    rcases ho : otok P.1 P.2.1 P.2.2 l with _ | ⟨U, V, S⟩
    · simp [pvT, ho]
    · simp [pvT, ho, wtk_eq, wdat]

/-- Arguments of `factT`: dimension and matrix; word tokens. -/
theorem factT_computable : Computable fun x : (Ty.prod .nat smT).denote × List ℕ => factT x.1.1 x.1.2 x.2 := by
  have he : Computable fun _ : (Ty.prod .nat smT).denote => ((1 : ℕ), idS 1) :=
    Computable.const _
  have hl : TComputable (.prod (.prod .nat smT) .nat) (.prod .nat smT) fun y =>
      if y.2 = 0 then (y.1.1, boxS y.1.1 y.1.1 y.1.2)
      else if y.2 = 1 then (y.1.1, tab y.1.1 y.1.1 fun i j => CP.conj (getE y.1.2 i j)) else ((1 : ℕ), idS 1) :=
    tcomp_of (.cond (natEq (snd v0) (.const 0)) (.pair (fst (fst v0)) (boxSE (fst (fst v0)) (fst (fst v0)) (snd (fst v0))))
      (.cond (natEq (snd v0) (.const 1)) (.pair (fst (fst v0))
        (tabE (fst (fst v0)) (fst (fst v0)) (cpConj (getEE (snd (fst v2)) v1 v0))))
        (.const ((1 : ℕ), idS 1)))) rfl _ fun y => by
      by_cases h0 : y.2 = 0
      · simp [h0]
      · by_cases h1 : y.2 = 1
        · simp [h1]
        · simp [h0, h1]
  have hn : TComputable (.prod (.prod .nat smT) (.prod (.prod .nat smT) (.prod .nat smT))) (.prod .nat smT)
      fun y => (y.2.1.1 * y.2.2.1, kronS y.2.1.1 y.2.1.1 y.2.2.1 y.2.2.1 y.2.1.2 y.2.2.2) :=
    tcomp_of (.pair (natMul (fst (fst (snd v0))) (fst (snd (snd v0))))
      (kronSE (fst (fst (snd v0))) (fst (fst (snd v0))) (fst (snd (snd v0))) (fst (snd (snd v0)))
        (snd (fst (snd v0))) (snd (snd (snd v0))))) rfl _ fun y => by simp
  exact (Prog.acata_computable (P := .prod .nat smT) (B := .prod .nat smT) _ he _ hl _ hn).of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal.Univ
