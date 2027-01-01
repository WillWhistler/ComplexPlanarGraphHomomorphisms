module

public import SymPlGH.Decision.Loops.Code
public import SymPlGH.Algorithm.Language.Library
public import SymPlGH.Algorithm.Language.Computability

/-!
# The checks of a loop graph as a program (Section 44)

Finite checks are imposed on the combinatorial list of a loop graph (Section 44). The checker `checkCode`
on codes of loop graphs is written in the embedded language (`checkProg`); `eval_checkProg` identifies its
denotation with `checkCode`, and `checkCode_primrec` follows from `primrec_closed`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

open SymPlGH.Algorithm.Language SymPlGH.Algorithm.Language.Expr

/-- Coded letters. -/
abbrev letterTy : Ty := .prod .nat (.prod (.prod .nat .nat) .bool)

/-- Codes of loop graphs. -/
abbrev codeTy : Ty :=
  .prod .nat (.prod .nat (.prod .nat (.prod (.list (.prod .nat .nat)) (.prod (.list (.list .nat))
    (.list (.list letterTy))))))

example : codeTy.denote = LoopCode := rfl

namespace CodeProg

variable {Γ : List Ty}

/-! ### Leaf primitives -/

/-- The function `LoopCode.inv1N` is primitive recursive. -/
theorem inv1N_primrec : Primrec LoopCode.inv1N :=
  Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd)))

/-- The function `LoopCode.invN` is primitive recursive. -/
theorem invN_primrec : Primrec LoopCode.invN :=
  Primrec.list_reverse.comp (Primrec.list_map Primrec.id (inv1N_primrec.comp Primrec.snd).to₂)

/-- Deciding membership of a word in a list of words is primitive recursive. -/
theorem mem_primrec : Primrec₂ fun (l : List (List Letter0)) (w : List Letter0) => decide (w ∈ l) := by
  show Primrec fun p : List (List Letter0) × List Letter0 => decide (p.2 ∈ p.1)
  exact ((Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
    (Primrec.list_length.comp Primrec.fst)).decide).of_eq fun p => by simp [List.idxOf_lt_length_iff]

/-- Boolean equality of pairs of naturals is primitive recursive. -/
theorem beqP_primrec : Primrec₂ fun (a b : ℕ × ℕ) => a == b :=
  (Primrec.eq.decide).of_eq fun a b => (beq_eq_decide a b).symm

/-- Boolean equality of optional naturals is primitive recursive. -/
theorem beqO_primrec : Primrec₂ fun (a b : Option ℕ) => a == b :=
  (Primrec.eq.decide).of_eq fun a b => (beq_eq_decide a b).symm

/-- `w ∈ l`. -/
def memE (l : Expr Γ (.list (.list letterTy))) (w : Expr Γ (.list letterTy)) : Expr Γ .bool :=
  prim₂ (α := .list (.list letterTy)) (β := .list letterTy) (τ := .bool) _ mem_primrec l w

/-- The inverse word. -/
def invE (w : Expr Γ (.list letterTy)) : Expr Γ (.list letterTy) :=
  .prim (σ := .list letterTy) (τ := .list letterTy) LoopCode.invN invN_primrec w

/-- Equality of pairs. -/
def pairEq (a b : Expr Γ (.prod .nat .nat)) : Expr Γ .bool :=
  prim₂ (α := .prod .nat .nat) (β := .prod .nat .nat) (τ := .bool) (fun a b => a == b) beqP_primrec a b

/-- Equality of optional numbers. -/
def optEq (a b : Expr Γ (.option .nat)) : Expr Γ .bool :=
  prim₂ (α := .option .nat) (β := .option .nat) (τ := .bool) (fun a b => a == b) beqO_primrec a b

/-- Append of words. -/
def appE (a b : Expr Γ (.list letterTy)) : Expr Γ (.list letterTy) :=
  prim₂ (α := .list letterTy) (β := .list letterTy) (τ := .list letterTy) (· ++ ·) Primrec.list_append a b

/-- `isSome`. -/
def isSomeE (a : Expr Γ (.option .nat)) : Expr Γ .bool :=
  .prim (σ := .option .nat) (τ := .bool) Option.isSome Primrec.option_isSome a

/-- `∃ i < n, p i`. -/
def existsLt (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) : Expr Γ .bool := not (forallLt n (not p))

/-- Not all entries fail `p` exactly when some entry satisfies `p`. -/
theorem not_all_not {γ : Type} (l : List γ) (p : γ → Bool) : (!(l.all fun x => !p x)) = l.any p := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The program `existsLt` evaluates to `(List.range (n.eval env)).any fun i => p.eval (i, env)`. -/
@[simp] theorem eval_existsLt (n : Expr Γ .nat) (p : Expr (.nat :: Γ) .bool) (env : Env Γ) :
    (existsLt n p).eval env = (List.range (n.eval env)).any fun i => p.eval (i, env) := by
  simp only [existsLt, eval_not, eval_forallLt]
  exact not_all_not _ _

/-- The program `memE` evaluates to `decide` at the values of its arguments. -/
@[simp] theorem eval_memE (l : Expr Γ (.list (.list letterTy))) (w : Expr Γ (.list letterTy)) (env : Env Γ) :
    (memE l w).eval env = decide ((w.eval env : List Letter0) ∈ (l.eval env : List (List Letter0))) := rfl
/-- The program `invE` evaluates to `LoopCode.invN (w.eval env)`. -/
@[simp] theorem eval_invE (w : Expr Γ (.list letterTy)) (env : Env Γ) :
    (invE w).eval env = LoopCode.invN (w.eval env) := rfl
/-- The program `pairEq` evaluates to `((a.eval env : ℕ × ℕ) == b.eval env)`. -/
@[simp] theorem eval_pairEq (a b : Expr Γ (.prod .nat .nat)) (env : Env Γ) :
    (pairEq a b).eval env = ((a.eval env : ℕ × ℕ) == b.eval env) := rfl
/-- The program `optEq` evaluates to `((a.eval env : Option ℕ) == b.eval env)`. -/
@[simp] theorem eval_optEq (a b : Expr Γ (.option .nat)) (env : Env Γ) :
    (optEq a b).eval env = ((a.eval env : Option ℕ) == b.eval env) := rfl
/-- The program `appE` evaluates to `((a.eval env : List Letter0) ++ b.eval env)`. -/
@[simp] theorem eval_appE (a b : Expr Γ (.list letterTy)) (env : Env Γ) :
    (appE a b).eval env = ((a.eval env : List Letter0) ++ b.eval env) := rfl
/-- The program `isSomeE` evaluates to `(a.eval env : Option ℕ).isSome`. -/
@[simp] theorem eval_isSomeE (a : Expr Γ (.option .nat)) (env : Env Γ) :
    (isSomeE a).eval env = (a.eval env : Option ℕ).isSome := rfl

/-! ### Reading the code -/

/-- The expression for the left height of a loop code. -/
def hLE (c : Expr Γ codeTy) : Expr Γ .nat := fst c
/-- The expression for the right height of a loop code. -/
def hRE (c : Expr Γ codeTy) : Expr Γ .nat := fst (snd c)
/-- The expression for the vertex count of a loop code. -/
def nvE (c : Expr Γ codeTy) : Expr Γ .nat := fst (snd (snd c))
/-- The expression for the parts of a loop code. -/
def partsE (c : Expr Γ codeTy) : Expr Γ (.list (.prod .nat .nat)) := fst (snd (snd (snd c)))
/-- The expression for the table of a loop code. -/
def tableE (c : Expr Γ codeTy) : Expr Γ (.list (.list .nat)) := fst (snd (snd (snd (snd c))))
/-- The expression for the relations of a loop code. -/
def relsE (c : Expr Γ codeTy) : Expr Γ (.list (.list letterTy)) := snd (snd (snd (snd (snd c))))

/-- The expression for the part of a vertex. -/
def partE (c : Expr Γ codeTy) (x : Expr Γ .nat) : Expr Γ (.prod .nat .nat) := getD (partsE c) x ((0 : ℕ), (0 : ℕ))

/-- The expression for the edge end at a vertex in a part. -/
def edgeE (c : Expr Γ codeTy) (p : Expr Γ (.prod .nat .nat)) (x : Expr Γ .nat) : Expr Γ .nat :=
  getD (getD (tableE c) (natAdd (snd p) (natMul (hRE c) (fst p))) ([] : List ℕ)) x (0 : ℕ)

/-- The expression for the source vertex of a letter. -/
def srcE (c : Expr Γ codeTy) (a : Expr Γ letterTy) : Expr Γ .nat :=
  .cond (snd (snd a)) (fst a) (edgeE c (fst (snd a)) (fst a))

/-- The expression for the target vertex of a letter. -/
def tgtE (c : Expr Γ codeTy) (a : Expr Γ letterTy) : Expr Γ .nat :=
  .cond (snd (snd a)) (edgeE c (fst (snd a)) (fst a)) (fst a)

/-- The program `partE` evaluates to `LoopCode.partN (c.eval env) (x.eval env)`. -/
@[simp] theorem eval_partE (c : Expr Γ codeTy) (x : Expr Γ .nat) (env : Env Γ) :
    (partE c x).eval env = LoopCode.partN (c.eval env) (x.eval env) := rfl
/-- The program `edgeE` evaluates to `LoopCode.edgeN (c.eval env) (p.eval env) (x.eval env)`. -/
@[simp] theorem eval_edgeE (c : Expr Γ codeTy) (p : Expr Γ (.prod .nat .nat)) (x : Expr Γ .nat) (env : Env Γ) :
    (edgeE c p x).eval env = LoopCode.edgeN (c.eval env) (p.eval env) (x.eval env) := rfl
/-- The program `srcE` evaluates to `LoopCode.srcN (c.eval env) (a.eval env)`. -/
@[simp] theorem eval_srcE (c : Expr Γ codeTy) (a : Expr Γ letterTy) (env : Env Γ) :
    (srcE c a).eval env = LoopCode.srcN (c.eval env) (a.eval env) := by
  simp only [srcE, eval_cond, eval_snd, eval_fst, eval_edgeE, LoopCode.srcN]; cases (a.eval env).2.2 <;> rfl
/-- The program `tgtE` evaluates to `LoopCode.tgtN (c.eval env) (a.eval env)`. -/
@[simp] theorem eval_tgtE (c : Expr Γ codeTy) (a : Expr Γ letterTy) (env : Env Γ) :
    (tgtE c a).eval env = LoopCode.tgtN (c.eval env) (a.eval env) := by
  simp only [tgtE, eval_cond, eval_snd, eval_fst, eval_edgeE, LoopCode.tgtN]; cases (a.eval env).2.2 <;> rfl

/-- The program `hLE` evaluates to `LoopCode.hL (c.eval env)`. -/
@[simp] theorem eval_hLE (c : Expr Γ codeTy) (env : Env Γ) : (hLE c).eval env = LoopCode.hL (c.eval env) := rfl
/-- The program `hRE` evaluates to `LoopCode.hR (c.eval env)`. -/
@[simp] theorem eval_hRE (c : Expr Γ codeTy) (env : Env Γ) : (hRE c).eval env = LoopCode.hR (c.eval env) := rfl
/-- The program `nvE` evaluates to `LoopCode.nv (c.eval env)`. -/
@[simp] theorem eval_nvE (c : Expr Γ codeTy) (env : Env Γ) : (nvE c).eval env = LoopCode.nv (c.eval env) := rfl
/-- The program `relsE` evaluates to `LoopCode.rels (c.eval env)`. -/
@[simp] theorem eval_relsE (c : Expr Γ codeTy) (env : Env Γ) :
    (relsE c).eval env = LoopCode.rels (c.eval env) := rfl
/-- The program `partsE` evaluates to `LoopCode.parts (c.eval env)`. -/
@[simp] theorem eval_partsE (c : Expr Γ codeTy) (env : Env Γ) :
    (partsE c).eval env = LoopCode.parts (c.eval env) := rfl
/-- The program `tableE` evaluates to `LoopCode.table (c.eval env)`. -/
@[simp] theorem eval_tableE (c : Expr Γ codeTy) (env : Env Γ) :
    (tableE c).eval env = LoopCode.table (c.eval env) := rfl

/-! ### Variables beyond `3` -/

/-- The fifth variable of a context. -/
abbrev v4 {a b c d τ : Ty} : Expr (a :: b :: c :: d :: τ :: Γ) τ := .var (.there (.there (.there (.there .here))))
/-- The sixth variable of a context. -/
abbrev v5 {a b c d e τ : Ty} : Expr (a :: b :: c :: d :: e :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there .here)))))
/-- The seventh variable of a context. -/
abbrev v6 {a b c d e f τ : Ty} : Expr (a :: b :: c :: d :: e :: f :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there (.there .here))))))

/-- The fifth variable of an environment evaluates to the fifth stored value. -/
@[simp] theorem eval_v4 {a b c d τ : Ty} (e : Env (a :: b :: c :: d :: τ :: Γ)) :
    (v4 : Expr (a :: b :: c :: d :: τ :: Γ) τ).eval e = e.2.2.2.2.1 := rfl
/-- The sixth variable of an environment evaluates to the sixth stored value. -/
@[simp] theorem eval_v5 {a b c d e' τ : Ty} (e : Env (a :: b :: c :: d :: e' :: τ :: Γ)) :
    (v5 : Expr (a :: b :: c :: d :: e' :: τ :: Γ) τ).eval e = e.2.2.2.2.2.1 := rfl
/-- The variable `v6` evaluates to the seventh entry of the environment. -/
@[simp] theorem eval_v6 {a b c d e' f τ : Ty} (e : Env (a :: b :: c :: d :: e' :: f :: τ :: Γ)) :
    (v6 : Expr (a :: b :: c :: d :: e' :: f :: τ :: Γ) τ).eval e = e.2.2.2.2.2.2.1 := rfl

/-! ### Paths -/

/-- Following a word from no vertex gives no vertex. -/
theorem foldl_none (c : LoopCode) (w : List Letter0) :
    w.foldl (fun acc a => acc.bind fun y => if c.srcN a = y then some (c.tgtN a) else none) none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- Following a word in the code is a left fold over its letters. -/
theorem followN_foldl (c : LoopCode) : ∀ (x : ℕ) (w : List Letter0),
    c.followN x w = w.foldl (fun acc a => acc.bind fun y => if c.srcN a = y then some (c.tgtN a) else none) (some x)
  | x, [] => rfl
  | x, a :: w => by
    simp only [LoopCode.followN, List.foldl_cons, Option.bind_some]
    split_ifs
    · exact followN_foldl c _ w
    · exact (foldl_none c w).symm

/-- `followN`. -/
def followE (c : Expr Γ codeTy) (x : Expr Γ .nat) (w : Expr Γ (.list letterTy)) : Expr Γ (.option .nat) :=
  .fold w (some x) (.optCase v1 (.const none)
    (.cond (natEq (srcE c.weaken.weaken.weaken v1) v0) (some (tgtE c.weaken.weaken.weaken v1)) (.const none)))

/-- The program `followE` evaluates to `LoopCode.followN (c.eval env) (x.eval env) (w.eval env)`. -/
@[simp] theorem eval_followE (c : Expr Γ codeTy) (x : Expr Γ .nat) (w : Expr Γ (.list letterTy)) (env : Env Γ) :
    (followE c x w).eval env = LoopCode.followN (c.eval env) (x.eval env) (w.eval env) := by
  rw [followN_foldl]
  simp only [followE, eval_fold, eval_some, eval_optCase, eval_const, eval_cond, eval_natEq, eval_srcE,
    eval_tgtE, eval_weaken, eval_v0, eval_v1]
  congr 1
  funext acc a
  cases acc with
  | none => rfl
  | some y => simp only [Option.bind_some]; by_cases h : LoopCode.srcN (c.eval env) a = y <;> simp [h]

/-! ### Preimages -/

/-- The recursion keeping the first index satisfying `q` is `find?` over the range. -/
theorem rec_find (q : ℕ → Bool) : ∀ n : ℕ,
    Nat.rec (motive := fun _ => Option ℕ) none
      (fun i acc => Option.casesOn acc (bif q i then Option.some i else none) fun x => Option.some x) n =
      (List.range n).find? q
  | 0 => rfl
  | n + 1 => by
    have ih := rec_find q n
    show Option.casesOn (motive := fun _ => Option ℕ) (Nat.rec (motive := fun _ => Option ℕ) none
      (fun i acc => Option.casesOn acc (bif q i then Option.some i else none) fun x => Option.some x) n)
      (bif q n then Option.some n else none) (fun x => Option.some x) = _
    rw [ih, List.range_succ, List.find?_append]
    cases (List.range n).find? q <;> cases hq : q n <;> simp [hq]

/-- `preN`. -/
def preE (c : Expr Γ codeTy) (p d : Expr Γ (.prod .nat .nat)) (y : Expr Γ .nat) : Expr Γ (.option .nat) :=
  findLt (nvE c) (and (pairEq (partE c.weaken v0) d.weaken) (natEq (edgeE c.weaken p.weaken v0) y.weaken))

/-- The program `preE` evaluates to `LoopCode.preN (c.eval env) (p.eval env) (d.eval env) (y.eval
    env)`. -/
@[simp] theorem eval_preE (c : Expr Γ codeTy) (p d : Expr Γ (.prod .nat .nat)) (y : Expr Γ .nat) (env : Env Γ) :
    (preE c p d y).eval env = LoopCode.preN (c.eval env) (p.eval env) (d.eval env) (y.eval env) := by
  rw [preE, eval_findLt]
  simp only [eval_and, eval_pairEq, eval_natEq, eval_partE, eval_edgeE, eval_weaken, eval_v0, eval_nvE]
  rw [rec_find]
  simp only [LoopCode.preN, beq_eq_decide]

/-! ### Ratios and agreement -/

/-- `hRatioN`. -/
def hRatioE (c : Expr Γ codeTy) (σ : Expr Γ .bool) (r i j x : Expr Γ .nat) : Expr Γ (.option (.list letterTy)) :=
  .cond σ
    (.optCase (preE c (partE c x) (.pair i j) x) (.const none)
      (some (cons (.pair v0 (.pair (partE c.weaken x.weaken) (.const false)))
        (cons (.pair v0 (.pair (.pair (fst (partE c.weaken x.weaken)) r.weaken) (.const true))) (.const [])))))
    (.optCase (preE c (.pair i j) (.pair (fst (partE c x)) r) (edgeE c (.pair i j) x)) (.const none)
      (some (cons (.pair x.weaken (.pair (.pair i.weaken j.weaken) (.const true)))
        (cons (.pair v0 (.pair (.pair i.weaken j.weaken) (.const false))) (.const [])))))

/-- `vRatioN`. -/
def vRatioE (c : Expr Γ codeTy) (σ : Expr Γ .bool) (l i j x : Expr Γ .nat) : Expr Γ (.option (.list letterTy)) :=
  .cond σ
    (.optCase (preE c (partE c x) (.pair i j) x) (.const none)
      (some (cons (.pair v0 (.pair (partE c.weaken x.weaken) (.const false)))
        (cons (.pair v0 (.pair (.pair l.weaken (snd (partE c.weaken x.weaken))) (.const true))) (.const [])))))
    (.optCase (preE c (.pair i j) (.pair l (snd (partE c x))) (edgeE c (.pair i j) x)) (.const none)
      (some (cons (.pair x.weaken (.pair (.pair i.weaken j.weaken) (.const true)))
        (cons (.pair v0 (.pair (.pair i.weaken j.weaken) (.const false))) (.const [])))))

/-- The program `hRatioE` evaluates to `LoopCode.hRatioN` at the values of its arguments. -/
@[simp] theorem eval_hRatioE (c : Expr Γ codeTy) (σ : Expr Γ .bool) (r i j x : Expr Γ .nat) (env : Env Γ) :
    (hRatioE c σ r i j x).eval env =
      LoopCode.hRatioN (c.eval env) (σ.eval env) (r.eval env) (i.eval env) (j.eval env) (x.eval env) := by
  simp only [hRatioE, eval_cond, eval_optCase, eval_preE, eval_partE, eval_pair, eval_edgeE, eval_fst,
    eval_some, eval_cons, eval_const, eval_weaken, eval_v0, LoopCode.hRatioN]
  cases σ.eval env
  · cases LoopCode.preN (c.eval env) (i.eval env, j.eval env)
      ((LoopCode.partN (c.eval env) (x.eval env)).1, r.eval env)
      (LoopCode.edgeN (c.eval env) (i.eval env, j.eval env) (x.eval env)) <;> rfl
  · cases LoopCode.preN (c.eval env) (LoopCode.partN (c.eval env) (x.eval env)) (i.eval env, j.eval env)
      (x.eval env) <;> rfl

/-- The program `vRatioE` evaluates to `LoopCode.vRatioN` at the values of its arguments. -/
@[simp] theorem eval_vRatioE (c : Expr Γ codeTy) (σ : Expr Γ .bool) (l i j x : Expr Γ .nat) (env : Env Γ) :
    (vRatioE c σ l i j x).eval env =
      LoopCode.vRatioN (c.eval env) (σ.eval env) (l.eval env) (i.eval env) (j.eval env) (x.eval env) := by
  simp only [vRatioE, eval_cond, eval_optCase, eval_preE, eval_partE, eval_pair, eval_edgeE, eval_snd,
    eval_some, eval_cons, eval_const, eval_weaken, eval_v0, LoopCode.vRatioN]
  cases σ.eval env
  · cases LoopCode.preN (c.eval env) (i.eval env, j.eval env)
      (l.eval env, (LoopCode.partN (c.eval env) (x.eval env)).2)
      (LoopCode.edgeN (c.eval env) (i.eval env, j.eval env) (x.eval env)) <;> rfl
  · cases LoopCode.preN (c.eval env) (LoopCode.partN (c.eval env) (x.eval env)) (i.eval env, j.eval env)
      (x.eval env) <;> rfl

/-- `agreeN`. -/
def agreeE (c : Expr Γ codeTy) (A B : Expr Γ (.option (.list letterTy))) (x : Expr Γ .nat) : Expr Γ .bool :=
  .optCase A (.const false) (.optCase B.weaken (.const false)
    (and (and (optEq (followE c.weaken.weaken x.weaken.weaken v1) (followE c.weaken.weaken x.weaken.weaken v0))
      (isSomeE (followE c.weaken.weaken x.weaken.weaken v1)))
      (memE (relsE c.weaken.weaken) (appE (invE v0) v1))))

/-- The program `agreeE` evaluates to `LoopCode.agreeN (c.eval env) (A.eval env) (B.eval env)
    (x.eval env)`. -/
@[simp] theorem eval_agreeE (c : Expr Γ codeTy) (A B : Expr Γ (.option (.list letterTy))) (x : Expr Γ .nat)
    (env : Env Γ) :
    (agreeE c A B x).eval env = LoopCode.agreeN (c.eval env) (A.eval env) (B.eval env) (x.eval env) := by
  simp only [agreeE, eval_optCase, eval_const, eval_weaken, eval_and, eval_optEq, eval_followE, eval_isSomeE,
    eval_memE, eval_relsE, eval_appE, eval_invE, eval_v0, eval_v1]
  cases A.eval env <;> cases B.eval env <;> rfl

/-! ### The clauses -/

/-- `[true, false].all`. -/
def boolAll (F : Expr (.bool :: Γ) .bool) : Expr Γ .bool := and (.let_ (.const true) F) (.let_ (.const false) F)

/-- The program `boolAll` evaluates to `[true, false].all fun σ => F.eval (σ, env)`. -/
@[simp] theorem eval_boolAll (F : Expr (.bool :: Γ) .bool) (env : Env Γ) :
    (boolAll F).eval env = [true, false].all fun σ => F.eval (σ, env) := by
  simp [boolAll]

/-- The well-formedness of a code. -/
def wfE (c : Expr Γ codeTy) : Expr Γ .bool :=
  and (and (and (and (natEq (length (partsE c)) (nvE c))
    (all (partsE c) (and (natLt (fst v0) (hLE c.weaken)) (natLt (snd v0) (hRE c.weaken)))))
    (natEq (length (tableE c)) (natMul (hLE c) (hRE c))))
    (all (tableE c) (and (natEq (length v0) (nvE c.weaken)) (all v0 (natLt v0 (nvE c.weaken.weaken))))))
    (all (relsE c) (all v0 (and (and (natLt (fst v0) (nvE c.weaken.weaken))
      (natLt (fst (fst (snd v0))) (hLE c.weaken.weaken))) (natLt (snd (fst (snd v0))) (hRE c.weaken.weaken)))))

/-- The program `wfE` evaluates to `LoopCode.wf (c.eval env)`. -/
@[simp] theorem eval_wfE (c : Expr Γ codeTy) (env : Env Γ) : (wfE c).eval env = LoopCode.wf (c.eval env) := by
  simp only [wfE, eval_and, eval_natEq, eval_length, eval_partsE, eval_nvE, eval_all, eval_natLt, eval_fst,
    eval_snd, eval_v0, eval_hLE, eval_hRE, eval_weaken, eval_tableE, eval_natMul, eval_relsE, LoopCode.wf,
    beq_eq_decide]
  rfl

/-- The diagonal bisections. -/
def diagE (c : Expr Γ codeTy) : Expr Γ .bool :=
  forallLt (nvE c) (and (natEq (edgeE c.weaken (partE c.weaken v0) v0) v0)
    (memE (relsE c.weaken) (cons (.pair v0 (.pair (partE c.weaken v0) (.const true))) (.const []))))

end CodeProg

end SymPlGH.Decision.Loops
