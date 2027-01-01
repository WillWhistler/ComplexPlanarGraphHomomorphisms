module

public import SymPlGH.Decision.RealTest.Programs.Elim

/-!
# The decision procedure for real sentences as a program

Coefficient extraction, one existential elimination on a disjunctive normal
form, the stack machine of quantifier elimination on postfix codes and the
final evaluation at the zero environment, as programs of the language
Lemma 17.29.  `decideTokens_computable` follows from the
general theorem `computable_closed` of the language.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest.Prog

open SymPlGH.Algorithm.Language Expr Frac

variable {Γ : List Ty}

/-- Tokens. -/
abbrev tokenT : Ty := .prod .nat atomT
/-- Disjunctive normal forms. -/
abbrev dnfT : Ty := .list (.list atomT)

example : tokenT.denote = Token := rfl
example : dnfT.denote = DNF := rfl

/-- The program `listCase` evaluates to the case analysis of the list value. -/
@[simp] theorem eval_listCase {σ τ : Ty} (env : Env Γ) (l : Expr Γ (.list σ)) (n : Expr Γ τ)
    (c : Expr (σ :: .list σ :: Γ) τ) :
    (Expr.listCase l n c).eval env =
      List.casesOn (motive := fun _ => τ.denote) (l.eval env : List σ.denote) (n.eval env)
        fun x xs => c.eval (x, xs, env) := rfl

/-- `List.tail`. -/
def tail {α : Ty} (l : Expr Γ (.list α)) : Expr Γ (.list α) :=
  .prim (σ := .list α) (τ := .list α) List.tail Primrec.list_tail l

/-- The program `tail` evaluates to `(l.eval env : List α.denote).tail`. -/
@[simp] theorem eval_tail {α : Ty} (env : Env Γ) (l : Expr Γ (.list α)) :
    (tail l).eval env = (l.eval env : List α.denote).tail := rfl

/-- `MPoly.deg0`. -/
def deg0E (m : Expr Γ monoT) : Expr Γ .nat := getD (snd m) (.const 0) 0

/-- The program `deg0E` evaluates to `MPoly.deg0 (m.eval env)`. -/
@[simp] theorem eval_deg0E (env : Env Γ) (m : Expr Γ monoT) :
    (deg0E m).eval env = MPoly.deg0 (m.eval env) := by
  simp only [deg0E, MPoly.deg0, eval_getD, eval_snd, eval_const]
  cases (m.eval env).2 <;> rfl

/-- `MPoly.coeffs`. -/
def coeffsP : Expr [mpolyT] (.list mpolyT) :=
  map (range (natAdd (.fold (map v0 (deg0E v0)) (.const 0) (natMax v1 v0)) (.const 1)))
    (map (filter v1 (natEq (deg0E v0) v1)) (.pair (fst v0) (tail (snd v0))))

/-- The expression for the coefficient list of a polynomial. -/
def coeffsE (p : Expr Γ mpolyT) : Expr Γ (.list mpolyT) := call coeffsP p

/-- The program `coeffsE` evaluates to `MPoly.coeffs (p.eval env)`. -/
@[simp] theorem eval_coeffsE (env : Env Γ) (p : Expr Γ mpolyT) :
    (coeffsE p).eval env = MPoly.coeffs (p.eval env) := by
  simp [coeffsE, coeffsP, MPoly.coeffs, MPoly.slice, MPoly.maxDeg0, Bool.beq_eq_decide_eq]

/-- `conjPolys`. -/
def conjPolysE (c : Expr Γ (.list atomT)) : Expr Γ (.list lfT) :=
  map c (map (coeffsE (fst v0)) (fOfMP v0))

/-- The program `conjPolysE` evaluates to `conjPolys (c.eval env)`. -/
@[simp] theorem eval_conjPolysE (env : Env Γ) (c : Expr Γ (.list atomT)) :
    (conjPolysE c).eval env = conjPolys (c.eval env) := by
  simp [conjPolysE, conjPolys]

/-- `elimConj`. -/
def elimConjP : Expr [.list atomT] dnfT :=
  map (filter (decideSignsBE (conjPolysE v0) (map v0 (snd v0))) (snd v0)) (fst v0)

/-- `elimEx`. -/
def elimExE (D : Expr Γ dnfT) : Expr Γ dnfT := flatMap D (call elimConjP v0)

/-- The program `elimExE` evaluates to `elimEx (D.eval env)`. -/
@[simp] theorem eval_elimExE (env : Env Γ) (D : Expr Γ dnfT) :
    (elimExE D).eval env = elimEx (D.eval env) := by
  simp [elimExE, elimConjP, elimEx]
  rfl

/-- `dnfAnd`. -/
def dnfAndE (D E : Expr Γ dnfT) : Expr Γ dnfT := flatMap D (map E.weaken (append v1 v0))

/-- The program `dnfAndE` evaluates to `dnfAnd (D.eval env) (E.eval env)`. -/
@[simp] theorem eval_dnfAndE (env : Env Γ) (D E : Expr Γ dnfT) :
    (dnfAndE D E).eval env = dnfAnd (D.eval env) (E.eval env) := by
  simp [dnfAndE, dnfAnd]

/-- `dnfNot`. -/
def dnfNotE (D : Expr Γ dnfT) : Expr Γ dnfT :=
  .prim (σ := dnfT) (τ := dnfT) List.sections Primrec.list_sections
    (map D (map v0 (.pair (fst v0) (.pair (not (fst (snd v0)))
      (.pair (not (fst (snd (snd v0)))) (not (snd (snd (snd v0)))))))))

/-- The program `dnfNotE` evaluates to `dnfNot (D.eval env)`. -/
@[simp] theorem eval_dnfNotE (env : Env Γ) (D : Expr Γ dnfT) :
    (dnfNotE D).eval env = dnfNot (D.eval env) := by
  show List.sections _ = _
  simp only [eval_map, eval_v0, eval_pair, eval_fst, eval_snd, eval_not, dnfNot]
  rfl

/-- The pop-two case of the stack machine. -/
def pop2 (s : Expr Γ (.list dnfT)) (f : Expr (dnfT :: dnfT :: Γ) dnfT) :
    Expr Γ (.option (.list dnfT)) :=
  .listCase s (.const none) (.listCase v1 (.const none)
    (some (cons (.let_ v2 (.let_ v1 f.weaken2.weaken2.weaken2.weaken2)) v1)))

/-- The pop-one case of the stack machine. -/
def pop1 (s : Expr Γ (.list dnfT)) (f : Expr (dnfT :: Γ) dnfT) : Expr Γ (.option (.list dnfT)) :=
  .listCase s (.const none) (some (cons f.weaken1 v1))

/-- `qeStep`. -/
def qeStepP : Expr [.prod (.option (.list dnfT)) tokenT] (.option (.list dnfT)) :=
  .optCase (fst v0) (.const none) <|
  let t : Expr (.list dnfT :: [.prod (.option (.list dnfT)) tokenT]) tokenT := snd v1
  .cond (natEq (fst t) (.const 0)) (some (cons (cons (cons (snd t) nil) nil) v0)) <|
  .cond (natEq (fst t) (.const 1)) (some (cons (cons nil nil) v0)) <|
  .cond (natEq (fst t) (.const 2)) (some (cons nil v0)) <|
  .cond (natEq (fst t) (.const 3)) (pop2 v0 (dnfAndE v0 v1)) <|
  .cond (natEq (fst t) (.const 4)) (pop2 v0 (append v0 v1)) <|
  .cond (natEq (fst t) (.const 5)) (pop1 v0 (dnfNotE v0)) <|
  .cond (natEq (fst t) (.const 6)) (pop1 v0 (elimExE v0)) <|
  .cond (natEq (fst t) (.const 7)) (pop1 v0 (dnfNotE (elimExE (dnfNotE v0)))) <|
  .const none

/-- The program `qeStepP` evaluates to `qeStep env.1.1 env.1.2`. -/
@[simp] theorem eval_qeStepP (env : Env [.prod (.option (.list dnfT)) tokenT]) :
    qeStepP.eval env = qeStep env.1.1 env.1.2 := by
  obtain ⟨⟨st, t⟩, u⟩ := env
  cases st with
  | none => rfl
  | some s =>
    simp only [qeStepP, qeStep, stackStep, pop1, pop2, eval_optCase, eval_fst, eval_snd, eval_v0,
      eval_v1, eval_cond, eval_natEq, eval_const]
    split_ifs <;> rcases s with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [*]

/-- `evalZero`. -/
def evalZeroE (p : Expr Γ mpolyT) : Expr Γ .int :=
  sumInt (map (filter p (all (snd v0) (natEq v0 (.const 0)))) (fst v0))

/-- The program `evalZeroE` evaluates to `evalZero (p.eval env)`. -/
@[simp] theorem eval_evalZeroE (env : Env Γ) (p : Expr Γ mpolyT) :
    (evalZeroE p).eval env = evalZero (p.eval env) := by
  simp [evalZeroE, evalZero, Bool.beq_eq_decide_eq]
  rfl

/-- `Int.sign`. -/
def intSignE (z : Expr Γ .int) : Expr Γ .int :=
  .cond (intEq z (.const 0)) (.const 0) (.cond (intLe z (.const 0)) (.const (-1)) (.const 1))

/-- The program `intSignE` evaluates to `Int.sign (z.eval env)`. -/
@[simp] theorem eval_intSignE (env : Env Γ) (z : Expr Γ .int) :
    (intSignE z).eval env = Int.sign (z.eval env) := by
  simp only [intSignE, eval_cond, eval_intEq, eval_intLe, eval_const]
  rcases lt_trichotomy (z.eval env : ℤ) 0 with h | h | h
  · simp [h.ne, h.le, Int.sign_eq_neg_one_of_neg h]
  · simp [h]
  · simp [h.ne', not_le.2 h, Int.sign_eq_one_of_pos h]

/-- `evalDNF0`. -/
def evalDNF0E (D : Expr Γ dnfT) : Expr Γ .bool :=
  any D (all v0 (condHoldsE (snd v0) (intSignE (evalZeroE (fst v0)))))

/-- The program `evalDNF0E` evaluates to `evalDNF0 (D.eval env)`. -/
@[simp] theorem eval_evalDNF0E (env : Env Γ) (D : Expr Γ dnfT) :
    (evalDNF0E D).eval env = evalDNF0 (D.eval env) := by
  simp [evalDNF0E, evalDNF0]

/-- **The decision procedure for real sentences**, as a closed program. -/
def decideTokensP : Expr [.list tokenT] .bool :=
  .optCase (.fold v0 (.const (some [])) (call qeStepP (.pair v1 v0))) (.const false)
    (.listCase v0 (.const false) (.listCase v1 (evalDNF0E v0) (.const false)))

/-- The program `decideTokensP` evaluates to `decideTokens ts`. -/
theorem eval_decideTokensP (ts : List Token) : decideTokensP.eval (ts, ()) = decideTokens ts := by
  simp only [decideTokensP, decideTokens, eval_optCase, eval_fold, eval_v0, eval_const, eval_call,
    eval_pair, eval_v1, eval_qeStepP]
  rcases ts.foldl qeStep (some []) with _ | ⟨_ | ⟨D, _ | ⟨E, r⟩⟩⟩ <;> simp

end SymPlGH.Decision.RealTest.Prog
