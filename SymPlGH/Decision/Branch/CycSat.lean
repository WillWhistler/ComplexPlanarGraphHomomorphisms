module

public import SymPlGH.Algorithm.Language.Computability
public import SymPlGH.Algorithm.Language.Library

/-!
# The saturation of the generated pairs of Lemma 45.1

Lemma 45.1: on each shore the pairs `(j mod h₂, f_j)` are generated under addition of tags and pointwise
multiplication, including `(0,1)`, keeping the same function at different tags and keeping zero products. Each
value lies in `{0} ∪ μ_{h₂}`, so saturation terminates.

The tags are read modulo `G`, the order of the grades of the datum (`gcd(gradeOrder, h₂)`, a divisor
of `h₂`), and the values modulo `M = h₂`. A function on the `n` two-power labels with values in
`{0} ∪ μ_M` is stored by exponents: `none` for `0`, `some e` for `ζ_M^e` (`Pat`). The product of two
pairs adds the tags modulo `G` and multiplies pointwise (`pairMul`); one step of the saturation inserts
every product of two listed pairs (`satStep`), and `satFuel G M n` steps from the generators and
`(0, 1)` give the saturation (`saturate`). The program
`saturateProg` in the embedded language computes it, so `saturate` is primitive recursive
(`saturate_primrec`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Algorithm.Language Expr

/-- A function on the two-power labels with values in `{0} ∪ μ_M`, by exponents. -/
abbrev Pat := List (Option ℕ)

/-- The product of two values in `{0} ∪ μ_M`. -/
def mulOpt (M : ℕ) (a b : Option ℕ) : Option ℕ := a.bind fun x => b.map fun y => (x + y) % M

/-- The pointwise product on `n` labels. -/
def patMul (M n : ℕ) (f g : Pat) : Pat :=
  (List.range n).map fun x => mulOpt M (f.getD x none) (g.getD x none)

/-- The product of two pairs: tags add modulo `G`, functions multiply pointwise. -/
def pairMul (G M n : ℕ) (a b : ℕ × Pat) : ℕ × Pat :=
  ((a.1 + b.1) % G, patMul M n a.2 b.2)

/-- Insert a pair unless it is listed. -/
def insertNew (S : List (ℕ × Pat)) (a : ℕ × Pat) : List (ℕ × Pat) :=
  if S.all (fun b => !decide (b = a)) then S ++ [a] else S

/-- One step of the saturation: insert every product of two listed pairs. -/
def satStep (G M n : ℕ) (S : List (ℕ × Pat)) : List (ℕ × Pat) :=
  S.foldl (fun acc a => S.foldl (fun acc' b => insertNew acc' (pairMul G M n a b)) acc) S

/-- The constant function `1` on `n` labels. -/
def onePat (n : ℕ) : Pat := (List.range n).map fun _ => some 0

/-- Enough steps: the number of pairs of tags `< M` and functions with values in `{0} ∪ μ_M`. -/
def satFuel (G M n : ℕ) : ℕ := G * (M + 1) ^ n + 1

/-- **The saturation of the generated pairs** from `(0, 1)` and the generators. -/
def saturate (G M n : ℕ) (gens : List (ℕ × Pat)) : List (ℕ × Pat) :=
  (satStep G M n)^[satFuel G M n] (gens.foldl insertNew [(0, onePat n)])

/-! ### The program -/

/-- The language type of patterns: lists of optional numbers. -/
abbrev patTy : Ty := .list (.option .nat)
/-- The language type of pairs of a number and a pattern. -/
abbrev pairTy : Ty := .prod .nat patTy

/-- `mulOpt` is primitive recursive as a function of the tuple of its arguments. -/
theorem mulOpt_primrec : Primrec₂ (fun (M : ℕ) (p : Option ℕ × Option ℕ) => mulOpt M p.1 p.2) := by
  refine Primrec.option_bind (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
  exact Primrec.nat_mod.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))

/-- Deciding equality of two pairs in `ℕ × Pat` is primitive recursive. -/
theorem pairEq_primrec : Primrec₂ (fun (a b : ℕ × Pat) => decide (a = b)) :=
  Primrec.eq.decide

variable {Γ : List Ty}

/-- `mulOpt M a b`. -/
def mulOptE (M : Expr Γ .nat) (a b : Expr Γ (.option .nat)) : Expr Γ (.option .nat) :=
  prim₂ (α := .nat) (β := .prod (.option .nat) (.option .nat)) (τ := .option .nat)
    (fun M p => mulOpt M p.1 p.2) mulOpt_primrec M (Expr.pair a b)

/-- `patMul M n f g`. -/
def patMulE (M n : Expr Γ .nat) (f g : Expr Γ patTy) : Expr Γ patTy :=
  map (range n) (mulOptE M.weaken (getD f.weaken v0 none) (getD g.weaken v0 none))

/-- `pairMul G M n a b`. -/
def pairMulE (G M n : Expr Γ .nat) (a b : Expr Γ pairTy) : Expr Γ pairTy :=
  Expr.pair (prim₂ (α := .nat) (β := .nat) (τ := .nat) (· % ·) Primrec.nat_mod
      (natAdd (fst a) (fst b)) G)
    (patMulE M n (snd a) (snd b))

/-- `insertNew S a`. -/
def insertNewE (S : Expr Γ (.list pairTy)) (a : Expr Γ pairTy) : Expr Γ (.list pairTy) :=
  Expr.cond (all S (not (prim₂ (α := pairTy) (β := pairTy) (τ := .bool) (fun x y => decide (x = y))
      pairEq_primrec v0 a.weaken)))
    (concat S a) S

/-- `satStep G M n S`. -/
def satStepE (G M n : Expr Γ .nat) (S : Expr Γ (.list pairTy)) : Expr Γ (.list pairTy) :=
  Expr.fold S S
    (Expr.fold S.weaken.weaken v1
      (insertNewE v1 (pairMulE G.weaken.weaken.weaken.weaken M.weaken.weaken.weaken.weaken
        n.weaken.weaken.weaken.weaken v2 v0)))

/-- The program `mulOptE` evaluates to `mulOpt (M.eval env) (a.eval env) (b.eval env)`. -/
theorem eval_mulOptE (M : Expr Γ .nat) (a b : Expr Γ (.option .nat)) (env : Env Γ) :
    (mulOptE M a b).eval env = mulOpt (M.eval env) (a.eval env) (b.eval env) := rfl

/-- The program `patMulE` evaluates to `patMul (M.eval env) (n.eval env) (f.eval env) (g.eval
    env)`. -/
theorem eval_patMulE (M n : Expr Γ .nat) (f g : Expr Γ patTy) (env : Env Γ) :
    (patMulE M n f g).eval env = patMul (M.eval env) (n.eval env) (f.eval env) (g.eval env) := by
  simp [patMulE, patMul, eval_mulOptE]

/-- The program `pairMulE` evaluates to `pairMul` at the values of its arguments. -/
theorem eval_pairMulE (G M n : Expr Γ .nat) (a b : Expr Γ pairTy) (env : Env Γ) :
    (pairMulE G M n a b).eval env =
      pairMul (G.eval env) (M.eval env) (n.eval env) (a.eval env) (b.eval env) := by
  simp only [pairMulE, eval_pair, eval_patMulE, pairMul]
  rfl

/-- The program `insertNewE` evaluates to `insertNew (S.eval env) (a.eval env)`. -/
theorem eval_insertNewE (S : Expr Γ (.list pairTy)) (a : Expr Γ pairTy) (env : Env Γ) :
    (insertNewE S a).eval env = insertNew (S.eval env) (a.eval env) := by
  simp only [insertNewE, eval_cond, eval_all, eval_not, eval_concat, insertNew]
  split <;> rename_i h <;> simp_all

/-- The program `satStepE` evaluates to `satStep (G.eval env) (M.eval env) (n.eval env) (S.eval
    env)`. -/
theorem eval_satStepE (G M n : Expr Γ .nat) (S : Expr Γ (.list pairTy)) (env : Env Γ) :
    (satStepE G M n S).eval env = satStep (G.eval env) (M.eval env) (n.eval env) (S.eval env) := by
  simp only [satStepE, eval_fold, eval_weaken, eval_v1, eval_insertNewE, eval_pairMulE, eval_v2,
    eval_v0, satStep]

/-- **The saturation as a closed program** on `(G, M, n, gens)`. -/
def saturateProg : Expr [.prod .nat (.prod .nat (.prod .nat (.list pairTy)))] (.list pairTy) :=
  Expr.let_ (fst v0) <| Expr.let_ (fst (snd v1)) <| Expr.let_ (fst (snd (snd v2))) <|
    Expr.natRec
      (natAdd (natMul v2 (Expr.natRec v0 (.const 1) (natMul v1 (natAdd v3 (.const 1))))) (.const 1))
      (Expr.fold (snd (snd (snd v3)))
        (cons (Expr.pair (.const 0) (map (range v0) (some (.const 0)))) (.const []))
        (insertNewE v1 v0))
      (satStepE (Expr.var (.there (.there (.there (.there .here))))) v3 v2 v1)

/-- Recursion on `k` with a constant step is the `k`-fold iterate. -/
theorem rec_eq_iterate {α : Type} (f : α → α) (z : α) :
    ∀ k : ℕ, Nat.rec (motive := fun _ => α) z (fun _ acc => f acc) k = f^[k] z
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← rec_eq_iterate f z k]

/-- The program `saturateProg` evaluates to `saturate G M n gens`. -/
theorem eval_saturateProg (G M n : ℕ) (gens : List (ℕ × Pat)) :
    saturateProg.eval ((G, M, n, gens), ()) = saturate G M n gens := by
  have hv4 : ∀ (k : ℕ) (acc : List (ℕ × Pat)),
      (Expr.var (.there (.there (.there (.there .here)))) :
        Expr [.nat, .list pairTy, .nat, .nat, .nat, .prod .nat (.prod .nat (.prod .nat (.list pairTy)))] .nat).eval
        (k, acc, n, M, G, (G, M, n, gens), ()) = G := fun _ _ => rfl
  have hit : ∀ k, (fun acc => acc * (M + 1))^[k] 1 = (M + 1) ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]
  simp only [saturateProg, eval_let, eval_natRec, eval_fold, eval_cons, eval_pair, eval_const,
    eval_map, eval_range, eval_some, eval_insertNewE, eval_satStepE, eval_natAdd, eval_natMul,
    eval_fst, eval_snd, eval_v0, eval_v1, eval_v2, eval_v3, hv4, rec_eq_iterate, hit]
  rw [saturate, satFuel, Function.iterate_succ_apply']
  rfl

/-- **The saturation is primitive recursive.** -/
theorem saturate_primrec : Primrec fun x : ℕ × ℕ × ℕ × List (ℕ × Pat) => saturate x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (primrec_closed saturateProg rfl).of_eq fun x => eval_saturateProg x.1 x.2.1 x.2.2.1 x.2.2.2

end SymPlGH.Decision.Branch
