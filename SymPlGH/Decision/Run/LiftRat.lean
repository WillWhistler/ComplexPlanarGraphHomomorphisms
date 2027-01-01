module

public import SymPlGH.Decision.Rational
public import SymPlGH.Decision.Run.M1Code

/-!
# The multiplicities of the lift from the moduli

Lemma 20.5: a matrix `D` is made by taking `l_x^k` copies of each
colour, with integral levels `D L_x`, `D` the product of the denominators of
the distinct levels. From the moduli of a specialized code the levels
`L_x = ∑_y ρ_{xy}²` are exact rationals (`levQ`), and the multiplicities
`ν_x = (D L_x)^k` are computed (`nuOf`); the copy list repeats each row
`ν_x` times (`copyList`). Rationals are handled in programs as reduced pairs
through the primitive recursive operations of `SymPlGH.Decision.Rational`.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog
  SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog

namespace LiftRat

/-! ### Plain definitions -/

/-- The rational `a / b`. -/
def qPair (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / p.2

/-- The level of row `x`. -/
def levQ (m : List (List (ℕ × ℕ))) (cols x : ℕ) : ℚ :=
  (List.range cols).foldl (fun acc y => acc + qPair (modAt m x y) * qPair (modAt m x y)) 0

/-- Row `x` is the first row of its level. -/
def firstOcc (m : List (List (ℕ × ℕ))) (cols x : ℕ) : Bool :=
  (List.range x).all fun x' => !decide (levQ m cols x' = levQ m cols x)

/-- The product of the denominators of the distinct levels. -/
def denQ (m : List (List (ℕ × ℕ))) (rows cols : ℕ) : ℕ :=
  (List.range rows).foldl (fun acc x => acc * (if firstOcc m cols x then (levQ m cols x).den else 1)) 1

/-- The integral level `D L_x`. -/
def natLev (m : List (List (ℕ × ℕ))) (rows cols x : ℕ) : ℕ :=
  (levQ m cols x).num.natAbs * (denQ m rows cols / (levQ m cols x).den)

/-- The multiplicity `(D L_x)^k`. -/
def nuOf (m : List (List (ℕ × ℕ))) (rows cols k x : ℕ) : ℕ := natLev m rows cols x ^ k

/-- Every row repeated by its multiplicity. -/
def copyList (m : List (List (ℕ × ℕ))) (rows cols k : ℕ) : List ℕ :=
  (List.range rows).flatMap fun x => List.replicate (nuOf m rows cols k x) x

/-! ### The product of the denominators of the distinct levels -/

/-- The product over the first occurrences of each value. -/
def denOf (f : ℕ → ℚ) (rows : ℕ) : ℕ :=
  (List.range rows).foldl (fun acc x => acc *
    (if (List.range x).all (fun x' => !decide (f x' = f x)) then (f x).den else 1)) 1

/-- The common denominator `denQ` is the denominator of the level list. -/
theorem denQ_eq (m : List (List (ℕ × ℕ))) (rows cols : ℕ) :
    denQ m rows cols = denOf (levQ m cols) rows := rfl

/-- A left fold of multiplication over a range is the start times the product. -/
theorem foldl_mul_eq_prod (g : ℕ → ℕ) (n a : ℕ) :
    (List.range n).foldl (fun acc x => acc * g x) a = a * ∏ x ∈ Finset.range n, g x := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.prod_range_succ]
    simp [mul_assoc]

/-- **The denominators of the distinct values.** -/
theorem denOf_eq (f : ℕ → ℚ) (rows : ℕ) :
    denOf f rows = ∏ v ∈ (Finset.range rows).image f, v.den := by
  classical
  let first : ℕ → Prop := fun x => ∀ x' < x, f x' ≠ f x
  have hfirst : ∀ x, ((List.range x).all fun x' => !decide (f x' = f x)) = true ↔ first x := by
    intro x
    simp [first, List.all_eq_true]
  rw [denOf, foldl_mul_eq_prod, one_mul]
  have h1 : ∏ x ∈ Finset.range rows,
      (if ((List.range x).all fun x' => !decide (f x' = f x)) = true then (f x).den else 1) =
      ∏ x ∈ (Finset.range rows).filter first, (f x).den := by
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun x _ => by
      by_cases h : first x
      · rw [M1.iteT ((hfirst x).2 h), M1.iteT h]
      · rw [M1.iteF (fun h' => h ((hfirst x).1 h')), M1.iteF h]
  rw [h1]
  have himage : ((Finset.range rows).filter first).image f = (Finset.range rows).image f := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
      refine ⟨Nat.find hex, ⟨lt_of_le_of_lt (Nat.find_min' hex rfl) hx, fun x' hx' h =>
        Nat.find_min hex hx' (h.trans (Nat.find_spec hex))⟩, Nat.find_spec hex⟩
  rw [← himage, Finset.prod_image]
  intro x hx x' hx' h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hx'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hx'.2 x hlt h
  · exact hx.2 x' hlt h.symm

/-! ### Rationals as reduced pairs in programs -/

section Pairs

local instance : Primcodable ℚ := ratPrimcodable

/-- A rational as its reduced pair. -/
def ofQ (q : ℚ) : ℤ × ℕ := (q.num, q.den)

/-- The rational of a pair. -/
def toQ (p : ℤ × ℕ) : ℚ := mkRat p.1 p.2

/-- Reading back a coded rational gives it. -/
@[simp] theorem toQ_ofQ (q : ℚ) : toQ (ofQ q) = q := Rat.mkRat_self q

/-- The coding of rationals is injective. -/
theorem ofQ_inj {q q' : ℚ} : ofQ q = ofQ q' ↔ q = q' :=
  ⟨fun h => by rw [← toQ_ofQ q, h, toQ_ofQ], fun h => h ▸ rfl⟩

/-- The function `toQ` is primitive recursive. -/
theorem toQ_primrec : Primrec toQ := mkRat_primrec.comp Primrec.fst Primrec.snd

/-- The function `ofQ` is primitive recursive. -/
theorem ofQ_primrec : Primrec ofQ := ratNum_primrec.pair ratDen_primrec

/-- Addition of pairs. -/
def addP (p : (ℤ × ℕ) × (ℤ × ℕ)) : ℤ × ℕ := ofQ (toQ p.1 + toQ p.2)

/-- Multiplication of pairs. -/
def mulP (p : (ℤ × ℕ) × (ℤ × ℕ)) : ℤ × ℕ := ofQ (toQ p.1 * toQ p.2)

/-- The pair of `a / b`. -/
def qP (p : ℕ × ℕ) : ℤ × ℕ := ofQ (qPair p)

/-- The function `addP` is primitive recursive. -/
theorem addProgram_primrec : Primrec addP :=
  ofQ_primrec.comp (ratAdd_primrec.comp (toQ_primrec.comp Primrec.fst) (toQ_primrec.comp Primrec.snd))

/-- The function `mulP` is primitive recursive. -/
theorem mulProgram_primrec : Primrec mulP :=
  ofQ_primrec.comp (ratMul_primrec.comp (toQ_primrec.comp Primrec.fst) (toQ_primrec.comp Primrec.snd))

/-- The function `qP` is primitive recursive. -/
theorem qProgram_primrec : Primrec qP := by
  have : Primrec fun p : ℕ × ℕ => mkRat (p.1 : ℤ) p.2 :=
    mkRat_primrec.comp (intNatCast_primrec.comp Primrec.fst) Primrec.snd
  refine (ofQ_primrec.comp this).of_eq fun p => ?_
  simp [qP, qPair, Rat.mkRat_eq_div]

end Pairs

/-! ### Programs -/

namespace Prog

variable {Γ : List Ty}

/-- Rationals. -/
abbrev qT : Ty := .prod .int .nat

/-- Moduli. -/
abbrev modT : Ty := .list (.list (.prod .nat .nat))

/-- The expression for the sum of two rationals. -/
def addE (a b : Expr Γ qT) : Expr Γ qT := .prim (σ := .prod qT qT) (τ := qT) addP addProgram_primrec (.pair a b)
/-- The expression for the product of two rationals. -/
def mulE (a b : Expr Γ qT) : Expr Γ qT := .prim (σ := .prod qT qT) (τ := qT) mulP mulProgram_primrec (.pair a b)
/-- The expression for the rational with a given numerator and denominator. -/
def qE (p : Expr Γ (.prod .nat .nat)) : Expr Γ qT := .prim (σ := .prod .nat .nat) (τ := qT) qP qProgram_primrec p

/-- The program `addE` evaluates to `addP (a.eval env, b.eval env)`. -/
@[simp] theorem eval_addE (env : Env Γ) (a b : Expr Γ qT) :
    (addE a b).eval env = addP (a.eval env, b.eval env) := rfl
/-- The program `mulE` evaluates to `mulP (a.eval env, b.eval env)`. -/
@[simp] theorem eval_mulE (env : Env Γ) (a b : Expr Γ qT) :
    (mulE a b).eval env = mulP (a.eval env, b.eval env) := rfl
/-- The program `qE` evaluates to the rational `qP` of the value of its argument. -/
@[simp] theorem eval_qE (env : Env Γ) (p : Expr Γ (.prod .nat .nat)) :
    (qE p).eval env = qP (p.eval env) := rfl

/-- Folding coded additions is coding the folded sum. -/
theorem foldl_ofQ {α : Type} (f : α → ℚ) (l : List α) (q : ℚ) :
    l.foldl (fun acc y => addP (acc, ofQ (f y))) (ofQ q) = ofQ (l.foldl (fun acc y => acc + f y) q) := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    simp [addP]

/-- `levQ` as a reduced pair. -/
def levP : Expr [.prod modT (.prod .nat .nat)] qT :=
  .fold (range (fst (snd v0))) (.const (ofQ 0))
    (addE v1 (mulE (qE (getD (getD (fst v2) (snd (snd v2)) []) v0 (1, 1)))
      (qE (getD (getD (fst v2) (snd (snd v2)) []) v0 (1, 1)))))

/-- The program `levP` evaluates to `ofQ (levQ m cols x)`. -/
theorem eval_levP (m : List (List (ℕ × ℕ))) (cols x : ℕ) :
    levP.eval ((m, (cols, x)), ()) = ofQ (levQ m cols x) := by
  have : ∀ y, mulP (qP (modAt m x y), qP (modAt m x y)) =
      ofQ (qPair (modAt m x y) * qPair (modAt m x y)) := fun y => by simp [mulP, qP]
  simp only [levP, eval_fold, eval_range, eval_fst, eval_snd, eval_v0, eval_v1, eval_v2,
    eval_const, eval_addE, eval_mulE, eval_qE, eval_getD]
  simp only [show ∀ y, ((m.getD x []).getD y (1, 1)) = modAt m x y from fun _ => rfl, this]
  rw [foldl_ofQ]
  rfl

/-- `ofQ` is computable as a function of the tuple of its arguments. -/
theorem lev_computable : Computable fun p : List (List (ℕ × ℕ)) × ℕ × ℕ => ofQ (levQ p.1 p.2.1 p.2.2) :=
  (computable_closed levP rfl).of_eq fun p => eval_levP p.1 p.2.1 p.2.2

/-- `levQ` in a program. -/
def levE (m : Expr Γ modT) (cols x : Expr Γ .nat) : Expr Γ qT :=
  .comp (σ := .prod modT (.prod .nat .nat)) (τ := qT) _ lev_computable (.pair m (.pair cols x))

/-- The program `levE` evaluates to `ofQ (levQ (m.eval env) (cols.eval env) (x.eval env))`. -/
@[simp] theorem eval_levE (env : Env Γ) (m : Expr Γ modT) (cols x : Expr Γ .nat) :
    (levE m cols x).eval env = ofQ (levQ (m.eval env) (cols.eval env) (x.eval env)) := rfl

/-- Equality of reduced pairs. -/
def eqQ (a b : Expr Γ qT) : Expr Γ .bool := and (intEq (fst a) (fst b)) (natEq (snd a) (snd b))

/-- The program `eqQ` evaluates to `decide (a.eval env = b.eval env)`. -/
@[simp] theorem eval_eqQ (env : Env Γ) (a b : Expr Γ qT) :
    (eqQ a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [eqQ, eval_and, eval_intEq, eval_natEq, eval_fst, eval_snd]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩,
    fun ⟨h1, h2⟩ => ⟨decide_eq_true h1, decide_eq_true h2⟩⟩

/-- `nuOf`. Input `(m, ((rows, cols), (k, x)))`. -/
def nuP : Expr [.prod modT (.prod (.prod .nat .nat) (.prod .nat .nat))] .nat :=
  .let_ (.fold (range (fst (fst (snd v0)))) (.const 1)
      (natMul v1 (.cond (all (range v0) (not (eqQ (levE (fst v3) (snd (fst (snd v3))) v0)
          (levE (fst v3) (snd (fst (snd v3))) v1))))
        (snd (levE (fst v2) (snd (fst (snd v2))) v0)) (.const 1))))
    (natPow (natMul (natAbs (fst (levE (fst v1) (snd (fst (snd v1))) (snd (snd (snd v1))))))
        (natDiv v0 (snd (levE (fst v1) (snd (fst (snd v1))) (snd (snd (snd v1)))))))
      (fst (snd (snd v1))))

/-- `nuOf` is computable as a function of the tuple of its arguments. -/
theorem nu_computable :
    Computable fun p : List (List (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ) =>
      nuOf p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 :=
  (computable_closed nuP rfl).of_eq fun p => by
    simp only [nuP, eval_let, eval_fold, eval_range, eval_fst, eval_snd, eval_v0, eval_v1, eval_v2,
      eval_v3, eval_const, eval_natMul, eval_cond, eval_all, eval_not, eval_eqQ, eval_levE,
      eval_natPow, eval_natAbs, eval_natDiv, ofQ_inj]
    simp only [nuOf, natLev, denQ, firstOcc, ofQ, Bool.cond_eq_ite]
    rfl

end Prog

end LiftRat

end SymPlGH.Decision.Run
