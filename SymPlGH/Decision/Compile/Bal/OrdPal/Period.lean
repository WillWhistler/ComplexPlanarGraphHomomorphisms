module

public import SymPlGH.Decision.Branch.ChoiceProg
public import SymPlGH.Decision.Arithmetic.Torsion
public import SymPlGH.Decision.Arithmetic.Degree

/-!
# The period of the ordinary palette

Section 43.1 fixes a period `ℓ` of a choice `(H, θ)` with unit diagonal, once; it need not be the least,
and the procedure takes `ℓ = 2 n_tor(b)` (step (P6) of Section 45.3). The ordinary palette, its
certificates and the bounds of Theorem 43.9 are formed at a *period function* `T : PeriodFn`, which gives
at each code an even number `pf.per c ≥ 2` that either passes the test of a period on the numbers of the
code (`periodB`) or is the period `torsionPeriod c = 2 · torsionExp (degBound ds)` of the field of the code.

* `periodB c ℓ` tests `D(x, y) ^ ℓ = D(0, 0) ^ ℓ` and `D(x, x) ^ (ℓ / 2) = D(0, 0) ^ (ℓ / 2)` for all rows
  `x, y`: at a denoted sheet an even `ℓ ≥ 2` passes exactly when it is a period of some choice with unit
  diagonal (`OddMomentSharp.periodB_iff_exists_lift`).
* `codePeriod` is the period of the procedure, `torsionPeriod`; every root of unity of the field of the code has
  `torsionPeriod c / 2`-th power one (`Arithmetic/Torsion`).
* `PeriodFn.atPeriod ℓ` is `ℓ` at every code at which `ℓ` is even, at least `2` and passes the test, and
  `torsionPeriod` elsewhere: the period `ℓ` of Section 43.1 at the code at hand.
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic

/-! ### The test of a period on the numbers of a code -/

/-- The equations of a period `l`: `D(x, x) ^ (l / 2) = D(0, 0) ^ (l / 2)` and `D(x, y) ^ l = D(0, 0) ^ l`
for all rows `x, y`. -/
def periodAtoms (c : SheetCode) (l : ℕ) : List Atom :=
  (List.range c.rows).flatMap fun x =>
    eqAtoms (NumC.npow (c.entry x x) (l / 2)) (NumC.npow (c.entry 0 0) (l / 2)) ++
      (List.range c.rows).flatMap fun y =>
        eqAtoms (NumC.npow (c.entry x y) l) (NumC.npow (c.entry 0 0) l)

/-- The test of a period `l` on the code. -/
def periodB (c : SheetCode) (l : ℕ) : Bool := Spec.decideAt c.vars (periodAtoms c l)

/-- **The period of the field of the code**, `l = 2 · torsionExp (degBound ds)`. -/
def torsionPeriod (c : SheetCode) : ℕ := 2 * torsionExp (degBound c.vars)

/-! ### Computability -/

namespace Prog

open SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog

/-- `periodAtoms` as a program. -/
def periodAtomsP : Expr [.prod sheetT .nat] (.list atomT) :=
  flatMap (range (rowsCE (fst v0)))
    (append
      (eqAtomsE (npowE (entE (fst v1) v0 v0) (natDiv (snd v1) (.const 2)))
        (npowE (entE (fst v1) (.const 0) (.const 0)) (natDiv (snd v1) (.const 2))))
      (flatMap (range (rowsCE (fst v1)))
        (eqAtomsE (npowE (entE (fst v2) v1 v0) (snd v2))
          (npowE (entE (fst v2) (.const 0) (.const 0)) (snd v2)))))

theorem eval_periodAtomsP (c : SheetCode) (l : ℕ) :
    periodAtomsP.eval ((c, l), ()) = periodAtoms c l := by
  simp [periodAtomsP, periodAtoms, rowsCE, SheetCode.rows]

end Prog

open SymPlGH.Algorithm.Language Prog in
theorem periodAtoms_computable : Computable fun p : SheetCode × ℕ => periodAtoms p.1 p.2 :=
  (computable_closed periodAtomsP rfl).of_eq fun p => eval_periodAtomsP p.1 p.2

namespace Prog

open SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog

/-- `periodB` as a program. -/
def periodBP : Expr [.prod sheetT .nat] .bool :=
  decideAtE (varsE (fst v0)) (fn (σ := .prod sheetT .nat) _ periodAtoms_computable v0)

end Prog

open SymPlGH.Algorithm.Language Prog in
theorem periodB_computable : Computable fun p : SheetCode × ℕ => periodB p.1 p.2 :=
  (computable_closed periodBP rfl).of_eq fun p => by
    simp [periodBP, periodB, Spec.decideAt]

/-- The function `degBound` is primitive recursive. -/
theorem degBound_primrec : Primrec degBound := by
  have h : Primrec fun ds : List SymPlGH.Decision.RealTest.Iso => (ds.map fun d => d.1.length).foldr (· * ·) 1 :=
    Primrec.list_foldr (Primrec.list_map Primrec.id (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).to₂)
      (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_mul.comp (Primrec.const 2) h).of_eq fun ds => ?_
  simp [degBound, List.prod_eq_foldr]

open SymPlGH.Decision.Run.Spec.Prog in
/-- The function `torsionExp` is primitive recursive. -/
theorem torsionExp_primrec : Primrec torsionExp :=
  Primrec.list_foldl (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
      (Primrec.succ.comp Primrec.snd).to₂)
    (Primrec.const 1) (lcm_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- The function `torsionPeriod` is computable. -/
theorem torsionPeriod_computable : Computable torsionPeriod :=
  (Primrec.nat_mul.comp (Primrec.const 2) (torsionExp_primrec.comp
    (degBound_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))).to_comp

theorem torsionPeriod_even_one_lt (c : SheetCode) : torsionPeriod c % 2 = 0 ∧ 1 < torsionPeriod c := by
  have := torsionExp_pos (degBound c.vars)
  unfold torsionPeriod
  omega

/-! ### Period functions -/

/-- **A period function**: at each code an even number at least `2`, computable from the code, which passes the
test of a period on the numbers of the code or is the period `torsionPeriod c` of its field. -/
structure PeriodFn where
  /-- The period at a code. -/
  per : SheetCode → ℕ
  computable : Computable per
  even : ∀ c, per c % 2 = 0
  one_lt : ∀ c, 1 < per c
  valid : ∀ c, periodB c (per c) = true ∨ per c = torsionPeriod c

/-- **The period of the procedure**: `torsionPeriod c = 2 n_tor(b)` (step (P6) of Section 45.3). -/
def codePeriod : PeriodFn where
  per := torsionPeriod
  computable := torsionPeriod_computable
  even c := (torsionPeriod_even_one_lt c).1
  one_lt c := (torsionPeriod_even_one_lt c).2
  valid _ := Or.inr rfl

/-- The test that `ℓ` is a period at a code: even, at least `2`, and passing the test of a period. -/
def isPeriodB (c : SheetCode) (ℓ : ℕ) : Bool := decide (1 < ℓ) && decide (ℓ % 2 = 0) && periodB c ℓ

/-- **The period `ℓ` at the codes of which it is a period**, and `torsionPeriod` at the others. -/
def PeriodFn.atPeriod (ℓ : ℕ) : PeriodFn where
  per c := if isPeriodB c ℓ then ℓ else torsionPeriod c
  computable := by
    have hb : Computable fun c => isPeriodB c ℓ :=
      (Primrec.and.to_comp.comp (Computable.const (decide (1 < ℓ) && decide (ℓ % 2 = 0)))
        (periodB_computable.comp (Computable.id.pair (Computable.const ℓ)))).of_eq fun _ => rfl
    refine (Computable.cond hb (Computable.const ℓ) torsionPeriod_computable).of_eq fun c => ?_
    by_cases h : isPeriodB c ℓ <;> simp [h]
  even c := by
    by_cases h : isPeriodB c ℓ
    · simp only [h, ↓reduceIte]; simp [isPeriodB] at h; exact h.1.2
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact (torsionPeriod_even_one_lt c).1
  one_lt c := by
    by_cases h : isPeriodB c ℓ
    · simp only [h, ↓reduceIte]; simp [isPeriodB] at h; exact h.1.1
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact (torsionPeriod_even_one_lt c).2
  valid c := by
    by_cases h : isPeriodB c ℓ
    · simp only [h, ↓reduceIte]; simp [isPeriodB] at h; exact Or.inl h.2
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact Or.inr trivial

theorem PeriodFn.atPeriod_per {c : SheetCode} {ℓ : ℕ} (h1 : 1 < ℓ) (h2 : ℓ % 2 = 0) (hp : periodB c ℓ = true) :
    (PeriodFn.atPeriod ℓ).per c = ℓ := by
  simp [PeriodFn.atPeriod, isPeriodB, h1, h2, hp]

end SymPlGH.Decision.Compile.Bal.OrdPal
