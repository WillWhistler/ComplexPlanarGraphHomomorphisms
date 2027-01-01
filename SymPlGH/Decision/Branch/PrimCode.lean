module

public import SymPlGH.Decision.Branch.PrimShape
public import SymPlGH.Decision.Branch.Rel

/-!
# The numerical check of a certificate of Lemma 45.1

Lemma 45.1. The numbers of the dephased datum are fractions in the
described numbers of a sorted code `c` (`coreN`, `oddTabN`, `twoTabN`, `momN`, base
colours `0`), and every finite test of `BuildFacts` is a Boolean combination of exact
tests `zB` (a fraction vanishes) and `eqB` (two fractions agree) decided by the real
solver at the described numbers (`numB`). The quadratic test reads products of
numbered group elements through `prodIdx` (the first row equal to the entrywise
product of two rows).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest

variable (c : SheetCode) (w : PrimCert)

/-! ### Exact tests -/

/-- The fraction vanishes. -/
def zB (a : NumC) : Bool := Spec.decideAt c.vars (zeroAtoms a.1)

/-- The two fractions agree. -/
def eqB (a b : NumC) : Bool := Spec.decideAt c.vars (eqAtoms a b)

/-- `∀ i < n, p i` and `∃ i < n, p i`. -/
def anyLt (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).any p

/-! ### The numbers -/

/-- `κ = B(0,0)`. -/
def kapN : NumC := c.entry 0 0
/-- `ξₓ = B(x,0)/κ`. -/
def xiN (x : ℕ) : NumC := NumC.mul (c.entry x 0) (NumC.inv (kapN c))
/-- `η_y = B(0,y)/κ`. -/
def etaN (y : ℕ) : NumC := NumC.mul (c.entry 0 y) (NumC.inv (kapN c))
/-- The dephased core. -/
def coreN (i j : ℕ) : NumC :=
  NumC.mul (NumC.mul (c.entry (w.leftRep.getD i 0) (w.rightRep.getD j 0)) (kapN c))
    (NumC.inv (NumC.mul (c.entry (w.leftRep.getD i 0) 0) (c.entry 0 (w.rightRep.getD j 0))))
/-- `e_o`. -/
def eoN : ℕ := (2 ^ w.t) ^ Nat.totient w.oddPeriod
/-- `e_2`. -/
def e2N : ℕ := w.oddPeriod ^ Nat.totient (2 ^ w.t)
/-- The class of a label pair on a shore. -/
def spN (side : Bool) (a u : ℕ) : ℕ :=
  if side then w.colSplit.idxOf (a, u) else w.rowSplit.idxOf (a, u)
/-- The odd table. -/
def oddTabN (a b : ℕ) : NumC := NumC.npow (coreN c w (spN w false a 0) (spN w true b 0)) (eoN w)
/-- The two-power table. -/
def twoTabN (u v : ℕ) : NumC := NumC.npow (coreN c w (spN w false 0 u) (spN w true 0 v)) (e2N w)
/-- The class moments. -/
def momN (side : Bool) (s i : ℕ) : NumC :=
  if side then sumC (((List.range c.cols).filter fun y => w.rightClass.getD y 0 == i).map
      fun y => NumC.npow (etaN c y) s)
  else sumC (((List.range c.rows).filter fun x => w.leftClass.getD x 0 == i).map
      fun x => NumC.npow (xiN c x) s)

/-! ### The tests -/

/-- The table of the numbered group on a shore: rows of the odd table (`false`), its
columns (`true`). -/
def tabN (side : Bool) (a b : ℕ) : NumC := if side then oddTabN c w b a else oddTabN c w a b

/-- `a · b = d` in the numbering. -/
def srelB (side : Bool) (a b d : ℕ) : Bool :=
  Spec.decideAt c.vars ((List.range w.m).flatMap fun β =>
    eqAtoms (NumC.mul (tabN c w side a β) (tabN c w side b β)) (tabN c w side d β))

/-- The product in the numbering (`m` if there is none). -/
def prodIdx (side : Bool) (a b : ℕ) : ℕ := ((List.range w.m).find? fun d => srelB c w side a b d).getD w.m

/-- The marks of the quadratic test. -/
def markN (side : Bool) (s u a : ℕ) : NumC := NumC.npow (momN c w side s (spN w side a u)) (2 ^ w.t)

/-- **The quadratic test** of one mark. -/
def quadB (side : Bool) (s u : ℕ) : Bool :=
  let f := markN c w side s u
  let nz := fun a => !zB c (f a)
  let pr := prodIdx c w side
  allLt w.m (fun a => zB c (f a)) ||
  (allLt w.m (fun x => allLt w.m (fun y => allLt w.m (fun z => allLt w.m (fun a =>
      !(nz x && nz y && nz z && srelB c w side a y (pr x z)) || nz a)))) &&
    allLt w.m (fun x => allLt w.m (fun y => !(nz x && nz y) ||
      eqB c (NumC.mul (f x) (NumC.conj (f x))) (NumC.mul (f y) (NumC.conj (f y))))) &&
    allLt w.m (fun x => allLt w.m (fun x' => allLt w.m (fun g => allLt w.m (fun h =>
      !(nz x && nz x' && nz (pr x g) && nz (pr x h) && nz (pr x' g) && nz (pr x' h)) ||
        eqB c (NumC.mul (NumC.mul (NumC.mul (f (pr (pr x g) h)) (f x)) (f (pr x' g))) (f (pr x' h)))
          (NumC.mul (NumC.mul (NumC.mul (f (pr (pr x' g) h)) (f x')) (f (pr x g))) (f (pr x h))))))))

/-- The exponent `oddPeriod · 2^t`. -/
def bigP : ℕ := w.oddPeriod * 2 ^ w.t

/-- **The numerical check.** -/
def numB : Bool :=
  -- the factorization
  allLt c.rows (fun x => allLt c.cols (fun y =>
    eqB c (NumC.mul (NumC.mul (c.entry x y) (c.entry (w.leftRep.getD (w.leftClass.getD x 0) 0) 0))
        (c.entry 0 (w.rightRep.getD (w.rightClass.getD y 0) 0)))
      (NumC.mul (NumC.mul (c.entry x 0) (c.entry 0 y))
        (c.entry (w.leftRep.getD (w.leftClass.getD x 0) 0) (w.rightRep.getD (w.rightClass.getD y 0) 0))))) &&
  -- the phases
  allLt c.rows (fun x => eqB c (NumC.npow (xiN c x) w.period) NumC.one) &&
  allLt c.cols (fun y => eqB c (NumC.npow (etaN c y) w.period) NumC.one) &&
  -- the core
  allLt w.q (fun i => allLt w.q (fun j => eqB c (NumC.npow (coreN c w i j) (bigP w)) NumC.one)) &&
  allLt w.q (fun i => allLt w.q (fun j => eqB c (coreN c w i j)
    (NumC.mul (oddTabN c w (w.rowSplit.getD i (0, 0)).1 (w.colSplit.getD j (0, 0)).1)
      (twoTabN c w (w.rowSplit.getD i (0, 0)).2 (w.colSplit.getD j (0, 0)).2)))) &&
  -- the two-power table is complex Hadamard
  allLt w.n (fun u => allLt w.n (fun v =>
    eqB c (NumC.mul (twoTabN c w u v) (NumC.conj (twoTabN c w u v))) NumC.one &&
    eqB c (sumC ((List.range w.n).map fun x => NumC.mul (twoTabN c w u x) (NumC.conj (twoTabN c w v x))))
      (NumC.ofInt (if u = v then (w.n : ℤ) else 0)) &&
    eqB c (sumC ((List.range w.n).map fun x => NumC.mul (NumC.conj (twoTabN c w x u)) (twoTabN c w x v)))
      (NumC.ofInt (if u = v then (w.n : ℤ) else 0)))) &&
  -- the group of rows
  allLt w.m (fun a => allLt w.m (fun a' => anyLt w.m (fun a'' => srelB c w false a a' a''))) &&
  allLt w.m (fun a => allLt w.m (fun a' => decide (a = a') ||
    !Spec.decideAt c.vars ((List.range w.m).flatMap fun b => eqAtoms (oddTabN c w a b) (oddTabN c w a' b)))) &&
  allLt w.m (fun b => allLt w.m (fun b' => decide (b = b') ||
    !Spec.decideAt c.vars ((List.range w.m).flatMap fun a => eqAtoms (oddTabN c w a b) (oddTabN c w a b')))) &&
  -- the moments
  [false, true].all (fun side => allLt w.period (fun s =>
    allLt w.q (fun i => allLt w.q (fun i' => zB c (momN c w side s i) || zB c (momN c w side s i') ||
      eqB c (NumC.npow (momN c w side s i) (bigP w)) (NumC.npow (momN c w side s i') (bigP w)))) &&
    allLt w.m (fun a => allLt w.n (fun u =>
      (!zB c (momN c w side s (spN w side a u))) ==
        (anyLt w.n (fun v => !zB c (momN c w side s (spN w side a v))) &&
          anyLt w.m (fun x => !zB c (momN c w side s (spN w side x u)))))) &&
    allLt w.n (fun u => allLt w.m (fun a => allLt w.m (fun a' =>
      zB c (momN c w side s (spN w side a u)) || zB c (momN c w side s (spN w side a' u)) ||
        eqB c (NumC.npow (momN c w side s (spN w side a u)) w.oddPeriod)
          (NumC.npow (momN c w side s (spN w side a' u)) w.oddPeriod)))) &&
    allLt w.m (fun a => allLt w.n (fun u => allLt w.n (fun u' =>
      zB c (momN c w side s (spN w side a u)) || zB c (momN c w side s (spN w side a u')) ||
        eqB c (NumC.npow (momN c w side s (spN w side a u)) (2 ^ w.t))
          (NumC.npow (momN c w side s (spN w side a u')) (2 ^ w.t))))) &&
    allLt w.n (fun u => quadB c w side s u)))

end SymPlGH.Decision.Branch
