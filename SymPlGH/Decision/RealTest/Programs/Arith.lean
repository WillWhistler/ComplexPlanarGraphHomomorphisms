module

public import SymPlGH.Decision.RealTest.Programs.Lib
public import SymPlGH.Decision.Polynomial

/-!
# Programs for polynomials, fractions and coefficient lists

The arithmetic of `RealTest/MPoly` and `RealTest/Branch` as programs of the
language, each with its `eval` lemma Lemma 17.29.
Every routine is a closed program `…P : Expr [input] output`; the builder
`…E` applies it to arguments in any context.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest.Prog

open SymPlGH.Algorithm.Language Expr Frac

variable {Γ : List Ty}

/-- Natural maximum. -/
def natMax (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) max Primrec.nat_max a b

/-- The program `natMax` evaluates to `max (a.eval env : ℕ) (b.eval env)`. -/
@[simp] theorem eval_natMax (env : Env Γ) (a b : Expr Γ .nat) :
    (natMax a b).eval env = max (a.eval env : ℕ) (b.eval env) := rfl

/-- Integer negation. -/
def intNeg (a : Expr Γ .int) : Expr Γ .int :=
  .prim (σ := .int) (τ := .int) (fun z : ℤ => -z) intNeg_primrec a

/-- The program `intNeg` evaluates to `-(a.eval env : ℤ)`. -/
@[simp] theorem eval_intNeg (env : Env Γ) (a : Expr Γ .int) :
    (intNeg a).eval env = -(a.eval env : ℤ) := rfl

/-- Integer powers. -/
def intPow (a : Expr Γ .int) (n : Expr Γ .nat) : Expr Γ .int :=
  prim₂ (α := .int) (β := .nat) (τ := .int) (fun (z : ℤ) (k : ℕ) => z ^ k)
    (SymPlGH.Decision.PolynomialCertificates.pow_primrec SymPlGH.Decision.intMul_primrec) a n

/-- The program `intPow` evaluates to `(a.eval env : ℤ) ^ (n.eval env : ℕ)`. -/
@[simp] theorem eval_intPow (env : Env Γ) (a : Expr Γ .int) (n : Expr Γ .nat) :
    (intPow a n).eval env = (a.eval env : ℤ) ^ (n.eval env : ℕ) := rfl

/-- `List.replicate`. -/
def replicate {α : Ty} (n : Expr Γ .nat) (a : Expr Γ α) : Expr Γ (.list α) :=
  prim₂ (α := .nat) (β := α) (τ := .list α) List.replicate Primrec.list_replicate n a

/-- The program `replicate` evaluates to `List.replicate (n.eval env) (a.eval env)`. -/
@[simp] theorem eval_replicate {α : Ty} (env : Env Γ) (n : Expr Γ .nat) (a : Expr Γ α) :
    (replicate n a).eval env = List.replicate (n.eval env) (a.eval env) := rfl

/-- `List.dropLast`. -/
def dropLast {α : Ty} (l : Expr Γ (.list α)) : Expr Γ (.list α) :=
  .prim (σ := .list α) (τ := .list α) List.dropLast
    ((Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
      Primrec.id).of_eq fun l => by simp [List.dropLast_eq_take]) l

/-- The program `dropLast` evaluates to `(l.eval env : List α.denote).dropLast`. -/
@[simp] theorem eval_dropLast {α : Ty} (env : Env Γ) (l : Expr Γ (.list α)) :
    (dropLast l).eval env = (l.eval env : List α.denote).dropLast := rfl

/-! ### Polynomials -/

/-- `MPoly.addExp`. -/
def addExpP : Expr [.prod (.list .nat) (.list .nat)] (.list .nat) :=
  map (range (natMax (length (fst v0)) (length (snd v0))))
    (natAdd (getD (fst v1) v0 0) (getD (snd v1) v0 0))

/-- The program `addExpP` evaluates to `MPoly.addExp env.1.1 env.1.2`. -/
@[simp] theorem eval_addExpP (env : Env [.prod (.list .nat) (.list .nat)]) :
    addExpP.eval env = MPoly.addExp env.1.1 env.1.2 := by
  simp [addExpP, MPoly.addExp]

/-- `MPoly.neg`. -/
def negP : Expr [mpolyT] mpolyT := map v0 (.pair (intNeg (fst v0)) (snd v0))

/-- The program `negP` evaluates to `MPoly.neg env.1`. -/
@[simp] theorem eval_negP (env : Env [mpolyT]) : negP.eval env = MPoly.neg env.1 := by
  simp [negP, MPoly.neg]

/-- `MPoly.mul`. -/
def mulP : Expr [.prod mpolyT mpolyT] mpolyT :=
  flatMap (fst v0) (map (snd v1)
    (.pair (intMul (fst v1) (fst v0)) (call addExpP (.pair (snd v1) (snd v0)))))

/-- The program `mulP` evaluates to `MPoly.mul env.1.1 env.1.2`. -/
@[simp] theorem eval_mulP (env : Env [.prod mpolyT mpolyT]) :
    mulP.eval env = MPoly.mul env.1.1 env.1.2 := by
  simp [mulP, MPoly.mul]

/-- Builders. -/
def mpAdd (a b : Expr Γ mpolyT) : Expr Γ mpolyT := append a b
/-- The expression for the negation of a polynomial. -/
def mpNeg (a : Expr Γ mpolyT) : Expr Γ mpolyT := call negP a
/-- The expression for the product of two polynomials. -/
def mpMul (a b : Expr Γ mpolyT) : Expr Γ mpolyT := call mulP (.pair a b)
/-- The expression for a constant polynomial. -/
def mpConst (c : ℤ) : Expr Γ mpolyT := .const (MPoly.const c)

/-- The program `mpAdd` evaluates to `MPoly.add (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_mpAdd (env : Env Γ) (a b : Expr Γ mpolyT) :
    (mpAdd a b).eval env = MPoly.add (a.eval env) (b.eval env) := rfl
/-- The program `mpNeg` evaluates to `MPoly.neg (a.eval env)`. -/
@[simp] theorem eval_mpNeg (env : Env Γ) (a : Expr Γ mpolyT) :
    (mpNeg a).eval env = MPoly.neg (a.eval env) := by simp [mpNeg]
/-- The program `mpMul` evaluates to `MPoly.mul (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_mpMul (env : Env Γ) (a b : Expr Γ mpolyT) :
    (mpMul a b).eval env = MPoly.mul (a.eval env) (b.eval env) := by simp [mpMul]
/-- The program `mpConst` evaluates to `MPoly.const c`. -/
@[simp] theorem eval_mpConst (env : Env Γ) (c : ℤ) :
    (mpConst c : Expr Γ mpolyT).eval env = MPoly.const c := rfl

/-! ### Fractions -/

/-- `Frac.add`. -/
def fAddP : Expr [.prod fracT fracT] fracT :=
  .pair (mpAdd (mpMul (fst (fst v0)) (snd (snd v0))) (mpMul (fst (snd v0)) (snd (fst v0))))
    (mpMul (snd (fst v0)) (snd (snd v0)))

/-- `Frac.mul`. -/
def fMulP : Expr [.prod fracT fracT] fracT :=
  .pair (mpMul (fst (fst v0)) (fst (snd v0))) (mpMul (snd (fst v0)) (snd (snd v0)))

/-- The expression for the sum of two fractions. -/
def fAdd (a b : Expr Γ fracT) : Expr Γ fracT := call fAddP (.pair a b)
/-- The expression for the product of two fractions. -/
def fMul (a b : Expr Γ fracT) : Expr Γ fracT := call fMulP (.pair a b)
/-- The expression for the negation of a fraction. -/
def fNeg (a : Expr Γ fracT) : Expr Γ fracT := .pair (mpNeg (fst a)) (snd a)
/-- The expression for the difference of two fractions. -/
def fSub (a b : Expr Γ fracT) : Expr Γ fracT := fAdd a (fNeg b)
/-- The expression for the inverse of a fraction, exchanging numerator and denominator. -/
def fInv (a : Expr Γ fracT) : Expr Γ fracT := .pair (snd a) (fst a)
/-- The expression for the zero fraction. -/
def fZero : Expr Γ fracT := .const Frac.zero
/-- The expression for the unit fraction. -/
def fOne : Expr Γ fracT := .const Frac.one
/-- The expression for an integer as a fraction. -/
def fOfInt (c : Expr Γ .int) : Expr Γ fracT := .pair (cons (.pair c nil) nil) (mpConst 1)
/-- The expression for a polynomial as a fraction. -/
def fOfMP (p : Expr Γ mpolyT) : Expr Γ fracT := .pair p (mpConst 1)

section FracLemmas

variable (env : Env Γ)

/-- The program `fAdd` evaluates to `Frac.add (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_fAdd (a b : Expr Γ fracT) :
    (fAdd a b).eval env = Frac.add (a.eval env) (b.eval env) := by
  simp [fAdd, fAddP, Frac.add]
/-- The program `fMul` evaluates to `Frac.mul (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_fMul (a b : Expr Γ fracT) :
    (fMul a b).eval env = Frac.mul (a.eval env) (b.eval env) := by
  simp [fMul, fMulP, Frac.mul]
/-- The program `fNeg` evaluates to `Frac.neg (a.eval env)`. -/
@[simp] theorem eval_fNeg (a : Expr Γ fracT) : (fNeg a).eval env = Frac.neg (a.eval env) := by
  simp [fNeg, Frac.neg]
/-- The program `fSub` evaluates to `Frac.sub (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_fSub (a b : Expr Γ fracT) :
    (fSub a b).eval env = Frac.sub (a.eval env) (b.eval env) := by
  simp [fSub, Frac.sub]
/-- The program `fInv` evaluates to `Frac.inv (a.eval env)`. -/
@[simp] theorem eval_fInv (a : Expr Γ fracT) : (fInv a).eval env = Frac.inv (a.eval env) := rfl
/-- The program `fZero` evaluates to `Frac.zero`. -/
@[simp] theorem eval_fZero : (fZero : Expr Γ fracT).eval env = Frac.zero := rfl
/-- The program `fOne` evaluates to `Frac.one`. -/
@[simp] theorem eval_fOne : (fOne : Expr Γ fracT).eval env = Frac.one := rfl
/-- The program `fOfInt` evaluates to `Frac.ofInt (c.eval env)`. -/
@[simp] theorem eval_fOfInt (c : Expr Γ .int) : (fOfInt c).eval env = Frac.ofInt (c.eval env) := rfl
/-- The program `fOfMP` evaluates to `Frac.ofMP (p.eval env)`. -/
@[simp] theorem eval_fOfMP (p : Expr Γ mpolyT) : (fOfMP p).eval env = Frac.ofMP (p.eval env) := rfl

end FracLemmas

/-- `Frac.sum`. -/
def fSum (l : Expr Γ lfT) : Expr Γ fracT := foldr l fZero (fAdd v0 v1)

/-- The program `fSum` evaluates to `Frac.sum (l.eval env)`. -/
@[simp] theorem eval_fSum (env : Env Γ) (l : Expr Γ lfT) :
    (fSum l).eval env = Frac.sum (l.eval env) := by
  simp [fSum, Frac.sum]

/-! ### Coefficient lists -/

/-- `addLF`. -/
def addLFP : Expr [.prod lfT lfT] lfT :=
  map (range (natMax (length (fst v0)) (length (snd v0))))
    (fAdd (getD (fst v1) v0 Frac.zero) (getD (snd v1) v0 Frac.zero))

/-- The expression for the sum of two coefficient lists. -/
def addLFE (a b : Expr Γ lfT) : Expr Γ lfT := call addLFP (.pair a b)

/-- The program `addLFE` evaluates to `addLF (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_addLFE (env : Env Γ) (a b : Expr Γ lfT) :
    (addLFE a b).eval env = addLF (a.eval env) (b.eval env) := by
  simp [addLFE, addLFP, addLF]

/-- `smulLF`. -/
def smulLFE (c : Expr Γ fracT) (l : Expr Γ lfT) : Expr Γ lfT := map l (fMul c.weaken v0)

/-- The program `smulLFE` evaluates to `smulLF (c.eval env) (l.eval env)`. -/
@[simp] theorem eval_smulLFE (env : Env Γ) (c : Expr Γ fracT) (l : Expr Γ lfT) :
    (smulLFE c l).eval env = smulLF (c.eval env) (l.eval env) := by
  simp [smulLFE, smulLF]

/-- `subLF`. -/
def subLFE (a b : Expr Γ lfT) : Expr Γ lfT := addLFE a (smulLFE (fOfInt (.const (-1))) b)

/-- The program `subLFE` evaluates to `subLF (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_subLFE (env : Env Γ) (a b : Expr Γ lfT) :
    (subLFE a b).eval env = subLF (a.eval env) (b.eval env) := by
  simp [subLFE, subLF]

/-- `mulLF`. -/
def mulLFP : Expr [.prod lfT lfT] lfT :=
  foldr (fst v0) nil (addLFE (smulLFE v0 (snd v2)) (cons fZero v1))

/-- The expression for the product of two coefficient lists. -/
def mulLFE (a b : Expr Γ lfT) : Expr Γ lfT := call mulLFP (.pair a b)

/-- The program `mulLFE` evaluates to `mulLF (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_mulLFE (env : Env Γ) (a b : Expr Γ lfT) :
    (mulLFE a b).eval env = mulLF (a.eval env) (b.eval env) := by
  simp [mulLFE, mulLFP, mulLF]

/-- `derivLF`. -/
def derivLFP : Expr [lfT] lfT :=
  map (range (natSub (length v0) (.const 1)))
    (fMul (fOfInt (intOfNat (natAdd v0 (.const 1)))) (getD v1 (natAdd v0 (.const 1)) Frac.zero))

/-- The expression for the derivative of a coefficient list. -/
def derivLFE (a : Expr Γ lfT) : Expr Γ lfT := call derivLFP a

/-- The program `derivLFE` evaluates to `derivLF (a.eval env)`. -/
@[simp] theorem eval_derivLFE (env : Env Γ) (a : Expr Γ lfT) :
    (derivLFE a).eval env = derivLF (a.eval env) := by
  simp [derivLFE, derivLFP, derivLF]

/-- `leadLF`. -/
def leadLFE (l : Expr Γ lfT) : Expr Γ fracT := getD l (natSub (length l) (.const 1)) Frac.zero

/-- The program `leadLFE` evaluates to `leadLF (l.eval env)`. -/
@[simp] theorem eval_leadLFE (env : Env Γ) (l : Expr Γ lfT) :
    (leadLFE l).eval env = leadLF (l.eval env) := rfl

/-- `xpowLF`. -/
def xpowLFE (k : Expr Γ .nat) : Expr Γ lfT := append (replicate k fZero) (cons fOne nil)

/-- The program `xpowLFE` evaluates to `xpowLF (k.eval env)`. -/
@[simp] theorem eval_xpowLFE (env : Env Γ) (k : Expr Γ .nat) :
    (xpowLFE k).eval env = xpowLF (k.eval env) := rfl

/-- `prodLF`. -/
def prodLFE (F : Expr Γ (.list lfT)) : Expr Γ lfT := foldr F (cons fOne nil) (mulLFE v0 v1)

/-- The program `prodLFE` evaluates to `prodLF (F.eval env)`. -/
@[simp] theorem eval_prodLFE (env : Env Γ) (F : Expr Γ (.list lfT)) :
    (prodLFE F).eval env = prodLF (F.eval env) := by
  simp [prodLFE, prodLF]

/-- `powLF`. -/
def powLFE (p : Expr Γ lfT) (e : Expr Γ .nat) : Expr Γ lfT :=
  .natRec e (cons fOne nil) (mulLFE p.weaken.weaken v1)

/-- The program `powLFE` evaluates to `powLF (p.eval env) (e.eval env)`. -/
@[simp] theorem eval_powLFE (env : Env Γ) (p : Expr Γ lfT) (e : Expr Γ .nat) :
    (powLFE p e).eval env = powLF (p.eval env) (e.eval env) := by
  simp [powLFE, powLF]

/-- `powProdLF`. -/
def powProdLFE (F : Expr Γ (.list lfT)) (es : Expr Γ (.list .nat)) : Expr Γ lfT :=
  foldr (zip F es) (cons fOne nil) (mulLFE (powLFE (fst v0) (snd v0)) v1)

/-- The program `powProdLFE` evaluates to `powProdLF (F.eval env) (es.eval env)`. -/
@[simp] theorem eval_powProdLFE (env : Env Γ) (F : Expr Γ (.list lfT)) (es : Expr Γ (.list .nat)) :
    (powProdLFE F es).eval env = powProdLF (F.eval env) (es.eval env) := by
  simp [powProdLFE, powProdLF]

/-! ### Signs -/

/-- `Frac.signB`. -/
def signBE (a : Expr Γ fracT) : Expr Γ (brT .int) := query (mpMul (fst a) (snd a))

/-- The program `signBE` evaluates to `Frac.signB (a.eval env)`. -/
@[simp] theorem eval_signBE (env : Env Γ) (a : Expr Γ fracT) :
    (signBE a).eval env = Frac.signB (a.eval env) := by
  simp [signBE, Frac.signB]

/-- `Frac.isZeroB`. -/
def isZeroBE (a : Expr Γ fracT) : Expr Γ (brT .bool) :=
  brMap (prim₂ (α := .int) (β := .int) (τ := .bool) (fun a b : ℤ => a == b)
    (Primrec.beq) v0 (.const 0)) (query (fst a))

/-- The program `isZeroBE` evaluates to `Frac.isZeroB (a.eval env)`. -/
@[simp] theorem eval_isZeroBE (env : Env Γ) (a : Expr Γ fracT) :
    (isZeroBE a).eval env = Frac.isZeroB (a.eval env) := by
  simp [isZeroBE, Frac.isZeroB]

end SymPlGH.Decision.RealTest.Prog
