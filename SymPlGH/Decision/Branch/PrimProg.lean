module

public import SymPlGH.Decision.Branch.PrimCheck
public import SymPlGH.Decision.Branch.RelProg

/-!
# The check of a certificate of Lemma 45.1 is computable

Lemma 45.1. The numbers and tests of `PrimCode` are programs of the
embedded language; the check `primaryCert` is computable (`primaryCert_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog SymPlGH.Decision.Run.Spec

/-- Euler's totient of `n` is the number of `a < n` coprime to `n`. -/
theorem totient_eq_filter (n : ℕ) :
    Nat.totient n = ((List.range n).filter fun a => decide (Nat.gcd n a = 1)).length := by
  rw [Nat.totient_eq_card_coprime]; rfl

namespace Prog

variable {Γ : List Ty}

/-- `Nat.totient`. -/
def totientP : Expr [.nat] .nat :=
  length (filter (range v0) (natEq (prim₂ (α := .nat) (β := .nat) (τ := .nat) Nat.gcd
    SymPlGH.Decision.natGcd_primrec v1 v0) (.const 1)))

end Prog

/-- The function `Nat.totient` is computable. -/
theorem totient_computable : Computable Nat.totient :=
  (computable_closed Prog.totientP rfl).of_eq fun n => by
    simp [Prog.totientP, totient_eq_filter n]
    rfl

namespace Prog

/-- Certificates of Lemma 45.1. -/
abbrev certT : Ty :=
  .prod (.prod .nat (.prod (.list .nat) (.prod (.list .nat) (.prod (.list .nat) (.list .nat)))))
    (.prod (.prod .nat (.prod .nat (.prod (.list (.prod .nat .nat)) (.list (.prod .nat .nat)))))
      (.prod .nat (.prod .nat (.prod .nat (.prod .nat (.prod (.list (.list .nat))
        (.prod (.list (.list (.option (.list (.option .nat))))) (.list (.list (.option .nat))))))))))

example : certT.denote = PrimCert := rfl

variable {Γ : List Ty} (w : Expr Γ certT)

/-- The expression for the number `q` of a certificate. -/
def qE : Expr Γ .nat := fst (fst w)
/-- The expression for the left class list of a certificate. -/
def lclE : Expr Γ (.list .nat) := fst (snd (fst w))
/-- The expression for the right class list of a certificate. -/
def rclE : Expr Γ (.list .nat) := fst (snd (snd (fst w)))
/-- The expression for the left representative list of a certificate. -/
def lrepE : Expr Γ (.list .nat) := fst (snd (snd (snd (fst w))))
/-- The expression for the right representative list of a certificate. -/
def rrepE : Expr Γ (.list .nat) := snd (snd (snd (snd (fst w))))
/-- The expression for the number `m` of a certificate. -/
def mE : Expr Γ .nat := fst (fst (snd w))
/-- The expression for the number `n` of a certificate. -/
def nE : Expr Γ .nat := fst (snd (fst (snd w)))
/-- The expression for the row pairs of a certificate. -/
def rsE : Expr Γ (.list (.prod .nat .nat)) := fst (snd (snd (fst (snd w))))
/-- The expression for the column pairs of a certificate. -/
def csE : Expr Γ (.list (.prod .nat .nat)) := snd (snd (snd (fst (snd w))))
/-- The expression for the odd count of a certificate. -/
def oddE : Expr Γ .nat := fst (snd (snd w))
/-- The expression for the number `t` of a certificate. -/
def tE : Expr Γ .nat := fst (snd (snd (snd w)))
/-- The expression for the period of a certificate. -/
def perE : Expr Γ .nat := fst (snd (snd (snd (snd w))))
/-- The expression for the component count of a certificate. -/
def cpnE : Expr Γ .nat := fst (snd (snd (snd (snd (snd w)))))

/-- The program `qE` evaluates to the number of classes of the certificate. -/
@[simp] theorem eval_qE (env : Env Γ) : (qE w).eval env = PrimCert.q (w.eval env) := rfl
/-- The program `lclE` evaluates to `PrimCert.leftClass (w.eval env)`. -/
@[simp] theorem eval_lclE (env : Env Γ) : (lclE w).eval env = PrimCert.leftClass (w.eval env) := rfl
/-- The program `rclE` evaluates to `PrimCert.rightClass (w.eval env)`. -/
@[simp] theorem eval_rclE (env : Env Γ) : (rclE w).eval env = PrimCert.rightClass (w.eval env) := rfl
/-- The program `lrepE` evaluates to `PrimCert.leftRep (w.eval env)`. -/
@[simp] theorem eval_lrepE (env : Env Γ) : (lrepE w).eval env = PrimCert.leftRep (w.eval env) := rfl
/-- The program `rrepE` evaluates to `PrimCert.rightRep (w.eval env)`. -/
@[simp] theorem eval_rrepE (env : Env Γ) : (rrepE w).eval env = PrimCert.rightRep (w.eval env) := rfl
/-- The program `mE` evaluates to the odd part `m` of the certificate. -/
@[simp] theorem eval_mE (env : Env Γ) : (mE w).eval env = PrimCert.m (w.eval env) := rfl
/-- The program `nE` evaluates to the two-power part `n` of the certificate. -/
@[simp] theorem eval_nE (env : Env Γ) : (nE w).eval env = PrimCert.n (w.eval env) := rfl
/-- The program `rsE` evaluates to `PrimCert.rowSplit (w.eval env)`. -/
@[simp] theorem eval_rsE (env : Env Γ) : (rsE w).eval env = PrimCert.rowSplit (w.eval env) := rfl
/-- The program `csE` evaluates to `PrimCert.colSplit (w.eval env)`. -/
@[simp] theorem eval_csE (env : Env Γ) : (csE w).eval env = PrimCert.colSplit (w.eval env) := rfl
/-- The program `oddE` evaluates to `PrimCert.oddPeriod (w.eval env)`. -/
@[simp] theorem eval_oddE (env : Env Γ) : (oddE w).eval env = PrimCert.oddPeriod (w.eval env) := rfl
/-- The program `tE` evaluates to the exponent `t` of the certificate. -/
@[simp] theorem eval_tE (env : Env Γ) : (tE w).eval env = PrimCert.t (w.eval env) := rfl
/-- The program `perE` evaluates to `PrimCert.period (w.eval env)`. -/
@[simp] theorem eval_perE (env : Env Γ) : (perE w).eval env = PrimCert.period (w.eval env) := rfl
/-- The program `cpnE` evaluates to `PrimCert.couponExponent (w.eval env)`. -/
@[simp] theorem eval_cpnE (env : Env Γ) : (cpnE w).eval env = PrimCert.couponExponent (w.eval env) := rfl

/-- `List.idxOf` of a pair. -/
def idxE (l : Expr Γ (.list (.prod .nat .nat))) (a : Expr Γ (.prod .nat .nat)) : Expr Γ .nat :=
  prim₂ (α := .prod .nat .nat) (β := .list (.prod .nat .nat)) (τ := .nat) List.idxOf
    Primrec.list_idxOf a l

/-- The program `idxE` evaluates to `List.idxOf (a.eval env) (l.eval env)`. -/
@[simp] theorem eval_idxE (env : Env Γ) (l : Expr Γ (.list (.prod .nat .nat))) (a : Expr Γ (.prod .nat .nat)) :
    (idxE l a).eval env = List.idxOf (a.eval env) (l.eval env) := rfl

/-- `spN`. -/
def spE (side : Expr Γ .bool) (a u : Expr Γ .nat) : Expr Γ .nat :=
  .cond side (idxE (csE w) (.pair a u)) (idxE (rsE w) (.pair a u))

/-- The program `spE` evaluates to `spN (w.eval env) (side.eval env) (a.eval env) (u.eval env)`. -/
@[simp] theorem eval_spE (env : Env Γ) (side : Expr Γ .bool) (a u : Expr Γ .nat) :
    (spE w side a u).eval env = spN (w.eval env) (side.eval env) (a.eval env) (u.eval env) := by
  simp [spE, spN]

end Prog

namespace Prog

/-- `coreN`. -/
def coreNP : Expr [.prod sheetT (.prod certT (.prod .nat .nat))] numT :=
  numMul (numMul (entE (fst v0) (getD (lrepE (fst (snd v0))) (fst (snd (snd v0))) 0)
      (getD (rrepE (fst (snd v0))) (snd (snd (snd v0))) 0)) (entE (fst v0) (.const 0) (.const 0)))
    (numInv (numMul (entE (fst v0) (getD (lrepE (fst (snd v0))) (fst (snd (snd v0))) 0) (.const 0))
      (entE (fst v0) (.const 0) (getD (rrepE (fst (snd v0))) (snd (snd (snd v0))) 0))))

end Prog

/-- `coreN` is computable as a function of the tuple of its arguments. -/
theorem coreN_computable : Computable fun p : SheetCode × PrimCert × ℕ × ℕ => coreN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed Prog.coreNP rfl).of_eq fun p => by simp [Prog.coreNP, coreN, kapN]

/-- The power `a ^ b` of natural numbers is computable in `a` and `b`. -/
theorem natPow_computable : Computable₂ fun a b : ℕ => a ^ b :=
  (SymPlGH.Decision.PolynomialCertificates.pow_primrec Primrec.nat_mul).to_comp

/-- The function `eoN` is computable. -/
theorem eoN_computable : Computable eoN :=
  (natPow_computable.comp ((natPow_computable.comp (Computable.const 2)
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    ) (totient_computable.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))).of_eq
    fun _ => rfl

/-- The function `e2N` is computable. -/
theorem e2N_computable : Computable e2N :=
  (natPow_computable.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
    (totient_computable.comp (natPow_computable.comp (Computable.const 2)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))).of_eq
    fun _ => rfl

namespace Prog

variable {Γ : List Ty}

/-- The expression for the core number of a certificate at `(i, j)`. -/
def coreNE (c : Expr Γ sheetT) (w : Expr Γ certT) (i j : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT (.prod certT (.prod .nat .nat))) (τ := numT) _ coreN_computable
    (.pair c (.pair w (.pair i j)))

/-- The program `coreNE` evaluates to `coreN (c.eval env) (w.eval env) (i.eval env) (j.eval env)`. -/
@[simp] theorem eval_coreNE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (i j : Expr Γ .nat) :
    (coreNE c w i j).eval env = coreN (c.eval env) (w.eval env) (i.eval env) (j.eval env) := by
  simp only [coreNE, eval_fn, eval_pair]

/-- The expression for the number `eoN` of a certificate. -/
def eoNE (w : Expr Γ certT) : Expr Γ .nat := fn (σ := certT) (τ := .nat) _ eoN_computable w
/-- The expression for the number `e2N` of a certificate. -/
def e2NE (w : Expr Γ certT) : Expr Γ .nat := fn (σ := certT) (τ := .nat) _ e2N_computable w

/-- The program `eoNE` evaluates to `eoN (w.eval env)`. -/
@[simp] theorem eval_eoNE (env : Env Γ) (w : Expr Γ certT) : (eoNE w).eval env = eoN (w.eval env) := by
  simp only [eoNE, eval_fn]
/-- The program `e2NE` evaluates to `e2N (w.eval env)`. -/
@[simp] theorem eval_e2NE (env : Env Γ) (w : Expr Γ certT) : (e2NE w).eval env = e2N (w.eval env) := by
  simp only [e2NE, eval_fn]

/-- `oddTabN`. -/
def oddTabNP : Expr [.prod sheetT (.prod certT (.prod .nat .nat))] numT :=
  npowE (coreNE (fst v0) (fst (snd v0)) (spE (fst (snd v0)) (.const false) (fst (snd (snd v0))) (.const 0))
      (spE (fst (snd v0)) (.const true) (snd (snd (snd v0))) (.const 0))) (eoNE (fst (snd v0)))

/-- `twoTabN`. -/
def twoTabNP : Expr [.prod sheetT (.prod certT (.prod .nat .nat))] numT :=
  npowE (coreNE (fst v0) (fst (snd v0)) (spE (fst (snd v0)) (.const false) (.const 0) (fst (snd (snd v0))))
      (spE (fst (snd v0)) (.const true) (.const 0) (snd (snd (snd v0))))) (e2NE (fst (snd v0)))

/-- `xiN`. -/
def xiNP : Expr [.prod sheetT .nat] numT :=
  numMul (entE (fst v0) (snd v0) (.const 0)) (numInv (entE (fst v0) (.const 0) (.const 0)))

/-- `etaN`. -/
def etaNP : Expr [.prod sheetT .nat] numT :=
  numMul (entE (fst v0) (.const 0) (snd v0)) (numInv (entE (fst v0) (.const 0) (.const 0)))

end Prog

/-- `oddTabN` is computable as a function of the tuple of its arguments. -/
theorem oddTabN_computable : Computable fun p : SheetCode × PrimCert × ℕ × ℕ =>
    oddTabN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed Prog.oddTabNP rfl).of_eq fun p => by simp [Prog.oddTabNP, oddTabN]

/-- `twoTabN` is computable as a function of the tuple of its arguments. -/
theorem twoTabN_computable : Computable fun p : SheetCode × PrimCert × ℕ × ℕ =>
    twoTabN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed Prog.twoTabNP rfl).of_eq fun p => by simp [Prog.twoTabNP, twoTabN]

/-- `xiN` is computable as a function of the tuple of its arguments. -/
theorem xiN_computable : Computable fun p : SheetCode × ℕ => xiN p.1 p.2 :=
  (computable_closed Prog.xiNP rfl).of_eq fun p => by simp [Prog.xiNP, xiN, kapN]

/-- `etaN` is computable as a function of the tuple of its arguments. -/
theorem etaN_computable : Computable fun p : SheetCode × ℕ => etaN p.1 p.2 :=
  (computable_closed Prog.etaNP rfl).of_eq fun p => by simp [Prog.etaNP, etaN, kapN]

namespace Prog

variable {Γ : List Ty}

/-- The expression for the number `ξ` of a sheet at `x`. -/
def xiNE (c : Expr Γ sheetT) (x : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT .nat) (τ := numT) _ xiN_computable (.pair c x)
/-- The expression for the number `η` of a sheet at `y`. -/
def etaNE (c : Expr Γ sheetT) (y : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT .nat) (τ := numT) _ etaN_computable (.pair c y)

/-- The program `xiNE` evaluates to `xiN (c.eval env) (x.eval env)`. -/
@[simp] theorem eval_xiNE (env : Env Γ) (c : Expr Γ sheetT) (x : Expr Γ .nat) :
    (xiNE c x).eval env = xiN (c.eval env) (x.eval env) := by simp only [xiNE, eval_fn, eval_pair]
/-- The program `etaNE` evaluates to `etaN (c.eval env) (y.eval env)`. -/
@[simp] theorem eval_etaNE (env : Env Γ) (c : Expr Γ sheetT) (y : Expr Γ .nat) :
    (etaNE c y).eval env = etaN (c.eval env) (y.eval env) := by simp only [etaNE, eval_fn, eval_pair]

/-- `momN`. -/
def momNP : Expr [.prod sheetT (.prod certT (.prod .bool (.prod .nat .nat)))] numT :=
  .cond (fst (snd (snd v0)))
    (sumNE (filter (range (colsCE (fst v0))) (natEq (getD (rclE (fst (snd v1))) v0 0) (snd (snd (snd (snd v1))))))
      (npowE (etaNE (fst v1) v0) (fst (snd (snd (snd v1))))))
    (sumNE (filter (range (rowsCE (fst v0))) (natEq (getD (lclE (fst (snd v1))) v0 0) (snd (snd (snd (snd v1))))))
      (npowE (xiNE (fst v1) v0) (fst (snd (snd (snd v1))))))

end Prog

/-- `momN` is computable as a function of the tuple of its arguments. -/
theorem momN_computable : Computable fun p : SheetCode × PrimCert × Bool × ℕ × ℕ =>
    momN p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed Prog.momNP rfl).of_eq fun p => by
    rcases p with ⟨c, w, side, s, i⟩
    cases side <;> simp [Prog.momNP, momN, rowsCE, colsCE, SheetCode.rows, SheetCode.cols] <;>
      exact congrArg sumC (congrArg _ (List.filter_congr fun x _ => (beq_eq_decide _ _).symm))

namespace Prog

/-- The closed expression deciding whether a number of the sheet's field is zero. -/
def zBP : Expr [.prod sheetT numT] .bool := decideAtE (varsE (fst v0)) (zeroAtomsE (fst (snd v0)))
/-- The closed expression deciding whether two numbers of the sheet's field are equal. -/
def eqBP : Expr [.prod sheetT (.prod numT numT)] .bool :=
  decideAtE (varsE (fst v0)) (eqAtomsE (fst (snd v0)) (snd (snd v0)))

end Prog

/-- `zB` is computable as a function of the tuple of its arguments. -/
theorem zB_computable : Computable fun p : SheetCode × NumC => zB p.1 p.2 :=
  (computable_closed Prog.zBP rfl).of_eq fun p => by simp [Prog.zBP, zB, Spec.decideAt]

/-- `eqB` is computable as a function of the tuple of its arguments. -/
theorem eqB_computable : Computable fun p : SheetCode × NumC × NumC => eqB p.1 p.2.1 p.2.2 :=
  (computable_closed Prog.eqBP rfl).of_eq fun p => by simp [Prog.eqBP, eqB, Spec.decideAt]

namespace Prog

variable {Γ : List Ty}

/-- The expression deciding whether a number of the sheet's field is zero. -/
def zBE (c : Expr Γ sheetT) (a : Expr Γ numT) : Expr Γ .bool :=
  fn (σ := .prod sheetT numT) (τ := .bool) _ zB_computable (.pair c a)
/-- The expression deciding whether two numbers of the sheet's field are equal. -/
def eqBE (c : Expr Γ sheetT) (a b : Expr Γ numT) : Expr Γ .bool :=
  fn (σ := .prod sheetT (.prod numT numT)) (τ := .bool) _ eqB_computable (.pair c (.pair a b))
/-- The expression for the odd table entry of a certificate at `(a, b)`. -/
def oddTabNE (c : Expr Γ sheetT) (w : Expr Γ certT) (a b : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT (.prod certT (.prod .nat .nat))) (τ := numT) _ oddTabN_computable
    (.pair c (.pair w (.pair a b)))
/-- The expression for the two-table entry of a certificate at `(a, b)`. -/
def twoTabNE (c : Expr Γ sheetT) (w : Expr Γ certT) (a b : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT (.prod certT (.prod .nat .nat))) (τ := numT) _ twoTabN_computable
    (.pair c (.pair w (.pair a b)))
/-- The expression for the moment of a certificate at a side, a slot and an index. -/
def momNE (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool) (s i : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT (.prod certT (.prod .bool (.prod .nat .nat)))) (τ := numT) _ momN_computable
    (.pair c (.pair w (.pair side (.pair s i))))

/-- The program `zBE` evaluates to `zB (c.eval env) (a.eval env)`. -/
@[simp] theorem eval_zBE (env : Env Γ) (c : Expr Γ sheetT) (a : Expr Γ numT) :
    (zBE c a).eval env = zB (c.eval env) (a.eval env) := by simp only [zBE, eval_fn, eval_pair]
/-- The program `eqBE` evaluates to `eqB (c.eval env) (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_eqBE (env : Env Γ) (c : Expr Γ sheetT) (a b : Expr Γ numT) :
    (eqBE c a b).eval env = eqB (c.eval env) (a.eval env) (b.eval env) := by
  simp only [eqBE, eval_fn, eval_pair]
/-- The program `oddTabNE` evaluates to `oddTabN (c.eval env) (w.eval env) (a.eval env) (b.eval
    env)`. -/
@[simp] theorem eval_oddTabNE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (a b : Expr Γ .nat) :
    (oddTabNE c w a b).eval env = oddTabN (c.eval env) (w.eval env) (a.eval env) (b.eval env) := by
  simp only [oddTabNE, eval_fn, eval_pair]
/-- The program `twoTabNE` evaluates to `twoTabN (c.eval env) (w.eval env) (a.eval env) (b.eval
    env)`. -/
@[simp] theorem eval_twoTabNE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (a b : Expr Γ .nat) :
    (twoTabNE c w a b).eval env = twoTabN (c.eval env) (w.eval env) (a.eval env) (b.eval env) := by
  simp only [twoTabNE, eval_fn, eval_pair]
/-- The program `momNE` evaluates to the described moment `momN` of the code and the certificate. -/
@[simp] theorem eval_momNE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool)
    (s i : Expr Γ .nat) :
    (momNE c w side s i).eval env = momN (c.eval env) (w.eval env) (side.eval env) (s.eval env) (i.eval env) := by
  simp only [momNE, eval_fn, eval_pair]

/-- `tabN`. -/
def tabNE (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool) (a b : Expr Γ .nat) : Expr Γ numT :=
  .cond side (oddTabNE c w b a) (oddTabNE c w a b)

/-- The program `tabNE` evaluates to `tabN` at the values of its arguments. -/
@[simp] theorem eval_tabNE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool)
    (a b : Expr Γ .nat) :
    (tabNE c w side a b).eval env = tabN (c.eval env) (w.eval env) (side.eval env) (a.eval env) (b.eval env) := by
  simp only [tabNE, eval_cond, eval_oddTabNE, tabN]; cases side.eval env <;> rfl

/-- `srelB`. -/
def srelBP : Expr [.prod sheetT (.prod certT (.prod .bool (.prod .nat (.prod .nat .nat))))] .bool :=
  decideAtE (varsE (fst v0)) (flatMap (range (mE (fst (snd v0))))
    (eqAtomsE (numMul (tabNE (fst v1) (fst (snd v1)) (fst (snd (snd v1))) (fst (snd (snd (snd v1)))) v0)
        (tabNE (fst v1) (fst (snd v1)) (fst (snd (snd v1))) (fst (snd (snd (snd (snd v1))))) v0))
      (tabNE (fst v1) (fst (snd v1)) (fst (snd (snd v1))) (snd (snd (snd (snd (snd v1))))) v0)))

end Prog

/-- `srelB` is computable as a function of the tuple of its arguments. -/
theorem srelB_computable : Computable fun p : SheetCode × PrimCert × Bool × ℕ × ℕ × ℕ =>
    srelB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 :=
  (computable_closed Prog.srelBP rfl).of_eq fun p => by
    simp [Prog.srelBP, srelB, Spec.decideAt]

namespace Prog

variable {Γ : List Ty}

/-- The expression for the slot relation of a certificate at a side. -/
def srelBE (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool) (a b d : Expr Γ .nat) : Expr Γ .bool :=
  fn (σ := .prod sheetT (.prod certT (.prod .bool (.prod .nat (.prod .nat .nat))))) (τ := .bool) _
    srelB_computable (.pair c (.pair w (.pair side (.pair a (.pair b d)))))

/-- The program `srelBE` evaluates to `srelB` at the values of its arguments. -/
@[simp] theorem eval_srelBE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool)
    (a b d : Expr Γ .nat) : (srelBE c w side a b d).eval env =
      srelB (c.eval env) (w.eval env) (side.eval env) (a.eval env) (b.eval env) (d.eval env) := by
  simp only [srelBE, eval_fn, eval_pair]

/-- `prodIdx`. -/
def prodIdxP : Expr [.prod sheetT (.prod certT (.prod .bool (.prod .nat .nat)))] .nat :=
  .listCase (filter (range (mE (fst (snd v0))))
      (srelBE (fst v1) (fst (snd v1)) (fst (snd (snd v1))) (fst (snd (snd (snd v1))))
        (snd (snd (snd (snd v1)))) v0))
    (mE (fst (snd v0))) v0

end Prog

/-- `prodIdx` is computable as a function of the tuple of its arguments. -/
theorem prodIdx_computable : Computable fun p : SheetCode × PrimCert × Bool × ℕ × ℕ =>
    prodIdx p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed Prog.prodIdxP rfl).of_eq fun p => by
    simp only [Prog.prodIdxP, eval_listCase, eval_filter, eval_range, eval_srelBE, Prog.eval_mE,
      eval_fst, eval_snd, eval_v0, eval_v1, prodIdx]
    rw [← List.head?_filter]
    cases List.filter _ _ <;> rfl

namespace Prog

/-- The input of the quadratic test. -/
abbrev quadInT : Ty := .prod sheetT (.prod certT (.prod .bool (.prod .nat .nat)))

variable {Γ : List Ty} (inp : Expr Γ quadInT)

/-- The expression for the product index of a certificate at a side. -/
def prodIdxE (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool) (a b : Expr Γ .nat) : Expr Γ .nat :=
  fn (σ := .prod sheetT (.prod certT (.prod .bool (.prod .nat .nat)))) (τ := .nat) _ prodIdx_computable
    (.pair c (.pair w (.pair side (.pair a b))))

/-- The program `prodIdxE` evaluates to `prodIdx` at the values of its arguments. -/
@[simp] theorem eval_prodIdxE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool)
    (a b : Expr Γ .nat) : (prodIdxE c w side a b).eval env =
      prodIdx (c.eval env) (w.eval env) (side.eval env) (a.eval env) (b.eval env) := by
  simp only [prodIdxE, eval_fn, eval_pair]

/-- The expression for the quadratic factor at `a`. -/
def qF (a : Expr Γ .nat) : Expr Γ numT :=
  npowE (momNE (fst inp) (fst (snd inp)) (fst (snd (snd inp))) (fst (snd (snd (snd inp))))
    (spE (fst (snd inp)) (fst (snd (snd inp))) a (snd (snd (snd (snd inp))))))
    (natPow (.const 2) (tE (fst (snd inp))))
/-- The quadratic factor at `a` is nonzero. -/
def qNZ (a : Expr Γ .nat) : Expr Γ .bool := not (zBE (fst inp) (qF inp a))
/-- The product index used by the quadratic part. -/
def qPR (a b : Expr Γ .nat) : Expr Γ .nat := prodIdxE (fst inp) (fst (snd inp)) (fst (snd (snd inp))) a b
/-- The slot relation used by the quadratic part. -/
def qSR (a b d : Expr Γ .nat) : Expr Γ .bool := srelBE (fst inp) (fst (snd inp)) (fst (snd (snd inp))) a b d
/-- The number `m` of the certificate of the quadratic part. -/
def qM : Expr Γ .nat := mE (fst (snd inp))

/-- `quadB`. -/
def quadBP : Expr [quadInT] .bool :=
  or (all (range (qM v0)) (zBE (fst v1) (qF v1 v0)))
    (and (and
      (all (range (qM v0)) (all (range (qM v1)) (all (range (qM v2)) (all (range (qM v3))
        (or (not (and (and (and (qNZ v4 v3) (qNZ v4 v2)) (qNZ v4 v1)) (qSR v4 v0 v2 (qPR v4 v3 v1))))
          (qNZ v4 v0))))))
      (all (range (qM v0)) (all (range (qM v1))
        (or (not (and (qNZ v2 v1) (qNZ v2 v0)))
          (eqBE (fst v2) (numMul (qF v2 v1) (numConj (qF v2 v1))) (numMul (qF v2 v0) (numConj (qF v2 v0))))))))
      (all (range (qM v0)) (all (range (qM v1)) (all (range (qM v2)) (all (range (qM v3))
        (or (not (and (and (and (and (and (qNZ v4 v3) (qNZ v4 v2)) (qNZ v4 (qPR v4 v3 v1)))
              (qNZ v4 (qPR v4 v3 v0))) (qNZ v4 (qPR v4 v2 v1))) (qNZ v4 (qPR v4 v2 v0))))
          (eqBE (fst v4)
            (numMul (numMul (numMul (qF v4 (qPR v4 (qPR v4 v3 v1) v0)) (qF v4 v3)) (qF v4 (qPR v4 v2 v1)))
              (qF v4 (qPR v4 v2 v0)))
            (numMul (numMul (numMul (qF v4 (qPR v4 (qPR v4 v2 v1) v0)) (qF v4 v2)) (qF v4 (qPR v4 v3 v1)))
              (qF v4 (qPR v4 v3 v0))))))))))

end Prog

/-- `quadB` is computable as a function of the tuple of its arguments. -/
theorem quadB_computable : Computable fun p : SheetCode × PrimCert × Bool × ℕ × ℕ =>
    quadB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed Prog.quadBP rfl).of_eq fun p => by
    simp [Prog.quadBP, quadB, Prog.qF, Prog.qNZ, Prog.qPR, Prog.qSR, Prog.qM, markN, allLt]

/-- The moment tests at one shore and one degree. -/
def momPart (c : SheetCode) (w : PrimCert) (side : Bool) (s : ℕ) : Bool :=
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
    allLt w.n (fun u => quadB c w side s u)

namespace Prog

/-- The sixth variable of a context. -/
abbrev v5 {Γ : List Ty} {a b c d e τ : Ty} : Expr (a :: b :: c :: d :: e :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there .here)))))

/-- The sixth variable of an environment evaluates to the sixth stored value. -/
@[simp] theorem eval_v5 {Γ : List Ty} {a b c d e τ : Ty} (env : Env (a :: b :: c :: d :: e :: τ :: Γ)) :
    (v5 : Expr (a :: b :: c :: d :: e :: τ :: Γ) τ).eval env = env.2.2.2.2.2.1 := rfl

/-- The input of the moment tests. -/
abbrev momPInT : Ty := .prod sheetT (.prod certT (.prod .bool .nat))

variable {Γ : List Ty} (inp : Expr Γ momPInT)

/-- The moment at index `i` used by the moment part. -/
def mM (i : Expr Γ .nat) : Expr Γ numT :=
  momNE (fst inp) (fst (snd inp)) (fst (snd (snd inp))) (snd (snd (snd inp))) i
/-- The moment at the shifted slot used by the moment part. -/
def mMS (a u : Expr Γ .nat) : Expr Γ numT := mM inp (spE (fst (snd inp)) (fst (snd (snd inp))) a u)
/-- The zero test used by the moment part. -/
def mZ (x : Expr Γ numT) : Expr Γ .bool := zBE (fst inp) x
/-- The equality test used by the moment part. -/
def mEq (x y : Expr Γ numT) : Expr Γ .bool := eqBE (fst inp) x y
/-- The certificate of the moment-part input. -/
def mW : Expr Γ certT := fst (snd inp)

/-- The closed expression checking the moment part of a certificate. -/
def momPartP : Expr [momPInT] .bool :=
  and (and (and (and
    (all (range (qE (mW v0))) (all (range (qE (mW v1)))
      (or (or (mZ v2 (mM v2 v1)) (mZ v2 (mM v2 v0)))
        (mEq v2 (npowE (mM v2 v1) (natMul (oddE (mW v2)) (natPow (.const 2) (tE (mW v2)))))
          (npowE (mM v2 v0) (natMul (oddE (mW v2)) (natPow (.const 2) (tE (mW v2)))))))))
    (all (range (mE (mW v0))) (all (range (nE (mW v1)))
      (prim₂ (α := .bool) (β := .bool) (τ := .bool) (· == ·) Primrec.beq
        (not (mZ v2 (mMS v2 v1 v0)))
        (and (any (range (nE (mW v2))) (not (mZ v3 (mMS v3 v2 v0))))
          (any (range (mE (mW v2))) (not (mZ v3 (mMS v3 v0 v1)))))))))
    (all (range (nE (mW v0))) (all (range (mE (mW v1))) (all (range (mE (mW v2)))
      (or (or (mZ v3 (mMS v3 v1 v2)) (mZ v3 (mMS v3 v0 v2)))
        (mEq v3 (npowE (mMS v3 v1 v2) (oddE (mW v3))) (npowE (mMS v3 v0 v2) (oddE (mW v3)))))))))
    (all (range (mE (mW v0))) (all (range (nE (mW v1))) (all (range (nE (mW v2)))
      (or (or (mZ v3 (mMS v3 v2 v1)) (mZ v3 (mMS v3 v2 v0)))
        (mEq v3 (npowE (mMS v3 v2 v1) (natPow (.const 2) (tE (mW v3))))
          (npowE (mMS v3 v2 v0) (natPow (.const 2) (tE (mW v3))))))))))
    (all (range (nE (mW v0)))
      (fn (σ := quadInT) (τ := .bool) _ quadB_computable
        (.pair (fst v1) (.pair (fst (snd v1)) (.pair (fst (snd (snd v1))) (.pair (snd (snd (snd v1))) v0))))))

end Prog

/-- `momPart` is computable as a function of the tuple of its arguments. -/
theorem momPart_computable : Computable fun p : SheetCode × PrimCert × Bool × ℕ =>
    momPart p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed Prog.momPartP rfl).of_eq fun p => by
    simp [Prog.momPartP, momPart, Prog.mM, Prog.mMS, Prog.mZ, Prog.mEq, Prog.mW, allLt, anyLt, bigP]

namespace Prog

/-- The closed expression with value `c` when `a = b` and `0` otherwise, on the input `(a, (b,
    c))`. -/
def indZP : Expr [.prod .nat (.prod .nat .nat)] .int :=
  .cond (natEq (fst v0) (fst (snd v0))) (intOfNat (snd (snd v0))) (.const 0)

end Prog

/-- The integer indicator sending `(a, b, c)` to `c` when `a = b` and to `0` otherwise is
    computable. -/
theorem indZ_computable : Computable fun p : ℕ × ℕ × ℕ => if p.1 = p.2.1 then (p.2.2 : ℤ) else 0 :=
  (computable_closed Prog.indZP rfl).of_eq fun p => by
    rcases p with ⟨u, v, n⟩
    by_cases h : u = v <;> simp [Prog.indZP, h]

/-- The numerical check of a certificate is the conjunction of its listed equality and zero tests. -/
theorem numB_eq (c : SheetCode) (w : PrimCert) : numB c w =
    (allLt c.rows (fun x => allLt c.cols (fun y =>
      eqB c (NumC.mul (NumC.mul (c.entry x y) (c.entry (w.leftRep.getD (w.leftClass.getD x 0) 0) 0))
          (c.entry 0 (w.rightRep.getD (w.rightClass.getD y 0) 0)))
        (NumC.mul (NumC.mul (c.entry x 0) (c.entry 0 y))
          (c.entry (w.leftRep.getD (w.leftClass.getD x 0) 0) (w.rightRep.getD (w.rightClass.getD y 0) 0))))) &&
    allLt c.rows (fun x => eqB c (NumC.npow (xiN c x) w.period) NumC.one) &&
    allLt c.cols (fun y => eqB c (NumC.npow (etaN c y) w.period) NumC.one) &&
    allLt w.q (fun i => allLt w.q (fun j => eqB c (NumC.npow (coreN c w i j) (bigP w)) NumC.one)) &&
    allLt w.q (fun i => allLt w.q (fun j => eqB c (coreN c w i j)
      (NumC.mul (oddTabN c w (w.rowSplit.getD i (0, 0)).1 (w.colSplit.getD j (0, 0)).1)
        (twoTabN c w (w.rowSplit.getD i (0, 0)).2 (w.colSplit.getD j (0, 0)).2)))) &&
    allLt w.n (fun u => allLt w.n (fun v =>
      eqB c (NumC.mul (twoTabN c w u v) (NumC.conj (twoTabN c w u v))) NumC.one &&
      eqB c (sumC ((List.range w.n).map fun x => NumC.mul (twoTabN c w u x) (NumC.conj (twoTabN c w v x))))
        (NumC.ofInt (if u = v then (w.n : ℤ) else 0)) &&
      eqB c (sumC ((List.range w.n).map fun x => NumC.mul (NumC.conj (twoTabN c w x u)) (twoTabN c w x v)))
        (NumC.ofInt (if u = v then (w.n : ℤ) else 0)))) &&
    allLt w.m (fun a => allLt w.m (fun a' => anyLt w.m (fun a'' => srelB c w false a a' a''))) &&
    allLt w.m (fun a => allLt w.m (fun a' => decide (a = a') ||
      !Spec.decideAt c.vars ((List.range w.m).flatMap fun b => eqAtoms (oddTabN c w a b) (oddTabN c w a' b)))) &&
    allLt w.m (fun b => allLt w.m (fun b' => decide (b = b') ||
      !Spec.decideAt c.vars ((List.range w.m).flatMap fun a => eqAtoms (oddTabN c w a b) (oddTabN c w a b')))) &&
    [false, true].all (fun side => allLt w.period (fun s => momPart c w side s))) := by
  simp only [numB, momPart]

namespace Prog

/-- The first group of numeric checks of a certificate. -/
def numPart0 : Expr [.prod sheetT certT] .bool :=
  all (range (rowsCE (fst v0))) (all (range (colsCE (fst v1)))
      (eqBE (fst v2)
        (numMul (numMul (entE (fst v2) v1 v0)
            (entE (fst v2) (getD (lrepE (snd v2)) (getD (lclE (snd v2)) v1 0) 0) (.const 0)))
          (entE (fst v2) (.const 0) (getD (rrepE (snd v2)) (getD (rclE (snd v2)) v0 0) 0)))
        (numMul (numMul (entE (fst v2) v1 (.const 0)) (entE (fst v2) (.const 0) v0))
          (entE (fst v2) (getD (lrepE (snd v2)) (getD (lclE (snd v2)) v1 0) 0)
            (getD (rrepE (snd v2)) (getD (rclE (snd v2)) v0 0) 0)))))

/-- The numeric check on the rows of a sheet. -/
def numPart1 : Expr [.prod sheetT certT] .bool :=
  all (range (rowsCE (fst v0))) (eqBE (fst v1) (npowE (xiNE (fst v1) v0) (perE (snd v1))) (.const NumC.one))

/-- The numeric check on the columns of a sheet. -/
def numPart2 : Expr [.prod sheetT certT] .bool :=
  all (range (colsCE (fst v0))) (eqBE (fst v1) (npowE (etaNE (fst v1) v0) (perE (snd v1))) (.const NumC.one))

/-- A numeric check over pairs of indices below `q`. -/
def numPart3 : Expr [.prod sheetT certT] .bool :=
  all (range (qE (snd v0))) (all (range (qE (snd v1)))
      (eqBE (fst v2) (npowE (coreNE (fst v2) (snd v2) v1 v0)
        (natMul (oddE (snd v2)) (natPow (.const 2) (tE (snd v2))))) (.const NumC.one)))

/-- A numeric check over pairs of indices below `q`. -/
def numPart4 : Expr [.prod sheetT certT] .bool :=
  all (range (qE (snd v0))) (all (range (qE (snd v1)))
      (eqBE (fst v2) (coreNE (fst v2) (snd v2) v1 v0)
        (numMul (oddTabNE (fst v2) (snd v2) (fst (getD (rsE (snd v2)) v1 (0, 0))) (fst (getD (csE (snd v2)) v0 (0, 0))))
          (twoTabNE (fst v2) (snd v2) (snd (getD (rsE (snd v2)) v1 (0, 0))) (snd (getD (csE (snd v2)) v0 (0, 0)))))))

/-- A numeric check over pairs of indices below `n`. -/
def numPart5 : Expr [.prod sheetT certT] .bool :=
  all (range (nE (snd v0))) (all (range (nE (snd v1)))
      (and (and
        (eqBE (fst v2) (numMul (twoTabNE (fst v2) (snd v2) v1 v0) (numConj (twoTabNE (fst v2) (snd v2) v1 v0)))
          (.const NumC.one))
        (eqBE (fst v2) (sumNE (range (nE (snd v2)))
            (numMul (twoTabNE (fst v3) (snd v3) v2 v0) (numConj (twoTabNE (fst v3) (snd v3) v1 v0))))
          (ofIntE (fn (σ := .prod .nat (.prod .nat .nat)) (τ := .int) _ indZ_computable
            (.pair v1 (.pair v0 (nE (snd v2))))))))
        (eqBE (fst v2) (sumNE (range (nE (snd v2)))
            (numMul (numConj (twoTabNE (fst v3) (snd v3) v0 v2)) (twoTabNE (fst v3) (snd v3) v0 v1)))
          (ofIntE (fn (σ := .prod .nat (.prod .nat .nat)) (τ := .int) _ indZ_computable
            (.pair v1 (.pair v0 (nE (snd v2)))))))))

/-- A numeric check over pairs of indices below `m`. -/
def numPart6 : Expr [.prod sheetT certT] .bool :=
  all (range (mE (snd v0))) (all (range (mE (snd v1)))
      (any (range (mE (snd v2))) (srelBE (fst v3) (snd v3) (.const false) v2 v1 v0)))

/-- A numeric check over pairs of indices below `m`. -/
def numPart7 : Expr [.prod sheetT certT] .bool :=
  all (range (mE (snd v0))) (all (range (mE (snd v1)))
      (or (natEq v1 v0) (not (decideAtE (varsE (fst v2)) (flatMap (range (mE (snd v2)))
        (eqAtomsE (oddTabNE (fst v3) (snd v3) v2 v0) (oddTabNE (fst v3) (snd v3) v1 v0)))))))

/-- A numeric check over pairs of indices below `m`. -/
def numPart8 : Expr [.prod sheetT certT] .bool :=
  all (range (mE (snd v0))) (all (range (mE (snd v1)))
      (or (natEq v1 v0) (not (decideAtE (varsE (fst v2)) (flatMap (range (mE (snd v2)))
        (eqAtomsE (oddTabNE (fst v3) (snd v3) v0 v2) (oddTabNE (fst v3) (snd v3) v0 v1)))))))

/-- A numeric check over both sides and the period. -/
def numPart9 : Expr [.prod sheetT certT] .bool :=
  all (.const [false, true]) (all (range (perE (snd v1)))
      (fn (σ := momPInT) (τ := .bool) _ momPart_computable
        (.pair (fst v2) (.pair (snd v2) (.pair v1 v0)))))

/-- The conjunction of all numeric checks of a certificate. -/
def numBP : Expr [.prod sheetT certT] .bool :=
  and (and (and (and (and (and (and (and (and (call numPart0 v0) (call numPart1 v0)) (call numPart2 v0))
    (call numPart3 v0)) (call numPart4 v0)) (call numPart5 v0)) (call numPart6 v0)) (call numPart7 v0))
    (call numPart8 v0)) (call numPart9 v0)

end Prog

/-- `numB` is computable as a function of the tuple of its arguments. -/
theorem numB_computable : Computable fun p : SheetCode × PrimCert => numB p.1 p.2 :=
  (computable_closed Prog.numBP rfl).of_eq fun p => by
    rw [numB_eq]
    simp [Prog.numBP, Prog.numPart0, Prog.numPart1, Prog.numPart2, Prog.numPart3, Prog.numPart4,
      Prog.numPart5, Prog.numPart6, Prog.numPart7, Prog.numPart8, Prog.numPart9, allLt, anyLt, bigP,
      rowsCE, colsCE, SheetCode.rows, SheetCode.cols, Spec.decideAt]
    rfl

namespace Prog

/-- Input: certificate, rows, columns. -/
abbrev shInT : Ty := .prod certT (.prod .nat .nat)

/-- Equality of pairs of numbers, as an expression. -/
def pairEq {Γ : List Ty} (a b : Expr Γ (.prod .nat .nat)) : Expr Γ .bool :=
  prim₂ (α := .prod .nat .nat) (β := .prod .nat .nat) (τ := .bool) (fun x y => decide (x = y))
    Primrec.eq.decide a b

/-- The program `pairEq` decides equality of two pairs of naturals. -/
@[simp] theorem eval_pairEq {Γ : List Ty} (env : Env Γ) (a b : Expr Γ (.prod .nat .nat)) :
    (pairEq a b).eval env = decide (a.eval env = b.eval env) := rfl

/-- The positivity checks of the shape part. -/
def shPart0 : Expr [shInT] .bool :=
  and (and (natLt (.const 0) (qE (fst v0))) (natLt (.const 0) (fst (snd v0)))) (natLt (.const 0) (snd (snd v0)))
/-- A group of bound checks of the shape part. -/
def shPart1 : Expr [shInT] .bool :=
  and (and (and (all (range (fst (snd v0))) (natLt (getD (lclE (fst v1)) v0 0) (qE (fst v1))))
    (all (range (snd (snd v0))) (natLt (getD (rclE (fst v1)) v0 0) (qE (fst v1)))))
    (all (range (qE (fst v0))) (natLt (getD (lrepE (fst v1)) v0 0) (fst (snd v1)))))
    (all (range (qE (fst v0))) (natLt (getD (rrepE (fst v1)) v0 0) (snd (snd v1))))
/-- A group of class checks of the shape part. -/
def shPart2 : Expr [shInT] .bool :=
  and (all (range (qE (fst v0))) (natEq (getD (lclE (fst v1)) (getD (lrepE (fst v1)) v0 0) 0) v0))
    (all (range (qE (fst v0))) (natEq (getD (rclE (fst v1)) (getD (rrepE (fst v1)) v0 0) 0) v0))
/-- A group of class checks of the shape part. -/
def shPart3 : Expr [shInT] .bool :=
  and (and (and (natEq (getD (lclE (fst v0)) (.const 0) 0) (.const 0))
    (natEq (getD (rclE (fst v0)) (.const 0) 0) (.const 0)))
    (natEq (getD (lrepE (fst v0)) (.const 0) 0) (.const 0)))
    (natEq (getD (rrepE (fst v0)) (.const 0) 0) (.const 0))
/-- The length checks of the row and column pairs. -/
def shPart4 : Expr [shInT] .bool :=
  and (natEq (length (rsE (fst v0))) (qE (fst v0))) (natEq (length (csE (fst v0))) (qE (fst v0)))
/-- A group of row-pair checks of the shape part. -/
def shPart5 : Expr [shInT] .bool :=
  and (all (range (qE (fst v0))) (and (natLt (fst (getD (rsE (fst v1)) v0 (0, 0))) (mE (fst v1)))
      (natLt (snd (getD (rsE (fst v1)) v0 (0, 0))) (nE (fst v1)))))
    (all (range (qE (fst v0))) (and (natLt (fst (getD (csE (fst v1)) v0 (0, 0))) (mE (fst v1)))
      (natLt (snd (getD (csE (fst v1)) v0 (0, 0))) (nE (fst v1)))))
/-- A group of pair checks of the shape part. -/
def shPart6 : Expr [shInT] .bool :=
  and (all (range (qE (fst v0))) (all (range (qE (fst v1)))
      (or (not (pairEq (getD (rsE (fst v2)) v1 (0, 0)) (getD (rsE (fst v2)) v0 (0, 0)))) (natEq v1 v0))))
    (all (range (qE (fst v0))) (all (range (qE (fst v1)))
      (or (not (pairEq (getD (csE (fst v2)) v1 (0, 0)) (getD (csE (fst v2)) v0 (0, 0)))) (natEq v1 v0))))
/-- The size checks of the shape part. -/
def shPart7 : Expr [shInT] .bool :=
  and (and (and (and (and (natEq (qE (fst v0)) (natMul (mE (fst v0)) (nE (fst v0))))
    (natEq (natMod (mE (fst v0)) (.const 2)) (.const 1)))
    (natEq (natMod (oddE (fst v0)) (.const 2)) (.const 1)))
    (natLt (.const 1) (oddE (fst v0))))
    (natLt (.const 0) (perE (fst v0))))
    (natEq (natMod (natMul (oddE (fst v0)) (natPow (.const 2) (tE (fst v0)))) (perE (fst v0))) (.const 0))

/-- The conjunction of all shape checks of a certificate. -/
def shapeBP : Expr [shInT] .bool :=
  and (and (and (and (and (and (and (call shPart0 v0) (call shPart1 v0)) (call shPart2 v0)) (call shPart3 v0))
    (call shPart4 v0)) (call shPart5 v0)) (call shPart6 v0)) (call shPart7 v0)

end Prog

/-- The shape check of a certificate is the conjunction of its listed range and consistency tests. -/
theorem shapeB_eq (w : PrimCert) (l r : ℕ) : shapeB w l r =
    ((decide (0 < w.q) && decide (0 < l) && decide (0 < r)) &&
    (allLt l (fun x => decide (w.leftClass.getD x 0 < w.q)) &&
    allLt r (fun y => decide (w.rightClass.getD y 0 < w.q)) &&
    allLt w.q (fun i => decide (w.leftRep.getD i 0 < l)) &&
    allLt w.q (fun j => decide (w.rightRep.getD j 0 < r))) &&
    (allLt w.q (fun i => decide (w.leftClass.getD (w.leftRep.getD i 0) 0 = i)) &&
    allLt w.q (fun j => decide (w.rightClass.getD (w.rightRep.getD j 0) 0 = j))) &&
    (decide (w.leftClass.getD 0 0 = 0) && decide (w.rightClass.getD 0 0 = 0) &&
    decide (w.leftRep.getD 0 0 = 0) && decide (w.rightRep.getD 0 0 = 0)) &&
    (decide (w.rowSplit.length = w.q) && decide (w.colSplit.length = w.q)) &&
    (allLt w.q (fun i => decide ((w.rowSplit.getD i (0, 0)).1 < w.m) &&
      decide ((w.rowSplit.getD i (0, 0)).2 < w.n)) &&
    allLt w.q (fun j => decide ((w.colSplit.getD j (0, 0)).1 < w.m) &&
      decide ((w.colSplit.getD j (0, 0)).2 < w.n))) &&
    (allLt w.q (fun i => allLt w.q (fun i' =>
      !decide (w.rowSplit.getD i (0, 0) = w.rowSplit.getD i' (0, 0)) || decide (i = i'))) &&
    allLt w.q (fun j => allLt w.q (fun j' =>
      !decide (w.colSplit.getD j (0, 0) = w.colSplit.getD j' (0, 0)) || decide (j = j')))) &&
    (decide (w.q = w.m * w.n) && decide (w.m % 2 = 1) && decide (w.oddPeriod % 2 = 1) &&
    decide (1 < w.oddPeriod) && decide (0 < w.period) &&
    decide (w.oddPeriod * 2 ^ w.t % w.period = 0))) := by
  simp only [shapeB, Bool.and_assoc, Nat.dvd_iff_mod_eq_zero]

/-- `shapeB` is computable as a function of the tuple of its arguments. -/
theorem shapeB_computable : Computable fun p : PrimCert × ℕ × ℕ => shapeB p.1 p.2.1 p.2.2 :=
  (computable_closed Prog.shapeBP rfl).of_eq fun p => by
    rw [shapeB_eq]
    simp [Prog.shapeBP, Prog.shPart0, Prog.shPart1, Prog.shPart2, Prog.shPart3, Prog.shPart4,
      Prog.shPart5, Prog.shPart6, Prog.shPart7, allLt, Bool.and_assoc]
    rfl

namespace Prog

/-- `twoPowB`. -/
def twoPowP : Expr [certT] .bool :=
  and (and (natLt (.const 0) (tE v0))
      (natEq (natMod (cpnE v0) (natPow (.const 2) (tE v0))) (.const 0)))
    (natEq (natMod (perE v0) (natPow (.const 2) (tE v0))) (.const 0))

end Prog

/-- The function `twoPowB` is computable. -/
theorem twoPowB_computable : Computable twoPowB :=
  (computable_closed Prog.twoPowP rfl).of_eq fun w => by
    simp [Prog.twoPowP, twoPowB, Nat.dvd_iff_mod_eq_zero, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rfl

/-- **The check of Lemma 45.1 is computable.** -/
theorem primaryCert_computable : Computable fun p : SheetCode × PrimCert => primaryCert p.1 p.2 := by
  have h1 : Computable fun p : SheetCode × PrimCert => !p.1.ordinary :=
    (Primrec.not.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hr : Primrec fun p : SheetCode × PrimCert => p.1.rows :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hc : Primrec fun p : SheetCode × PrimCert => p.1.cols :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hf : Computable fun p : SheetCode × PrimCert => ((p.2, p.1.rows, p.1.cols) : PrimCert × ℕ × ℕ) :=
    Computable.pair Computable.snd (Computable.pair hr.to_comp hc.to_comp)
  have h2 := shapeB_computable.comp hf
  have h3 : Computable fun p : SheetCode × PrimCert => numB p.1 p.2 := numB_computable
  have h4 : Computable fun p : SheetCode × PrimCert => twoPowB p.2 := twoPowB_computable.comp Computable.snd
  have h12 := Primrec.and.to_comp.comp h1 h2
  have h123 := Primrec.and.to_comp.comp h12 h3
  exact Primrec.and.to_comp.comp h123 h4

end SymPlGH.Decision.Branch
