module

public import SymPlGH.Decision.Branch.PrimMatch
public import SymPlGH.Decision.Branch.PrimProg
public import SymPlGH.Decision.Run.M1Prog

/-!
# The full check of a certificate of Lemma 45.1 is computable

The tests of `PrimMatch` are programs of the embedded language: the sentence pinning
`ζ` (`zetaEqB_computable`), the tests of the moments (`colB_computable`,
`shoreB_computable`) and of the two-power table, and the full check
(`primaryCertFull_computable`, `primaryCertFullSearch_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog SymPlGH.Decision.Run.Spec
open SymPlGH.Decision.Run.M1.Prog

namespace Prog

variable {Γ : List Ty}

/-- `zetaAtoms`. -/
def zetaAtomsP : Expr [.nat] (.list atomT) :=
  .cond (natLt v0 (.const 2)) nil
    (append (append (zeroAtomsE (cpAdd (cpMul (cpVar (.const 0)) (cpVar (.const 0))) (cpInt (.const 1))))
        (cons (.pair (mpVarE (.const 1)) (.const posC)) nil))
      (flatMap (range (natSub v0 (.const 2)))
        (append (zeroAtomsE (cpSub (cpMul (cpVar (natAdd v0 (.const 1))) (cpVar (natAdd v0 (.const 1))))
            (cpVar v0)))
          (cons (.pair (mpVarE (natMul (.const 2) (natAdd v0 (.const 1)))) (.const posC)) nil))))

/-- `zetaN`. -/
def zetaNP : Expr [.nat] numT :=
  .cond (natEq v0 (.const 0)) (.const (NumC.ofInt 1))
    (.cond (natEq v0 (.const 1)) (.const (NumC.ofInt (-1)))
      (.pair (cpVar (natSub v0 (.const 2))) (.const (CP.int 1))))

end Prog

/-- The atoms of the sentence pinning `ζ` are computable from a certificate. -/
theorem zetaAtoms_computable : Computable zetaAtoms :=
  (computable_closed Prog.zetaAtomsP rfl).of_eq fun t => by
    by_cases ht : t < 2
    · simp [Prog.zetaAtomsP, zetaAtoms, ht]
    · simp [Prog.zetaAtomsP, zetaAtoms, ht]

/-- The number `ζ` of a certificate, as a described number, is computable. -/
theorem zetaN_computable : Computable zetaN :=
  (computable_closed Prog.zetaNP rfl).of_eq fun t => by
    rcases t with _ | _ | t <;> simp [Prog.zetaNP, zetaN, NumC.ofCP]

namespace Prog

/-- `zetaEqB`, input `(c, (t, (a, e)))`. -/
def zetaEqBP : Expr [.prod sheetT (.prod .nat (.prod numT .nat))] .bool :=
  decideE (describeE (varsE (fst v0)) (fn (σ := .prod .nat (.list tokenT)) _ exTokens_computable
    (.pair (natMul (.const 2) (natSub (fst (snd v0)) (.const 1)))
      (conjCodeE (append (fn _ zetaAtoms_computable (fst (snd v0)))
        (eqAtomsE (numShiftE (natMul (.const 2) (natSub (fst (snd v0)) (.const 1))) (fst (snd (snd v0))))
          (npowE (fn _ zetaN_computable (fst (snd v0))) (snd (snd (snd v0))))))))))

end Prog

/-- `zetaB` is computable as a function of the tuple of its arguments. -/
theorem zetaEqB_computable : Computable fun p : SheetCode × ℕ × NumC × ℕ =>
    zetaB p.1.vars p.2.1 [(p.2.2.1, p.2.2.2)] :=
  (computable_closed Prog.zetaEqBP rfl).of_eq fun p => by
    simp [Prog.zetaEqBP, zetaB, zetaVars, SheetCode.vars]

namespace Prog

variable {Γ : List Ty}

/-- `zetaEqB`. -/
def zetaEqBE (c : Expr Γ sheetT) (w : Expr Γ certT) (a : Expr Γ numT) (e : Expr Γ .nat) : Expr Γ .bool :=
  fn (σ := .prod sheetT (.prod .nat (.prod numT .nat))) (τ := .bool) _ zetaEqB_computable
    (.pair c (.pair (tE w) (.pair a e)))

/-- The program `zetaEqBE` evaluates to `zetaEqB (c.eval env) (w.eval env) (a.eval env) (e.eval
    env)`. -/
@[simp] theorem eval_zetaEqBE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (a : Expr Γ numT)
    (e : Expr Γ .nat) :
    (zetaEqBE c w a e).eval env = zetaEqB (c.eval env) (w.eval env) (a.eval env) (e.eval env) := by
  simp only [zetaEqBE, eval_fn, eval_pair]; rfl

/-- The two-power table of a certificate. -/
def cExpE (w : Expr Γ certT) : Expr Γ (.list (.list .nat)) := fst (snd (snd (snd (snd (snd (snd w))))))
/-- The two-power parts of the moments of a certificate. -/
def momentsE (w : Expr Γ certT) : Expr Γ (.list (.list (.option (.list (.option .nat))))) :=
  fst (snd (snd (snd (snd (snd (snd (snd w)))))))
/-- The classes of `b_j` of a certificate. -/
def bLocE (w : Expr Γ certT) : Expr Γ (.list (.list (.option .nat))) :=
  snd (snd (snd (snd (snd (snd (snd (snd w)))))))

/-- `shoreK`. -/
def shoreKE (side : Expr Γ .bool) : Expr Γ .nat := .cond side (.const 1) (.const 0)

/-- The program `shoreKE` evaluates to `shoreK (side.eval env)`. -/
@[simp] theorem eval_shoreKE (env : Env Γ) (side : Expr Γ .bool) :
    (shoreKE side).eval env = shoreK (side.eval env) := by
  cases h : side.eval env <;> simp [shoreKE, shoreK, h]

/-- The input of the column test: `(c, (w, (side, (j, (i₀, (f, x))))))`. -/
abbrev colInT : Ty :=
  .prod sheetT (.prod certT (.prod .bool (.prod .nat (.prod .nat (.prod (.list (.option .nat)) .nat)))))

variable (inp : Expr Γ colInT)

/-- The sheet component of the match-check input. -/
def colC : Expr Γ sheetT := fst inp
/-- The certificate component of the match-check input. -/
def colW : Expr Γ certT := fst (snd inp)
/-- The side component of the match-check input. -/
def colS : Expr Γ .bool := fst (snd (snd inp))
/-- The `j` component of the match-check input. -/
def colJ : Expr Γ .nat := fst (snd (snd (snd inp)))
/-- The `i` component of the match-check input. -/
def colI : Expr Γ .nat := fst (snd (snd (snd (snd inp))))
/-- The pattern component of the match-check input. -/
def colF : Expr Γ (.list (.option .nat)) := fst (snd (snd (snd (snd (snd inp)))))
/-- The last number component of the match-check input. -/
def colX : Expr Γ .nat := snd (snd (snd (snd (snd (snd inp)))))
/-- The moment at the class of `(a, x)`. -/
def colMS (a : Expr Γ .nat) : Expr Γ numT :=
  momNE (colC inp) (colW inp) (colS inp) (colJ inp) (spE (colW inp) (colS inp) a (colX inp))
/-- `ratioN` at the class of `(a, x)`. -/
def colR (a : Expr Γ .nat) : Expr Γ numT :=
  npowE (numMul (colMS inp a) (numInv (momNE (colC inp) (colW inp) (colS inp) (colJ inp) (colI inp)))) (e2NE (colW inp))

/-- `colB`. -/
def colBP : Expr [colInT] .bool :=
  .optCase (getD (colF v0) (colX v0) none)
    (all (range (mE (colW v0))) (zBE (colC v1) (colMS v1 v0)))
    (and (any (range (mE (colW v1))) (not (zBE (colC v2) (colMS v2 v0))))
      (all (range (mE (colW v1))) (or (zBE (colC v2) (colMS v2 v0)) (zetaEqBE (colC v2) (colW v2) (colR v2 v0) v1))))

end Prog

/-- `colB` is computable as a function of the tuple of its arguments. -/
theorem colB_computable : Computable fun p : SheetCode × PrimCert × Bool × ℕ × ℕ × List (Option ℕ) × ℕ =>
    colB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 :=
  (computable_closed Prog.colBP rfl).of_eq fun p => by
    rcases p with ⟨c, w, side, j, i₀, f, x⟩
    rcases hf : f.getD x none with _ | e
    · simp [Prog.colBP, colB, hf, Prog.colC, Prog.colW, Prog.colS, Prog.colJ, Prog.colF, Prog.colX, Prog.colMS, allLt,
        -List.getD_eq_getElem?_getD]
    · simp [-List.getD_eq_getElem?_getD, Prog.colBP, colB, hf, Prog.colC, Prog.colW, Prog.colS, Prog.colJ, Prog.colI, Prog.colF, Prog.colX, Prog.colMS,
        Prog.colR, allLt, anyLt, ratioN]

namespace Prog

variable {Γ : List Ty}

/-- `colB`. -/
def colBE (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool) (j i₀ : Expr Γ .nat)
    (f : Expr Γ (.list (.option .nat))) (x : Expr Γ .nat) : Expr Γ .bool :=
  fn (σ := colInT) (τ := .bool) _ colB_computable (.pair c (.pair w (.pair side (.pair j (.pair i₀ (.pair f x))))))

/-- The program `colBE` evaluates to `colB` at the values of its arguments. -/
@[simp] theorem eval_colBE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool)
    (j i₀ : Expr Γ .nat) (f : Expr Γ (.list (.option .nat))) (x : Expr Γ .nat) :
    (colBE c w side j i₀ f x).eval env =
      colB (c.eval env) (w.eval env) (side.eval env) (j.eval env) (i₀.eval env) (f.eval env) (x.eval env) := by
  simp only [colBE, eval_fn, eval_pair]

/-- `shoreB`, input `(c, (w, (side, j)))`. -/
def shoreBP : Expr [momPInT] .bool :=
  .optCase (getD (getD (momentsE (mW v0)) (shoreKE (fst (snd (snd v0)))) []) (snd (snd (snd v0))) none)
    (all (range (qE (mW v0))) (zBE (fst v1) (mM v1 v0)))
    (.optCase (getD (getD (bLocE (mW v1)) (shoreKE (fst (snd (snd v1)))) []) (snd (snd (snd v1))) none)
      (.const false)
      (and (and (natLt v0 (qE (mW v2))) (not (zBE (fst v2) (mM v2 v0))))
        (all (range (nE (mW v2)))
          (colBE (fst v3) (mW v3) (fst (snd (snd v3))) (snd (snd (snd v3))) v1 v2 v0))))

end Prog

/-- `shoreB` is computable as a function of the tuple of its arguments. -/
theorem shoreB_computable : Computable fun p : SheetCode × PrimCert × Bool × ℕ =>
    shoreB p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed Prog.shoreBP rfl).of_eq fun p => by
    rcases p with ⟨c, w, side, j⟩
    rcases hm : momEntry w side j with _ | f
    · simp only [momEntry, PrimCert.moments] at hm
      simp [-List.getD_eq_getElem?_getD, Prog.shoreBP, shoreB, momEntry, hm, Prog.mM, Prog.mW,
        Prog.momentsE, Prog.bLocE, PrimCert.moments, allLt]
    · rcases hb : bLocEntry w side j with _ | i₀
      · simp only [momEntry, PrimCert.moments] at hm
        simp only [bLocEntry, PrimCert.bLoc] at hb
        simp [-List.getD_eq_getElem?_getD, Prog.shoreBP, shoreB, momEntry, bLocEntry, hm, hb, Prog.mW,
          Prog.momentsE, Prog.bLocE, PrimCert.moments, PrimCert.bLoc]
      · simp only [momEntry, PrimCert.moments] at hm
        simp only [bLocEntry, PrimCert.bLoc] at hb
        simp [-List.getD_eq_getElem?_getD, Prog.shoreBP, shoreB, momEntry, bLocEntry, hm, hb, Prog.mM,
          Prog.mW, Prog.momentsE, Prog.bLocE, PrimCert.moments, PrimCert.bLoc, allLt]
        rfl

namespace Prog

variable {Γ : List Ty}

/-- The expression for the shore test of a certificate at a side and an index. -/
def shoreBE (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool) (j : Expr Γ .nat) : Expr Γ .bool :=
  fn (σ := momPInT) (τ := .bool) _ shoreB_computable (.pair c (.pair w (.pair side j)))

/-- The program `shoreBE` evaluates to `shoreB (c.eval env) (w.eval env) (side.eval env) (j.eval
    env)`. -/
@[simp] theorem eval_shoreBE (env : Env Γ) (c : Expr Γ sheetT) (w : Expr Γ certT) (side : Expr Γ .bool)
    (j : Expr Γ .nat) :
    (shoreBE c w side j).eval env = shoreB (c.eval env) (w.eval env) (side.eval env) (j.eval env) := by
  simp only [shoreBE, eval_fn, eval_pair]

/-- `certMatchB`, input `(c, w)`. -/
def certMatchBP : Expr [.prod sheetT certT] .bool :=
  and (all (range (nE (snd v0))) (all (range (nE (snd v1)))
      (zetaEqBE (fst v2) (snd v2) (twoTabNE (fst v2) (snd v2) v1 v0) (getD (getD (cExpE (snd v2)) v1 []) v0 0))))
    (all (range (perE (snd v0)))
      (and (shoreBE (fst v1) (snd v1) (.const false) v0) (shoreBE (fst v1) (snd v1) (.const true) v0)))

end Prog

/-- `certMatchB` is computable as a function of the tuple of its arguments. -/
theorem certMatchB_computable : Computable fun p : SheetCode × PrimCert => certMatchB p.1 p.2 :=
  (computable_closed Prog.certMatchBP rfl).of_eq fun p => by
    simp [Prog.certMatchBP, certMatchB, cExpB, Prog.cExpE, PrimCert.cExp, allLt]

/-- **The full check of Lemma 45.1 is computable.** -/
theorem primaryCertFull_computable : Computable fun p : SheetCode × PrimCert => primaryCertFull p.1 p.2 :=
  (Primrec.and.to_comp.comp primaryCert_computable certMatchB_computable).of_eq fun _ => rfl

end SymPlGH.Decision.Branch
