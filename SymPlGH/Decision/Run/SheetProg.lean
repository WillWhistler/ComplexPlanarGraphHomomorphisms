module

public import SymPlGH.Decision.Run.SheetRun
public import SymPlGH.Decision.Run.M1Prog

/-!
# The atoms of a shape as programs

The atoms of the equations of a shape on a code
(`Sheet.atoms`) and the sentence `Sheet.sentB` are programs of the embedded
language, hence computable.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog
  SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog SymPlGH.Decision.Run.M1.Prog
open NumC (one npow ofInt)

namespace Prog

variable {Γ : List Ty}

/-- Shapes. -/
abbrev shapeT : Ty := .prod .nat (.prod .nat (.prod .nat (.prod .nat (.prod .nat .nat))))
/-- A code, an order bound and a shape. -/
abbrev ctxT : Ty := .prod sheetT (.prod .nat shapeT)

example : shapeT.denote = Shape := rfl

/-- The expression for the number `m` of a shape. -/
def gmE (g : Expr Γ shapeT) : Expr Γ .nat := fst g
/-- The expression for the number `e` of a shape. -/
def geE (g : Expr Γ shapeT) : Expr Γ .nat := fst (snd g)
/-- The expression for the number `n₁` of a shape. -/
def gn1E (g : Expr Γ shapeT) : Expr Γ .nat := fst (snd (snd g))
/-- The expression for the number `n₂` of a shape. -/
def gn2E (g : Expr Γ shapeT) : Expr Γ .nat := fst (snd (snd (snd g)))
/-- The expression for the number `n₃` of a shape. -/
def gn3E (g : Expr Γ shapeT) : Expr Γ .nat := fst (snd (snd (snd (snd g))))
/-- The expression for the number `n₄` of a shape. -/
def gn4E (g : Expr Γ shapeT) : Expr Γ .nat := snd (snd (snd (snd (snd g))))

/-- The program `gmE` evaluates to `Shape.m (g.eval env)`. -/
@[simp] theorem eval_gmE (env : Env Γ) (g : Expr Γ shapeT) : (gmE g).eval env = Shape.m (g.eval env) := rfl
/-- The program `geE` evaluates to `Shape.e (g.eval env)`. -/
@[simp] theorem eval_geE (env : Env Γ) (g : Expr Γ shapeT) : (geE g).eval env = Shape.e (g.eval env) := rfl
/-- The program `gn1E` evaluates to `Shape.n1 (g.eval env)`. -/
@[simp] theorem eval_gn1E (env : Env Γ) (g : Expr Γ shapeT) :
    (gn1E g).eval env = Shape.n1 (g.eval env) := rfl
/-- The program `gn2E` evaluates to `Shape.n2 (g.eval env)`. -/
@[simp] theorem eval_gn2E (env : Env Γ) (g : Expr Γ shapeT) :
    (gn2E g).eval env = Shape.n2 (g.eval env) := rfl
/-- The program `gn3E` evaluates to `Shape.n3 (g.eval env)`. -/
@[simp] theorem eval_gn3E (env : Env Γ) (g : Expr Γ shapeT) :
    (gn3E g).eval env = Shape.n3 (g.eval env) := rfl
/-- The program `gn4E` evaluates to `Shape.n4 (g.eval env)`. -/
@[simp] theorem eval_gn4E (env : Env Γ) (g : Expr Γ shapeT) :
    (gn4E g).eval env = Shape.n4 (g.eval env) := rfl

/-- `dig`. -/
def digE (k n x : Expr Γ .nat) : Expr Γ .nat := natMod (natDiv n (natPow k x)) k

/-- The program `digE` evaluates to `dig (k.eval env) (n.eval env) (x.eval env)`. -/
@[simp] theorem eval_digE (env : Env Γ) (k n x : Expr Γ .nat) :
    (digE k n x).eval env = dig (k.eval env) (n.eval env) (x.eval env) := by
  simp [digE, dig]

/-- The expression for the left class of row `x`. -/
def lcE (g : Expr Γ shapeT) (x : Expr Γ .nat) : Expr Γ .nat := digE (gmE g) (gn1E g) x
/-- The expression for the left word of row `x`. -/
def lwE (g : Expr Γ shapeT) (x : Expr Γ .nat) : Expr Γ .nat :=
  digE (natPow (.const 2) (geE g)) (gn2E g) x
/-- The expression for the right class of column `x`. -/
def rcE (g : Expr Γ shapeT) (x : Expr Γ .nat) : Expr Γ .nat := digE (gmE g) (gn3E g) x
/-- The expression for the right word of column `x`. -/
def rwE (g : Expr Γ shapeT) (x : Expr Γ .nat) : Expr Γ .nat :=
  digE (natPow (.const 2) (geE g)) (gn4E g) x

/-- The program `lcE` evaluates to `Shape.lc (g.eval env) (x.eval env)`. -/
@[simp] theorem eval_lcE (env : Env Γ) (g : Expr Γ shapeT) (x : Expr Γ .nat) :
    (lcE g x).eval env = Shape.lc (g.eval env) (x.eval env) := by simp [lcE, Shape.lc]
/-- The program `lwE` evaluates to `Shape.lw (g.eval env) (x.eval env)`. -/
@[simp] theorem eval_lwE (env : Env Γ) (g : Expr Γ shapeT) (x : Expr Γ .nat) :
    (lwE g x).eval env = Shape.lw (g.eval env) (x.eval env) := by simp [lwE, Shape.lw]
/-- The program `rcE` evaluates to `Shape.rc (g.eval env) (x.eval env)`. -/
@[simp] theorem eval_rcE (env : Env Γ) (g : Expr Γ shapeT) (x : Expr Γ .nat) :
    (rcE g x).eval env = Shape.rc (g.eval env) (x.eval env) := by simp [rcE, Shape.rc]
/-- The program `rwE` evaluates to `Shape.rw (g.eval env) (x.eval env)`. -/
@[simp] theorem eval_rwE (env : Env Γ) (g : Expr Γ shapeT) (x : Expr Γ .nat) :
    (rwE g x).eval env = Shape.rw (g.eval env) (x.eval env) := by simp [rwE, Shape.rw]

/-- `bit`. -/
def bitE (w j : Expr Γ .nat) : Expr Γ .bool := natEq (digE (.const 2) w j) (.const 1)

/-- The program `bitE` evaluates to `bit (w.eval env) (j.eval env)`. -/
@[simp] theorem eval_bitE (env : Env Γ) (w j : Expr Γ .nat) :
    (bitE w j).eval env = bit (w.eval env) (j.eval env) := by simp [bitE, bit]

/-- Equality of booleans. -/
def boolEqE (a b : Expr Γ .bool) : Expr Γ .bool := .cond a b (not b)

/-- The program `boolEqE` evaluates to `decide (a.eval env = b.eval env)`. -/
@[simp] theorem eval_boolEqE (env : Env Γ) (a b : Expr Γ .bool) :
    (boolEqE a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [boolEqE, eval_cond, eval_not]
  cases a.eval env <;> cases b.eval env <;> rfl

/-- `Nat.pair`. -/
def pairE (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) Nat.pair Primrec₂.natPair a b

/-- The program `pairE` evaluates to `Nat.pair (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_pairE (env : Env Γ) (a b : Expr Γ .nat) :
    (pairE a b).eval env = Nat.pair (a.eval env) (b.eval env) := rfl

/-- The expression for the variable index `7j + 1`. -/
def iKE (j : Expr Γ .nat) : Expr Γ .nat := natAdd (natMul (.const 7) j) (.const 1)
/-- The expression for the variable index `7j + 2`. -/
def iTE (j : Expr Γ .nat) : Expr Γ .nat := natAdd (natMul (.const 7) j) (.const 2)
/-- The expression for the variable index `7j + 3`. -/
def iT'E (j : Expr Γ .nat) : Expr Γ .nat := natAdd (natMul (.const 7) j) (.const 3)
/-- The expression for the variable index `7 ⟨a, b⟩ + 4`. -/
def iHE (a b : Expr Γ .nat) : Expr Γ .nat := natAdd (natMul (.const 7) (pairE a b)) (.const 4)
/-- The expression for the variable index `7 ⟨a, b⟩ + 5`. -/
def iBE (a b : Expr Γ .nat) : Expr Γ .nat := natAdd (natMul (.const 7) (pairE a b)) (.const 5)
/-- The expression for the variable index `7 ⟨a, b⟩ + 6`. -/
def iB'E (a b : Expr Γ .nat) : Expr Γ .nat := natAdd (natMul (.const 7) (pairE a b)) (.const 6)

/-- The program `iKE` evaluates to `iK (j.eval env)`. -/
@[simp] theorem eval_iKE (env : Env Γ) (j : Expr Γ .nat) : (iKE j).eval env = iK (j.eval env) := rfl
/-- The program `iTE` evaluates to `iT (j.eval env)`. -/
@[simp] theorem eval_iTE (env : Env Γ) (j : Expr Γ .nat) : (iTE j).eval env = iT (j.eval env) := rfl
/-- The program `iT'E` evaluates to `iT' (j.eval env)`. -/
@[simp] theorem eval_iT'E (env : Env Γ) (j : Expr Γ .nat) : (iT'E j).eval env = iT' (j.eval env) := rfl
/-- The program `iHE` evaluates to `iH (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_iHE (env : Env Γ) (a b : Expr Γ .nat) :
    (iHE a b).eval env = iH (a.eval env) (b.eval env) := rfl
/-- The program `iBE` evaluates to `iB (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_iBE (env : Env Γ) (a b : Expr Γ .nat) :
    (iBE a b).eval env = iB (a.eval env) (b.eval env) := rfl
/-- The program `iB'E` evaluates to `iB' (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_iB'E (env : Env Γ) (a b : Expr Γ .nat) :
    (iB'E a b).eval env = iB' (a.eval env) (b.eval env) := rfl

/-- `size`. -/
def sizeE (l r N : Expr Γ .nat) (g : Expr Γ shapeT) : Expr Γ .nat :=
  natMul (.const 7) (natAdd (natAdd (natAdd (natAdd l r) (geE g))
    (natPow (natAdd (natAdd (gmE g) N) (geE g)) (.const 2))) (.const 1))

/-- The program `sizeE` evaluates to `size (l.eval env) (r.eval env) (N.eval env) (g.eval env)`. -/
@[simp] theorem eval_sizeE (env : Env Γ) (l r N : Expr Γ .nat) (g : Expr Γ shapeT) :
    (sizeE l r N g).eval env = size (l.eval env) (r.eval env) (N.eval env) (g.eval env) := by
  simp [sizeE, size]

/-- The unknown `j`. -/
def vNE (j : Expr Γ .nat) : Expr Γ numT := .pair (cpVar j) (.const (CP.int 1))

/-- The program `vNE` evaluates to `vN (j.eval env)`. -/
@[simp] theorem eval_vNE (env : Env Γ) (j : Expr Γ .nat) : (vNE j).eval env = vN (j.eval env) := by
  simp [vNE, vN, NumC.var]

/-- `npow`. -/
def npowE (a : Expr Γ numT) (k : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod numT .nat) _ npow_computable (.pair a k)

/-- The program `npowE` evaluates to `npow (a.eval env) (k.eval env)`. -/
@[simp] theorem eval_npowE (env : Env Γ) (a : Expr Γ numT) (k : Expr Γ .nat) :
    (npowE a k).eval env = npow (a.eval env) (k.eval env) := rfl

/-- `ofInt` of a natural number. -/
def ofNatE (m : Expr Γ .nat) : Expr Γ numT := .pair (cpInt (intOfNat m)) (.const (CP.int 1))

/-- The program `ofNatE` evaluates to `ofInt (m.eval env)`. -/
@[simp] theorem eval_ofNatE (env : Env Γ) (m : Expr Γ .nat) :
    (ofNatE m).eval env = ofInt (m.eval env) := by simp [ofNatE, NumC.ofInt]

/-- `prodN` of a mapped range. -/
def prodNE (n : Expr Γ .nat) (f : Expr (.nat :: Γ) numT) : Expr Γ numT :=
  .fold (range n) (.const one) (numMul v1 f.weaken1)

/-- The program `prodNE` evaluates to `prodN ((List.range (n.eval env)).map fun x => f.eval (x,
    env))`. -/
@[simp] theorem eval_prodNE (env : Env Γ) (n : Expr Γ .nat) (f : Expr (.nat :: Γ) numT) :
    (prodNE n f).eval env = prodN ((List.range (n.eval env)).map fun x => f.eval (x, env)) := by
  simp [prodNE, prodN, List.foldl_map]

/-- `nzAtom`. -/
def nzAtomE (p : Expr Γ cpT) : Expr Γ atomT := .pair (fst (cpMul p (cpConj p))) (.const neC)

/-- The program `nzAtomE` evaluates to `nzAtom (p.eval env)`. -/
@[simp] theorem eval_nzAtomE (env : Env Γ) (p : Expr Γ cpT) :
    (nzAtomE p).eval env = nzAtom (p.eval env) := by
  simp [nzAtomE, nzAtom, CP.reMulConj]

/-- The shift of a code entry past the unknowns. Input `(c, (N, g))` at `p`. -/
def entSE (p : Expr Γ ctxT) (x y : Expr Γ .nat) : Expr Γ numT :=
  numShiftE (natMul (.const 2) (sizeE (rowsE (fst p)) (colsE (fst p)) (fst (snd p)) (snd (snd p))))
    (entryE (fst p) x y)

/-- The program `entSE` evaluates to `entS` at the values of its arguments. -/
@[simp] theorem eval_entSE (env : Env Γ) (p : Expr Γ ctxT) (x y : Expr Γ .nat) :
    (entSE p x y).eval env =
      entS (p.eval env).1 (p.eval env).2.1 (p.eval env).2.2 (x.eval env) (y.eval env) := by
  simp [entSE, entS, shiftK]

/-! ### The families -/

/-- The program for the good-entry atoms. -/
def goodAP : Expr [ctxT] (.list atomT) :=
  flatMap (range (rowsE (fst v0))) (map (range (colsE (fst v1))) (nzAtomE (snd (entSE v2 v1 v0))))

/-- `goodA` is computable as a function of the tuple of its arguments. -/
theorem goodA_computable : Computable fun p : ctxT.denote => goodA p.1 p.2.1 p.2.2 :=
  (computable_closed goodAP rfl).of_eq fun p => by
    simp [goodAP, goodA, List.map_map, Function.comp_def]

/-- The program for the axis atoms. -/
def axisAP : Expr [ctxT] (.list atomT) :=
  flatMap (range (geE (snd (snd v0))))
    (cons (nzAtomE (cpVar (iKE v0))) (cons (nzAtomE (cpSub (cpVar (iKE v0)) (.const (CP.int 1))))
      (cons (nzAtomE (cpAdd (cpVar (iKE v0)) (.const (CP.int 1))))
        (cons (nzAtomE (cpSub (cpVar (iKE v0)) (.const iC)))
          (cons (nzAtomE (cpAdd (cpVar (iKE v0)) (.const iC))) nil)))))

/-- `axisA` is computable as a function of the tuple of its arguments. -/
theorem axisA_computable : Computable fun p : ctxT.denote => axisA p.2.2 :=
  (computable_closed axisAP rfl).of_eq fun p => by
    simp [axisAP, axisA]

/-- The program for the power equations. -/
def powAP : Expr [ctxT] (.list atomT) :=
  append (append
    (flatMap (range (rowsE (fst v0))) (eqAtomsE (npowE (vNE (iTE v0)) (fst (snd v1))) (.const one)))
    (flatMap (range (colsE (fst v0))) (eqAtomsE (npowE (vNE (iT'E v0)) (fst (snd v1))) (.const one))))
    (flatMap (range (gmE (snd (snd v0)))) (flatMap (range (gmE (snd (snd v1))))
      (eqAtomsE (npowE (vNE (iHE v1 v0)) (fst (snd v2))) (.const one))))

/-- `powA` is computable as a function of the tuple of its arguments. -/
theorem powA_computable : Computable fun p : ctxT.denote => powA p.1 p.2.1 p.2.2 :=
  (computable_closed powAP rfl).of_eq fun p => by
    simp [powAP, powA]

/-- The program for the bit equations. -/
def bitAP : Expr [ctxT] (.list atomT) :=
  append
    (flatMap (range (fst (snd v0))) (flatMap (range (geE (snd (snd v1))))
      (eqAtomsE (numMul (vNE (iBE v1 v0)) (vNE (iBE v1 v0))) (vNE (iBE v1 v0)))))
    (flatMap (range (fst (snd v0))) (flatMap (range (geE (snd (snd v1))))
      (eqAtomsE (numMul (vNE (iB'E v1 v0)) (vNE (iB'E v1 v0))) (vNE (iB'E v1 v0)))))

/-- `bitA` is computable as a function of the tuple of its arguments. -/
theorem bitA_computable : Computable fun p : ctxT.denote => bitA p.2.1 p.2.2 :=
  (computable_closed bitAP rfl).of_eq fun p => by
    simp [bitAP, bitA]

/-- The program for the Hadamard equations. -/
def hadAP : Expr [ctxT] (.list atomT) :=
  flatMap (range (gmE (snd (snd v0)))) (flatMap (range (gmE (snd (snd v1))))
    (eqAtomsE (sumNE (gmE (snd (snd v2))) (numMul (vNE (iHE v2 v0)) (numConj (vNE (iHE v1 v0)))))
      (.cond (natEq v1 v0) (ofNatE (gmE (snd (snd v2)))) (.const M1.zeroN))))

/-- `hadA` is computable as a function of the tuple of its arguments. -/
theorem hadA_computable : Computable fun p : ctxT.denote => hadA p.2.2 :=
  (computable_closed hadAP rfl).of_eq fun p => by
    simp only [hadAP, hadA]
    simp only [RealTest.Prog.eval_flatMap, eval_range, eval_gmE, eval_snd, eval_v0, eval_v1, eval_v2,
      eval_eqAtomsE, eval_sumNE, eval_numMul, eval_vNE, eval_iHE, eval_numConj, eval_cond, eval_natEq,
      eval_ofNatE, eval_const]
    congr 1; funext a; congr 1; funext a'; congr 1
    by_cases h : a = a' <;> simp [h]

/-- `wfN`. -/
def wfNE (e v w : Expr Γ .nat) : Expr Γ numT :=
  prodNE e (.cond (boolEqE (bitE v.weaken v0) (bitE w.weaken v0)) (.const one) (vNE (iKE v0)))

/-- The program `wfNE` evaluates to `wfN (e.eval env) (v.eval env) (w.eval env)`. -/
@[simp] theorem eval_wfNE (env : Env Γ) (e v w : Expr Γ .nat) :
    (wfNE e v w).eval env = wfN (e.eval env) (v.eval env) (w.eval env) := by
  simp [wfNE, wfN]

/-- The program for the entry equations. -/
def entAP : Expr [ctxT] (.list atomT) :=
  flatMap (range (rowsE (fst v0))) (flatMap (range (colsE (fst v1)))
    (eqAtomsE (entSE v2 v1 v0) (numMul (numMul (numMul (numMul (vNE (.const 0)) (vNE (iTE v1)))
      (vNE (iT'E v0))) (vNE (iHE (lcE (snd (snd v2)) v1) (rcE (snd (snd v2)) v0))))
      (wfNE (geE (snd (snd v2))) (lwE (snd (snd v2)) v1) (rwE (snd (snd v2)) v0)))))

/-- `entA` is computable as a function of the tuple of its arguments. -/
theorem entA_computable : Computable fun p : ctxT.denote => entA p.1 p.2.1 p.2.2 :=
  (computable_closed entAP rfl).of_eq fun p => by
    simp [entAP, entA]

/-- `momN` with the label and index maps as programs in the summation variable. -/
def momNE (n : Expr Γ .nat) (cl wl iθ : Expr (.nat :: Γ) .nat) (a w d : Expr Γ .nat) : Expr Γ numT :=
  sumNE n (.cond (and (natEq cl a.weaken) (natEq wl w.weaken)) (npowE (vNE iθ) d.weaken)
    (.const M1.zeroN))

/-- The program `momNE` evaluates to `momN` at the values of its arguments. -/
@[simp] theorem eval_momNE (env : Env Γ) (n : Expr Γ .nat) (cl wl iθ : Expr (.nat :: Γ) .nat)
    (a w d : Expr Γ .nat) :
    (momNE n cl wl iθ a w d).eval env = momN (n.eval env) (fun x => cl.eval (x, env))
      (fun x => wl.eval (x, env)) (fun x => iθ.eval (x, env)) (a.eval env) (w.eval env)
      (d.eval env) := by
  simp only [momNE, momN, eval_sumNE, eval_cond, eval_and, eval_natEq, eval_weaken, eval_npowE,
    eval_vNE, eval_const]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  by_cases h : cl.eval (x, env) = a.eval env ∧ wl.eval (x, env) = w.eval env
  · simp [h]
  · rw [M1.iteF h]
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    rw [M1.iteF h]

/-- `sgnN` with the index map as a program in the product variable. -/
def sgnNE (e : Expr Γ .nat) (β : Expr (.nat :: Γ) .nat) (w : Expr Γ .nat) : Expr Γ numT :=
  prodNE e (.cond (bitE w.weaken v0) (numSub (.const one) (numMul (.const (ofInt 2)) (vNE β)))
    (.const one))

/-- The program `sgnNE` evaluates to `sgnN (e.eval env) (fun j => β.eval (j, env)) (w.eval env)`. -/
@[simp] theorem eval_sgnNE (env : Env Γ) (e : Expr Γ .nat) (β : Expr (.nat :: Γ) .nat)
    (w : Expr Γ .nat) :
    (sgnNE e β w).eval env = sgnN (e.eval env) (fun j => β.eval (j, env)) (w.eval env) := by
  simp [sgnNE, sgnN, Bool.cond_eq_ite]

/-- The program for the moment equations. -/
def momAP : Expr [ctxT] (.list atomT) :=
  append
    (flatMap (range (fst (snd v0))) (flatMap (range (gmE (snd (snd v1))))
      (flatMap (range (natPow (.const 2) (geE (snd (snd v2)))))
        (eqAtomsE
          (momNE (rowsE (fst v3)) (lcE (snd (snd v3)).weaken v0) (lwE (snd (snd v3)).weaken v0)
            (iTE v0) v1 v0 v2)
          (numMul (momNE (rowsE (fst v3)) (lcE (snd (snd v3)).weaken v0)
              (lwE (snd (snd v3)).weaken v0) (iTE v0) v1 (.const 0) v2)
            (sgnNE (geE (snd (snd v3))) (iBE v2.weaken v0) v0))))))
    (flatMap (range (fst (snd v0))) (flatMap (range (gmE (snd (snd v1))))
      (flatMap (range (natPow (.const 2) (geE (snd (snd v2)))))
        (eqAtomsE
          (momNE (colsE (fst v3)) (rcE (snd (snd v3)).weaken v0) (rwE (snd (snd v3)).weaken v0)
            (iT'E v0) v1 v0 v2)
          (numMul (momNE (colsE (fst v3)) (rcE (snd (snd v3)).weaken v0)
              (rwE (snd (snd v3)).weaken v0) (iT'E v0) v1 (.const 0) v2)
            (sgnNE (geE (snd (snd v3))) (iB'E v2.weaken v0) v0))))))

/-- `momA` is computable as a function of the tuple of its arguments. -/
theorem momA_computable : Computable fun p : ctxT.denote => momA p.1 p.2.1 p.2.2 :=
  (computable_closed momAP rfl).of_eq fun p => by
    simp [momAP, momA]

/-- The program for the ordinary equations. -/
def ordAP : Expr [ctxT] (.list atomT) :=
  .cond (fst (fst v0))
    (append (flatMap (range (colsE (fst v0))) (eqAtomsE (vNE (iT'E v0)) (vNE (iTE v0))))
      (flatMap (range (gmE (snd (snd v0)))) (flatMap (range (gmE (snd (snd v1))))
        (eqAtomsE (vNE (iHE v1 v0)) (vNE (iHE v0 v1))))))
    nil

/-- `ordA` is computable as a function of the tuple of its arguments. -/
theorem ordA_computable : Computable fun p : ctxT.denote => ordA p.1 p.2.2 :=
  (computable_closed ordAP rfl).of_eq fun p => by
    obtain ⟨⟨o, rest⟩, q⟩ := p
    cases o <;> simp [ordAP, ordA, SheetCode.ordinary]

/-- The program for all atoms of a shape. -/
def atomsP : Expr [ctxT] (.list atomT) :=
  append (append (append (append (append (append (append (append
    (fn (σ := ctxT) _ goodA_computable v0) (.const scaleA))
    (fn (σ := ctxT) _ axisA_computable v0)) (fn (σ := ctxT) _ powA_computable v0))
    (fn (σ := ctxT) _ bitA_computable v0)) (fn (σ := ctxT) _ hadA_computable v0))
    (fn (σ := ctxT) _ entA_computable v0)) (fn (σ := ctxT) _ momA_computable v0))
    (fn (σ := ctxT) _ ordA_computable v0)

/-- `atoms` is computable as a function of the tuple of its arguments. -/
theorem atoms_computable : Computable fun p : ctxT.denote => atoms p.1 p.2.1 p.2.2 :=
  (computable_closed atomsP rfl).of_eq fun p => by
    simp only [atomsP, atoms, eval_append, eval_fn, eval_v0, eval_const]

/-- The program deciding the sentence of a shape. -/
def sentBP : Expr [ctxT] .bool :=
  decideE (describeE (varsE (fst v0)) (fn (σ := .prod .nat (.list tokenT)) _ exTokens_computable
    (.pair (natMul (.const 2) (sizeE (rowsE (fst v0)) (colsE (fst v0)) (fst (snd v0)) (snd (snd v0))))
      (conjCodeE (fn (σ := ctxT) _ atoms_computable v0)))))

/-- `sentB` is computable as a function of the tuple of its arguments. -/
theorem sentB_computable : Computable fun p : ctxT.denote => sentB p.1 p.2.1 p.2.2 :=
  (computable_closed sentBP rfl).of_eq fun p => by
    simp only [sentBP, sentB, eval_decideE, eval_describeE, eval_varsE, eval_fst, eval_v0, eval_fn,
      eval_pair, eval_natMul, eval_const, eval_sizeE, eval_rowsE, eval_colsE, eval_snd,
      eval_conjCodeE, code_exC]

end Prog

end SymPlGH.Decision.Run.Sheet
