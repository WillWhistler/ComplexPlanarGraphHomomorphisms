module

public import SymPlGH.Decision.Compile.Bal.OddPal.Code
public import SymPlGH.Decision.Compile.Bal.OrdPal.Prog
public import SymPlGH.Decision.Branch.PrimMatchProg

/-!
# The literal palette of the odd cyclic branch is computable

Section 44 and Theorem 45.2 (a finite real sentence over algebraic constants):
the palette of the odd cyclic branch is computed from the cyclic datum. The generators are coded by tuples
`(tag, shore, charge, charge, pattern)` (`OGen.ofCode`), and every function of `OddPal/Code` is a program
of the embedded language on these codes (`oddPal_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic
open SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog
open SymPlGH.Decision.Compile.Bal.OrdPal (classAt digitN)
open SymPlGH.Decision.Compile.Bal.OrdPal.Prog (natDivE eval_natDivE)

/-- Codes of generators: `(tag, shore, charge, second charge, pattern)`. -/
abbrev OCode := ℕ × Bool × ℕ × ℕ × Pat

/-- **The generator of a code**: tags `0, …, 5` for the cup, the unit, the product, the coupon and the
two orders of the edge. -/
def OGen.ofCode : OCode → OGen
  | (0, s, u, _, _) => .cup s u
  | (1, _, _, _, _) => .unit
  | (2, s, u, u', _) => .prod s u u'
  | (3, s, u, _, f) => .coupon s u f
  | (4, _, _, _, _) => .edgeLR
  | (5, _, _, _, _) => .edgeRL
  | (6, _, _, _, _) => .edgeLRd
  | (_ + 7, _, _, _, _) => .edgeRLd

/-- The coupon codes of one shore. -/
def shoreCouponsC (s : Bool) (g h : ℕ) (L : List (ℕ × Pat)) : List OCode :=
  L.flatMap fun p => ((List.range h).filter fun u => u % g = p.1 % g).map fun u => (3, s, u, 0, p.2)

/-- **The codes of the generators of the cyclic palette.** -/
def oddGensC (cc : CycCode) : List OCode :=
  ((List.range (2 ^ (cc.1 + 1))).map fun u => ((0, false, u, 0, []) : OCode)) ++
    ((List.range (2 ^ (cc.1 + 1))).map fun u => ((0, true, u, 0, []) : OCode)) ++ [(1, false, 0, 0, [])] ++
    ((List.range (2 ^ (cc.1 + 1))).flatMap fun u => (List.range (2 ^ (cc.1 + 1))).map fun u' =>
      ((2, false, u, u', []) : OCode)) ++
    ((List.range (2 ^ (cc.1 + 1))).flatMap fun u => (List.range (2 ^ (cc.1 + 1))).map fun u' =>
      ((2, true, u, u', []) : OCode)) ++
    shoreCouponsC false cc.2.1 (2 ^ (cc.1 + 1)) cc.2.2.2.2.1 ++
    shoreCouponsC true cc.2.1 (2 ^ (cc.1 + 1)) cc.2.2.2.2.2.1 ++
    [(4, false, 0, 0, []), (5, false, 0, 0, []), (6, false, 0, 0, []), (7, false, 0, 0, [])]

/-- Decoding the coded odd generators gives the odd generators. -/
theorem map_ofCode_oddGensC (cc : CycCode) : (oddGensC cc).map OGen.ofCode = oddGens cc := by
  simp [oddGensC, oddGens, shoreCouponsC, shoreCoupons, List.map_flatMap, OGen.ofCode, Function.comp_def]

/-- The palette through the codes. -/
theorem oddPal_eq_codes (cc : CycCode) :
    oddPal cc = (oddGensC cc).map fun e => oddPalState cc (OGen.ofCode e) := by
  rw [oddPal, ← map_ofCode_oddGensC, List.map_map]
  rfl

namespace Prog

variable {Γ : List Ty}

/-- The code type of generator codes. -/
abbrev ocT : Ty := .prod .nat (.prod .bool (.prod .nat (.prod .nat patTy)))

/-- The code type of cyclic data. -/
abbrev cycT : Ty :=
  .prod .nat (.prod .nat (.prod .nat (.prod (.list (.list .nat)) (.prod (.list pairTy) (.prod (.list pairTy)
    (.option (.prod .bool .nat)))))))

example : ocT.denote = OCode := rfl
example : cycT.denote = CycCode := rfl

/-! ### The length and the value of a generator -/

/-- `OGen.len` of a code. -/
def lenP : Expr [ocT] .nat :=
  .cond (natEq (fst v0) (.const 0)) (.const 2) (.cond (natEq (fst v0) (.const 1)) (.const 1)
    (.cond (natEq (fst v0) (.const 2)) (.const 3) (.cond (natEq (fst v0) (.const 3)) (.const 1) (.const 2))))

/-- `OGen.ofCode` is computable as a function of the tuple of its arguments. -/
theorem len_computable : Computable fun e : OCode => (OGen.ofCode e).len :=
  (computable_closed lenP rfl).of_eq fun e => by
    rcases e with ⟨k, s, u, u', f⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [lenP, OGen.ofCode, OGen.len]

/-- The expression for the length of an odd coupon. -/
def lenE (e : Expr Γ ocT) : Expr Γ .nat := fn _ len_computable e

/-- The program `lenE` evaluates to `(OGen.ofCode (e.eval env)).len`. -/
@[simp] theorem eval_lenE (env : Env Γ) (e : Expr Γ ocT) :
    (lenE e).eval env = (OGen.ofCode (e.eval env)).len := rfl

/-- The value of a conjugate edge entry, `(M − cExp(a, b) mod M) mod M`. -/
def edgeValE (M : Expr Γ .nat) (cExp : Expr Γ (.list (.list .nat))) (a b : Expr Γ .nat) : Expr Γ .nat :=
  natMod (natSub M (natMod (getD (getD cExp a []) b 0) M)) M

/-- `ogVal` on `(M, cExp, code, colours)`. -/
def ogValP : Expr [.prod .nat (.prod (.list (.list .nat)) (.prod ocT (.list .nat)))] (.option .nat) :=
  .cond (natEq (fst (fst (snd (snd v0)))) (.const 0))
    (.cond (and (natEq (length (snd (snd (snd v0)))) (.const 2))
        (natEq (getD (snd (snd (snd v0))) (.const 0) 0) (getD (snd (snd (snd v0))) (.const 1) 0)))
      (some (.const 0)) (.const none))
  (.cond (natEq (fst (fst (snd (snd v0)))) (.const 1))
    (.cond (natEq (length (snd (snd (snd v0)))) (.const 1)) (some (.const 0)) (.const none))
  (.cond (natEq (fst (fst (snd (snd v0)))) (.const 2))
    (.cond (and (natEq (length (snd (snd (snd v0)))) (.const 3))
        (and (natEq (getD (snd (snd (snd v0))) (.const 1) 0) (getD (snd (snd (snd v0))) (.const 2) 0))
          (natEq (getD (snd (snd (snd v0))) (.const 0) 0) (getD (snd (snd (snd v0))) (.const 2) 0))))
      (some (.const 0)) (.const none))
  (.cond (natEq (fst (fst (snd (snd v0)))) (.const 3))
    (.cond (natEq (length (snd (snd (snd v0)))) (.const 1))
      (getD (snd (snd (snd (snd (fst (snd (snd v0))))))) (getD (snd (snd (snd v0))) (.const 0) 0) none)
      (.const none))
  (.cond (natEq (fst (fst (snd (snd v0)))) (.const 4))
    (.cond (natEq (length (snd (snd (snd v0)))) (.const 2))
      (some (getD (getD (fst (snd v0)) (getD (snd (snd (snd v0))) (.const 0) 0) [])
        (getD (snd (snd (snd v0))) (.const 1) 0) 0)) (.const none))
  (.cond (natEq (fst (fst (snd (snd v0)))) (.const 5))
    (.cond (natEq (length (snd (snd (snd v0)))) (.const 2))
      (some (getD (getD (fst (snd v0)) (getD (snd (snd (snd v0))) (.const 1) 0) [])
        (getD (snd (snd (snd v0))) (.const 0) 0) 0)) (.const none))
  (.cond (natEq (fst (fst (snd (snd v0)))) (.const 6))
    (.cond (natEq (length (snd (snd (snd v0)))) (.const 2))
      (some (edgeValE (fst v0) (fst (snd v0)) (getD (snd (snd (snd v0))) (.const 1) 0)
        (getD (snd (snd (snd v0))) (.const 0) 0))) (.const none))
    (.cond (natEq (length (snd (snd (snd v0)))) (.const 2))
      (some (edgeValE (fst v0) (fst (snd v0)) (getD (snd (snd (snd v0))) (.const 0) 0)
        (getD (snd (snd (snd v0))) (.const 1) 0))) (.const none))))))))

/-- `ogVal` is computable as a function of the tuple of its arguments. -/
theorem ogVal_computable :
    Computable fun x : ℕ × List (List ℕ) × OCode × List ℕ => ogVal x.1 x.2.1 (OGen.ofCode x.2.2.1) x.2.2.2 :=
  (computable_closed ogValP rfl).of_eq fun x => by
    rcases x with ⟨M, cExp, ⟨k, s, u, u', f⟩, l⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
    simp [ogValP, edgeValE, OGen.ofCode, ogVal]

/-- The expression for the value of an odd coupon at a digit list. -/
def ogValE (M : Expr Γ .nat) (cExp : Expr Γ (.list (.list .nat))) (e : Expr Γ ocT) (l : Expr Γ (.list .nat)) :
    Expr Γ (.option .nat) :=
  fn (σ := .prod .nat (.prod (.list (.list .nat)) (.prod ocT (.list .nat)))) _ ogVal_computable
    (.pair M (.pair cExp (.pair e l)))

/-- The program `ogValE` evaluates to `ogVal` at the values of its arguments. -/
@[simp] theorem eval_ogValE (env : Env Γ) (M : Expr Γ .nat) (cExp : Expr Γ (.list (.list .nat)))
    (e : Expr Γ ocT) (l : Expr Γ (.list .nat)) :
    (ogValE M cExp e l).eval env = ogVal (M.eval env) (cExp.eval env) (OGen.ofCode (e.eval env)) (l.eval env) :=
  rfl

/-! ### Digits, `ζ` and entries -/

/-- `classAt` on `(k, d, len, i, t)`. -/
def classAtP : Expr [.prod .nat (.prod .nat (.prod .nat (.prod .nat .nat)))] (.list .nat) :=
  map (range (fst (snd (snd v0))))
    (natMod (natDivE (fst (snd (snd (snd v1))))
        (natPow (fst v1) (natSub (natSub (natMul (fst (snd (snd v1))) (fst (snd v1))) (.const 1))
          (natAdd (natMul v0 (fst (snd v1))) (snd (snd (snd (snd v1))))))))
      (fst v1))

/-- `classAt` is computable as a function of the tuple of its arguments. -/
theorem classAt_computable :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => classAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (computable_closed classAtP rfl).of_eq fun x => by
    simp [classAtP, classAt, digitN]

/-- The expression for the class at an index. -/
def classAtE (k d len i t : Expr Γ .nat) : Expr Γ (.list .nat) :=
  fn (σ := .prod .nat (.prod .nat (.prod .nat (.prod .nat .nat)))) _ classAt_computable
    (.pair k (.pair d (.pair len (.pair i t))))

/-- The program `classAtE` evaluates to `classAt` at the values of its arguments. -/
@[simp] theorem eval_classAtE (env : Env Γ) (k d len i t : Expr Γ .nat) :
    (classAtE k d len i t).eval env =
      classAt (k.eval env) (d.eval env) (len.eval env) (i.eval env) (t.eval env) := rfl

/-- `zetaN`. -/
def zetaNP : Expr [.nat] numT :=
  .cond (natEq v0 (.const 0)) (.const (NumC.ofInt 1))
    (.cond (natEq v0 (.const 1)) (.const (NumC.ofInt (-1))) (vNE (natSub v0 (.const 2))))

/-- The function `zetaN` is computable. -/
alias zetaN_computable := SymPlGH.Decision.Branch.zetaN_computable

/-- `optNum` on `(t, o)`. -/
def optNumP : Expr [.prod .nat (.option .nat)] numT :=
  .optCase (snd v0) (.const (NumC.ofInt 0)) (npowE (fn (σ := .nat) (τ := numT) _ zetaN_computable (fst v1)) v0)

/-- `optNum` is computable as a function of the tuple of its arguments. -/
theorem optNum_computable : Computable fun x : ℕ × Option ℕ => optNum x.1 x.2 :=
  (computable_closed optNumP rfl).of_eq fun x => by
    rcases x with ⟨t, _ | e⟩ <;> rfl

/-- The expression turning an optional number into a field number. -/
def optNumE (t : Expr Γ .nat) (o : Expr Γ (.option .nat)) : Expr Γ numT :=
  fn (σ := .prod .nat (.option .nat)) _ optNum_computable (.pair t o)

/-- The program `optNumE` evaluates to `optNum (t.eval env) (o.eval env)`. -/
@[simp] theorem eval_optNumE (env : Env Γ) (t : Expr Γ .nat) (o : Expr Γ (.option .nat)) :
    (optNumE t o).eval env = optNum (t.eval env) (o.eval env) := rfl

/-- `digitVal` on `(M, p, o)`. -/
theorem digitVal_computable : Computable fun x : ℕ × ℕ × Option ℕ => digitVal x.1 x.2.1 x.2.2 := by
  have hw : Primrec fun x : ℕ × ℕ × Option ℕ => sortedWeight x.2.1 :=
    sortedWeight_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hg : Computable₂ fun (x : ℕ × ℕ × Option ℕ) (e : ℕ) => sortedWeight x.2.1 * e % x.1 :=
    (Primrec.nat_mod.comp (Primrec.nat_mul.comp (hw.comp Primrec.fst) Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).to_comp.to₂
  exact (Computable.option_map (Computable.snd.comp Computable.snd) hg).of_eq fun _ => rfl

/-- The expression for the value of an optional digit. -/
def digitValE (M p : Expr Γ .nat) (o : Expr Γ (.option .nat)) : Expr Γ (.option .nat) :=
  fn (σ := .prod .nat (.prod .nat (.option .nat))) _ digitVal_computable (.pair M (.pair p o))

/-- The program `digitValE` evaluates to `digitVal (M.eval env) (p.eval env) (o.eval env)`. -/
@[simp] theorem eval_digitValE (env : Env Γ) (M p : Expr Γ .nat) (o : Expr Γ (.option .nat)) :
    (digitValE M p o).eval env = digitVal (M.eval env) (p.eval env) (o.eval env) := rfl

/-- `oentry` on `(cc, d, code, idx)`. -/
def oentryP : Expr [.prod cycT (.prod .nat (.prod ocT .nat))] numT :=
  foldr (range (fst (snd v0))) (.const (NumC.ofInt 1))
    (numMul (optNumE (fst (fst v2))
        (digitValE (natPow (.const 2) (fst (fst v2))) v0
          (ogValE (natPow (.const 2) (fst (fst v2))) (fst (snd (snd (snd (fst v2))))) (fst (snd (snd v2)))
            (classAtE (fst (snd (snd (fst v2)))) (fst (snd v2)) (lenE (fst (snd (snd v2))))
              (snd (snd (snd v2))) v0))))
      v1)

/-- `oentry` is computable as a function of the tuple of its arguments. -/
theorem oentry_computable :
    Computable fun x : CycCode × ℕ × OCode × ℕ => oentry x.1 x.2.1 (OGen.ofCode x.2.2.1) x.2.2.2 :=
  (computable_closed oentryP rfl).of_eq fun x => by
    simp [oentryP, oentry]

/-- `oddPalState` on `(cc, code)`. -/
def oddPalStateP : Expr [.prod cycT ocT] (.prod .nat (.prod .nat (.list (.list numT)))) :=
  .let_ (.const 4)
    (.let_ (natPow (fst (snd (snd (fst v1)))) (natMul v0 (lenE (snd v1))))
      (.pair v0 (.pair (.const 1) (map (range v0)
        (cons (fn (σ := .prod cycT (.prod .nat (.prod ocT .nat))) _ oentry_computable
          (.pair (fst v3) (.pair v2 (.pair (snd v3) v0)))) (.const []))))))

/-- `oddPalState` is computable as a function of the tuple of its arguments. -/
theorem oddPalState_computable :
    Computable fun x : CycCode × OCode => oddPalState x.1 (OGen.ofCode x.2) :=
  (computable_closed oddPalStateP rfl).of_eq fun x => by
    simp [oddPalStateP, oddPalState, repDeg]

/-! ### The generators and the palette -/

/-- `shoreCouponsC` on `(s, g, h, L)`. -/
def shoreCouponsP : Expr [.prod .bool (.prod .nat (.prod .nat (.list pairTy)))] (.list ocT) :=
  flatMap (snd (snd (snd v0)))
    (map (filter (range (fst (snd (snd v1)))) (natEq (natMod v0 (fst (snd v2))) (natMod (fst v1) (fst (snd v2)))))
      (.pair (.const 3) (.pair (fst v2) (.pair v0 (.pair (.const 0) (snd v1))))))

/-- `shoreCouponsC` is computable as a function of the tuple of its arguments. -/
theorem shoreCoupons_computable :
    Computable fun x : Bool × ℕ × ℕ × List (ℕ × Pat) => shoreCouponsC x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (computable_closed shoreCouponsP rfl).of_eq fun x => by
    simp [shoreCouponsP, shoreCouponsC]
    rfl

/-- The expression for the coupons of one shore. -/
def shoreCouponsE (s : Expr Γ .bool) (g h : Expr Γ .nat) (L : Expr Γ (.list pairTy)) : Expr Γ (.list ocT) :=
  fn (σ := .prod .bool (.prod .nat (.prod .nat (.list pairTy)))) _ shoreCoupons_computable
    (.pair s (.pair g (.pair h L)))

/-- The program `shoreCouponsE` evaluates to `shoreCouponsC (s.eval env) (g.eval env) (h.eval env)
    (L.eval env)`. -/
@[simp] theorem eval_shoreCouponsE (env : Env Γ) (s : Expr Γ .bool) (g h : Expr Γ .nat)
    (L : Expr Γ (.list pairTy)) :
    (shoreCouponsE s g h L).eval env = shoreCouponsC (s.eval env) (g.eval env) (h.eval env) (L.eval env) :=
  rfl

/-- `oddGensC`. -/
def oddGensP : Expr [cycT] (.list ocT) :=
  .let_ (natPow (.const 2) (natAdd (fst v0) (.const 1)))
    (append (map (range v0) (.pair (.const 0) (.pair (.const false) (.pair v0 (.pair (.const 0) (.const []))))))
    (append (map (range v0) (.pair (.const 0) (.pair (.const true) (.pair v0 (.pair (.const 0) (.const []))))))
    (append (.const [(1, false, 0, 0, [])])
    (append (flatMap (range v0) (map (range v1)
        (.pair (.const 2) (.pair (.const false) (.pair v1 (.pair v0 (.const [])))))))
    (append (flatMap (range v0) (map (range v1)
        (.pair (.const 2) (.pair (.const true) (.pair v1 (.pair v0 (.const [])))))))
    (append (shoreCouponsE (.const false) (fst (snd v1)) v0 (fst (snd (snd (snd (snd v1))))))
    (append (shoreCouponsE (.const true) (fst (snd v1)) v0 (fst (snd (snd (snd (snd (snd v1)))))))
      (.const [(4, false, 0, 0, []), (5, false, 0, 0, []), (6, false, 0, 0, []), (7, false, 0, 0, [])]))))))))

/-- The function `oddGensC` is computable. -/
theorem oddGensC_computable : Computable oddGensC :=
  (computable_closed oddGensP rfl).of_eq fun cc => by
    simp [oddGensP, oddGensC]

/-- **The literal palette of the odd cyclic branch is computable** from the cyclic datum. -/
theorem oddPal_computable : Computable oddPal :=
  (computable_closed (σ := cycT) (τ := .list (.prod .nat (.prod .nat (.list (.list numT)))))
    (map (fn (σ := cycT) (τ := .list ocT) _ oddGensC_computable v0)
      (fn (σ := .prod cycT ocT) _ oddPalState_computable (.pair v1 v0))) rfl).of_eq fun cc => by
    simp [oddPal_eq_codes]

end Prog

end SymPlGH.Decision.Compile.Bal.OddPal
