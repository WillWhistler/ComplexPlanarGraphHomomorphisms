module

public import SymPlGH.Decision.Compile.Bal.ProgShape
public import SymPlGH.Decision.Compile.Bal.SymTerms

/-!
# Programs for the symbolic structure maps over a reference

See Theorem 45.2 and Section 43. Programs computing, from a shape, the symbolic
actions of the basis of the reference (`sL1E`, `sLlE`, `sRlE`), the symbolic balancing projection
(`sPE`), the action maps (`sALE`, `sARE`) and the symbolic composites, tensor products, adjoints,
unitors and associators, all at the unknown matrices of the shape.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile

variable {Γ : List Ty} (env : Env Γ) (S : Expr Γ shapeT)

/-- `sumS`. -/
def sumSE (r c : Expr Γ .nat) (l : Expr Γ (.list smT)) : Expr Γ smT :=
  foldr l (.const []) (addSE r.weaken.weaken c.weaken.weaken v0 v1)

/-- The program `sumSE` evaluates to `sumS (r.eval env) (c.eval env) (l.eval env)`. -/
@[simp] theorem eval_sumSE (r c : Expr Γ .nat) (l : Expr Γ (.list smT)) :
    (sumSE r c l).eval env = sumS (r.eval env) (c.eval env) (l.eval env) := by
  simp [sumSE, sumS]

/-- `Shape.sL1`. -/
def sL1E (c i : Expr Γ .nat) : Expr Γ smT := boxSE (cdimE S c) (cdimE S c) (mvarE S (actLIdxE S c i))
/-- `Shape.sR1`. -/
def sR1E (c i : Expr Γ .nat) : Expr Γ smT := boxSE (cdimE S c) (cdimE S c) (mvarE S (actRIdxE S c i))

/-- The program `sL1E` evaluates to `Shape.sL1` at the values of its arguments. -/
@[simp] theorem eval_sL1E (c i : Expr Γ .nat) :
    (sL1E S c i).eval env = Shape.sL1 (S.eval env) (Shape.mvar (S.eval env)) (c.eval env) (i.eval env) := by
  simp [sL1E, Shape.sL1]
/-- The program `sR1E` evaluates to `Shape.sR1` at the values of its arguments. -/
@[simp] theorem eval_sR1E (c i : Expr Γ .nat) :
    (sR1E S c i).eval env = Shape.sR1 (S.eval env) (Shape.mvar (S.eval env)) (c.eval env) (i.eval env) := by
  simp [sR1E, Shape.sR1]

/-- `Shape.sLl`. -/
def sLlE (l : Expr Γ (.list .nat)) (i : Expr Γ .nat) : Expr Γ smT :=
  .listCase l (.const [])
    (.listCase v1 (sL1E S.weaken.weaken v0 i.weaken.weaken)
      (kronSE (cdimE S.weaken.weaken.weaken.weaken v2) (cdimE S.weaken.weaken.weaken.weaken v2)
        (cszE S.weaken.weaken.weaken.weaken v3) (cszE S.weaken.weaken.weaken.weaken v3)
        (sL1E S.weaken.weaken.weaken.weaken v2 i.weaken.weaken.weaken.weaken)
        (idSE (cszE S.weaken.weaken.weaken.weaken v3))))

/-- The program `sLlE` evaluates to `Shape.sLl` at the values of its arguments. -/
@[simp] theorem eval_sLlE (l : Expr Γ (.list .nat)) (i : Expr Γ .nat) :
    (sLlE S l i).eval env = Shape.sLl (S.eval env) (Shape.mvar (S.eval env)) (l.eval env) (i.eval env) := by
  unfold sLlE
  rcases h : l.eval env with _ | ⟨c, _ | ⟨d, l'⟩⟩
  all_goals simp [Expr.eval, h, Mem.get, Shape.sLl]

/-- The step of `Shape.sRl` from the right. -/
theorem foldr_sRl (s : Shape) (i : ℕ) : ∀ l : List ℕ,
    l.foldr (fun c (acc : List ℕ × SM) => (c :: acc.1, if acc.1 = [] then s.sR1 s.mvar c i else
      kronS (s.cdim c) (s.cdim c) (s.csz acc.1) (s.csz acc.1) (idS (s.cdim c)) acc.2)) ([], []) =
      (l, s.sRl s.mvar l i)
  | [] => rfl
  | [c] => rfl
  | c :: d :: l => by
    rw [List.foldr_cons, foldr_sRl s i (d :: l)]
    rfl

/-- `Shape.sRl`. -/
def sRlE (l : Expr Γ (.list .nat)) (i : Expr Γ .nat) : Expr Γ smT :=
  snd (foldr l (.const (([] : List ℕ), ([] : SM)))
    (.pair (cons v0 (fst v1))
      (.cond (natEq (length (fst v1)) (.const 0)) (sR1E S.weaken.weaken v0 i.weaken.weaken)
        (kronSE (cdimE S.weaken.weaken v0) (cdimE S.weaken.weaken v0) (cszE S.weaken.weaken (fst v1))
          (cszE S.weaken.weaken (fst v1)) (idSE (cdimE S.weaken.weaken v0)) (snd v1)))))

/-- The program `sRlE` evaluates to `Shape.sRl` at the values of its arguments. -/
@[simp] theorem eval_sRlE (l : Expr Γ (.list .nat)) (i : Expr Γ .nat) :
    (sRlE S l i).eval env = Shape.sRl (S.eval env) (Shape.mvar (S.eval env)) (l.eval env) (i.eval env) := by
  have h := foldr_sRl (S.eval env) (i.eval env) (l.eval env)
  simp only [sRlE, eval_snd, eval_foldr]
  refine (congrArg Prod.snd ?_).trans (congrArg Prod.snd h)
  congr 1
  funext c acc
  by_cases h0 : acc.1 = [] <;> simp [Expr.eval, Mem.get, h0]

/-- The step of `Shape.sP` from the right. -/
theorem foldr_sP (s : Shape) : ∀ l : List ℕ,
    l.foldr (fun c (acc : List ℕ × SM) => (c :: acc.1, if acc.1 = [] then idS (s.cdim c) else
      sumS (s.cdim c * s.csz acc.1) (s.cdim c * s.csz acc.1)
        ((List.range s.kdim).map fun i => kronS (s.cdim c) (s.cdim c) (s.csz acc.1) (s.csz acc.1)
          (mulS (s.cdim c) (s.cdim c) (s.cdim c) (s.sR1 s.mvar c i) (idS (s.cdim c)))
          (mulS (s.csz acc.1) (s.csz acc.1) (s.csz acc.1) (s.sLl s.mvar acc.1 i) acc.2)))) ([], idS 1) =
      (l, s.sP s.mvar l)
  | [] => rfl
  | [c] => rfl
  | c :: d :: l => by
    rw [List.foldr_cons, foldr_sP s (d :: l)]
    rfl

/-- `Shape.sP`. -/
def sPE (l : Expr Γ (.list .nat)) : Expr Γ smT :=
  snd (foldr l (.const (([] : List ℕ), idS 1))
    (.pair (cons v0 (fst v1))
      (.cond (natEq (length (fst v1)) (.const 0)) (idSE (cdimE S.weaken.weaken v0))
        (sumSE (natMul (cdimE S.weaken.weaken v0) (cszE S.weaken.weaken (fst v1)))
          (natMul (cdimE S.weaken.weaken v0) (cszE S.weaken.weaken (fst v1)))
          (map (range (kdimE S.weaken.weaken))
            (kronSE (cdimE S.weaken.weaken.weaken v1) (cdimE S.weaken.weaken.weaken v1)
              (cszE S.weaken.weaken.weaken (fst v2)) (cszE S.weaken.weaken.weaken (fst v2))
              (mulSE (cdimE S.weaken.weaken.weaken v1) (cdimE S.weaken.weaken.weaken v1)
                (cdimE S.weaken.weaken.weaken v1) (sR1E S.weaken.weaken.weaken v1 v0)
                (idSE (cdimE S.weaken.weaken.weaken v1)))
              (mulSE (cszE S.weaken.weaken.weaken (fst v2)) (cszE S.weaken.weaken.weaken (fst v2))
                (cszE S.weaken.weaken.weaken (fst v2)) (sLlE S.weaken.weaken.weaken (fst v2) v0)
                (snd v2))))))))

/-- The program `sPE` evaluates to `Shape.sP (S.eval env) (Shape.mvar (S.eval env)) (l.eval env)`. -/
@[simp] theorem eval_sPE (l : Expr Γ (.list .nat)) :
    (sPE S l).eval env = Shape.sP (S.eval env) (Shape.mvar (S.eval env)) (l.eval env) := by
  have h := foldr_sP (S.eval env) (l.eval env)
  simp only [sPE, eval_snd, eval_foldr]
  refine (congrArg Prod.snd ?_).trans (congrArg Prod.snd h)
  congr 1
  funext c acc
  by_cases h0 : acc.1 = [] <;> simp [Expr.eval, Mem.get, h0]

/-- `Shape.sAL`. -/
def sALE (l : Expr Γ (.list .nat)) : Expr Γ smT :=
  tabE (cszE S l) (natMul (kdimE S) (cszE S l))
    (getEE (mulSE (cszE S.weaken.weaken l.weaken.weaken) (cszE S.weaken.weaken l.weaken.weaken)
        (cszE S.weaken.weaken l.weaken.weaken)
        (sLlE S.weaken.weaken l.weaken.weaken (natDiv v0 (cszE S.weaken.weaken l.weaken.weaken)))
        (sPE S.weaken.weaken l.weaken.weaken))
      v1 (natModE v0 (cszE S.weaken.weaken l.weaken.weaken)))

/-- The program `sALE` evaluates to `Shape.sAL (S.eval env) (Shape.mvar (S.eval env)) (l.eval
    env)`. -/
@[simp] theorem eval_sALE (l : Expr Γ (.list .nat)) :
    (sALE S l).eval env = Shape.sAL (S.eval env) (Shape.mvar (S.eval env)) (l.eval env) := by
  simp [sALE, Shape.sAL]

/-- `Shape.sAR`. -/
def sARE (l : Expr Γ (.list .nat)) : Expr Γ smT :=
  tabE (cszE S l) (natMul (cszE S l) (kdimE S))
    (getEE (mulSE (cszE S.weaken.weaken l.weaken.weaken) (cszE S.weaken.weaken l.weaken.weaken)
        (cszE S.weaken.weaken l.weaken.weaken)
        (sRlE S.weaken.weaken l.weaken.weaken (natModE v0 (kdimE S.weaken.weaken)))
        (sPE S.weaken.weaken l.weaken.weaken))
      v1 (natDiv v0 (kdimE S.weaken.weaken)))

/-- The program `sARE` evaluates to `Shape.sAR (S.eval env) (Shape.mvar (S.eval env)) (l.eval
    env)`. -/
@[simp] theorem eval_sARE (l : Expr Γ (.list .nat)) :
    (sARE S l).eval env = Shape.sAR (S.eval env) (Shape.mvar (S.eval env)) (l.eval env) := by
  simp [sARE, Shape.sAR]


/-- `Shape.scomp`. -/
def scompE (lX lY lZ : Expr Γ (.list .nat)) (G F : Expr Γ smT) : Expr Γ smT := mulSE (cszE S lZ) (cszE S lY) (cszE S lX) G F

/-- The program `scompE` evaluates to `Shape.scomp` at the values of its arguments. -/
@[simp] theorem eval_scompE (lX lY lZ : Expr Γ (.list .nat)) (G F : Expr Γ smT) : (scompE S lX lY lZ G F).eval env =
    Shape.scomp (S.eval env) (lX.eval env) (lY.eval env) (lZ.eval env) (G.eval env) (F.eval env) := by
  simp [scompE, Shape.scomp]

/-- `Shape.stens`. -/
def stensE (lX lY lX' lY' : Expr Γ (.list .nat)) (F G : Expr Γ smT) : Expr Γ smT :=
  mulSE (cszE S (append lY lY')) (cszE S (append lY lY')) (cszE S (append lX lX')) (sPE S (append lY lY'))
    (kronSE (cszE S lY) (cszE S lX) (cszE S lY') (cszE S lX') F G)

/-- The program `stensE` evaluates to `Shape.stens` at the values of its arguments. -/
@[simp] theorem eval_stensE (lX lY lX' lY' : Expr Γ (.list .nat)) (F G : Expr Γ smT) : (stensE S lX lY lX' lY' F G).eval env =
    Shape.stens (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) (lY.eval env) (lX'.eval env)
      (lY'.eval env) (F.eval env) (G.eval env) := by
  simp [stensE, Shape.stens]

/-- `Shape.swl`. -/
def swlE (lW lY lZ : Expr Γ (.list .nat)) (G : Expr Γ smT) : Expr Γ smT := stensE S lW lW lY lZ (sPE S lW) G

/-- The program `swlE` evaluates to `Shape.swl` at the values of its arguments. -/
@[simp] theorem eval_swlE (lW lY lZ : Expr Γ (.list .nat)) (G : Expr Γ smT) : (swlE S lW lY lZ G).eval env =
    Shape.swl (S.eval env) (Shape.mvar (S.eval env)) (lW.eval env) (lY.eval env) (lZ.eval env) (G.eval env) := by
  simp [swlE, Shape.swl]

/-- `Shape.swr`. -/
def swrE (lX lY lW : Expr Γ (.list .nat)) (F : Expr Γ smT) : Expr Γ smT := stensE S lX lY lW lW F (sPE S lW)

/-- The program `swrE` evaluates to `Shape.swr` at the values of its arguments. -/
@[simp] theorem eval_swrE (lX lY lW : Expr Γ (.list .nat)) (F : Expr Γ smT) : (swrE S lX lY lW F).eval env =
    Shape.swr (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) (lY.eval env) (lW.eval env) (F.eval env) := by
  simp [swrE, Shape.swr]

/-- `Shape.sadj`. -/
def sadjE (lX lY : Expr Γ (.list .nat)) (F : Expr Γ smT) : Expr Γ smT := adjSE (cszE S lY) (cszE S lX) F

/-- The program `sadjE` evaluates to `Shape.sadj (S.eval env) (lX.eval env) (lY.eval env) (F.eval
    env)`. -/
@[simp] theorem eval_sadjE (lX lY : Expr Γ (.list .nat)) (F : Expr Γ smT) : (sadjE S lX lY F).eval env =
    Shape.sadj (S.eval env) (lX.eval env) (lY.eval env) (F.eval env) := by
  simp [sadjE, Shape.sadj]

/-- `Shape.slu`. -/
def sluE (lX : Expr Γ (.list .nat)) : Expr Γ smT :=
  mulSE (cszE S lX) (cszE S (cons (.const 0) lX)) (cszE S (cons (.const 0) lX)) (sALE S lX)
    (sPE S (cons (.const 0) lX))

/-- The program `sluE` evaluates to `Shape.slu (S.eval env) (Shape.mvar (S.eval env)) (lX.eval
    env)`. -/
@[simp] theorem eval_sluE (lX : Expr Γ (.list .nat)) : (sluE S lX).eval env =
    Shape.slu (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) := by
  simp [sluE, Shape.slu]

/-- `Shape.sru`. -/
def sruE (lX : Expr Γ (.list .nat)) : Expr Γ smT :=
  mulSE (cszE S lX) (cszE S (append lX (cons (.const 0) nil))) (cszE S (append lX (cons (.const 0) nil)))
    (sARE S lX) (sPE S (append lX (cons (.const 0) nil)))

/-- The program `sruE` evaluates to `Shape.sru (S.eval env) (Shape.mvar (S.eval env)) (lX.eval
    env)`. -/
@[simp] theorem eval_sruE (lX : Expr Γ (.list .nat)) : (sruE S lX).eval env =
    Shape.sru (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) := by
  simp [sruE, Shape.sru]

/-- `Shape.sluI`. -/
def sluIE (lX : Expr Γ (.list .nat)) : Expr Γ smT := sadjE S (cons (.const 0) lX) lX (sluE S lX)

/-- The program `sluIE` evaluates to `Shape.sluI (S.eval env) (Shape.mvar (S.eval env)) (lX.eval
    env)`. -/
@[simp] theorem eval_sluIE (lX : Expr Γ (.list .nat)) : (sluIE S lX).eval env =
    Shape.sluI (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) := by
  simp [sluIE, Shape.sluI]

/-- `Shape.sruI`. -/
def sruIE (lX : Expr Γ (.list .nat)) : Expr Γ smT := sadjE S (append lX (cons (.const 0) nil)) lX (sruE S lX)

/-- The program `sruIE` evaluates to `Shape.sruI (S.eval env) (Shape.mvar (S.eval env)) (lX.eval
    env)`. -/
@[simp] theorem eval_sruIE (lX : Expr Γ (.list .nat)) : (sruIE S lX).eval env =
    Shape.sruI (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) := by
  simp [sruIE, Shape.sruI]

/-- `Shape.sA`. -/
def sAE (lX lY lZ : Expr Γ (.list .nat)) : Expr Γ smT := sPE S (append lX (append lY lZ))

/-- The program `sAE` evaluates to `Shape.sA` at the values of its arguments. -/
@[simp] theorem eval_sAE (lX lY lZ : Expr Γ (.list .nat)) : (sAE S lX lY lZ).eval env =
    Shape.sA (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) (lY.eval env) (lZ.eval env) := by
  simp [sAE, Shape.sA]

/-- `Shape.sAI`. -/
def sAIE (lX lY lZ : Expr Γ (.list .nat)) : Expr Γ smT := sadjE S (append (append lX lY) lZ) (append lX (append lY lZ)) (sAE S lX lY lZ)

/-- The program `sAIE` evaluates to `Shape.sAI` at the values of its arguments. -/
@[simp] theorem eval_sAIE (lX lY lZ : Expr Γ (.list .nat)) : (sAIE S lX lY lZ).eval env =
    Shape.sAI (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) (lY.eval env) (lZ.eval env) := by
  simp [sAIE, Shape.sAI]

/-! ### Composite symbolic maps of the checks -/

/-- `[0]`, the code list of the reference. -/
def zeroL : Expr Γ (.list .nat) := cons (.const 0) nil

/-- The program `zeroL` evaluates to `[0]`. -/
@[simp] theorem eval_zeroL : (zeroL : Expr Γ (.list .nat)).eval env = [0] := rfl

/-- `Shape.sbHat`. -/
def sbHatE (li lB lj : Expr Γ (.list .nat)) (Bm : Expr Γ smT) : Expr Γ smT :=
  scompE S (append li lB) lj (append lj zeroL) (sruIE S lj) Bm

/-- The program `sbHatE` evaluates to `Shape.sbHat` at the values of its arguments. -/
@[simp] theorem eval_sbHatE (li lB lj : Expr Γ (.list .nat)) (Bm : Expr Γ smT) :
    (sbHatE S li lB lj Bm).eval env = Shape.sbHat (S.eval env) (Shape.mvar (S.eval env)) (li.eval env)
      (lB.eval env) (lj.eval env) (Bm.eval env) := by
  simp [sbHatE, Shape.sbHat]

/-- `Shape.strans`. -/
def stransE (li lU lL lk lV : Expr Γ (.list .nat)) (Pl Xm : Expr Γ smT) : Expr Γ smT :=
  scompE S (append (append li lU) lL) (append li (append lU lL)) (append lk (append lV lU))
    (scompE S (append li (append lU lL)) (append li (append lL lU)) (append lk (append lV lU))
      (scompE S (append li (append lL lU)) (append (append li lL) lU) (append lk (append lV lU))
        (scompE S (append (append li lL) lU) (append (append lk lV) lU) (append lk (append lV lU))
          (sAE S lk lV lU)
          (swrE S (append li lL) (append lk lV) lU Xm))
        (sAIE S li lL lU))
      (swlE S li (append lU lL) (append lL lU) Pl))
    (sAE S li lU lL)

/-- The program `stransE` evaluates to `Shape.strans` at the values of its arguments. -/
@[simp] theorem eval_stransE (li lU lL lk lV : Expr Γ (.list .nat)) (Pl Xm : Expr Γ smT) :
    (stransE S li lU lL lk lV Pl Xm).eval env = Shape.strans (S.eval env) (Shape.mvar (S.eval env))
      (li.eval env) (lU.eval env) (lL.eval env) (lk.eval env) (lV.eval env) (Pl.eval env) (Xm.eval env) := by
  simp [stransE, Shape.strans]

/-- `Shape.sbTest`. -/
def sbTestE (li lB lj lL xk xV yk yV : Expr Γ (.list .nat)) (PlB Pl0 Bm Xm Ym : Expr Γ smT) : Expr Γ smT :=
  scompE S (append xk (append xV lB)) (append (append li lB) lL) (append yk (append yV zeroL))
    (scompE S (append (append li lB) lL) (append (append lj zeroL) lL) (append yk (append yV zeroL))
      (stransE S lj zeroL lL yk yV Pl0 Ym)
      (swrE S (append li lB) (append lj zeroL) lL (sbHatE S li lB lj Bm)))
    (sadjE S (append (append li lB) lL) (append xk (append xV lB)) (stransE S li lB lL xk xV PlB Xm))

/-- The program `sbTestE` evaluates to `Shape.sbTest` at the values of its arguments. -/
@[simp] theorem eval_sbTestE (li lB lj lL xk xV yk yV : Expr Γ (.list .nat)) (PlB Pl0 Bm Xm Ym : Expr Γ smT) :
    (sbTestE S li lB lj lL xk xV yk yV PlB Pl0 Bm Xm Ym).eval env =
      Shape.sbTest (S.eval env) (Shape.mvar (S.eval env)) (li.eval env) (lB.eval env) (lj.eval env)
        (lL.eval env) (xk.eval env) (xV.eval env) (yk.eval env) (yV.eval env) (PlB.eval env) (Pl0.eval env)
        (Bm.eval env) (Xm.eval env) (Ym.eval env) := by
  simp [sbTestE, Shape.sbTest]

/-- `Shape.spre`. -/
def spreE (li lm lm' lU lW xk xV yk yV : Expr Γ (.list .nat)) (Xm Ym Gm : Expr Γ smT) : Expr Γ smT :=
  scompE S (append xk (append xV lU)) (append (append xk xV) lU) (append yk (append yV lW))
    (scompE S (append (append xk xV) lU) (append (append li lm) lU) (append yk (append yV lW))
      (scompE S (append (append li lm) lU) (append li (append lm lU)) (append yk (append yV lW))
        (scompE S (append li (append lm lU)) (append li (append lm' lW)) (append yk (append yV lW))
          (scompE S (append li (append lm' lW)) (append (append li lm') lW) (append yk (append yV lW))
            (scompE S (append (append li lm') lW) (append (append yk yV) lW) (append yk (append yV lW))
              (sAE S yk yV lW)
              (swrE S (append li lm') (append yk yV) lW Ym))
            (sAIE S li lm' lW))
          (swlE S li (append lm lU) (append lm' lW) Gm))
        (sAE S li lm lU))
      (swrE S (append xk xV) (append li lm) lU (sadjE S (append li lm) (append xk xV) Xm)))
    (sAIE S xk xV lU)

/-- The program `spreE` evaluates to `Shape.spre` at the values of its arguments. -/
@[simp] theorem eval_spreE (li lm lm' lU lW xk xV yk yV : Expr Γ (.list .nat)) (Xm Ym Gm : Expr Γ smT) :
    (spreE S li lm lm' lU lW xk xV yk yV Xm Ym Gm).eval env =
      Shape.spre (S.eval env) (Shape.mvar (S.eval env)) (li.eval env) (lm.eval env) (lm'.eval env)
        (lU.eval env) (lW.eval env) (xk.eval env) (xV.eval env) (yk.eval env) (yV.eval env) (Xm.eval env)
        (Ym.eval env) (Gm.eval env) := by
  simp [spreE, Shape.spre]

/-- `Shape.spair`. -/
def spairE (li lB lB' lj lk : Expr Γ (.list .nat)) (Bm Bm' : Expr Γ smT) : Expr Γ smT :=
  scompE S (append li (append lB lB')) (append (append li lB) lB') (append lk zeroL)
    (scompE S (append (append li lB) lB') (append lj lB') (append lk zeroL)
      (scompE S (append lj lB') lk (append lk zeroL) (sruIE S lk) Bm')
      (swrE S (append li lB) lj lB' Bm))
    (sAIE S li lB lB')

/-- The program `spairE` evaluates to `Shape.spair` at the values of its arguments. -/
@[simp] theorem eval_spairE (li lB lB' lj lk : Expr Γ (.list .nat)) (Bm Bm' : Expr Γ smT) :
    (spairE S li lB lB' lj lk Bm Bm').eval env =
      Shape.spair (S.eval env) (Shape.mvar (S.eval env)) (li.eval env) (lB.eval env) (lB'.eval env)
        (lj.eval env) (lk.eval env) (Bm.eval env) (Bm'.eval env) := by
  simp [spairE, Shape.spair]

/-- `Shape.sstar`. -/
def sstarE (li lB lj : Expr Γ (.list .nat)) (Bm : Expr Γ smT) : Expr Γ smT :=
  scompE S (append lj zeroL) lj (append li lB) (sadjE S (append li lB) lj Bm) (sruE S lj)

/-- The program `sstarE` evaluates to `Shape.sstar` at the values of its arguments. -/
@[simp] theorem eval_sstarE (li lB lj : Expr Γ (.list .nat)) (Bm : Expr Γ smT) :
    (sstarE S li lB lj Bm).eval env = Shape.sstar (S.eval env) (Shape.mvar (S.eval env)) (li.eval env)
      (lB.eval env) (lj.eval env) (Bm.eval env) := by
  simp [sstarE, Shape.sstar]

/-- `Shape.sqmap`. -/
def sqmapE (lL lU lW : Expr Γ (.list .nat)) (PU PW F : Expr Γ smT) : Expr Γ smT :=
  scompE S (append lL lU) (append lU lL) (append lL lW)
    (scompE S (append lU lL) (append lW lL) (append lL lW) PW (swrE S lU lW lL F))
    (sadjE S (append lU lL) (append lL lU) PU)

/-- The program `sqmapE` evaluates to `Shape.sqmap` at the values of its arguments. -/
@[simp] theorem eval_sqmapE (lL lU lW : Expr Γ (.list .nat)) (PU PW F : Expr Γ smT) :
    (sqmapE S lL lU lW PU PW F).eval env = Shape.sqmap (S.eval env) (Shape.mvar (S.eval env)) (lL.eval env)
      (lU.eval env) (lW.eval env) (PU.eval env) (PW.eval env) (F.eval env) := by
  simp [sqmapE, Shape.sqmap]

/-- `Shape.sterm`. -/
def stermE (li lU lB lV lj : Expr Γ (.list .nat)) (Bm Sm : Expr Γ smT) : Expr Γ smT :=
  scompE S (append li lU) (append li (append lB lV)) (append lj lV)
    (scompE S (append li (append lB lV)) (append (append li lB) lV) (append lj lV)
      (swrE S (append li lB) lj lV Bm) (sAIE S li lB lV))
    (swlE S li lU (append lB lV) Sm)

/-- The program `stermE` evaluates to `Shape.sterm` at the values of its arguments. -/
@[simp] theorem eval_stermE (li lU lB lV lj : Expr Γ (.list .nat)) (Bm Sm : Expr Γ smT) :
    (stermE S li lU lB lV lj Bm Sm).eval env = Shape.sterm (S.eval env) (Shape.mvar (S.eval env))
      (li.eval env) (lU.eval env) (lB.eval env) (lV.eval env) (lj.eval env) (Bm.eval env) (Sm.eval env) := by
  simp [stermE, Shape.sterm]

end SymPlGH.Decision.Compile.Bal.Prog
