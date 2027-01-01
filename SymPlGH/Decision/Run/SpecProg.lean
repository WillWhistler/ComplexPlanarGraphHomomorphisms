module

public import SymPlGH.Decision.Run.SpecOut
public import SymPlGH.Decision.Run.SupportProg

/-!
# The specialization step as programs

The admissibility test `Spec.adm`, the certificate test
`Spec.valid` and the output `Spec.out` of the specialization step
(Lemma 18.4) are programs of the embedded language, hence computable
(`adm_computable`, `valid_computable`, `out_computable`). Each operation is a
closed program with its `eval` lemma; composite programs use the computable
pieces through `fn`.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Algorithm.Language Expr
  SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog

namespace Spec

namespace Prog

variable {Γ : List Ty}

/-- A computable function applied inside a program. -/
def fn {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Computable f) (a : Expr Γ σ) : Expr Γ τ :=
  .comp f hf a

/-- The program applying a computable function evaluates to the function at the value of its
    argument. -/
@[simp] theorem eval_fn {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Computable f) (a : Expr Γ σ)
    (env : Env Γ) : (fn f hf a).eval env = f (a.eval env) := rfl

/-- Certificates. -/
abbrev certT : Ty :=
  .prod (.prod .nat (.list .int)) (.prod (.list (.list .int)) (.prod (.list (.list .int)) (.list .bool)))

example : certT.denote = Cert := rfl

/-- Natural remainder. -/
def natMod (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) (· % ·) Primrec.nat_mod a b

/-- The program `natMod` evaluates to `(a.eval env : ℕ) % b.eval env`. -/
@[simp] theorem eval_natMod (env : Env Γ) (a b : Expr Γ .nat) :
    (natMod a b).eval env = (a.eval env : ℕ) % b.eval env := rfl

/-- Natural powers. -/
def natPow (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) (· ^ ·)
    (SymPlGH.Decision.PolynomialCertificates.pow_primrec Primrec.nat_mul) a b

/-- The program `natPow` evaluates to `(a.eval env : ℕ) ^ (b.eval env : ℕ)`. -/
@[simp] theorem eval_natPow (env : Env Γ) (a b : Expr Γ .nat) :
    (natPow a b).eval env = (a.eval env : ℕ) ^ (b.eval env : ℕ) := rfl

/-- The function `Nat.lcm` is primitive recursive. -/
theorem lcm_primrec : Primrec₂ Nat.lcm :=
  (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.fst Primrec.snd)
    (SymPlGH.Decision.natGcd_primrec.comp Primrec.fst Primrec.snd)).of_eq fun _ => rfl

/-- Least common multiple. -/
def natLcm (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) Nat.lcm lcm_primrec a b

/-- The program `natLcm` evaluates to `Nat.lcm (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_natLcm (env : Env Γ) (a b : Expr Γ .nat) :
    (natLcm a b).eval env = Nat.lcm (a.eval env) (b.eval env) := rfl

/-- `Int.natAbs`. -/
def natAbs (a : Expr Γ .int) : Expr Γ .nat :=
  .prim (σ := .int) (τ := .nat) Int.natAbs SymPlGH.Decision.intNatAbs_primrec a

/-- The program `natAbs` evaluates to `(a.eval env : ℤ).natAbs`. -/
@[simp] theorem eval_natAbs (env : Env Γ) (a : Expr Γ .int) :
    (natAbs a).eval env = (a.eval env : ℤ).natAbs := rfl

/-! ### Fractions -/

/-- `NumC.ofInt`. -/
def ofIntE (z : Expr Γ .int) : Expr Γ numT := .pair (cpInt z) (.const (CP.int 1))

/-- The program `ofIntE` evaluates to `NumC.ofInt (z.eval env)`. -/
@[simp] theorem eval_ofIntE (env : Env Γ) (z : Expr Γ .int) :
    (ofIntE z).eval env = NumC.ofInt (z.eval env) := rfl

/-- `NumC.npow`. -/
def npowP : Expr [.prod numT .nat] numT :=
  .fold (range (snd v0)) (.const NumC.one) (numMul v1 (fst v2))

/-- `NumC.npow` is computable as a function of the tuple of its arguments. -/
theorem npow_computable : Computable fun p : NumC × ℕ => NumC.npow p.1 p.2 :=
  (computable_closed npowP rfl).of_eq fun p => by simp [npowP, NumC.npow]

/-- `NumC.zpow`. -/
def zpowP : Expr [.prod numT .int] numT :=
  .cond (intLe (.const 0) (snd v0))
    (fn (σ := .prod numT .nat) _ npow_computable (.pair (fst v0) (natAbs (snd v0))))
    (fn (σ := .prod numT .nat) _ npow_computable (.pair (numInv (fst v0)) (natAbs (snd v0))))

/-- `NumC.zpow` is computable as a function of the tuple of its arguments. -/
theorem zpow_computable : Computable fun p : NumC × ℤ => NumC.zpow p.1 p.2 :=
  (computable_closed zpowP rfl).of_eq fun p => by
    simp only [zpowP, eval_cond, eval_intLe, eval_const, eval_snd, eval_v0, eval_fn, eval_pair,
      eval_fst, eval_natAbs, eval_numInv, NumC.zpow]
    by_cases h : 0 ≤ p.2 <;> simp [h]

/-- `NumC.prodRange n f`. -/
def prodRangeE (n : Expr Γ .nat) (f : Expr (.nat :: Γ) (.prod numT .int)) : Expr Γ numT :=
  .fold (range n) (.const NumC.one)
    (numMul v1 (fn (σ := .prod numT .int) _ zpow_computable f.weaken1))

/-- The program `prodRangeE` evaluates to `NumC.prodRange (n.eval env) fun i => f.eval (i, env)`. -/
@[simp] theorem eval_prodRangeE (env : Env Γ) (n : Expr Γ .nat)
    (f : Expr (.nat :: Γ) (.prod numT .int)) :
    (prodRangeE n f).eval env = NumC.prodRange (n.eval env) fun i => f.eval (i, env) := by
  simp [prodRangeE, NumC.prodRange]

/-- `NumC.horner`. -/
def hornerP : Expr [.prod (.list .int) numT] numT :=
  foldr (fst v0) (.const (NumC.ofInt 0)) (numAdd (ofIntE v0) (numMul (snd v2) v1))

/-- `NumC.horner` is computable as a function of the tuple of its arguments. -/
theorem horner_computable : Computable fun p : List ℤ × NumC => NumC.horner p.1 p.2 :=
  (computable_closed hornerP rfl).of_eq fun p => by simp [hornerP, NumC.horner]

/-! ### Codes -/

/-- The entry of index `i`. -/
def zP : Expr [.prod sheetT .nat] numT :=
  getD (getD (snd (snd (snd (fst v0)))) (natDiv (snd v0) (snd (fst (snd (fst v0))))) [])
    (natMod (snd v0) (snd (fst (snd (fst v0))))) (CP.int 0, CP.int 1)

/-- `z` is computable as a function of the tuple of its arguments. -/
theorem z_computable : Computable fun p : SheetCode × ℕ => p.1.z p.2 :=
  (computable_closed zP rfl).of_eq fun p => by
    simp [zP, SheetCode.z, SheetCode.entry, SheetCode.cols]

/-- `c.z i` in a program. -/
def zE (c : Expr Γ sheetT) (i : Expr Γ .nat) : Expr Γ numT :=
  fn (σ := .prod sheetT .nat) _ z_computable (.pair c i)

/-- The program `zE` evaluates to the generator of the code. -/
@[simp] theorem eval_zE (env : Env Γ) (c : Expr Γ sheetT) (i : Expr Γ .nat) :
    (zE c i).eval env = SheetCode.z (c.eval env) (i.eval env) := rfl

/-- The number of entries. -/
def sizeE (c : Expr Γ sheetT) : Expr Γ .nat := natMul (fst (fst (snd c))) (snd (fst (snd c)))

/-- The program `sizeE` evaluates to `SheetCode.size (c.eval env)`. -/
@[simp] theorem eval_sizeE (env : Env Γ) (c : Expr Γ sheetT) :
    (sizeE c).eval env = SheetCode.size (c.eval env) := rfl

/-- The described variables. -/
def varsE (c : Expr Γ sheetT) : Expr Γ (.list isoT) := fst (snd (snd c))

/-- The program `varsE` evaluates to `SheetCode.vars (c.eval env)`. -/
@[simp] theorem eval_varsE (env : Env Γ) (c : Expr Γ sheetT) :
    (varsE c).eval env = SheetCode.vars (c.eval env) := rfl

/-- `decideAt`. -/
def decideAtE (ds : Expr Γ (.list isoT)) (as : Expr Γ (.list atomT)) : Expr Γ .bool :=
  decideE (describeE ds (conjCodeE as))

/-- The program `decideAtE` evaluates to `decideAt (ds.eval env) (as.eval env)`. -/
@[simp] theorem eval_decideAtE (env : Env Γ) (ds : Expr Γ (.list isoT)) (as : Expr Γ (.list atomT)) :
    (decideAtE ds as).eval env = decideAt (ds.eval env) (as.eval env) := by
  simp [decideAtE, decideAt]

/-! ### The tests -/

/-- Variable `4`. -/
abbrev v4 {a b c d τ : Ty} : Expr (a :: b :: c :: d :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there .here))))

/-- The fifth variable of an environment evaluates to the fifth stored value. -/
@[simp] theorem eval_v4 {a b c d τ : Ty} (e : Env (a :: b :: c :: d :: τ :: Γ)) :
    (v4 : Expr (a :: b :: c :: d :: τ :: Γ) τ).eval e = e.2.2.2.2.1 := rfl

/-- `NumC.horner` in a program. -/
def hornerE (cs : Expr Γ (.list .int)) (w : Expr Γ numT) : Expr Γ numT :=
  fn (σ := .prod (.list .int) numT) _ horner_computable (.pair cs w)

/-- The program `hornerE` evaluates to `NumC.horner (cs.eval env) (w.eval env)`. -/
@[simp] theorem eval_hornerE (env : Env Γ) (cs : Expr Γ (.list .int)) (w : Expr Γ numT) :
    (hornerE cs w).eval env = NumC.horner (cs.eval env) (w.eval env) := rfl

/-- `boundAtoms`. -/
def boundAtomsP : Expr [.prod sheetT (.prod .nat (.list .int))] (.list atomT) :=
  flatMap (range (sizeE (fst v0)))
    (append
      (zeroAtomsE (fst (hornerE (concat (snd (snd v1)) (.const 1))
        (numMul (ofIntE (intOfNat (fst (snd v1)))) (zE (fst v1) v0)))))
      (zeroAtomsE (fst (hornerE (concat (snd (snd v1)) (.const 1))
        (numMul (ofIntE (intOfNat (fst (snd v1)))) (numInv (zE (fst v1) v0)))))))

/-- `boundAtoms` is computable as a function of the tuple of its arguments. -/
theorem boundAtoms_computable :
    Computable fun p : SheetCode × ℕ × List ℤ => boundAtoms p.1 p.2.1 p.2.2 :=
  (computable_closed boundAtomsP rfl).of_eq fun p => by simp [boundAtomsP, boundAtoms]

/-- A list matrix entry. -/
def mgetE (U : Expr Γ (.list (.list .int))) (i k : Expr Γ .nat) : Expr Γ .int :=
  getD (getD U i []) k 0

/-- The program `mgetE` evaluates to `mget (U.eval env) (i.eval env) (k.eval env)`. -/
@[simp] theorem eval_mgetE (env : Env Γ) (U : Expr Γ (.list (.list .int))) (i k : Expr Γ .nat) :
    (mgetE U i k).eval env = mget (U.eval env) (i.eval env) (k.eval env) := rfl

/-- `relN`. -/
def relNP : Expr [.prod sheetT (.list .int)] numT :=
  prodRangeE (sizeE (fst v0)) (.pair (zE (fst v1) v0) (getD (snd v1) v0 0))

/-- `relN` is computable as a function of the tuple of its arguments. -/
theorem relN_computable : Computable fun p : SheetCode × List ℤ => relN p.1 p.2 :=
  (computable_closed relNP rfl).of_eq fun p => by simp [relNP, relN]

/-- `colN`. -/
def colNP : Expr [.prod sheetT (.prod (.list (.list .int)) .nat)] numT :=
  prodRangeE (sizeE (fst v0)) (.pair (zE (fst v1) v0) (mgetE (fst (snd v1)) v0 (snd (snd v1))))

/-- `colN` is computable as a function of the tuple of its arguments. -/
theorem colN_computable :
    Computable fun p : SheetCode × List (List ℤ) × ℕ => colN p.1 p.2.1 p.2.2 :=
  (computable_closed colNP rfl).of_eq fun p => by simp [colNP, colN]

/-- `sumRange`. -/
def sumRangeE (n : Expr Γ .nat) (f : Expr (.nat :: Γ) .int) : Expr Γ .int :=
  .fold (range n) (.const 0) (intAdd v1 f.weaken1)

/-- The program `sumRangeE` evaluates to `sumRange (n.eval env) fun i => f.eval (i, env)`. -/
@[simp] theorem eval_sumRangeE (env : Env Γ) (n : Expr Γ .nat) (f : Expr (.nat :: Γ) .int) :
    (sumRangeE n f).eval env = sumRange (n.eval env) fun i => f.eval (i, env) := by
  simp [sumRangeE, sumRange]

/-- `mulOk`. -/
def mulOkP : Expr [.prod .nat (.prod (.list (.list .int)) (.list (.list .int)))] .bool :=
  all (range (fst v0)) (all (range (fst v1))
    (intEq (sumRangeE (fst v2) (intMul (mgetE (fst (snd v3)) v2 v0) (mgetE (snd (snd v3)) v0 v1)))
      (.cond (natEq v1 v0) (.const 1) (.const 0))))

/-- `mulOk` is computable as a function of the tuple of its arguments. -/
theorem mulOk_computable :
    Computable fun p : ℕ × List (List ℤ) × List (List ℤ) => mulOk p.1 p.2.1 p.2.2 :=
  (computable_closed mulOkP rfl).of_eq fun p => by
    simp only [mulOkP, mulOk, eval_all, eval_range, eval_fst, eval_snd, eval_v0, eval_v1,
      eval_v2, eval_v3, eval_intEq, eval_sumRangeE, eval_intMul, eval_mgetE, eval_cond,
      eval_natEq, eval_const]
    congr 1; funext i; congr 1; funext j
    by_cases h : i = j <;> simp [h]

/-- `fZero`. -/
def fZeroP : Expr [.prod .nat (.prod (.list (.list .int)) (.prod (.list .bool) (.list .int)))] .bool :=
  all (range (fst v0)) (or (not (getD (fst (snd (snd v1))) v0 false))
    (intEq (sumRangeE (fst v1) (intMul (mgetE (fst (snd v2)) v1 v0) (getD (snd (snd (snd v2))) v0 0)))
      (.const 0)))

/-- `fZero` is computable as a function of the tuple of its arguments. -/
theorem fZero_computable :
    Computable fun p : ℕ × List (List ℤ) × List Bool × List ℤ => fZero p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed fZeroP rfl).of_eq fun p => by simp [fZeroP, fZero]

/-- The box list of integer vectors unfolds as a recursion on the dimension. -/
theorem boxList_rec (H n : ℕ) : boxList H n = Nat.rec (motive := fun _ => List (List ℤ)) [[]]
    (fun _ acc => acc.flatMap fun v => (List.range (2 * H + 1)).map fun j : ℕ =>
      ((j : ℤ) - (H : ℤ)) :: v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [boxList, ih]

/-- `boxList`. -/
def boxListP : Expr [.prod .nat .nat] (.list (.list .int)) :=
  .natRec (snd v0) (.const [[]])
    (flatMap v1 (map (range (natAdd (natMul (.const 2) (fst v3)) (.const 1)))
      (cons (intSub (intOfNat v0) (intOfNat (fst v4)))
        v1)))

/-- `boxList` is computable as a function of the tuple of its arguments. -/
theorem boxList_computable : Computable fun p : ℕ × ℕ => boxList p.1 p.2 :=
  (computable_closed boxListP rfl).of_eq fun p => by
    simp [boxListP, boxList_rec]

/-- A left fold of additions is the start plus the sum of the images. -/
theorem foldl_add_map {α : Type} (f : α → ℕ) (a : ℕ) (l : List α) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- A left fold of multiplications is the start times the product of the images. -/
theorem foldl_mul_map {α : Type} (f : α → ℕ) (a : ℕ) (l : List α) :
    l.foldl (fun acc x => acc * f x) a = a * (l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

/-- `cauchy`. -/
def cauchyP : Expr [.list .int] .nat :=
  natAdd (.const 1) (.fold v0 (.const 0) (natAdd v1 (natAbs v0)))

/-- The function `cauchy` is computable. -/
theorem cauchy_computable : Computable cauchy :=
  (computable_closed cauchyP rfl).of_eq fun cs => by
    simp [cauchyP, cauchy, foldl_add_map]

/-- `degBound`. -/
def degBoundP : Expr [.list isoT] .nat :=
  natMul (.const 2) (.fold v0 (.const 1) (natMul v1 (length (fst v0))))

/-- The function `degBound` is computable. -/
theorem degBound_computable : Computable degBound :=
  (computable_closed degBoundP rfl).of_eq fun ds => by
    simp [degBoundP, degBound, foldl_mul_map]

/-- `torsionExp`. -/
def torsionExpP : Expr [.nat] .nat :=
  .fold (map (range (natMul (.const 2) v0)) (natAdd v0 (.const 1))) (.const 1) (natLcm v1 v0)

/-- The function `torsionExp` is computable. -/
theorem torsionExp_computable : Computable torsionExp :=
  (computable_closed torsionExpP rfl).of_eq fun D => by
    simp [torsionExpP, torsionExp]

/-- `boxH`. -/
def boxHP : Expr [.prod sheetT (.prod .nat (.list .int))] .nat :=
  natPow (natAdd (natMul (.const 2)
      (natPow (natMax (fst (snd v0)) (fn _ cauchy_computable (snd (snd v0)))) (sizeE (fst v0))))
      (.const 1))
    (fn _ degBound_computable (varsE (fst v0)))

/-- `boxH` is computable as a function of the tuple of its arguments. -/
theorem boxH_computable : Computable fun p : SheetCode × ℕ × List ℤ => boxH p.1 p.2.1 p.2.2 :=
  (computable_closed boxHP rfl).of_eq fun p => by simp [boxHP, boxH, bound]

/-- `tExp`. -/
theorem tExp_computable : Computable tExp :=
  (torsionExp_computable.comp (degBound_computable.comp
    (Computable.fst.comp (Computable.snd.comp Computable.snd)))).of_eq fun _ => rfl

/-- `valid`. -/
def validP : Expr [.prod sheetT certT] .bool :=
  and (and (and (and (natLt (.const 0) (fst (fst (snd v0))))
    (decideAtE (varsE (fst v0)) (fn (σ := .prod sheetT (.prod .nat (.list .int))) _
      boundAtoms_computable (.pair (fst v0) (fst (snd v0))))))
    (fn (σ := .prod .nat (.prod (.list (.list .int)) (.list (.list .int)))) _ mulOk_computable
      (.pair (sizeE (fst v0)) (.pair (fst (snd (snd v0))) (fst (snd (snd (snd v0))))))))
    (all (fn (σ := .prod .nat .nat) _ boxList_computable
        (.pair (fn (σ := .prod sheetT (.prod .nat (.list .int))) _ boxH_computable
          (.pair (fst v0) (fst (snd v0)))) (sizeE (fst v0))))
      (or (fn (σ := .prod .nat (.prod (.list (.list .int)) (.prod (.list .bool) (.list .int)))) _
          fZero_computable (.pair (sizeE (fst v1)) (.pair (fst (snd (snd (snd v1))))
            (.pair (snd (snd (snd (snd v1)))) v0))))
        (not (decideAtE (varsE (fst v1)) (eqAtomsE
          (fn (σ := .prod sheetT (.list .int)) _ relN_computable (.pair (fst v1) v0))
          (.const NumC.one)))))))
    (all (range (sizeE (fst v0)))
      (or (getD (snd (snd (snd (snd v1)))) v0 false)
        (decideAtE (varsE (fst v1)) (eqAtomsE
          (fn (σ := .prod numT .nat) _ npow_computable
            (.pair (fn (σ := .prod sheetT (.prod (.list (.list .int)) .nat)) _ colN_computable
              (.pair (fst v1) (.pair (fst (snd (snd v1))) v0)))
              (fn _ tExp_computable (fst v1))))
          (.const NumC.one)))))

/-- `valid` is computable as a function of the tuple of its arguments. -/
theorem valid_computable : Computable fun p : SheetCode × Cert => valid p.1 p.2 :=
  (computable_closed validP rfl).of_eq fun p => by simp [validP, valid]; rfl

/-- `admCode`. -/
def admCodeP : Expr [sheetT] (.list tokenT) :=
  cons (.const ((1, noAtom) : Token)) (flatMap (range (sizeE v0))
    (append (append (append (conjCodeE (zeroAtomsE (snd (zE v1 v0))))
      (.const ([(5, noAtom), (3, noAtom)] : List Token)))
      (conjCodeE (zeroAtomsE (fst (zE v1 v0)))))
      (.const ([(5, noAtom), (3, noAtom)] : List Token))))

/-- The function `adm` is computable. -/
theorem adm_computable : Computable adm :=
  ((computable_closed (decideE (describeE (varsE v0) (call admCodeP v0))) rfl).of_eq fun c => by
    simp [admCodeP, adm, admCode])

/-! ### The output -/

/-- `genN`. -/
def genNP : Expr [.prod sheetT (.prod (.list (.list .int)) (.prod (.list .bool) .nat))] numT :=
  .cond (getD (fst (snd (snd v0))) (snd (snd (snd v0))) false)
    (ofIntE (intOfNat (natAdd (natPow (.const 2) (natPow (.const 2) (snd (snd (snd v0)))))
      (.const 1))))
    (fn (σ := .prod sheetT (.prod (.list (.list .int)) .nat)) _ colN_computable
      (.pair (fst v0) (.pair (fst (snd v0)) (snd (snd (snd v0))))))

/-- `genN` is computable as a function of the tuple of its arguments. -/
theorem genN_computable :
    Computable fun p : SheetCode × List (List ℤ) × List Bool × ℕ => genN p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed genNP rfl).of_eq fun p => by
    simp only [genNP, genN, eval_cond, eval_getD, eval_fst, eval_snd, eval_v0, eval_ofIntE,
      eval_intOfNat, eval_natAdd, eval_natPow, eval_const, eval_fn, eval_pair]
    cases h : p.2.2.1.getD p.2.2.2 false <;> simp [target, Nat.fermatNumber]

/-- `specN`. -/
def specNP : Expr [.prod sheetT (.prod certT .nat)] numT :=
  prodRangeE (sizeE (fst v0)) (.pair
    (fn (σ := .prod sheetT (.prod (.list (.list .int)) (.prod (.list .bool) .nat))) _ genN_computable
      (.pair (fst v1) (.pair (fst (snd (fst (snd v1)))) (.pair (snd (snd (snd (fst (snd v1))))) v0))))
    (mgetE (fst (snd (snd (fst (snd v1))))) v0 (snd (snd v1))))

/-- `specN` is computable as a function of the tuple of its arguments. -/
theorem specN_computable : Computable fun p : SheetCode × Cert × ℕ => specN p.1 p.2.1 p.2.2 :=
  (computable_closed specNP rfl).of_eq fun p => by simp [specNP, specN]

/-- `out`. -/
def outP : Expr [.prod sheetT certT] sheetT :=
  .pair (fst (fst v0)) (.pair (.pair (fst (fst (snd (fst v0)))) (snd (fst (snd (fst v0)))))
    (.pair (varsE (fst v0)) (map (range (fst (fst (snd (fst v0)))))
      (map (range (snd (fst (snd (fst v1)))))
        (fn (σ := .prod sheetT (.prod certT .nat)) _ specN_computable
          (.pair (fst v2) (.pair (snd v2) (natAdd (natMul v1 (snd (fst (snd (fst v2))))) v0))))))))

/-- `out` is computable as a function of the tuple of its arguments. -/
theorem out_computable : Computable fun p : SheetCode × Cert => out p.1 p.2 :=
  (computable_closed outP rfl).of_eq fun p => by
    simp [outP, out, SheetCode.rows, SheetCode.cols, SheetCode.vars]

end Prog

end Spec

end SymPlGH.Decision.Run
