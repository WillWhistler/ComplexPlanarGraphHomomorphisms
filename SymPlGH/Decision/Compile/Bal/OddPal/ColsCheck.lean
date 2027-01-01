module

public import SymPlGH.Decision.Compile.Bal.ColsSpec
public import SymPlGH.Decision.Compile.Bal.OddPal.Prog
public import SymPlGH.Decision.Compile.Bal.OddRows
public import SymPlGH.Decision.Lists
public import SymPlGH.Decision.Mixed.Pairs

/-!
# The checks of the odd cyclic branch on certificates in column form

Sections 43 and 44: the two carrier letters are `V = V_{L,1}` and `V^∨ = V_{L,-1}`, and each original letter is
encoded in `V^k` by an isometry `ι` into a word on this alphabet of carriers with coordinate duals; the primitive
states are the empty state and `σ_p = (1 ⊗ ι_Y p ι_X^*) cup`, and the columns are `j(σ)` for each primitive state,
the empty one included, and `Σ_i j(e_i) ⋆ r_c ⋆ j(e_i^∨)` for each `c` and each oriented carrier letter `Y`, with
the coordinate cup on `Y Y^∨`. The literal letters are the carriers `V` (index
`0`) and `V^∨` (index `1`). The sort `(shore, charge)` of index `sortIdx` is encoded in `V^k` (`sortKi`) by the slot
that follows the palette at its index (the encoding slots, supplied by the certificate). The checks of the branch
(`oddColsCheck`):

* `oddLeafD`, with `leafOKC`: the leaf rows of the primitive states, as token expressions: the encoded state
  `ι_Y σ_k` of every palette slot `k`, the bent encoding `(1 ⊗ σ_k^* ι_Y^*) cup` of its adjoint and the bent
  encoding `(1 ⊗ ι_i ι_i^*) cup` of the identity of every sort, with the nested carrier cup (`cupTok`, `bendTok`);
* `oddCupsOK`: the carrier cups, the palette cups of `V_{L,1}` on `V V^∨` and of `V_{L,-1}` on `V^∨ V`;
* `oddSortsOK`: the layout lists the two carriers;
* `oddTestedOK`: the tested literal word is `V^{2h}`, the encoding of `V_{L,0} V_{L,0}`.

The pull back of the tested word (`oddPull`) is `ι_{L,0} ⊗ ι_{L,0}` with the size of `V_{L,0} V_{L,0}`. The checks
are programs of the embedded language (`oddColsCheck_computable`); with them, the data of the branch in column form
(`oddColsData`).
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.Cols

/-! ### The checks -/

/-- The index of a sort `(shore, charge)` among the literal letters of a layout: the charge on the left shore, `h`
plus the charge on the right shore. -/
def sortIdx (h : ℕ) (p : Bool × ℕ) : ℕ := (bif p.1 then h else 0) + p.2

/-- **The literal word of a generator code**: the indices of the sorts of the word of its primitive state. -/
def genW (h : ℕ) (e : OCode) : List ℕ := ((OGen.ofCode e).sorts h).map (sortIdx h)

/-- The generator code of a palette slot. -/
def genAt (cc : CycCode) (k : ℕ) : OCode := (oddGensC cc).getD k (0, false, 0, 0, [])

/-- **The power of the sort of index `i`** (Section 44: each original letter is encoded in `V^k`): `k ∈ {1, …, h}` with
`k ≡ u` mod `h` for the sort `V_{L,u}` (index `u`) and `-k ≡ u` mod `h` for the sort `V_{R,u}` (index `h + u`). -/
def sortKi (h i : ℕ) : ℕ := if i < h then (if i = 0 then h else i) else (if i = h then h else 2 * h - i)

/-- **The tokens of the tensor encoding of a list of sorts** (by index), the encoding slot of the sort of index `i`
being `base + i`: `ι_{i₁} ⊗ (ι_{i₂} ⊗ (⋯ ⊗ 1))`. -/
def iotaTok (base : ℕ) (l : List ℕ) : List MTok :=
  l.foldr (fun i t => [(0, base + i, 0)] ++ t ++ [(3, 0, 0)]) [(1, 1, 0)]

/-- The number of carrier letters of the encoding of a list of sorts (by index). -/
def nKs (h : ℕ) (l : List ℕ) : ℕ := l.foldr (fun i n => sortKi h i + n) 0

/-- **The tokens of the nested carrier cup** on `(V^∨)^n V^n`, from the slot `c` of the cup on `V^∨ V`:
`cup_0 = 1`, `cup_{n+1} = (1_q ⊗ cup_n ⊗ 1_q) cup`; the tokens of the nested coordinate cup (`OrdPal.nestTok`). -/
abbrev cupTok (q c : ℕ) : ℕ → List MTok := OrdPal.nestTok q c

/-- **The tokens of a bent map** (Theorem 43.4, `σ_p = (1 ⊗ ι_Y p ι_X^*) cup`): the map with the
tokens `f` from `n` carrier
letters, bent by the nested carrier cup. -/
def bendTok (q c n : ℕ) (f : List MTok) : List MTok :=
  [(1, q ^ n, 0)] ++ f ++ [(3, 0, 0)] ++ cupTok q c n ++ [(2, 0, 0)]

/-- The leaf of the encoded state of a palette slot `k` whose generator has the sorts of indices `gw`: `ι_Y σ_k` on
`V^m`. -/
def leafSt (base h k : ℕ) (gw : List ℕ) : List MTok × List ℕ :=
  (iotaTok base gw ++ [(0, k, 0), (2, 0, 0)], List.replicate (nKs h gw) 0)

/-- The leaf of the bent encoded adjoint of a palette slot `k`: `(1 ⊗ σ_k^* ι_Y^*) cup` on `(V^∨)^m`. -/
def leafAdj (base h q k : ℕ) (gw : List ℕ) : List MTok × List ℕ :=
  (bendTok q (h - 1) (nKs h gw) ([(0, k, 0), (4, 0, 0)] ++ iotaTok base gw ++ [(4, 0, 0), (2, 0, 0)]),
    List.replicate (nKs h gw) 1)

/-- The leaf of the bent encoded identity of the sort of index `i`: `(1 ⊗ ι_i ι_i^*) cup` on `(V^∨)^k V^k`. -/
def leafId (base h q i : ℕ) : List MTok × List ℕ :=
  (bendTok q (h - 1) (sortKi h i) [(0, base + i, 0), (0, base + i, 0), (4, 0, 0), (2, 0, 0)],
    List.replicate (sortKi h i) 1 ++ List.replicate (sortKi h i) 0)

/-- **The leaf rows of the odd branch** (Sections 43 and 44, the primitive states encoded through the carriers
`V = 0`, `V^∨ = 1`): for every palette slot its encoded state and the bent encoding of its adjoint, and for every sort
the bent encoding of its identity; the encoding slots follow the palette. -/
def oddLeafD (cc : CycCode) : List (List MTok × List ℕ) :=
  (List.range (oddGensC cc).length).map (fun k =>
      leafSt (oddGensC cc).length (2 ^ (cc.1 + 1)) k (genW (2 ^ (cc.1 + 1)) (genAt cc k))) ++
    (List.range (oddGensC cc).length).map (fun k =>
      leafAdj (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc) k (genW (2 ^ (cc.1 + 1)) (genAt cc k))) ++
    (List.range (2 * 2 ^ (cc.1 + 1))).map (leafId (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc))

/-- **The pull back of the tested word** (Section 44: `ι_β^*`, both letters pulled back before the scalar
test): the tokens of `ι_{L,0} ⊗ ι_{L,0}` and the size of `V_{L,0} V_{L,0}`. -/
def oddPull (cc : CycCode) : List MTok × ℕ :=
  (iotaTok (oddGensC cc).length [0, 0], (cc.2.2.1 ^ repDeg cc) ^ 2)

/-- A cup `(slot, literal letter, dual literal letter)` is listed. -/
def cupListed (cups : List (ℕ × ℕ × ℕ)) (k a b : ℕ) : Bool :=
  cups.any fun cu => decide (cu.1 = k) && decide (cu.2.1 = a) && decide (cu.2.2 = b)

/-- **The carrier cups are listed** (Section 43: each oriented carrier letter `Y`, with the coordinate cup on `Y Y^∨`):
the cup of `V_{L,1}` on `V V^∨` and the cup of `V_{L,-1}` on `V^∨ V`, at their slots at the head of the palette. -/
def oddCupsOK (cc : CycCode) (lay : ColsLayout) : Bool :=
  cupListed lay.1.2.2.1 1 0 1 && cupListed lay.1.2.2.1 (2 ^ (cc.1 + 1) - 1) 1 0

/-- **The carriers are literal letters of the layout**: the layout lists a word and an encoding slot for `V` and for
`V^∨`. -/
def oddSortsOK (lay : ColsLayout) : Bool := decide (2 ≤ lay.1.2.2.2.2.length)

/-- **The tested literal word is `V^{2h}`**, the encoding of `V_{L,0} V_{L,0}` (Section 44: encoded by `2h` copies of
`V`). -/
def oddTestedOK (cc : CycCode) (lay : ColsLayout) : Bool :=
  decide (lay.2.2.1.length = 2 * 2 ^ (cc.1 + 1)) && lay.2.2.1.all fun i => decide (i = 0)

/-- **The checks of the odd cyclic branch on a layout in column form** (Section 43 at the palette of a cyclic datum,
encoded through the carriers): the leaf rows of the primitive states, the carrier cups, the carriers and the tested
literal word. -/
def oddColsCheck (cc : CycCode) (s : Shape) (lay : ColsLayout) : Bool :=
  leafOKC s lay (oddLeafD cc) && oddCupsOK cc lay && oddSortsOK lay && oddTestedOK cc lay

/-! ### Primitive recursion of the token lists -/

section PrimrecTok

open Primrec

/-- The function `sortKi` is primitive recursive. -/
theorem sortKi_primrec : Primrec₂ sortKi :=
  Primrec.ite (nat_lt.comp snd fst) (Primrec.ite (Primrec.eq.comp snd (const 0)) fst snd)
    (Primrec.ite (Primrec.eq.comp snd fst) fst (nat_sub.comp (nat_mul.comp (const 2) fst) snd))

/-- The function `iotaTok` is primitive recursive. -/
theorem iotaTok_primrec : Primrec₂ iotaTok := by
  have h := Primrec.list_foldr (f := fun x : ℕ × List ℕ => x.2) (g := fun _ => ([(1, 1, 0)] : List MTok))
    (h := fun x p => [(0, x.1 + p.1, 0)] ++ p.2 ++ [((3, 0, 0) : MTok)]) snd (const _)
    (list_append.comp (list_append.comp (pr_cons (pr_tok (const 0) (nat_add.comp (fst.comp fst) (fst.comp snd))
      (const 0)) pr_nil) (snd.comp snd)) (const _)).to₂
  exact h.of_eq fun _ => rfl

/-- The function `nKs` is primitive recursive. -/
theorem nKs_primrec : Primrec₂ nKs := by
  have h := Primrec.list_foldr (f := fun x : ℕ × List ℕ => x.2) (g := fun _ => 0)
    (h := fun x p => sortKi x.1 p.1 + p.2) snd (const 0)
    (nat_add.comp (sortKi_primrec.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact h.of_eq fun _ => rfl

/-- `cupTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem cupTok_primrec : Primrec fun x : (ℕ × ℕ) × ℕ => cupTok x.1.1 x.1.2 x.2 :=
  OrdPal.nestTok_primrec

/-- `bendTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem bendTok_primrec : Primrec fun x : ((ℕ × ℕ) × ℕ) × List MTok => bendTok x.1.1.1 x.1.1.2 x.1.2 x.2 :=
  list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (pr_cons (pr_tok (const 1) (nat_pow.comp (fst.comp (fst.comp fst)) (snd.comp fst)) (const 0)) pr_nil) snd)
    (const [((3, 0, 0) : MTok)])) (cupTok_primrec.comp fst)) (const [((2, 0, 0) : MTok)])

/-- `leafSt` is primitive recursive as a function of the tuple of its arguments. -/
theorem leafSt_primrec : Primrec fun x : (ℕ × ℕ × ℕ) × List ℕ => leafSt x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  Primrec.pair (list_append.comp (iotaTok_primrec.comp (fst.comp fst) snd)
      (pr_cons (pr_tok (const 0) (snd.comp (snd.comp fst)) (const 0)) (const [((2, 0, 0) : MTok)])))
    (Primrec.list_replicate.comp (nKs_primrec.comp (fst.comp (snd.comp fst)) snd) (const 0))

/-- `leafAdj` is primitive recursive as a function of the tuple of its arguments. -/
theorem leafAdj_primrec :
    Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × List ℕ => leafAdj x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  have hn := nKs_primrec.comp (fst.comp (snd.comp (fst : Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × List ℕ => x.1))) snd
  have hf : Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      [(0, x.1.2.2.2, 0), ((4, 0, 0) : MTok)] ++ iotaTok x.1.1 x.2 ++ [(4, 0, 0), (2, 0, 0)] :=
    list_append.comp (list_append.comp
      (pr_cons (pr_tok (const 0) (snd.comp (snd.comp (snd.comp fst))) (const 0)) (const [((4, 0, 0) : MTok)]))
      (iotaTok_primrec.comp (fst.comp fst) snd)) (const _)
  have hb := bendTok_primrec.comp (Primrec.pair (Primrec.pair (Primrec.pair
    (fst.comp (snd.comp (snd.comp fst))) (nat_sub.comp (fst.comp (snd.comp fst)) (const 1))) hn) hf)
  exact (Primrec.pair hb (Primrec.list_replicate.comp hn (const 1))).of_eq fun _ => rfl

/-- `leafId` is primitive recursive as a function of the tuple of its arguments. -/
theorem leafId_primrec : Primrec fun x : ℕ × ℕ × ℕ × ℕ => leafId x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hk := sortKi_primrec.comp (fst.comp snd) (snd.comp (snd.comp (snd : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2)))
  have hi : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.1 + x.2.2.2 := nat_add.comp fst (snd.comp (snd.comp snd))
  have hf : Primrec fun x : ℕ × ℕ × ℕ × ℕ =>
      ([(0, x.1 + x.2.2.2, 0), (0, x.1 + x.2.2.2, 0), (4, 0, 0), (2, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (const 0) hi (const 0)) (pr_cons (pr_tok (const 0) hi (const 0)) (const _))
  have hb := bendTok_primrec.comp (Primrec.pair (Primrec.pair (Primrec.pair (fst.comp (snd.comp snd))
    (nat_sub.comp (fst.comp snd) (const 1))) hk) hf)
  exact (Primrec.pair hb (list_append.comp (Primrec.list_replicate.comp hk (const 1))
    (Primrec.list_replicate.comp hk (const 0)))).of_eq fun _ => rfl

end PrimrecTok

/-! ### The checks as programs -/

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Compile.Bal.Prog (mtokT shapeT)

variable {Γ : List Ty}

/-- Images. -/
abbrev imageT : Ty := .prod .nat (.prod .nat (.prod (.list .nat) (.list .nat)))
/-- Rows in column form. -/
abbrev colRowT : Ty := .prod (.list mtokT) (.prod (.list .nat) (.list (.prod .nat .nat)))
/-- **Layouts in column form.** -/
abbrev colsLayT : Ty :=
  .prod (.prod .nat (.prod .nat (.prod (.list (.prod .nat (.prod .nat .nat)))
      (.prod (.list .nat) (.list (.prod (.list .nat) .nat))))))
    (.prod (.list (.prod .nat (.list .nat))) (.prod (.list .nat) (.prod (.list imageT) (.list colRowT))))

example : colsLayT.denote = ColsLayout := rfl

/-- `OGen.sorts h` of a generator code, on `(h, code)`. -/
def sortsP : Expr [.prod .nat ocT] (.list (.prod .bool .nat)) :=
  .cond (natEq (fst (snd v0)) (.const 0))
    (cons (.pair (fst (snd (snd v0))) (natMod (fst (snd (snd (snd v0)))) (fst v0)))
      (cons (.pair (fst (snd (snd v0)))
        (natMod (natSub (fst v0) (natMod (fst (snd (snd (snd v0)))) (fst v0))) (fst v0))) nil))
  (.cond (natEq (fst (snd v0)) (.const 1)) (.const [(false, 0)])
  (.cond (natEq (fst (snd v0)) (.const 2))
    (cons (.pair (fst (snd (snd v0)))
        (natMod (natSub (fst v0) (natMod (fst (snd (snd (snd (snd v0))))) (fst v0))) (fst v0)))
      (cons (.pair (fst (snd (snd v0)))
          (natMod (natSub (fst v0) (natMod (fst (snd (snd (snd v0)))) (fst v0))) (fst v0)))
        (cons (.pair (fst (snd (snd v0)))
          (natMod (natAdd (fst (snd (snd (snd v0)))) (fst (snd (snd (snd (snd v0)))))) (fst v0))) nil)))
  (.cond (natEq (fst (snd v0)) (.const 3))
    (cons (.pair (fst (snd (snd v0)))
      (natMod (natSub (fst v0) (natMod (fst (snd (snd (snd v0)))) (fst v0))) (fst v0))) nil)
  (.cond (natEq (fst (snd v0)) (.const 4))
    (cons (.pair (.const false) (natMod (.const 1) (fst v0)))
      (cons (.pair (.const true) (natMod (.const 1) (fst v0))) nil))
  (.cond (natEq (fst (snd v0)) (.const 5))
    (cons (.pair (.const true) (natMod (.const 1) (fst v0)))
      (cons (.pair (.const false) (natMod (.const 1) (fst v0))) nil))
  (.cond (natEq (fst (snd v0)) (.const 6))
    (cons (.pair (.const true) (natMod (natSub (fst v0) (natMod (.const 1) (fst v0))) (fst v0)))
      (cons (.pair (.const false) (natMod (natSub (fst v0) (natMod (.const 1) (fst v0))) (fst v0))) nil))
    (cons (.pair (.const false) (natMod (natSub (fst v0) (natMod (.const 1) (fst v0))) (fst v0)))
      (cons (.pair (.const true) (natMod (natSub (fst v0) (natMod (.const 1) (fst v0))) (fst v0))) nil))))))))

/-- `OGen.ofCode` is computable as a function of the tuple of its arguments. -/
theorem sorts_computable : Computable fun x : ℕ × OCode => (OGen.ofCode x.2).sorts x.1 :=
  (computable_closed sortsP rfl).of_eq fun x => by
    rcases x with ⟨h, k, s, u, u', f⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [sortsP, OGen.ofCode, OGen.sorts]

/-- `OGen.sorts h` of a generator code. -/
def sortsE (h : Expr Γ .nat) (e : Expr Γ ocT) : Expr Γ (.list (.prod .bool .nat)) :=
  fn (σ := .prod .nat ocT) _ sorts_computable (.pair h e)

/-- The program `sortsE` evaluates to `(OGen.ofCode (e.eval env)).sorts (h.eval env)`. -/
@[simp] theorem eval_sortsE (env : Env Γ) (h : Expr Γ .nat) (e : Expr Γ ocT) :
    (sortsE h e).eval env = (OGen.ofCode (e.eval env)).sorts (h.eval env) := rfl

/-- `genW` on `(h, code)`. -/
def genWP : Expr [.prod .nat ocT] (.list .nat) :=
  map (sortsE (fst v0) (snd v0)) (natAdd (.cond (fst v0) (fst v1) (.const 0)) (snd v0))

/-- `genW` is computable as a function of the tuple of its arguments. -/
theorem genW_computable : Computable fun x : ℕ × OCode => genW x.1 x.2 :=
  (computable_closed genWP rfl).of_eq fun x => by
    simp [genWP, genW, sortIdx]

/-- `genW`. -/
def genWE (h : Expr Γ .nat) (e : Expr Γ ocT) : Expr Γ (.list .nat) :=
  fn (σ := .prod .nat ocT) _ genW_computable (.pair h e)

/-- The program `genWE` evaluates to `genW (h.eval env) (e.eval env)`. -/
@[simp] theorem eval_genWE (env : Env Γ) (h : Expr Γ .nat) (e : Expr Γ ocT) :
    (genWE h e).eval env = genW (h.eval env) (e.eval env) := rfl

/-- The period `h = 2^{t+1}` of a cyclic datum. -/
def periodE (cc : Expr Γ cycT) : Expr Γ .nat := natPow (.const 2) (natAdd (fst cc) (.const 1))

/-- The program `periodE` evaluates to `2 ^ ((cc.eval env : CycCode).1 + 1)`. -/
@[simp] theorem eval_periodE (env : Env Γ) (cc : Expr Γ cycT) :
    (periodE cc).eval env = 2 ^ ((cc.eval env : CycCode).1 + 1) := rfl

/-- The generator codes of the palette. -/
def gensE (cc : Expr Γ cycT) : Expr Γ (.list ocT) := fn _ oddGensC_computable cc

/-- The program `gensE` evaluates to `oddGensC (cc.eval env)`. -/
@[simp] theorem eval_gensE (env : Env Γ) (cc : Expr Γ cycT) : (gensE cc).eval env = oddGensC (cc.eval env) := rfl

/-- The number of colours of the replica of a cyclic datum: `n^4`. -/
def colsE (cc : Expr Γ cycT) : Expr Γ .nat := natPow (fst (snd (snd cc))) (.const 4)

/-- The program `colsE` evaluates to `(cc.eval env : CycCode).2.2.1 ^ repDeg (cc.eval env)`. -/
@[simp] theorem eval_colsE (env : Env Γ) (cc : Expr Γ cycT) :
    (colsE cc).eval env = (cc.eval env : CycCode).2.2.1 ^ repDeg (cc.eval env) := rfl

/-- Leaves. -/
abbrev leafT : Ty := .prod (.list mtokT) (.list .nat)

/-- `oddLeafD`. -/
def oddLeafDP : Expr [cycT] (.list leafT) :=
  append (append
    (map (range (length (gensE v0)))
      (.prim (σ := .prod (.prod .nat (.prod .nat .nat)) (.list .nat)) (τ := leafT)
        (fun x => leafSt x.1.1 x.1.2.1 x.1.2.2 x.2) leafSt_primrec
        (.pair (.pair (length (gensE v1)) (.pair (periodE v1) v0))
          (genWE (periodE v1) (getD (gensE v1) v0 (0, false, 0, 0, []))))))
    (map (range (length (gensE v0)))
      (.prim (σ := .prod (.prod .nat (.prod .nat (.prod .nat .nat))) (.list .nat)) (τ := leafT)
        (fun x => leafAdj x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) leafAdj_primrec
        (.pair (.pair (length (gensE v1)) (.pair (periodE v1) (.pair (colsE v1) v0)))
          (genWE (periodE v1) (getD (gensE v1) v0 (0, false, 0, 0, [])))))))
    (map (range (natMul (.const 2) (periodE v0)))
      (.prim (σ := .prod .nat (.prod .nat (.prod .nat .nat))) (τ := leafT)
        (fun x => leafId x.1 x.2.1 x.2.2.1 x.2.2.2) leafId_primrec
        (.pair (length (gensE v1)) (.pair (periodE v1) (.pair (colsE v1) v0)))))

/-- The program applying a primitive recursive function evaluates to the function at the value of
    its argument. -/
theorem eval_primE {σ τ : Ty} (f : σ.denote → τ.denote) (hf : Primrec f) (a : Expr Γ σ) (env : Env Γ) :
    (Expr.prim f hf a).eval env = f (a.eval env) := rfl

/-- The function `oddLeafD` is computable. -/
theorem oddLeafD_computable : Computable oddLeafD :=
  (computable_closed oddLeafDP rfl).of_eq fun x => by
    simp [oddLeafDP, oddLeafD, genAt, eval_primE]

/-- `cupListed` on `(cups, k, a, b)`. -/
def cupListedP : Expr [.prod (.list (.prod .nat (.prod .nat .nat))) (.prod .nat (.prod .nat .nat))] .bool :=
  any (fst v0) (and (and (natEq (fst v0) (fst (snd v1))) (natEq (fst (snd v0)) (fst (snd (snd v1)))))
    (natEq (snd (snd v0)) (snd (snd (snd v1)))))

/-- `cupListed` is computable as a function of the tuple of its arguments. -/
theorem cupListed_computable :
    Computable fun x : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => cupListed x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (computable_closed cupListedP rfl).of_eq fun x => by
    simp [cupListedP, cupListed]
    rfl

/-- The cups of a layout. -/
def cupsE (lay : Expr Γ colsLayT) : Expr Γ (.list (.prod .nat (.prod .nat .nat))) := fst (snd (snd (fst lay)))

/-- The literal letters of a layout: the word and the encoding slot of each. -/
def encLE (lay : Expr Γ colsLayT) : Expr Γ (.list (.prod (.list .nat) .nat)) := snd (snd (snd (snd (fst lay))))

/-- `oddCupsOK` on `(cc, lay)`. -/
def oddCupsOKP : Expr [.prod cycT colsLayT] .bool :=
  and (fn (σ := .prod (.list (.prod .nat (.prod .nat .nat))) (.prod .nat (.prod .nat .nat))) _ cupListed_computable
      (.pair (cupsE (snd v0)) (.pair (.const 1) (.pair (.const 0) (.const 1)))))
    (fn (σ := .prod (.list (.prod .nat (.prod .nat .nat))) (.prod .nat (.prod .nat .nat))) _ cupListed_computable
      (.pair (cupsE (snd v0)) (.pair (natSub (periodE (fst v0)) (.const 1)) (.pair (.const 1) (.const 0)))))

/-- `oddCupsOK` is computable as a function of the tuple of its arguments. -/
theorem oddCupsOK_computable : Computable fun x : CycCode × ColsLayout => oddCupsOK x.1 x.2 :=
  (computable_closed oddCupsOKP rfl).of_eq fun x => by
    simp [oddCupsOKP, oddCupsOK, cupsE]

/-- The function `oddSortsOK` is computable. -/
theorem oddSortsOK_computable : Computable oddSortsOK :=
  (Primrec.nat_le.decide.comp (Primrec.const 2) (Primrec.list_length.comp cl_L)).to_comp.of_eq fun _ => rfl

/-- `oddTestedOK`. -/
def oddTestedOKP : Expr [.prod cycT colsLayT] .bool :=
  and (natEq (length (fst (snd (snd (snd v0))))) (natMul (.const 2) (periodE (fst v0))))
    (all (fst (snd (snd (snd v0)))) (natEq v0 (.const 0)))

/-- `oddTestedOK` is computable as a function of the tuple of its arguments. -/
theorem oddTestedOK_computable : Computable fun x : CycCode × ColsLayout => oddTestedOK x.1 x.2 :=
  (computable_closed oddTestedOKP rfl).of_eq fun x => by
    simp [oddTestedOKP, oddTestedOK]
    rfl

/-- **The checks of the odd cyclic branch as a program** on `(cc, s, lay)`. -/
def oddColsCheckP : Expr [.prod cycT (.prod shapeT colsLayT)] .bool :=
  and (and (and (fn (σ := .prod (.prod shapeT colsLayT) (.list leafT)) (τ := .bool)
          (fun x => leafOKC x.1.1 x.1.2 x.2) leafOKC_primrec.to_comp
          (.pair (snd v0) (fn (σ := cycT) _ oddLeafD_computable (fst v0))))
        (fn (σ := .prod cycT colsLayT) _ oddCupsOK_computable (.pair (fst v0) (snd (snd v0)))))
      (fn (σ := colsLayT) _ oddSortsOK_computable (snd (snd v0))))
    (fn (σ := .prod cycT colsLayT) _ oddTestedOK_computable (.pair (fst v0) (snd (snd v0))))

/-- **The checks of the odd cyclic branch are computable.** -/
theorem oddColsCheck_computable : Computable fun x : CycCode × Shape × ColsLayout => oddColsCheck x.1 x.2.1 x.2.2 :=
  (computable_closed oddColsCheckP rfl).of_eq fun x => by
    simp [oddColsCheckP, oddColsCheck]

/-- **The pull back of the tested word is computable.** -/
theorem oddPull_computable : Computable oddPull := by
  have hb : Computable fun cc : CycCode => (oddGensC cc).length :=
    Computable.list_length.comp oddGensC_computable
  have hq : Primrec fun cc : CycCode => (cc.2.2.1 ^ repDeg cc) ^ 2 :=
    Primrec.nat_pow.comp (Primrec.nat_pow.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const 4)) (Primrec.const 2)
  exact (Computable.pair (iotaTok_primrec.to_comp.comp hb (Computable.const [0, 0])) hq.to_comp).of_eq
    fun _ => rfl

end Prog

/-! ### The data of the branch -/

/-- The palette of the cyclic datum of a certificate of Theorem 11.1. -/
@[irreducible] def oddPalW (c : SheetCode) (w : PrimCert) : Pal := ((cycOf c w).map oddPal).getD []

/-- The checks of the branch at the cyclic datum of a certificate of Theorem 11.1. -/
@[irreducible] def oddCheckW (c : SheetCode) (w : PrimCert) (s : Shape) (lay : ColsLayout) : Bool :=
  ((cycOf c w).map fun cc => oddColsCheck cc s lay).getD false

/-- The odd palette of a code and certificate is the palette of its cyclic code, or empty when
    there is none. -/
theorem oddPalW_eq (c : SheetCode) (w : PrimCert) : oddPalW c w = ((cycOf c w).map oddPal).getD [] := by
  unfold oddPalW; rfl

/-- The odd column check of a code and certificate is the column check of its cyclic code, or false
    when there is none. -/
theorem oddCheckW_eq (c : SheetCode) (w : PrimCert) (s : Shape) (lay : ColsLayout) :
    oddCheckW c w s lay = ((cycOf c w).map fun cc => oddColsCheck cc s lay).getD false := by
  unfold oddCheckW; rfl

/-- The function `oddPalW` is computable. -/
theorem oddPalW_computable : Computable₂ oddPalW := by
  let _ : Primcodable ((SheetCode × PrimCert) × CycCode) := Primcodable.prod
  have h1 : Computable fun p : SheetCode × PrimCert => (cycOf p.1 p.2).map oddPal :=
    Computable.option_map cycOf_computable (Prog.oddPal_computable.comp Computable.snd).to₂
  have h2 : Computable fun p : SheetCode × PrimCert => oddPalW p.1 p.2 :=
    (Computable.option_getD h1 (Computable.const [])).of_eq fun p => (oddPalW_eq p.1 p.2).symm
  exact h2.to₂

/-- `oddCheckW` is computable as a function of the tuple of its arguments. -/
theorem oddCheckW_computable :
    Computable fun x : (SheetCode × PrimCert) × Shape × ColsLayout => oddCheckW x.1.1 x.1.2 x.2.1 x.2.2 := by
  let _ : Primcodable ((SheetCode × PrimCert) × Shape × ColsLayout) := Primcodable.prod
  let _ : Primcodable (((SheetCode × PrimCert) × Shape × ColsLayout) × CycCode) := Primcodable.prod
  have hc : Computable fun x : (SheetCode × PrimCert) × Shape × ColsLayout => cycOf x.1.1 x.1.2 :=
    cycOf_computable.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
  have hg : Computable₂ fun (x : (SheetCode × PrimCert) × Shape × ColsLayout) (cc : CycCode) =>
      oddColsCheck cc x.2.1 x.2.2 :=
    (Prog.oddColsCheck_computable.comp (Computable.pair Computable.snd
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂
  exact (Computable.option_getD (Computable.option_map hc hg) (Computable.const false)).of_eq fun x =>
    (oddCheckW_eq _ _ _ _).symm

/-- The pull back of the tested word at the cyclic datum of a certificate of Theorem 11.1. -/
@[irreducible] def oddPullW (c : SheetCode) (w : PrimCert) : List MTok × ℕ := ((cycOf c w).map oddPull).getD ([], 0)

/-- The odd pull of a code and certificate is the pull of its cyclic code, or the empty default
    when there is none. -/
theorem oddPullW_eq (c : SheetCode) (w : PrimCert) : oddPullW c w = ((cycOf c w).map oddPull).getD ([], 0) := by
  unfold oddPullW; rfl

/-- The function `oddPullW` is computable. -/
theorem oddPullW_computable : Computable₂ oddPullW := by
  let _ : Primcodable ((SheetCode × PrimCert) × CycCode) := Primcodable.prod
  have h1 : Computable fun p : SheetCode × PrimCert => (cycOf p.1 p.2).map oddPull :=
    Computable.option_map cycOf_computable (Prog.oddPull_computable.comp Computable.snd).to₂
  have h2 : Computable fun p : SheetCode × PrimCert => oddPullW p.1 p.2 :=
    (Computable.option_getD h1 (Computable.const ([], 0))).of_eq fun p => (oddPullW_eq p.1 p.2).symm
  exact h2.to₂

end SymPlGH.Decision.Compile.Bal.OddPal
