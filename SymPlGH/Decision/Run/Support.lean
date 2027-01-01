module

public import SymPlGH.Decision.Run.SheetCode

/-!
# The support stage of the computed run

Section 40: otherwise `i∼j` when they coincide, are adjacent in the support, or share a neighbour, and the
input is rejected if this fails transitivity; each class is tested for an isolated loopless colour, a complete
looped block or a complete bipartite block, the neighbours of the least vertex giving the opposite shore for
the last test; isolated loopless colours are omitted and each remaining block is used in its mode.

The run reads the matrix code, selects an embedding (`selectEmbedding`), and
computes the zero pattern of the entries by exact zero tests
(`zeroPattern`). Everything after that is combinatorial on the pattern
(`supportPlan`):

* two colours are *near* when they are equal, adjacent in the loopless
  support graph, or have a common neighbour (`nearB`). In a basic support
  component (looped clique, complete bipartite, single loopless vertex) any
  two colours are near, so if nearness is not transitive some component is
  not basic and the problem is hard; otherwise nearness is reachability and
  its classes are the components;
* each component, listed in increasing order from its least colour, is
  classified (`classify`): all entries nonzero gives an ordinary block, a
  single loopless colour is omitted, and a complete bipartite component gives
  a sorted block with left shore the colours sharing the side of the least
  one; anything else rejects.

`runWith alg` applies a block algorithm `alg` to the code of every block
(`blockCode`) and collects the sheet codes; it is computable when `alg` is
(`runWith_computable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr

/-! ### Values -/

/-- The fraction of the entry in row `i`, column `j` of a matrix code. -/
def entryNum (c : Code) (i j : ℕ) : NumC :=
  (CP.lin (clearDen ((c.2.2.getD i []).getD j [])).2,
    CP.int (clearDen ((c.2.2.getD i []).getD j [])).1)

/-- The exact zero test of an entry, under descriptions `ds` of the embedding. -/
def isZero (ds : List Iso) (c : Code) (i j : ℕ) : Bool :=
  decideTokens (describeTokens ds (conjCode (zeroAtoms (entryNum c i j).1)))

/-- The zero pattern. -/
def zeroPattern (ds : List Iso) (c : Code) : List (List Bool) :=
  (List.range c.2.2.length).map fun i => (List.range c.2.2.length).map fun j => isZero ds c i j

/-- Pattern lookup; `true` (zero) outside. -/
def zget (Z : List (List Bool)) (i j : ℕ) : Bool := (Z.getD i []).getD j true

/-- Adjacency in the loopless support graph. -/
def adjB (Z : List (List Bool)) (i j : ℕ) : Bool := !(decide (i = j)) && !zget Z i j

/-- Equal, adjacent, or with a common neighbour. -/
def nearB (Z : List (List Bool)) (i j : ℕ) : Bool :=
  decide (i = j) || adjB Z i j || (List.range Z.length).any fun k => adjB Z i k && adjB Z k j

/-- Nearness is transitive. -/
def transB (Z : List (List Bool)) : Bool :=
  (List.range Z.length).all fun i => (List.range Z.length).all fun j =>
    (List.range Z.length).all fun k => !(nearB Z i j && nearB Z j k) || nearB Z i k

/-- The colours near `i`, in increasing order. -/
def compOf (Z : List (List Bool)) (i : ℕ) : List ℕ := (List.range Z.length).filter (nearB Z i)

/-- `i` is the least colour of its class. -/
def isRep (Z : List (List Bool)) (i : ℕ) : Bool := (List.range i).all fun j => !nearB Z j i

/-- A block: ordinary flag, left shore, right shore. -/
abbrev Block := Bool × List ℕ × List ℕ

/-- Classification of the class of `i`: `none` rejects, `some none` omits. -/
def classify (Z : List (List Bool)) (i : ℕ) : Option (Option Block) :=
  bif (compOf Z i).all (fun a => (compOf Z i).all fun b => !zget Z a b) then
    some (some (true, compOf Z i, compOf Z i))
  else bif decide ((compOf Z i).length = 1) then some none
  else bif !decide (((compOf Z i).filter fun j => !zget Z i j).length = 0) &&
      (compOf Z i).all (fun a => (compOf Z i).all fun b => zget Z a b == (zget Z i a == zget Z i b))
    then some (some (false, (compOf Z i).filter (fun j => zget Z i j),
      (compOf Z i).filter fun j => !zget Z i j))
  else none

/-- All results, or `none` if one is `none`. -/
def optSeq {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | o :: os => o.bind fun a => (optSeq os).map (a :: ·)

/-- The support plan. -/
def supportPlan (Z : List (List Bool)) : Option (List Block) :=
  bif transB Z then
    (optSeq (((List.range Z.length).filter (isRep Z)).map (classify Z))).map List.reduceOption
  else none

/-- The code of a block: entries as fractions over the embedding. -/
def blockCode (ds : List Iso) (c : Code) (b : Block) : SheetCode :=
  (b.1, (b.2.1.length, b.2.2.length), ds, b.2.1.map fun i => b.2.2.map fun j => entryNum c i j)

/-- **The computed run**, from a block algorithm. -/
noncomputable def runWith (alg : SheetCode → Option SheetCode) (c : Code) : Option (List SheetCode) :=
  (supportPlan (zeroPattern (selectEmbedding c) c)).bind fun bs =>
    optSeq (bs.map fun b => alg (blockCode (selectEmbedding c) c b))

/-! ### Programs -/

namespace Prog

open SymPlGH.Decision.RealTest.Prog

/-- Isolating descriptions. -/
abbrev isoT : Ty := .prod (.list .int) (.prod ratT ratT)
/-- Sheet codes. -/
abbrev sheetT : Ty := .prod .bool (.prod (.prod .nat .nat) (.prod (.list isoT) (.list (.list numT))))
/-- Blocks. -/
abbrev blockT : Ty := .prod .bool (.prod (.list .nat) (.list .nat))
/-- Patterns. -/
abbrev patT : Ty := .list (.list .bool)

example : isoT.denote = Iso := rfl
example : sheetT.denote = SheetCode := rfl
example : blockT.denote = Block := rfl

variable {Γ : List Ty}

/-- `conjCode`. -/
def conjCodeE (as : Expr Γ (.list atomT)) : Expr Γ (.list tokenT) :=
  cons (.const ((1, noAtom) : Token))
    (flatMap as (cons (.pair (.const 0) v0) (cons (.const ((3, noAtom) : Token)) nil)))

/-- The program `conjCodeE` evaluates to `conjCode (as.eval env)`. -/
@[simp] theorem eval_conjCodeE (env : Env Γ) (as : Expr Γ (.list atomT)) :
    (conjCodeE as).eval env = conjCode (as.eval env) := by
  simp [conjCodeE, conjCode]

/-- `entryNum`. -/
def entryNumP : Expr [.prod codeT (.prod .nat .nat)] numT :=
  .let_ (call clearDenP (getD (getD (snd (snd (fst v0))) (fst (snd v0)) []) (snd (snd v0)) []))
    (.pair (call linP (snd v0)) (cpInt (intOfNat (fst v0))))

/-- The program `entryNumP` evaluates to `entryNum env.1.1 env.1.2.1 env.1.2.2`. -/
@[simp] theorem eval_entryNumP (env : Env [.prod codeT (.prod .nat .nat)]) :
    entryNumP.eval env = entryNum env.1.1 env.1.2.1 env.1.2.2 := by
  simp [entryNumP, entryNum]

/-- `describeTokens`. -/
def describeE (ds : Expr Γ (.list isoT)) (ts : Expr Γ (.list tokenT)) : Expr Γ (.list tokenT) :=
  .comp (σ := .prod (.list isoT) (.list tokenT)) (τ := .list tokenT)
    (fun p => describeTokens p.1 p.2) describeTokens_computable (.pair ds ts)

/-- `decideTokens`. -/
def decideE (ts : Expr Γ (.list tokenT)) : Expr Γ .bool :=
  .comp (σ := .list tokenT) (τ := .bool) decideTokens decideTokens_computable ts

/-- The program `describeE` evaluates to `describeTokens (ds.eval env) (ts.eval env)`. -/
@[simp] theorem eval_describeE (env : Env Γ) (ds : Expr Γ (.list isoT)) (ts : Expr Γ (.list tokenT)) :
    (describeE ds ts).eval env = describeTokens (ds.eval env) (ts.eval env) := rfl

/-- The program `decideE` evaluates to `decideTokens (ts.eval env)`. -/
@[simp] theorem eval_decideE (env : Env Γ) (ts : Expr Γ (.list tokenT)) :
    (decideE ts).eval env = decideTokens (ts.eval env) := rfl

/-- `zeroPattern`. -/
def zeroPatternP : Expr [.prod (.list isoT) codeT] patT :=
  map (range (length (snd (snd (snd v0)))))
    (map (range (length (snd (snd (snd v1)))))
      (decideE (describeE (fst v2)
        (conjCodeE (zeroAtomsE (fst (call entryNumP (.pair (snd v2) (.pair v1 v0)))))))))

/-- The program `zeroPatternP` evaluates to `zeroPattern env.1.1 env.1.2`. -/
@[simp] theorem eval_zeroPatternP (env : Env [.prod (.list isoT) codeT]) :
    zeroPatternP.eval env = zeroPattern env.1.1 env.1.2 := by
  simp [zeroPatternP, zeroPattern, isZero]

/-- `zget`. -/
def zgetE (Z : Expr Γ patT) (i j : Expr Γ .nat) : Expr Γ .bool := getD (getD Z i []) j true

/-- `adjB`. -/
def adjE (Z : Expr Γ patT) (i j : Expr Γ .nat) : Expr Γ .bool :=
  and (not (natEq i j)) (not (zgetE Z i j))

/-- `nearB`, as a closed program. -/
def nearP : Expr [.prod patT (.prod .nat .nat)] .bool :=
  or (or (natEq (fst (snd v0)) (snd (snd v0))) (adjE (fst v0) (fst (snd v0)) (snd (snd v0))))
    (Prog.any (range (length (fst v0)))
      (and (adjE (fst v1) (fst (snd v1)) v0) (adjE (fst v1) v0 (snd (snd v1)))))

/-- The program `nearP` evaluates to `nearB env.1.1 env.1.2.1 env.1.2.2`. -/
@[simp] theorem eval_nearP (env : Env [.prod patT (.prod .nat .nat)]) :
    nearP.eval env = nearB env.1.1 env.1.2.1 env.1.2.2 := by
  simp only [nearP, nearB, adjE, adjB, zgetE, zget, eval_or, eval_and, eval_not, eval_natEq,
    eval_getD, eval_fst, eval_snd, eval_v0, eval_v1, eval_any, eval_range, eval_length]
  rfl

/-- `nearB` builder. -/
def nearE (Z : Expr Γ patT) (i j : Expr Γ .nat) : Expr Γ .bool := call nearP (.pair Z (.pair i j))

/-- The program `nearE` evaluates to `nearB (Z.eval env) (i.eval env) (j.eval env)`. -/
@[simp] theorem eval_nearE (env : Env Γ) (Z : Expr Γ patT) (i j : Expr Γ .nat) :
    (nearE Z i j).eval env = nearB (Z.eval env) (i.eval env) (j.eval env) := by
  simp [nearE]

/-- `compOf`, as a closed program. -/
def compOfP : Expr [.prod patT .nat] (.list .nat) :=
  filter (range (length (fst v0))) (nearE (fst v1) (snd v1) v0)

/-- The program `compOfP` evaluates to `compOf env.1.1 env.1.2`. -/
@[simp] theorem eval_compOfP (env : Env [.prod patT .nat]) :
    compOfP.eval env = compOf env.1.1 env.1.2 := by
  simp [compOfP, compOf]

/-- `classify`, as a closed program. -/
def classifyP : Expr [.prod patT .nat] (.option (.option blockT)) :=
  .let_ (call compOfP v0)
    (.cond (all v0 (all v1 (not (zgetE (fst v3) v1 v0))))
      (some (some (.pair (.const true) (.pair v0 v0))))
      (.cond (natEq (length v0) (.const 1)) (some (.const (none : Option Block)))
        (.cond (and (not (natEq (length (filter v0 (not (zgetE (fst v2) (snd v2) v0)))) (.const 0)))
            (all v0 (all v1 (prim₂ (α := .bool) (β := .bool) (τ := .bool) (· == ·)
              (Primrec.beq.comp₂ Primrec.fst Primrec.snd)
              (zgetE (fst v3) v1 v0)
              (prim₂ (α := .bool) (β := .bool) (τ := .bool) (· == ·)
                (Primrec.beq.comp₂ Primrec.fst Primrec.snd)
                (zgetE (fst v3) (snd v3) v1) (zgetE (fst v3) (snd v3) v0))))))
          (some (some (.pair (.const false) (.pair (filter v0 (zgetE (fst v2) (snd v2) v0))
            (filter v0 (not (zgetE (fst v2) (snd v2) v0)))))))
          (.const none))))

/-- The program `classifyP` evaluates to `classify env.1.1 env.1.2`. -/
@[simp] theorem eval_classifyP (env : Env [.prod patT .nat]) :
    classifyP.eval env = classify env.1.1 env.1.2 := by
  simp only [classifyP, classify, eval_let, eval_call, eval_compOfP, eval_cond, eval_all,
    eval_not, eval_and, eval_natEq, eval_length, eval_some, eval_pair, eval_const, eval_filter,
    zgetE, eval_getD, eval_v0, eval_v1, eval_v2, eval_v3, eval_fst, eval_snd, eval_prim₂, zget]
  rfl

end Prog

end SymPlGH.Decision.Run
