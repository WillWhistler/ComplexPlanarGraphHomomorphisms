module

public import SymPlGH.Even.Direct.Replay.ReplayRespell
public import SymPlGH.Even.Direct.Core.CoreExpr
public import SymPlGH.Even.Direct.Seed.SeedProgramKit
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# The respelled final state as a program

Lemmas 14.23 and 14.34. The respelled state (`respellState`) in
closed form: the `j`-th token of the postfix serialization of a recipe respelled from the occurrence `k` reads its
words in the copies after `k` and the word occurrences of the tokens before it (`Token.respell`, `respellTokens`,
`serialize_respellFrom`); the `i`-th node is respelled from the number of word occurrences of the owners before it
(`respellNode`, `respellNodes_eq`); the copies are one shifted program per occurrence (`respellWords_eq`). Each is a
map over a framed list with a retained value, so the respelled state is a program (`respellStateProgram`,
`respellStateProgram_run`). The word program of the respelled state has `(M + 1) * N` nodes for `M` word occurrences
of the owners and a program of `N` nodes (`length_respellState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct.SeedKit
open SymPlGH.Record.Direct.CompileProg (NB BB CodeB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run
  map_mapIdx_pair)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run addP addP_run appP appP_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.CoreProg (exprTokensP exprTokensP_run exprOfTokensProgram exprOfTokensProgram_run tokP tokP_run
  borProgram borProgram_run nodeOfCodeProgram TokB)

/-! ## The respelled state in closed form -/

/-- The word occurrences of a token: the source and the target of a coupon, the word of an identity, a cup or a
cap. -/
def Token.addrs (t : Token) : List ℕ :=
  if t.1 = 0 then [t.2.2.1, t.2.2.2] else if t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 then [t.2.1] else []

/-- A token respelled at the occurrence `c` over a program of `N` nodes: its word occurrences read the copies `c`
and `c + 1` in turn. -/
def Token.respell (N c : ℕ) (t : Token) : Token :=
  if t.1 = 0 then (t.1, t.2.1, (c + 1) * N + t.2.2.1, (c + 2) * N + t.2.2.2)
  else if t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 then (t.1, (c + 1) * N + t.2.1, t.2.2.1, t.2.2.2) else t

/-- The word occurrences of a recipe are those of its tokens. -/
theorem serialize_addrs : ∀ r : Expr, r.serialize.flatMap Token.addrs = r.addresses
  | .coupon _ _ _ => by simp [Expr.serialize, Token.addrs, Expr.addresses]
  | .identity _ => by simp [Expr.serialize, Token.addrs, Expr.addresses]
  | .cup _ => by simp [Expr.serialize, Token.addrs, Expr.addresses]
  | .cap _ => by simp [Expr.serialize, Token.addrs, Expr.addresses]
  | .comp f g => by
      simp only [Expr.serialize, List.flatMap_append, serialize_addrs f, serialize_addrs g, Expr.addresses]
      simp [Token.addrs]
  | .tensor f g => by
      simp only [Expr.serialize, List.flatMap_append, serialize_addrs f, serialize_addrs g, Expr.addresses]
      simp [Token.addrs]

/-- **The tokens of a list respelled from the occurrence `k`**: every token at `k` and the word occurrences of the
tokens before it. -/
def respellTokens (N k : ℕ) (ts : List Token) : List Token :=
  ts.mapIdx fun j t => Token.respell N (k + ((ts.take j).flatMap Token.addrs).length) t

/-- Respelling concatenated tokens respells the two parts in order. -/
theorem respellTokens_append (N k : ℕ) (a b : List Token) :
    respellTokens N k (a ++ b) = respellTokens N k a ++ respellTokens N (k + (a.flatMap Token.addrs).length) b := by
  unfold respellTokens
  rw [List.mapIdx_append]
  congr 1
  · refine List.mapIdx_eq_mapIdx_iff.mpr fun j hj => ?_
    rw [List.take_append_of_le_length hj.le]
  · refine List.mapIdx_eq_mapIdx_iff.mpr fun j _ => ?_
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel, List.flatMap_append,
      List.length_append, Nat.add_assoc]

/-- **The serialization of a respelled recipe** is its serialization respelled token by token. -/
theorem serialize_respellFrom (N : ℕ) :
    ∀ (r : Expr) (k : ℕ), (r.respellFrom N k).2.serialize = respellTokens N k r.serialize
  | .coupon _ _ _, k => by simp [Expr.respellFrom, Expr.serialize, respellTokens, Token.respell]
  | .identity _, k => by simp [Expr.respellFrom, Expr.serialize, respellTokens, Token.respell]
  | .cup _, k => by simp [Expr.respellFrom, Expr.serialize, respellTokens, Token.respell]
  | .cap _, k => by simp [Expr.respellFrom, Expr.serialize, respellTokens, Token.respell]
  | .comp f g, k => by
      simp only [Expr.respellFrom, Expr.serialize]
      rw [respellTokens_append, respellTokens_append, serialize_respellFrom N f, serialize_respellFrom N g,
        Expr.respellFrom_fst, serialize_addrs]
      simp [respellTokens, Token.respell]
  | .tensor f g, k => by
      simp only [Expr.respellFrom, Expr.serialize]
      rw [respellTokens_append, respellTokens_append, serialize_respellFrom N f, serialize_respellFrom N g,
        Expr.respellFrom_fst, serialize_addrs]
      simp [respellTokens, Token.respell]

/-- **A node respelled from the occurrence `k`**: an owner reads its words from the copy `k` on. -/
def respellNode (N k : ℕ) (v : MacroVertex) : MacroVertex :=
  match v.1 with
  | .inl _ => v
  | .inr recipe => (.inr (recipe.respellFrom N k).2, v.2)

/-- **The respelled nodes in closed form**: the `i`-th node respelled from the word occurrences of the owners before
it. -/
theorem respellNodes_eq (N : ℕ) : ∀ (k : ℕ) (vs : List MacroVertex),
    (respellNodes N k vs).2 = vs.mapIdx fun i v => respellNode N (k + (ownerAddresses (vs.take i)).length) v
  | k, [] => by simp [respellNodes]
  | k, v :: vs => by
      rw [List.mapIdx_cons]
      rcases hv : v.1 with l | recipe
      · have e : ∀ i, (ownerAddresses ((v :: vs).take (i + 1))).length = (ownerAddresses (vs.take i)).length := by
          intro i
          simp [ownerAddresses, hv]
        simp only [respellNodes, hv]
        rw [respellNodes_eq N k vs]
        congr 1
        · simp [respellNode, hv]
        · refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ => ?_
          rw [e]
      · have e : ∀ i, (ownerAddresses ((v :: vs).take (i + 1))).length =
            recipe.addresses.length + (ownerAddresses (vs.take i)).length := by
          intro i
          simp [ownerAddresses, hv]
        simp only [respellNodes, hv]
        rw [respellNodes_eq N _ vs]
        congr 1
        · simp [respellNode, hv, ownerAddresses]
        · refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ => ?_
          rw [e, Expr.respellFrom_fst, Nat.add_assoc]

/-- **The copies in closed form**: the program followed by its shifted copies `1, …, M`. -/
theorem respellWords_eq (ws : WordProgram) : ∀ M,
    respellWords ws M = ws ++ (List.range M).flatMap fun i => ws.map (shiftNode ((i + 1) * ws.length))
  | 0 => by simp [respellWords]
  | M + 1 => by
      rw [respellWords, respellWords_eq ws M, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]

/-! ## The programs -/

/-- The word occurrences of a token, as a program. -/
def tokAddrsProgram : Program Token (List ℕ) tokenBits (listBitEncoding NB) :=
  let k := projectFirst NB (prodBitEncoding NB (prodBitEncoding NB NB))
  let rest3 := projectSecond NB (prodBitEncoding NB (prodBitEncoding NB NB))
  let a := (projectFirst NB (prodBitEncoding NB NB)).comp rest3
  let rest2 := (projectSecond NB (prodBitEncoding NB NB)).comp rest3
  let b := (projectFirst NB NB).comp rest2
  let c := (projectSecond NB NB).comp rest2
  ifProgram (isNatProgram k 0) (appP (singleProgram b) (singleProgram c))
    (ifProgram (borProgram (isNatProgram k 1) (borProgram (isNatProgram k 2) (isNatProgram k 3))) (singleProgram a) (constant tokenBits (listBitEncoding NB) []))

/-- Running the program `tokAddrsProgram` on `t` returns `Token.addrs t`. -/
@[simp] theorem tokAddrsProgram_run (t : Token) : tokAddrsProgram.run t = Token.addrs t := by
  obtain ⟨k, a, b, c⟩ := t
  simp only [tokAddrsProgram, ifProgram_run, isNatProgram_run, borProgram_run, appP_run, singleProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, constant_run, Token.addrs]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h123 : k = 1 ∨ k = 2 ∨ k = 3
    · rcases h123 with rfl | rfl | rfl <;> simp
    · have h1 : k ≠ 1 := fun h => h123 (Or.inl h)
      have h2 : k ≠ 2 := fun h => h123 (Or.inr (Or.inl h))
      have h3 : k ≠ 3 := fun h => h123 (Or.inr (Or.inr h))
      simp [h0, h1, h2, h3]

/-- The word occurrences of the owner of a node, as a program. -/
def nodeAddrsProgram : Program MacroVertex (List ℕ) macroVertexBits (listBitEncoding NB) :=
  (twoWaySumProgram (constant NB (listBitEncoding NB) []) ((flatMapList tokAddrsProgram).comp exprTokensP)).comp
    (projectFirst (sumBitEncoding NB exprBits) (listBitEncoding (prodBitEncoding NB BB)))

/-- **The word occurrences of the owners of a list of nodes, in order**, as a program. -/
def ownerAddrsProgram : Program (List MacroVertex) (List ℕ) (listBitEncoding macroVertexBits) (listBitEncoding NB) :=
  flatMapList nodeAddrsProgram

/-- Running the program `ownerAddrsProgram` on `vs` returns `ownerAddresses vs`. -/
@[simp] theorem ownerAddrsProgram_run (vs : List MacroVertex) : ownerAddrsProgram.run vs = ownerAddresses vs := by
  have ht : tokAddrsProgram.run = Token.addrs := funext tokAddrsProgram_run
  simp only [ownerAddrsProgram, flatMapList_run, ownerAddresses]
  refine List.flatMap_congr fun v _ => ?_
  rcases v with ⟨l | recipe, ps⟩
  · rfl
  · simp [nodeAddrsProgram, ht, serialize_addrs]

/-- A token respelled at an occurrence over a program, as a program on `(t, (N, c))`. -/
def tokRespellProgram : Program (Token × (ℕ × ℕ)) Token (prodBitEncoding tokenBits (prodBitEncoding NB NB)) tokenBits :=
  let t := projectFirst tokenBits (prodBitEncoding NB NB)
  let N := (projectFirst NB NB).comp (projectSecond tokenBits (prodBitEncoding NB NB))
  let c := (projectSecond NB NB).comp (projectSecond tokenBits (prodBitEncoding NB NB))
  let k := (projectFirst NB (prodBitEncoding NB (prodBitEncoding NB NB))).comp t
  let rest3 := (projectSecond NB (prodBitEncoding NB (prodBitEncoding NB NB))).comp t
  let a := (projectFirst NB (prodBitEncoding NB NB)).comp rest3
  let rest2 := (projectSecond NB (prodBitEncoding NB NB)).comp rest3
  let b := (projectFirst NB NB).comp rest2
  let d := (projectSecond NB NB).comp rest2
  let copy (m : ℕ) (x : Program (Token × (ℕ × ℕ)) ℕ (prodBitEncoding tokenBits (prodBitEncoding NB NB)) NB) :=
    addP (multiplication.comp ((addP c (constant _ NB m)).fanout N)) x
  ifProgram (isNatProgram k 0) (tokP k a (copy 1 b) (copy 2 d))
    (ifProgram (borProgram (isNatProgram k 1) (borProgram (isNatProgram k 2) (isNatProgram k 3))) (tokP k (copy 1 a) b d) t)

/-- Running the program `tokRespellProgram` on `(t, (N, c))` returns `Token.respell N c t`. -/
@[simp] theorem tokRespellProgram_run (t : Token) (N c : ℕ) : tokRespellProgram.run (t, (N, c)) = Token.respell N c t := by
  obtain ⟨k, a, b, d⟩ := t
  simp only [tokRespellProgram, ifProgram_run, isNatProgram_run, borProgram_run, tokP_run, addP_run, Program.comp_run, Program.fanout_run,
    multiplication_run, projectFirst_run, projectSecond_run, constant_run, Token.respell]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h123 : k = 1 ∨ k = 2 ∨ k = 3
    · rcases h123 with rfl | rfl | rfl <;> simp
    · have h1 : k ≠ 1 := fun h => h123 (Or.inl h)
      have h2 : k ≠ 2 := fun h => h123 (Or.inr (Or.inl h))
      have h3 : k ≠ 3 := fun h => h123 (Or.inr (Or.inr h))
      simp [h0, h1, h2, h3]

/-- **The tokens of a list respelled from an occurrence**, as a program on `(ts, (N, k))`. -/
def tokensRespellProgram : Program (List Token × (ℕ × ℕ)) (List Token) (prodBitEncoding TokB (prodBitEncoding NB NB)) TokB :=
  let ts := projectFirst TokB (prodBitEncoding NB NB)
  let Nk := projectSecond TokB (prodBitEncoding NB NB)
  let jt := projectFirst (prodBitEncoding NB tokenBits) (prodBitEncoding TokB (prodBitEncoding NB NB))
  let ctx := projectSecond (prodBitEncoding NB tokenBits) (prodBitEncoding TokB (prodBitEncoding NB NB))
  let j := (projectFirst NB tokenBits).comp jt
  let t := (projectSecond NB tokenBits).comp jt
  let ts' := (projectFirst TokB (prodBitEncoding NB NB)).comp ctx
  let N := (projectFirst NB NB).comp ((projectSecond TokB (prodBitEncoding NB NB)).comp ctx)
  let k := (projectSecond NB NB).comp ((projectSecond TokB (prodBitEncoding NB NB)).comp ctx)
  let before :=
    (lengthFramedList NB).comp ((flatMapList tokAddrsProgram).comp ((takeFramedList tokenBits).comp (j.fanout ts')))
  (mapWith (tokRespellProgram.comp (t.fanout (N.fanout (addP k before))))).comp
    (((enumerateFramedList tokenBits).comp ts).fanout (ts.fanout Nk))

/-- Running the program `tokensRespellProgram` on `(ts, (N, k))` returns `respellTokens N k ts`. -/
@[simp] theorem tokensRespellProgram_run (ts : List Token) (N k : ℕ) :
    tokensRespellProgram.run (ts, (N, k)) = respellTokens N k ts := by
  simp [tokensRespellProgram, respellTokens, map_mapIdx_pair]

/-- **A recipe respelled from an occurrence**, as a program on `(r, (N, k))`. -/
def recipeRespellProgram : Program (Expr × (ℕ × ℕ)) Expr (prodBitEncoding exprBits (prodBitEncoding NB NB)) exprBits :=
  exprOfTokensProgram (tokensRespellProgram.comp ((exprTokensP.comp (projectFirst exprBits (prodBitEncoding NB NB))).fanout
      (projectSecond exprBits (prodBitEncoding NB NB))))
    (fun x => (x.1.respellFrom x.2.1 x.2.2).2) fun x => by
      rcases x with ⟨r, N, k⟩
      simp [serialize_respellFrom]

/-- Running the program `recipeRespellProgram` on `(r, (N, k))` returns `(r.respellFrom N k).2`. -/
@[simp] theorem recipeRespellProgram_run (r : Expr) (N k : ℕ) : recipeRespellProgram.run (r, (N, k)) = (r.respellFrom N k).2 :=
  rfl

/-- A node respelled from an occurrence, as a program on `(v, (N, k))`. -/
def nodeRespellProgram :
    Program (MacroVertex × (ℕ × ℕ)) MacroVertex (prodBitEncoding macroVertexBits (prodBitEncoding NB NB))
      macroVertexBits :=
  let v := projectFirst macroVertexBits (prodBitEncoding NB NB)
  let Nk := projectSecond macroVertexBits (prodBitEncoding NB NB)
  let label := (projectFirst (sumBitEncoding NB exprBits) (listBitEncoding (prodBitEncoding NB BB))).comp v
  let ports := (projectSecond (sumBitEncoding NB exprBits) (listBitEncoding (prodBitEncoding NB BB))).comp v
  let isR := (twoWaySumProgram (constant NB BB false) (constant exprBits BB true)).comp label
  let recipe := (twoWaySumProgram (constant NB exprBits (.identity 0)) (Program.identity exprBits)).comp label
  (ifProgram isR ((sumInr NB exprBits).comp (recipeRespellProgram.comp (recipe.fanout Nk))) label).fanout ports

/-- Running the program `nodeRespellProgram` on `(v, (N, k))` returns `respellNode N k v`. -/
@[simp] theorem nodeRespellProgram_run (v : MacroVertex) (N k : ℕ) : nodeRespellProgram.run (v, (N, k)) = respellNode N k v := by
  rcases v with ⟨l | r, ps⟩
  · simp [nodeRespellProgram, respellNode]
  · simp [nodeRespellProgram, respellNode]

/-- **The respelled nodes**, as a program on `(vs, N)`. -/
def nodesRespellProgram :
    Program (List MacroVertex × ℕ) (List MacroVertex) (prodBitEncoding (listBitEncoding macroVertexBits) NB)
      (listBitEncoding macroVertexBits) :=
  let vs := projectFirst (listBitEncoding macroVertexBits) NB
  let N := projectSecond (listBitEncoding macroVertexBits) NB
  let iv := projectFirst (prodBitEncoding NB macroVertexBits) (prodBitEncoding (listBitEncoding macroVertexBits) NB)
  let ctx := projectSecond (prodBitEncoding NB macroVertexBits) (prodBitEncoding (listBitEncoding macroVertexBits) NB)
  let i := (projectFirst NB macroVertexBits).comp iv
  let v := (projectSecond NB macroVertexBits).comp iv
  let vs' := (projectFirst (listBitEncoding macroVertexBits) NB).comp ctx
  let N' := (projectSecond (listBitEncoding macroVertexBits) NB).comp ctx
  let k := (lengthFramedList NB).comp (ownerAddrsProgram.comp ((takeFramedList macroVertexBits).comp (i.fanout vs')))
  (mapWith (nodeRespellProgram.comp (v.fanout (N'.fanout k)))).comp
    (((enumerateFramedList macroVertexBits).comp vs).fanout (vs.fanout N))

/-- Running the program `nodesRespellProgram` on `(vs, N)` returns `(respellNodes N 0 vs).2`. -/
@[simp] theorem nodesRespellProgram_run (vs : List MacroVertex) (N : ℕ) :
    nodesRespellProgram.run (vs, N) = (respellNodes N 0 vs).2 := by
  rw [respellNodes_eq]
  simp [nodesRespellProgram, map_mapIdx_pair]

/-- The code of a word node with its children moved, as a program on `(n, o)`. -/
def shiftCodeProgram : Program (WordNode ℕ ℕ × ℕ) (ℕ × ℕ × ℕ) (prodBitEncoding wordNodeBits NB) CodeB :=
  let c := wordNodeCodeProgram.comp (projectFirst wordNodeBits NB)
  let o := projectSecond wordNodeBits NB
  let t := (projectFirst NB (prodBitEncoding NB NB)).comp c
  let x := (projectFirst NB NB).comp ((projectSecond NB (prodBitEncoding NB NB)).comp c)
  let y := (projectSecond NB NB).comp ((projectSecond NB (prodBitEncoding NB NB)).comp c)
  t.fanout ((ifProgram (borProgram (isNatProgram t 3) (isNatProgram t 4)) (addP o x) x).fanout (ifProgram (isNatProgram t 3) (addP o y) y))

/-- Running the program `shiftCodeProgram` on `(n, o)` returns `wordNodeCode (shiftNode o n)`. -/
theorem shiftCodeProgram_run (n : WordNode ℕ ℕ) (o : ℕ) : shiftCodeProgram.run (n, o) = wordNodeCode (shiftNode o n) := by
  rcases n with _ | ⟨a, _ | _⟩ | ⟨l, r⟩ | x <;> simp [shiftCodeProgram, wordNodeCode, shiftNode]

/-- The shifted copy of a word node, as a program on `(n, o)`. -/
def shiftNodeProgram : Program (WordNode ℕ ℕ × ℕ) (WordNode ℕ ℕ) (prodBitEncoding wordNodeBits NB) wordNodeBits :=
  nodeOfCodeProgram shiftCodeProgram (fun i => shiftNode i.2 i.1) fun i => shiftCodeProgram_run i.1 i.2

/-- Running the program `shiftNodeProgram` on `(n, o)` returns `shiftNode o n`. -/
@[simp] theorem shiftNodeProgram_run (n : WordNode ℕ ℕ) (o : ℕ) : shiftNodeProgram.run (n, o) = shiftNode o n := rfl

/-- The shifted copy of a word program after the copy `i`, as a program on `(i, (ws, N))`. -/
def copyP :
    Program (ℕ × (WordProgram × ℕ)) WordProgram
      (prodBitEncoding NB (prodBitEncoding (listBitEncoding wordNodeBits) NB)) (listBitEncoding wordNodeBits) :=
  let i := projectFirst NB (prodBitEncoding (listBitEncoding wordNodeBits) NB)
  let ctx := projectSecond NB (prodBitEncoding (listBitEncoding wordNodeBits) NB)
  let ws := (projectFirst (listBitEncoding wordNodeBits) NB).comp ctx
  let N := (projectSecond (listBitEncoding wordNodeBits) NB).comp ctx
  (mapWith shiftNodeProgram).comp (ws.fanout (multiplication.comp ((addP i (constant _ NB 1)).fanout N)))

/-- Running the program `copyP` on `(i, (ws, N))` returns `ws.map (shiftNode ((i + 1) * N))`. -/
@[simp] theorem copyP_run (i : ℕ) (ws : WordProgram) (N : ℕ) :
    copyP.run (i, (ws, N)) = ws.map (shiftNode ((i + 1) * N)) := by
  simp [copyP]

/-- **The words of the respelled state**, as a program on `(ws, vs)`. -/
def respellWordsProgram :
    Program (WordProgram × List MacroVertex) WordProgram
      (prodBitEncoding (listBitEncoding wordNodeBits) (listBitEncoding macroVertexBits))
      (listBitEncoding wordNodeBits) :=
  let ws := projectFirst (listBitEncoding wordNodeBits) (listBitEncoding macroVertexBits)
  let vs := projectSecond (listBitEncoding wordNodeBits) (listBitEncoding macroVertexBits)
  let N := (lengthFramedList wordNodeBits).comp ws
  let addrs := ownerAddrsProgram.comp vs
  let idx := (framedPrefixRange NB).comp (((lengthFramedList NB).comp addrs).fanout addrs)
  appendBoth ws ((flatMapWith copyP).comp (idx.fanout (ws.fanout N)))

/-- Running the program `respellWordsProgram` on `(ws, vs)` returns `respellWords ws (ownerAddresses
vs).length`. -/
@[simp] theorem respellWordsProgram_run (ws : WordProgram) (vs : List MacroVertex) :
    respellWordsProgram.run (ws, vs) = respellWords ws (ownerAddresses vs).length := by
  rw [respellWords_eq]
  simp only [respellWordsProgram, appendBoth_run, Program.comp_run, Program.fanout_run, flatMapWith_run,
    framedPrefixRange_run, ownerAddrsProgram_run, projectFirst_run, projectSecond_run, lengthFramedList_run, copyP_run,
    min_self]

/-- **The respelled state as a program** (Lemmas 14.23 and 14.34). -/
def respellStateProgram : Program MacroState MacroState macroStateBits macroStateBits :=
  let I := macroStateBits
  let ws : Program MacroState WordProgram I (listBitEncoding wordNodeBits) := (projectFirst _ _).comp (projectFirst _ _)
  let ribbons : Program MacroState (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let nodes : Program MacroState (List MacroVertex) I (listBitEncoding macroVertexBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let N : Program MacroState ℕ I NB := (lengthFramedList wordNodeBits).comp ws
  ((respellWordsProgram.comp (ws.fanout nodes)).fanout (ribbons.fanout (nodesRespellProgram.comp (nodes.fanout N)))).fanout
    (projectSecond _ _)

/-- **The program writes the respelled state.** -/
theorem respellStateProgram_run (p : MacroState) : respellStateProgram.run p = respellState p := by
  obtain ⟨⟨ws, ribs, vs⟩, rest⟩ := p
  simp only [respellStateProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, respellWordsProgram_run, nodesRespellProgram_run]
  unfold respellState
  rw [respellNodes_fst, Nat.zero_add]

end SymPlGH.Record.Direct
