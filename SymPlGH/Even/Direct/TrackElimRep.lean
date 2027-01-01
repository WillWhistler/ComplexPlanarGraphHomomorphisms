module

public import SymPlGH.Even.Direct.TrackElimBits

/-!
# The tracking elimination on the tokens of the expressions

Lemmas 14.34 and 14.37 (Section 12): the tracking elimination reads its expressions only
through their postfix tokens. The top label of an expression is read off its tokens by one stack pass (`rootTermT`,
`rootTermT_tokens`), its number of word nodes and its number of variables by counting tokens (`wordCountT`,
`varCountT`). With the expression replaced by its tokens (`KtRep`, `toRep`) the tracked moves are the moves on tokens
(`rotNodeR`, `rotKR`, `tensorR`, `capNodeR`, `fuseR`, `capLoopR`, `elimStepR`, `eliminateRN`, `closeR`), and the
tracked elimination on the tables is the elimination on tokens (`toRep_close_eliminate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## Counts and the top label read off the tokens -/

/-- The number of word nodes of a token list: its tokens of a table, an identity, a cup or a cap. -/
def wordCountT (ts : List CToken) : ℕ := (ts.filter fun t => decide (2 ≤ t.1 ∧ t.1 ≤ 5)).length

/-- The number of variables of a token list: its tokens of an occurrence, a read or a selected letter. -/
def varCountT (ts : List CToken) : ℕ := (ts.filter fun t => decide (t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 7)).length

/-- **One step of the stack pass of the top label**: an occurrence pushes its variable, a composite multiplies the
label of its second factor by that of its first, a tensor product those of its first and second factors, every other
constructor pushes the unit; reads and selected letters advance the variables. -/
def rootStep (s : List AccTerm × ℕ) (t : CToken) : List AccTerm × ℕ :=
  if t.1 = 0 then (.var s.2 :: s.1, s.2 + 1)
  else if t.1 = 1 then (.one :: s.1, s.2 + 1)
  else if t.1 = 7 then (s.1, s.2 + 1)
  else if t.1 = 8 then (.mul (s.1.headD .one) (s.1.tail.headD .one) :: s.1.tail.tail, s.2)
  else if t.1 = 9 then (.mul (s.1.tail.headD .one) (s.1.headD .one) :: s.1.tail.tail, s.2)
  else (.one :: s.1, s.2)

/-- **The top label of a token list**: the top of the stack after the pass. -/
def rootTermT (ts : List CToken) : AccTerm := ((ts.foldl rootStep ([], 0)).1).headD .one

section Tokens

variable {n : ℕ} {S : CouponSignature n}

/-- The word count of tokens is additive over concatenation. -/
theorem wordCountT_append (a b : List CToken) : wordCountT (a ++ b) = wordCountT a + wordCountT b := by
  simp [wordCountT, List.filter_append]

/-- The variable count of tokens is additive over concatenation. -/
theorem varCountT_append (a b : List CToken) : varCountT (a ++ b) = varCountT a + varCountT b := by
  simp [varCountT, List.filter_append]

/-- The word count of the tokens of an expression is its word count. -/
theorem wordCountT_tokens : ∀ c : CExpr S, wordCountT c.tokens = wordCount c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by
      simp only [CExpr.tokens, wordCountT, wordCount, List.filter_cons, List.filter_map]
      simp [Function.comp_def]
  | .comp f g => by
      rw [CExpr.tokens, wordCountT_append, wordCountT_append, wordCountT_tokens f, wordCountT_tokens g]
      rfl
  | .tensor f g => by
      rw [CExpr.tokens, wordCountT_append, wordCountT_append, wordCountT_tokens f, wordCountT_tokens g]
      rfl

/-- The variable count of the tokens of an expression is the number of its variable kinds. -/
theorem varCountT_tokens : ∀ c : CExpr S, varCountT c.tokens = (CExpr.varKinds c).length
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by
      simp only [CExpr.tokens, varCountT, CExpr.varKinds, List.filter_cons, List.filter_map]
      simp [Function.comp_def]
  | .comp f g => by
      rw [CExpr.tokens, varCountT_append, varCountT_append, varCountT_tokens f, varCountT_tokens g]
      simp [CExpr.varKinds, varCountT]
  | .tensor f g => by
      rw [CExpr.tokens, varCountT_append, varCountT_append, varCountT_tokens f, varCountT_tokens g]
      simp [CExpr.varKinds, varCountT]

/-- Folding the root step over letter tokens raises the base by the number of letters. -/
theorem foldl_rootStep_letters (st : List AccTerm) :
    ∀ (ls : List (Fin n)) (base : ℕ), (ls.map CExpr.letterTok).foldl rootStep (st, base) = (st, base + ls.length)
  | [], base => rfl
  | a :: ls, base => by
      rw [List.map_cons, List.foldl_cons]
      have : rootStep (st, base) (CExpr.letterTok a) = (st, base + 1) := by simp [rootStep]
      rw [this, foldl_rootStep_letters st ls (base + 1)]
      simp only [List.length_cons]
      congr 1
      omega

/-- **The stack pass reads the top label of every expression**, its variables counted from the current base. -/
theorem foldl_rootStep_tokens : ∀ (c : CExpr S) (rest : List CToken) (st : List AccTerm) (base : ℕ),
    (c.tokens ++ rest).foldl rootStep (st, base) =
      rest.foldl rootStep (rootTerm c base :: st, base + (CExpr.varKinds c).length)
  | .occ _, rest, st, base => by simp [CExpr.tokens, rootStep, rootTerm, CExpr.varKinds]
  | .read _, rest, st, base => by simp [CExpr.tokens, rootStep, rootTerm, CExpr.varKinds]
  | .table _ _ _, rest, st, base => by simp [CExpr.tokens, rootStep, rootTerm, CExpr.varKinds]
  | .identity _, rest, st, base => by simp [CExpr.tokens, rootStep, rootTerm, CExpr.varKinds]
  | .cup _, rest, st, base => by simp [CExpr.tokens, rootStep, rootTerm, CExpr.varKinds]
  | .cap _, rest, st, base => by simp [CExpr.tokens, rootStep, rootTerm, CExpr.varKinds]
  | .select ls, rest, st, base => by
      rw [CExpr.tokens, List.cons_append, List.foldl_cons, List.foldl_append]
      have h6 : rootStep (st, base) (6, 0, (0, false), (0, false)) = (.one :: st, base) := by simp [rootStep]
      rw [h6, foldl_rootStep_letters]
      simp [rootTerm, CExpr.varKinds]
  | .comp f g, rest, st, base => by
      rw [CExpr.tokens, List.append_assoc, List.append_assoc, foldl_rootStep_tokens f, foldl_rootStep_tokens g]
      simp only [List.singleton_append, List.foldl_cons]
      have : rootStep (rootTerm g (base + (CExpr.varKinds f).length) :: rootTerm f base :: st,
          base + (CExpr.varKinds f).length + (CExpr.varKinds g).length) compTok =
          (rootTerm (.comp f g) base :: st, base + (CExpr.varKinds (.comp f g)).length) := by
        simp [rootStep, rootTerm, CExpr.varKinds, Nat.add_assoc]
      rw [this]
  | .tensor f g, rest, st, base => by
      rw [CExpr.tokens, List.append_assoc, List.append_assoc, foldl_rootStep_tokens f, foldl_rootStep_tokens g]
      simp only [List.singleton_append, List.foldl_cons]
      have : rootStep (rootTerm g (base + (CExpr.varKinds f).length) :: rootTerm f base :: st,
          base + (CExpr.varKinds f).length + (CExpr.varKinds g).length) tensTok =
          (rootTerm (.tensor f g) base :: st, base + (CExpr.varKinds (.tensor f g)).length) := by
        simp [rootStep, rootTerm, CExpr.varKinds, Nat.add_assoc]
      rw [this]

/-- **The top label of an expression read off its tokens.** -/
theorem rootTermT_tokens (c : CExpr S) : rootTermT c.tokens = rootTerm c 0 := by
  have h := foldl_rootStep_tokens c [] [] 0
  rw [List.append_nil] at h
  rw [rootTermT, h]
  rfl

end Tokens

/-! ## The tracked payloads on tokens -/

/-- **A tracked payload on tokens**: the tokens of the expression, the prefixes, the keys with their origins, the
carried entries and the variable offsets. -/
abbrev KtRep := List CToken × List AccTerm × List (ℕ × KeyOrigin) × List (MemberRead × (ℕ × ℕ × Bool) × ℕ) ×
  List (ℕ × ℕ)

/-- A tracked node on tokens: its row and its payload. -/
abbrev RNode := List (ℕ × Bool) × KtRep

/-- The payload on tokens of a tracked payload. -/
def toRep {L : ExactFieldPresentation} {R : RecordDatum L} (x : NodeKt R) : KtRep := (x.1.tokens, x.2)

/-- The encoding of a tracked payload on tokens: the bits of the payload. -/
abbrev ktRepBits : BitEncoding KtRep :=
  prodBitEncoding CompileProg.TB (prodBitEncoding (listBitEncoding accTermBits) (prodBitEncoding
    (listBitEncoding keyBits) (prodBitEncoding (listBitEncoding carriedBits)
      (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))))

/-- The encoding of a tracked node on tokens. -/
abbrev rnodeBits : BitEncoding RNode := prodBitEncoding CompileProg.RB ktRepBits

section RepMoves

variable (tt : TrackTables) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The tracked rotation on tokens** (`rotNodeKt`). -/
def rotNodeR (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : KtRep) : KtRep :=
  (rotNodeT e0 addr q row x.1, x.2.1.tail ++ [AccTerm.mul (.inv (rootTermT x.1)) (x.2.1.headD .one)],
    [(0, .rotCup q (AccTerm.mul (.inv (rootTermT x.1)) (x.2.1.headD .one)))] ++ x.2.2.1.map (fun t => (t.1 + 2, t.2)) ++
      [(wordCountT x.1 + 3, .rotCap q (x.2.1.headD .one))], x.2.2.2)

/-- `k` tracked rotations on tokens (`rotKKt`). -/
def rotKR : ℕ → RNode → RNode
  | 0, x => x
  | _ + 1, ([], c) => ([], c)
  | k + 1, (q :: row, c) => rotKR k (row ++ [q], rotNodeR e0 addr q row c)

/-- **The tracked tensor product on tokens** (`tensorKt`). -/
def tensorR (x y : KtRep) : KtRep :=
  (x.1 ++ y.1 ++ [tensTok], x.2.1 ++ y.2.1.map (AccTerm.shift (varCountT x.1)),
    x.2.2.1 ++ y.2.2.1.map (fun t => (t.1 + wordCountT x.1, t.2.shift (varCountT x.1))),
    x.2.2.2.1 ++ y.2.2.2.1.map (fun c => (c.1.shift (varCountT x.1), c.2.1, c.2.2 + varCountT x.1)),
    x.2.2.2.2 ++ y.2.2.2.2.map fun t => (t.1, t.2 + varCountT x.1))

/-- The read entry of the pair `i` of a cap on tokens (`readEntryKtT`). -/
def readEntryR (p' : ℕ × Bool) (x : KtRep) (i : ℕ) : Option (MemberRead × (ℕ × ℕ × Bool) × ℕ) :=
  let j := tt.runCount p' - 1 - i
  let cF := tt.runLetter (p'.1, !p'.2) i
  let cP := tt.runLetter p' j
  let mF := MemberRead.at (tt.runEnd (p'.1, !p'.2) i) (x.2.1.headD .one)
  let mP := MemberRead.at (tt.runEnd p' j) ((x.2.1.drop 1).headD .one)
  let en := tt.runEnters (p'.1, !p'.2) i
  if (if en then tt.runRead (p'.1, !p'.2) i else tt.runRead p' j) then
    (x.2.2.2.1.find? fun t => t.2.1 == if en then cF else cP).map fun t =>
      (if en then .ratio t.1 mF mP else .ratio t.1 mP mF, if en then cP else cF, t.2.2)
  else none

/-- **The tracked cap on tokens** (`capNodeKtT`). -/
def capNodeR (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : KtRep) : KtRep :=
  (capNodeT tt.e0 tt.addrOf p' row x.1, x.2.1.drop 2,
    x.2.2.1 ++ [(wordCountT x.1, .ribCap (p'.1, !p'.2) (x.2.1.headD .one) p' ((x.2.1.drop 1).headD .one))],
    x.2.2.2.1 ++ (tt.runReads (p'.1, !p'.2)).filterMap (readEntryR tt p' x), x.2.2.2.2)

/-- The tracked fusion on tokens (`fuseNodesKtT`). -/
def fuseR (e : ℕ) (b : Bool) (x y : RNode) : RNode :=
  let x' := rotKR tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x
  let y' := rotKR tt.e0 tt.addrOf (y.1.idxOf (e, !b)) y
  let t := rotKR tt.e0 tt.addrOf (x'.1.length - 1) (x'.1 ++ y'.1, tensorR x'.2 y'.2)
  (t.1.drop 2, capNodeR tt (e, !b) (t.1.drop 2) t.2)

/-- The tracked cap of a loop on tokens (`capLoopKtT`). -/
def capLoopR (e : ℕ) (b : Bool) (x : RNode) : RNode :=
  let x' := rotKR tt.e0 tt.addrOf (x.1.idxOf (e, b)) x
  (x'.1.drop 2, capNodeR tt (e, !b) (x'.1.drop 2) x'.2)

/-- **One tracked step on tokens** (`elimStepKtT`). -/
def elimStepR (nodes : List RNode) : List RNode :=
  match fuseSplit nodes with
  | some (q, x, y, rest) => fuseR tt q.1 q.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (q, x, rest) => capLoopR tt q.1 q.2 x :: rest
    | none => nodes

/-- `k` tracked steps on tokens. -/
def eliminateRN : ℕ → List RNode → List RNode
  | 0, nodes => nodes
  | k + 1, nodes => eliminateRN k (elimStepR tt nodes)

/-- The tracked closure on tokens (`closeNodesKt`). -/
def closeR : List RNode → KtRep
  | [] => ([idTok (e0, false)], [], [], [], [])
  | x :: rest => tensorR x.2 (closeR rest)

end RepMoves

/-! ## The moves on tokens are the tracked moves -/

section Commute

variable {L : ExactFieldPresentation} {R : RecordDatum L} (tt : TrackTables) (e0 : ℕ) (addr : ℕ → ℕ)

/-- Rotating a tracked node commutes with taking its representation. -/
theorem toRep_rotNodeKt (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) :
    toRep (rotNodeKt e0 addr q row x) = rotNodeR e0 addr q row (toRep x) := by
  have hw : wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
      (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) x.1) (.identity (portAt addr q)))) =
      wordCount x.1 + 3 := by
    simp only [wordCount]
    omega
  simp only [toRep, rotNodeKt, rotNodeR, tokens_rotNode, rootTermT_tokens, wordCountT_tokens, hw]

/-- Iterated rotation commutes with taking the representation. -/
theorem mapSnd_rotKKt : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R),
    mapSnd toRep (rotKKt e0 addr k x) = rotKR e0 addr k (mapSnd toRep x)
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (q :: row, c) => by
      rw [rotKKt, mapSnd_rotKKt k]
      simp only [mapSnd, rotKR, toRep_rotNodeKt]

/-- The tensor commutes with taking the representation. -/
theorem toRep_tensorKt (x y : NodeKt R) : toRep (tensorKt x y) = tensorR (toRep x) (toRep y) := by
  simp only [toRep, tensorKt, tensorR, CExpr.tokens, varCountT_tokens, wordCountT_tokens]

/-- Capping commutes with taking the representation. -/
theorem toRep_capNodeKtT (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) :
    toRep (capNodeKtT tt p' row x) = capNodeR tt p' row (toRep x) := by
  simp only [toRep, capNodeKtT, capNodeR, tokens_capNode, wordCountT_tokens]
  rfl

/-- Fusion commutes with taking the representation. -/
theorem mapSnd_fuseNodesKtT (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeKt R) :
    mapSnd toRep (fuseNodesKtT tt e b x y) = fuseR tt e b (mapSnd toRep x) (mapSnd toRep y) := by
  have hx := mapSnd_rotKKt tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x
  have hy := mapSnd_rotKKt tt.e0 tt.addrOf (y.1.idxOf (e, !b)) y
  simp only [mapSnd] at hx hy
  simp only [fuseNodesKtT, fuseR, mapSnd]
  rw [← hx, ← hy]
  have ht := mapSnd_rotKKt tt.e0 tt.addrOf ((rotKKt tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotKKt tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x).1 ++ (rotKKt tt.e0 tt.addrOf (y.1.idxOf (e, !b)) y).1,
      tensorKt (rotKKt tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x).2 (rotKKt tt.e0 tt.addrOf (y.1.idxOf (e, !b)) y).2)
  simp only [mapSnd, toRep_tensorKt] at ht
  rw [← ht, toRep_capNodeKtT]

/-- Capping a loop commutes with taking the representation. -/
theorem mapSnd_capLoopKtT (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeKt R) :
    mapSnd toRep (capLoopKtT tt e b x) = capLoopR tt e b (mapSnd toRep x) := by
  have hx := mapSnd_rotKKt tt.e0 tt.addrOf (x.1.idxOf (e, b)) x
  simp only [mapSnd] at hx
  simp only [capLoopKtT, capLoopR, mapSnd]
  rw [← hx, toRep_capNodeKtT]

/-- An elimination step commutes with taking the representation. -/
theorem map_elimStepKtT (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    (elimStepKtT tt nodes).map (mapSnd toRep) = elimStepR tt (nodes.map (mapSnd toRep)) := by
  unfold elimStepKtT elimStepR
  rw [fuseSplit_mapSnd]
  cases fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    simp [mapSnd_fuseNodesKtT]
  | none =>
    simp only [Option.map_none]
    rw [capSplit_mapSnd]
    cases capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      simp [mapSnd_capLoopKtT]
    | none => rfl

/-- The elimination commutes with taking the representation. -/
theorem map_eliminateKtTN : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)),
    (eliminateKtTN tt k nodes).map (mapSnd toRep) = eliminateRN tt k (nodes.map (mapSnd toRep))
  | 0, _ => rfl
  | k + 1, nodes => by
      rw [eliminateKtTN, map_eliminateKtTN k, map_elimStepKtT]
      rfl

/-- Closing commutes with taking the representation. -/
theorem toRep_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R),
    toRep (closeNodesKt e0 nodes) = closeR e0 (nodes.map (mapSnd toRep))
  | [] => rfl
  | x :: rest => by
      rw [closeNodesKt, toRep_tensorKt, toRep_closeNodesKt rest]
      rfl

/-- **The tracked elimination on the tables is the elimination on tokens.** -/
theorem toRep_close_eliminate (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    toRep (closeNodesKtT tt (eliminateKtT tt nodes)) =
      closeR tt.e0 (eliminateRN tt tt.steps (nodes.map (mapSnd toRep))) := by
  rw [closeNodesKtT, toRep_closeNodesKt, eliminateKtT, map_eliminateKtTN]

end Commute

end CutGraph

end SymPlGH.Record.Direct
