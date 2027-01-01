module

public import SymPlGH.Even.Direct.Compile.CompileNodeExpr
/-!
# The postfix tokens of a compressed expression

Lemmas 14.23, 14.34 and 14.37: the compressed expression
of a terminal state is written as a postfix list of tokens, one per constructor (a tag, a number and
two oriented word addresses), a selection as its tag followed by one token per letter
(`CExpr.tokens`). The tokens are read back by a stack parser (`CExpr.parse`), which gives the bit
encoding of compressed expressions (`compressBits`).

The elimination of Lemma 14.23 acts on the tokens of the node expressions by appending fixed pieces
(`idRowT`, `rotNodeT`, `rotKT`, `capNodeT`, `fuseNodesT`, `capLoopT`, `elimStepT`, `eliminateT`,
`closeNodesT`); the tokens of the eliminated expression are these operations on the tokens of the
initial nodes (`tokens_closeNodes_eliminate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- A token of the postfix serialization of a compressed expression: a tag, a number and two oriented
word addresses. -/
abbrev CToken := ℕ × ℕ × (ℕ × Bool) × (ℕ × Bool)

/-- The bit encoding of an oriented word address. -/
abbrev cportBits : BitEncoding (ℕ × Bool) := prodBitEncoding natBitEncoding boolBitEncoding

/-- The bit encoding of a token. -/
abbrev ctokenBits : BitEncoding CToken :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding cportBits cportBits))

/-- The token of an identity. -/
abbrev idTok (w : ℕ × Bool) : CToken := (3,0,w,(0,false))
/-- The token of a cup. -/
abbrev cupTok (w : ℕ × Bool) : CToken := (4,0,w,(0,false))
/-- The token of a cap. -/
abbrev capTok (w : ℕ × Bool) : CToken := (5,0,w,(0,false))
/-- The token of a composition. -/
abbrev compTok : CToken := (8,0,(0,false),(0,false))
/-- The token of a tensor product. -/
abbrev tensTok : CToken := (9,0,(0,false),(0,false))

variable {n : ℕ} {S : CouponSignature n}

namespace CExpr

/-- The token of one letter of a selection. -/
abbrev letterTok (a : Fin n) : CToken := (7,a.val,(0,false),(0,false))

/-- **The postfix tokens of a compressed expression**: children first, constructor last. -/
def tokens : CExpr S → List CToken
  | occ k => [(0,k.val,(0,false),(0,false))]
  | read a => [(1,a.val,(0,false),(0,false))]
  | table l s t => [(2,l,s,t)]
  | identity w => [idTok w]
  | cup w => [cupTok w]
  | cap w => [capTok w]
  | select ls => (6,0,(0,false),(0,false)) :: ls.map letterTok
  | comp f g => tokens f ++ tokens g ++ [compTok]
  | tensor f g => tokens f ++ tokens g ++ [tensTok]

/-- One step of the stack parser of tokens. -/
def parseStep (stack : List (CExpr S)) (t : CToken) : Option (List (CExpr S)) :=
  match t, stack with
  | (0,a,_,_), st => if h : a < S.coupons then some (occ ⟨a,h⟩ :: st) else none
  | (1,a,_,_), st => if h : a < n then some (read ⟨a,h⟩ :: st) else none
  | (2,l,s,u), st => some (table l s u :: st)
  | (3,_,w,_), st => some (identity w :: st)
  | (4,_,w,_), st => some (cup w :: st)
  | (5,_,w,_), st => some (cap w :: st)
  | (6,_,_,_), st => some (select [] :: st)
  | (7,a,_,_), select ls :: st => if h : a < n then some (select (ls ++ [⟨a,h⟩]) :: st) else none
  | (8,_,_,_), g :: f :: st => some (comp f g :: st)
  | (9,_,_,_), g :: f :: st => some (tensor f g :: st)
  | _, _ => none

/-- Parsing letter tokens on a selection extends the selection by those letters. -/
theorem parse_letters (rest : List CToken) (st : List (CExpr S)) :
    ∀ (ls' ls : List (Fin n)), (ls'.map letterTok ++ rest).foldlM parseStep (select ls :: st) =
      rest.foldlM parseStep (select (ls ++ ls') :: st)
  | [], ls => by simp
  | a :: ls', ls => by
    rw [List.map_cons, List.cons_append, List.foldlM_cons]
    have : parseStep (S := S) (select ls :: st) (letterTok a) = some (select (ls ++ [a]) :: st) := by
      simp [parseStep, letterTok, a.isLt]
    rw [this]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [parse_letters rest st ls' (ls ++ [a])]
    simp

/-- Parsing the tokens of an expression pushes the expression on the stack. -/
theorem parse_tokens_append (e : CExpr S) (rest : List CToken) (stack : List (CExpr S)) :
    (e.tokens ++ rest).foldlM parseStep stack = rest.foldlM parseStep (e :: stack) := by
  induction e generalizing rest stack with
  | occ k => simp [tokens, parseStep, k.isLt]
  | read a => simp [tokens, parseStep, a.isLt]
  | table l s t => simp [tokens, parseStep]
  | identity w => simp [tokens, parseStep]
  | cup w => simp [tokens, parseStep]
  | cap w => simp [tokens, parseStep]
  | select ls =>
    rw [tokens, List.cons_append, List.foldlM_cons]
    have : parseStep (S := S) stack (6,0,(0,false),(0,false)) = some (select [] :: stack) := by
      simp [parseStep]
    rw [this]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [parse_letters rest stack ls []]
    simp
  | comp f g ihf ihg =>
    rw [tokens, List.append_assoc, List.append_assoc, ihf, ihg]
    simp [parseStep]
  | tensor f g ihf ihg =>
    rw [tokens, List.append_assoc, List.append_assoc, ihf, ihg]
    simp [parseStep]

/-- Parse a token list: exactly one expression must remain. -/
def parse (ts : List CToken) : Option (CExpr S) :=
  (ts.foldlM parseStep []).bind fun
    | [e] => some e
    | _ => none

/-- Parsing the tokens of an expression gives back the expression. -/
theorem parse_tokens (e : CExpr S) : parse e.tokens = some e := by
  have run := parse_tokens_append e [] []
  rw [List.append_nil] at run
  rw [parse, run]
  rfl

end CExpr

/-- **The bit encoding of compressed expressions**: the framed list of their postfix tokens. -/
def compressBits : BitEncoding (CExpr S) where
  encode e := (listBitEncoding ctokenBits).encode e.tokens
  decode bits := ((listBitEncoding ctokenBits).decode bits).bind CExpr.parse
  decode_encode e := by
    rw [(listBitEncoding ctokenBits).decode_encode]
    exact CExpr.parse_tokens e

/-- The encoding of a compressed expression is the encoding of its tokens. -/
theorem compressBits_encode (e : CExpr S) :
    compressBits.encode e = (listBitEncoding ctokenBits).encode e.tokens := rfl

/-! ## The elimination on tokens -/

section Elimination

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- The tokens of the identity of a row. -/
def idRowT (row : List (ℕ × Bool)) : List CToken :=
  row.map (fun p => idTok (portAt addr p)) ++ idTok (e0,false) :: List.replicate row.length tensTok

/-- The tokens of an identity row are the identity row tokens `idRowT` of the row. -/
theorem tokens_idRow : ∀ row : List (ℕ × Bool), (idRow (S := S) e0 addr row).tokens = idRowT e0 addr row
  | [] => rfl
  | p :: row => by
    rw [idRow, CExpr.tokens, tokens_idRow row]
    simp [idRowT, CExpr.tokens, List.replicate_succ']

/-- The tokens of the rotation of a node by one port. -/
def rotNodeT (p : ℕ × Bool) (row : List (ℕ × Bool)) (t : List CToken) : List CToken :=
  [cupTok (mate (portAt addr p)), idTok (mate (portAt addr p))] ++ t ++
    [tensTok, idTok (portAt addr p), tensTok, compTok, capTok (portAt addr p)] ++ idRowT e0 addr row ++
    [tensTok, idTok (portAt addr p), tensTok, compTok]

/-- The tokens of a rotated node are the rotation tokens of its old tokens. -/
theorem tokens_rotNode (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) :
    (rotNode e0 addr p row c).tokens = rotNodeT e0 addr p row c.tokens := by
  simp [rotNode, rotateExpr, CExpr.tokens, rotNodeT, tokens_idRow, mate]

/-- The tokens of `k` rotations of a node. -/
def rotKT : ℕ → List (ℕ × Bool) × List CToken → List (ℕ × Bool) × List CToken
  | 0, x => x
  | _ + 1, ([],c) => ([],c)
  | k + 1, (p :: row,c) => rotKT k (row ++ [p],rotNodeT e0 addr p row c)

/-- Rotation commutes with taking tokens. -/
theorem rotKT_mapSnd : ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S),
    rotKT e0 addr k (mapSnd CExpr.tokens x) = mapSnd CExpr.tokens (rotK e0 addr k x)
  | 0, x => rfl
  | _ + 1, ([],c) => rfl
  | k + 1, (p :: row,c) => by
    rw [rotK, ← rotKT_mapSnd k]
    simp only [rotKT, mapSnd, tokens_rotNode]

/-- The tokens of a cap at the front of a node. -/
def capNodeT (p' : ℕ × Bool) (row : List (ℕ × Bool)) (t : List CToken) : List CToken :=
  t ++ capTok (portAt addr p') :: (idRowT e0 addr row ++ [tensTok, compTok])

/-- The tokens of a capped node are the capping tokens of its old tokens. -/
theorem tokens_capNode (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) :
    (capNode e0 addr p' row c).tokens = capNodeT e0 addr p' row c.tokens := by
  simp [capNode, CExpr.tokens, capNodeT, tokens_idRow]

/-- The tokens of the fusion of two nodes along the ribbon `e`. -/
def fuseNodesT (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × List CToken) : List (ℕ × Bool) × List CToken :=
  let x' := rotKT e0 addr (x.1.idxOf (e,b) + 1) x
  let y' := rotKT e0 addr (y.1.idxOf (e,!b)) y
  let t := rotKT e0 addr (x'.1.length - 1) (x'.1 ++ y'.1,x'.2 ++ y'.2 ++ [tensTok])
  (t.1.drop 2,capNodeT e0 addr (e,!b) (t.1.drop 2) t.2)

/-- Fusion commutes with taking tokens. -/
theorem fuseNodesT_mapSnd (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × CExpr S) :
    fuseNodesT e0 addr e b (mapSnd CExpr.tokens x) (mapSnd CExpr.tokens y) =
      mapSnd CExpr.tokens (fuseNodes e0 addr e b x y) := by
  have hx := rotKT_mapSnd e0 addr (x.1.idxOf (e,b) + 1) x
  have hy := rotKT_mapSnd e0 addr (y.1.idxOf (e,!b)) y
  simp only [fuseNodesT, fuseNodes, mapSnd] at hx hy ⊢
  rw [hx, hy]
  have ht := rotKT_mapSnd e0 addr ((rotK e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
    ((rotK e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotK e0 addr (y.1.idxOf (e,!b)) y).1,
      CExpr.tensor (rotK e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotK e0 addr (y.1.idxOf (e,!b)) y).2)
  simp only [mapSnd, CExpr.tokens] at ht
  rw [ht, tokens_capNode]

/-- The tokens of the cap of a loop of a node. -/
def capLoopT (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × List CToken) : List (ℕ × Bool) × List CToken :=
  let x' := rotKT e0 addr (x.1.idxOf (e,b)) x
  (x'.1.drop 2,capNodeT e0 addr (e,!b) (x'.1.drop 2) x'.2)

/-- Capping a loop commutes with taking tokens. -/
theorem capLoopT_mapSnd (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × CExpr S) :
    capLoopT e0 addr e b (mapSnd CExpr.tokens x) = mapSnd CExpr.tokens (capLoop e0 addr e b x) := by
  have hx := rotKT_mapSnd e0 addr (x.1.idxOf (e,b)) x
  simp only [capLoopT, capLoop, mapSnd] at hx ⊢
  rw [hx, tokens_capNode]

/-- One step of the elimination on tokens. -/
def elimStepT (nodes : List (List (ℕ × Bool) × List CToken)) : List (List (ℕ × Bool) × List CToken) :=
  match fuseSplit nodes with
  | some (p,x,y,rest) => fuseNodesT e0 addr p.1 p.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (p,x,rest) => capLoopT e0 addr p.1 p.2 x :: rest
    | none => nodes

/-- An elimination step commutes with taking tokens. -/
theorem elimStepT_mapSnd (nodes : List (List (ℕ × Bool) × CExpr S)) :
    elimStepT e0 addr (nodes.map (mapSnd CExpr.tokens)) = (elimStep e0 addr nodes).map (mapSnd CExpr.tokens) := by
  unfold elimStepT elimStep
  rw [fuseSplit_mapSnd]
  cases fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    simp [fuseNodesT_mapSnd]
  | none =>
    simp only [Option.map_none]
    rw [capSplit_mapSnd]
    cases capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      simp [capLoopT_mapSnd]
    | none => rfl

/-- `k` steps of the elimination on tokens. -/
def eliminateT : ℕ → List (List (ℕ × Bool) × List CToken) → List (List (ℕ × Bool) × List CToken)
  | 0, nodes => nodes
  | k + 1, nodes => eliminateT k (elimStepT e0 addr nodes)

/-- Elimination commutes with taking tokens. -/
theorem eliminateT_mapSnd : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)),
    eliminateT e0 addr k (nodes.map (mapSnd CExpr.tokens)) = (eliminate e0 addr k nodes).map (mapSnd CExpr.tokens)
  | 0, _ => rfl
  | k + 1, nodes => by
    rw [eliminateT, elimStepT_mapSnd, eliminateT_mapSnd k]
    rfl

/-- The tokens of the tensor product of the nodes. -/
def closeNodesT : List (List (ℕ × Bool) × List CToken) → List CToken
  | [] => [idTok (e0,false)]
  | x :: rest => x.2 ++ closeNodesT rest ++ [tensTok]

/-- Closing the nodes commutes with taking tokens. -/
theorem closeNodesT_mapSnd : ∀ nodes : List (List (ℕ × Bool) × CExpr S),
    closeNodesT e0 (nodes.map (mapSnd CExpr.tokens)) = (closeNodes e0 nodes).tokens
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons, closeNodesT, closeNodesT_mapSnd rest]
    rfl

/-- **The tokens of the eliminated expression of a list of nodes.** -/
theorem tokens_closeNodes_eliminate (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)) :
    (closeNodes e0 (eliminate e0 addr k nodes)).tokens =
      closeNodesT e0 (eliminateT e0 addr k (nodes.map (mapSnd CExpr.tokens))) := by
  rw [eliminateT_mapSnd, closeNodesT_mapSnd]

end Elimination

end SymPlGH.Record.Direct
