module

public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.TerminalStrands
public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product

/-!
# The keys of the recipe words as a straight-line program

Lemma 14.34 (each segment references a ribbon interval forward or in reversed dual order, or starts a fresh letter, and
the words are references to earlier words, of polynomial size; an order reversal independent of dualization stores four
addresses per node, indexed by order and pointwise duality).

The key of a letter of a recipe word is the letter node of the decorated replay that it reads, with an orientation: a
letter of a port ribbon, or the leaf of the written copy of the first letter of a strand meeting no port. The keys of
the recipe words are given by a straight-line program (`KeySLP`) over two sources of keys: the port places of the
nodes of the state, in node order (`portKeysOf`, defined from the state), and intervals of copies of first letters of
strands (`repKeys`), each source also read pointwise in the other orientation (`flip`). A node reads an interval of an
earlier node (`sub`), concatenates two earlier nodes (`cat`), reads an earlier node in reversed dual order (`dual`), or
is empty. Every node has a key word (`slpWord`, by a pass over the nodes, `slpReads`), and every recipe word has a root
node (`rootOf`). `KeySLPOK p key S` says that the root of every recipe word of an owner reads the keys `key` of its
letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner

/-! ## The nodes -/

/-- **A node of the straight-line program of the keys**: a source of keys (the port places of the nodes, or the copies
of first letters of strands meeting no port), read pointwise in the other orientation when `flip`; the letters
`k ≤ i < k + n` of an earlier node; the concatenation of two earlier nodes; an earlier node in reversed dual order; the
empty word. -/
inductive KNode where
  | ports (flip : Bool)
  | reps (flip : Bool)
  | sub (u k n : ℕ)
  | cat (u v : ℕ)
  | dual (u : ℕ)
  | empty
  deriving DecidableEq

/-- The code of a node: a tag and three numbers. -/
def knodeCode : KNode → ℕ × ℕ × ℕ × ℕ
  | .ports b => (0, if b then 1 else 0, 0, 0)
  | .reps b => (1, if b then 1 else 0, 0, 0)
  | .sub u k n => (2, u, k, n)
  | .cat u v => (3, u, v, 0)
  | .dual u => (4, u, 0, 0)
  | .empty => (5, 0, 0, 0)

/-- The node of a code. -/
def knodeDecode : ℕ × ℕ × ℕ × ℕ → Option KNode
  | (0, b, _, _) => some (.ports (b == 1))
  | (1, b, _, _) => some (.reps (b == 1))
  | (2, u, k, n) => some (.sub u k n)
  | (3, u, v, _) => some (.cat u v)
  | (4, u, _, _) => some (.dual u)
  | (5, _, _, _) => some .empty
  | _ => none

/-- The bit encoding of the code of a node. -/
abbrev knodeCodeBits : BitEncoding (ℕ × ℕ × ℕ × ℕ) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))

/-- **The bit encoding of a node.** -/
def knodeBits : BitEncoding KNode where
  encode x := knodeCodeBits.encode (knodeCode x)
  decode bits := (knodeCodeBits.decode bits).bind knodeDecode
  decode_encode x := by
    rw [Computability.Encoding.decode_encode]
    rcases x with b | b | ⟨u, k, n⟩ | ⟨u, v⟩ | u | _ <;> try cases b
    all_goals rfl

/-- **The straight-line program of the keys**: its nodes, the intervals `(w, s, n)` of copies of first letters of
strands (the letters `s ≤ i < s + n` of the recipe word `w`), and the root node of every recipe word. -/
abbrev KeySLP := List KNode × (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ))

/-- The bit encoding of a straight-line program of the keys. -/
abbrev keySLPBits : BitEncoding KeySLP :=
  prodBitEncoding (listBitEncoding knodeBits) (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding))) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))

/-! ## The key words -/

/-- Keys read pointwise in the other orientation when `b`. -/
def flipKeys (b : Bool) (l : List (ℕ × Bool)) : List (ℕ × Bool) := l.map fun k => (k.1, xor k.2 b)

/-- Keys read in reversed dual order: the other orientation, in the reverse order. -/
def dualKeys (l : List (ℕ × Bool)) : List (ℕ × Bool) := (l.map fun s => (s.1, !s.2)).reverse

/-- **The keys of the port places of the nodes of a state**, in node order: the letter node and the orientation of every
segment of every port (`portSegsZero`). -/
def portKeysOf (p : MacroState) : List (ℕ × Bool) := (p.1.2.2.flatMap (portSegsZero p)).map fun s => (s.1, s.2.1)

/-- **The keys of intervals of copies of first letters of strands**: the leaf occurrences of the written copies of the
recipe words at the letters of the intervals. -/
def repKeys (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) : List (ℕ × Bool) :=
  reps.flatMap fun r => ((chainOccs p r.1).drop r.2.1).take r.2.2

/-- **The key word of a node** from the key words of the nodes before it (`[]` at any other node). -/
def readKNode (P Rk : List (ℕ × Bool)) (acc : List (List (ℕ × Bool))) : KNode → List (ℕ × Bool)
  | .ports b => flipKeys b P
  | .reps b => flipKeys b Rk
  | .sub u k n => ((acc.getD u []).drop k).take n
  | .cat u v => acc.getD u [] ++ acc.getD v []
  | .dual u => dualKeys (acc.getD u [])
  | .empty => []

/-- The key words of a list of nodes, each read from the nodes before it. -/
def slpReadsOf (P Rk : List (ℕ × Bool)) (ns : List KNode) : List (List (ℕ × Bool)) :=
  ns.foldl (fun acc n => acc ++ [readKNode P Rk acc n]) []

/-- **The key words of the nodes** of a straight-line program of the keys. -/
def slpReads (p : MacroState) (S : KeySLP) : List (List (ℕ × Bool)) := slpReadsOf (portKeysOf p) (repKeys p S.2.1) S.1

/-- **The key word of a node** (`[]` off the program). -/
def slpWord (p : MacroState) (S : KeySLP) (u : ℕ) : List (ℕ × Bool) := (slpReads p S).getD u []

/-- **The root node of a recipe word.** -/
def rootOf (S : KeySLP) (w : ℕ) : ℕ := tableAddr' S.2.2 w

/-- **A straight-line program of the keys gives the keys of the recipe words** (Lemma 14.34): one root for every recipe
word, in the order of `recipeAddrs`; every interval of copies lies in a recipe word of an owner, every letter of it
keyed to its own copy (the first letter of a strand meeting no port); and the root of every recipe word of an owner
reads the keys `key` of its letters. -/
structure KeySLPOK (p : MacroState) (key : MacroVertex → SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × Bool)
    (S : KeySLP) : Prop where
  addrs : S.2.2.map Prod.fst = recipeAddrs p
  reps : ∀ r ∈ S.2.1, ∃ v ∈ p.1.2.2, ∃ e, v.1 = .inr e ∧ r.1 ∈ e.addresses ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length ∧
    ∀ i, r.2.1 ≤ i → i < r.2.1 + r.2.2 → key v e (r.1, i) = (chainOccs p r.1).getD i (0, false)
  keys : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
    slpWord p S (rootOf S w) = (Expr.posWord p.1.1 w).map (key v e)

/-! ## The pass over the nodes -/

/-- The reads of no nodes are empty. -/
@[simp] theorem slpReadsOf_nil (P Rk : List (ℕ × Bool)) : slpReadsOf P Rk [] = [] := rfl

/-- The reads of one more node append the read of that node. -/
theorem slpReadsOf_append_singleton (P Rk : List (ℕ × Bool)) (ns : List KNode) (n : KNode) :
    slpReadsOf P Rk (ns ++ [n]) = slpReadsOf P Rk ns ++ [readKNode P Rk (slpReadsOf P Rk ns) n] := by
  unfold slpReadsOf
  rw [List.foldl_append]
  rfl

/-- There is one read per node. -/
@[simp] theorem length_slpReadsOf (P Rk : List (ℕ × Bool)) (ns : List KNode) :
    (slpReadsOf P Rk ns).length = ns.length := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns n ih => simp [slpReadsOf_append_singleton, ih]

/-- **A longer list of nodes keeps the key words of the earlier nodes.** -/
theorem slpReadsOf_prefix (P Rk : List (ℕ × Bool)) (ns ms : List KNode) :
    ∃ more, slpReadsOf P Rk (ns ++ ms) = slpReadsOf P Rk ns ++ more := by
  induction ms using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ms m ih =>
      obtain ⟨more, h⟩ := ih
      refine ⟨more ++ [readKNode P Rk (slpReadsOf P Rk (ns ++ ms)) m], ?_⟩
      rw [← List.append_assoc, slpReadsOf_append_singleton, h, List.append_assoc]

/-- Dualizing keys keeps their number. -/
@[simp] theorem length_dualKeys (l : List (ℕ × Bool)) : (dualKeys l).length = l.length := by
  simp [dualKeys]

/-- Flipping keys keeps their number. -/
@[simp] theorem length_flipKeys (b : Bool) (l : List (ℕ × Bool)) : (flipKeys b l).length = l.length := by
  simp [flipKeys]

end KeyRuns

end SymPlGH.Record.Direct
