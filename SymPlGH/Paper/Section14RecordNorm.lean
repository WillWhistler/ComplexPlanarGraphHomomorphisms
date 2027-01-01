module

public import SymPlGH.Paper.Section14RecordMoveWBReroot

/-!
# The normal form of a tree of a record (proof of Lemma 14.23, `Trees`)

After a move the trees of a record are brought back to normal form, bottom up (`RTree.norm`):

* an equality tensor at a further leg of an equality tensor is spliced into it, and an equality tensor without
  further legs (a leg that ends nowhere) is dropped;
* an equality tensor with one further leg is removed, and one with none is a leg that ends nowhere;
* a crossing on a leg that ends nowhere is removed (the clearing with `m = 0`: no node is written; the content of the
  face that reads its two sides is closed along them, `NormStep.stub`);
* two crossings that follow each other on a leg are one crossing by the concatenated string (one concatenation, and
  a dual when their passages differ, `NormStep.merge`);
* a crossing next to a readout leaf is absorbed into it (a dual and two concatenations, `NormStep.absorb`).

The state of the operation is the program and the next fresh key (`(WordProgram × ℕ)`). The steps are reported in order; their
namings (`normNaming`) give the legs of the new crossings and readout leaves. The tree of the diagram of the result
agrees with that of the tree with its crossings on legs that end nowhere removed (`RTree.clearStubs`), and the result
is in normal form when the tree has a leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The steps -/

/-- **One step of the normal form**: a crossing (key, node of its string, passage) on a leg that ends nowhere is
removed; two crossings `k₁` (outer, `n₁` letters) and `k₂` (inner, `n₂` letters) become the crossing `key` by the
node `node`; the crossing `kc` (of `n` letters) is absorbed into the readout leaf `kr` (of `m` letters), giving the
readout leaf `key` on the node `node`. -/
inductive NormStep
  | stub (key node : ℕ) (inv : Bool)
  | merge (key k₁ k₂ n₁ n₂ node : ℕ)
  | absorb (key kc kr n m node : ℕ)
  deriving DecidableEq

/-- The naming after one step. -/
def NormStep.naming : NormStep → Naming → Naming
  | .stub _ _ _, nm => nm
  | .merge key k₁ k₂ n₁ n₂ _, nm => mergeNaming nm key k₁ k₂ n₁ n₂
  | .absorb key kc kr n m _, nm => absorbNaming nm key kc kr n m

/-- **The naming after a list of steps**, in order. -/
def normNaming (steps : List NormStep) (nm : Naming) : Naming :=
  steps.foldl (fun g x => x.naming g) nm

/-- A step that removes a crossing on a leg that ends nowhere. -/
def NormStep.isStub : NormStep → Prop
  | .stub _ _ _ => True
  | _ => False

/-- The crossings removed on legs that end nowhere, in order: key, node of the string, passage. -/
def NormStep.stubs (steps : List NormStep) : List (ℕ × ℕ × Bool) :=
  steps.filterMap fun x => match x with
    | .stub key p inv => some (key, p, inv)
    | _ => none

/-- **The node of two merged crossings**: the crossing by the node `p₁` (outer) and the crossing by `p₂` (inner);
the node, the passage of the merged crossing, and the program. One concatenation for one passage; a dual and a
concatenation for two. -/
def mergeNodes (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) : ℕ × Bool × WordProgram :=
  if inv₁ = inv₂ then (ws.length, inv₁, ws ++ [mergeNode p₁ p₂ inv₁])
  else if inv₁ then (ws.length + 1, false, ws ++ [.dual p₁, .cat p₂ ws.length])
  else (ws.length + 1, false, ws ++ [.dual p₂, .cat ws.length p₁])

/-! ## The operation -/

/-- The trees that a tree contributes to the further legs of an equality tensor: the further legs of an equality
tensor, which is spliced in, or the tree itself. -/
def RTree.spliceOne : RTree → List RTree
  | .equality cs => cs.trees
  | t => [t]

/-- The tree of an equality tensor with the given further legs: a leg that ends nowhere, the one further leg, or the
equality tensor. -/
def RTree.collapse : List RTree → RTree
  | [] => .equality .nil
  | [t] => t
  | t :: u :: ts => .equality (RForest.ofTrees (t :: u :: ts))

/-- **A crossing over a tree in normal form**: removed on a leg that ends nowhere, merged with a crossing below it,
absorbed into a readout leaf below it, or kept. -/
def RTree.crossOn (key p : ℕ) (inv : Bool) : RTree → (WordProgram × ℕ) → RTree × (WordProgram × ℕ) × List NormStep
  | .equality .nil, s => (.equality .nil, s, [.stub key p inv])
  | .crossing k₂ p₂ inv₂ c₂, s =>
    (.crossing s.2 (mergeNodes s.1 p inv p₂ inv₂).1 (mergeNodes s.1 p inv p₂ inv₂).2.1 c₂,
      ((mergeNodes s.1 p inv p₂ inv₂).2.2, s.2 + 1),
      [.merge s.2 key k₂ (crossWord s.1 p inv).length (crossWord s.1 p₂ inv₂).length
        (mergeNodes s.1 p inv p₂ inv₂).1])
  | .readout kr k z d, s =>
    (.readout s.2 k (s.1.length + 2) (d + 1), (s.1 ++ absorbNodes s.1 p z inv, s.2 + 1),
      [.absorb s.2 key kr (crossWord s.1 p inv).length (s.1.word z).length (s.1.length + 2)])
  | .equality (.cons t rest), s => (.crossing key p inv (.equality (.cons t rest)), s, [])
  | .corner c, s => (.crossing key p inv (.corner c), s, [])

mutual
/-- **The normal form of a tree of a record** (proof of Lemma 14.23, `Trees`), from the program and the next fresh
key: the tree, the program and the next fresh key after it, and the steps made, in order. -/
def RTree.norm : RTree → (WordProgram × ℕ) → RTree × (WordProgram × ℕ) × List NormStep
  | .equality cs, s => (RTree.collapse (RForest.norm cs s).1, (RForest.norm cs s).2.1, (RForest.norm cs s).2.2)
  | .crossing key p inv c, s =>
    ((RTree.crossOn key p inv (RTree.norm c s).1 (RTree.norm c s).2.1).1,
      (RTree.crossOn key p inv (RTree.norm c s).1 (RTree.norm c s).2.1).2.1,
      (RTree.norm c s).2.2 ++ (RTree.crossOn key p inv (RTree.norm c s).1 (RTree.norm c s).2.1).2.2)
  | .readout key k p d, s => (.readout key k p d, s, [])
  | .corner c, s => (.corner c, s, [])

/-- The normal form of the further legs of an equality tensor: their trees, spliced. -/
def RForest.norm : RForest → (WordProgram × ℕ) → List RTree × (WordProgram × ℕ) × List NormStep
  | .nil, s => ([], s, [])
  | .cons t rest, s =>
    ((RTree.norm t s).1.spliceOne ++ (RForest.norm rest (RTree.norm t s).2.1).1,
      (RForest.norm rest (RTree.norm t s).2.1).2.1,
      (RTree.norm t s).2.2 ++ (RForest.norm rest (RTree.norm t s).2.1).2.2)
end

mutual
/-- **A tree with its crossings on legs that end nowhere removed**: a crossing over a tree without leaves becomes a
leg that ends nowhere. -/
def RTree.clearStubs : RTree → RTree
  | .equality cs => .equality cs.clearStubs
  | .crossing key p inv c => if c.leaves = 0 then .equality .nil else .crossing key p inv c.clearStubs
  | .readout key k p d => .readout key k p d
  | .corner c => .corner c

/-- A forest with its crossings on legs that end nowhere removed. -/
def RForest.clearStubs : RForest → RForest
  | .nil => .nil
  | .cons t rest => .cons t.clearStubs rest.clearStubs
end


/-! ## The items of the readings after the steps -/

/-- **The items after one step of the normal form**: the sides of two merged crossings become the sides of the merged
crossing (at the places of the outer one), the near side, the readout leaf and the far side of an absorbed crossing
become the new readout leaf (at the place of the near side), the sides of a removed crossing are dropped. -/
def NormStep.applyItems : NormStep → List RItem → List RItem
  | .merge key k₁ k₂ _ _ P, l => l.filterMap fun it =>
      if it.key = k₁ ∧ it.side.isSome then some ⟨key, it.side, P⟩
      else if it.key = k₂ ∧ it.side.isSome then none else some it
  | .absorb key kc kr _ _ P, l => l.filterMap fun it =>
      if it.key = kc ∧ it.side = some false then some ⟨key, none, P⟩
      else if (it.key = kc ∧ it.side = some true) ∨ (it.key = kr ∧ it.side = none) then none else some it
  | .stub key _ _, l => l.filter fun it => !(decide (it.key = key) && it.side.isSome)

/-- The items after the steps of a normal form, in order. -/
def NormStep.applyAll (steps : List NormStep) (l : List RItem) : List RItem :=
  steps.foldl (fun l x => x.applyItems l) l

/-- **An item that a step reads**: a side of one of the two merged crossings; a side of the absorbed crossing or the
readout leaf it is absorbed into; a side of the removed crossing. -/
def NormStep.Touches : NormStep → RItem → Prop
  | .merge _ k₁ k₂ _ _ _, it => (it.key = k₁ ∨ it.key = k₂) ∧ it.side.isSome
  | .absorb _ kc kr _ _ _, it => (it.key = kc ∧ it.side.isSome) ∨ (it.key = kr ∧ it.side = none)
  | .stub key _ _, it => it.key = key ∧ it.side.isSome

/-- **A group of items that a step replaces**, adjacent and in the order of the contour: the near sides of the outer
then the inner crossing (of distinct keys), or the far sides of the inner then the outer crossing, of `n₁` and `n₂`
letters; the near
side of the absorbed crossing, the readout leaf and its far side, of `n`, `m` and `n` letters. -/
def NormStep.Group (ws : WordProgram) : NormStep → List RItem → Prop
  | .merge _ k₁ k₂ n₁ n₂ _, g => k₁ ≠ k₂ ∧ ∃ p₁ p₂, (ws.word p₁).length = n₁ ∧ (ws.word p₂).length = n₂ ∧
      (g = [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] ∨ g = [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩])
  | .absorb _ kc kr n m _, g => ∃ p p' z, (ws.word p).length = n ∧ (ws.word p').length = n ∧
      (ws.word z).length = m ∧ g = [⟨kc, some false, p⟩, ⟨kr, none, z⟩, ⟨kc, some true, p'⟩]
  | .stub _ _ _, _ => False

/-- **The items of an entry are in groups for a step**: the entry is cut into segments, each either free of the items
the step reads or one group that it replaces. -/
def NormStep.Segments (ws : WordProgram) (x : NormStep) (l : List RItem) : Prop :=
  ∃ segs : List (List RItem), l = segs.flatten ∧ ∀ g ∈ segs, (∀ it ∈ g, ¬ x.Touches it) ∨ x.Group ws g

/-- **The items of an entry are in groups for every step**, each step read on the items after the steps before it
(a removed crossing needs no group). -/
def NormStep.AllSegments (ws : WordProgram) : List NormStep → List RItem → Prop
  | [], _ => True
  | x :: rest, l => (x.isStub ∨ x.Segments ws l) ∧
      NormStep.AllSegments ws rest (x.applyItems l)

/-- **What a step leaves in the record**, on the final program and naming: the stub's string lies on the program;
the merged crossing has the near sides of `k₁` then `k₂` as its near side and the far sides of `k₂` then `k₁` as its
far side, its node of `n₂ + n₁` letters; the new readout leaf reads the near side of `kc`, the readout `kr` and the far
side of `kc`, its node of `n + m + n` letters. The keys that a step names lie below `b`. -/
def NormStep.Legs (ws : WordProgram) (nm : Naming) (b : ℕ) : NormStep → Prop
  | .stub key p _ => key < b ∧ p < ws.length
  | .merge key k₁ k₂ n₁ n₂ P => key < b ∧ k₁ < b ∧ k₂ < b ∧ P < ws.length ∧ (ws.word P).length = n₂ + n₁ ∧
      names nm key nearSide 0 (n₁ + n₂) = names nm k₁ nearSide 0 n₁ ++ names nm k₂ nearSide 0 n₂ ∧
      names nm key farSide 0 (n₂ + n₁) = names nm k₂ farSide 0 n₂ ++ names nm k₁ farSide 0 n₁
  | .absorb key kc kr n m P => key < b ∧ kc < b ∧ kr < b ∧ P < ws.length ∧ (ws.word P).length = n + m + n ∧
      names nm key readSide 0 (n + m + n) =
        names nm kc nearSide 0 n ++ names nm kr readSide 0 m ++ names nm kc farSide 0 n

/-- **The program, the keys and the naming after the normal form**: the program grows by appended nodes and refers
backwards; the next fresh key grows; the naming changes only at the new keys. -/
structure NormOK (s s' : (WordProgram × ℕ)) (steps : List NormStep) : Prop where
  grow : ∃ more, s'.1 = s.1 ++ more
  backward : Backward s'.1
  keys : s.2 ≤ s'.2
  naming : ∀ (nm : Naming) (κ : ℕ), (κ < s.2 ∨ s'.2 ≤ κ) → normNaming steps nm κ = nm κ

end SymPlGH.Paper.Section14Record
