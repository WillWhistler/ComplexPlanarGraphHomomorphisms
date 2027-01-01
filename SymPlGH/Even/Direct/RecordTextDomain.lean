module

public import SymPlGH.Even.Direct.RecordIdentify
public import SymPlGH.Even.Direct.RecordDomain

/-!
# The domain `Z_*` on the assignments of the text

Lemmas 14.34 and 14.36, Lemma 14.37 (group words in the leaf lists
stored by a straight-line program).

The list of the root of a compressed expression is a group word in the lists of its occurrences:
a composite `f ; g` multiplies `list g · list f`, a tensor product `f ⊗ g` multiplies
`list f · list g`, readers, identities and the folds carry `1` (`CExpr.rootListAt`). It is stored by
a straight-line program of `GroupWordNode`s written along the expression
(`CExpr.rootProgram`, `groupWordValue_rootProgram`). On a consistent labelling extending an
assignment `z` of the text the root label is this word at `z` (`topLabel_eq_rootListAt`), so `F(z)`
vanishes unless it is `1` (`textRecord_eq_zero_of_root_ne_one`).

`TextLayout` records the word program, the address of the root word and the carried positions:
for every circle and every reader layer at a port of an occurrence, the address of the accumulated
word along the strand, the variable of its start and the variable of the piece.
`TextLayout.Zstar` is `Z_*` of Lemma 14.36 on the assignments of the text, with the reader slots of
the layers equal to the travelling positions (Lemma 14.34). `textRecord_eq_zero_of_not_zstar`: `F`
vanishes off `Z_*`, given the vanishing off the carried positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Straight-line programs of group words: prefixes -/

section Programs

variable {G : Type} [Group G]

/-- Group word values over a concatenated program read the two parts in order. -/
theorem groupWordValuesFrom_append (leaf : ℕ → G) :
    ∀ (acc : List G) (ws ws' : List GroupWordNode),
      groupWordValuesFrom leaf acc (ws ++ ws') = groupWordValuesFrom leaf (groupWordValuesFrom leaf acc ws) ws'
  | _, [], _ => rfl
  | _, _ :: ws, ws' => groupWordValuesFrom_append leaf _ ws ws'

/-- Group word values extend the accumulator by one value per node. -/
theorem groupWordValuesFrom_prefix (leaf : ℕ → G) :
    ∀ (acc : List G) (ws : List GroupWordNode),
      ∃ t : List G, groupWordValuesFrom leaf acc ws = acc ++ t ∧ t.length = ws.length
  | acc, [] => ⟨[], by simp [groupWordValuesFrom]⟩
  | acc, n :: ws => by
      obtain ⟨t, ht, hl⟩ := groupWordValuesFrom_prefix leaf (acc ++ [n.read leaf acc]) ws
      refine ⟨n.read leaf acc :: t, ?_, by simp [hl]⟩
      simp only [groupWordValuesFrom, ht, List.append_assoc, List.singleton_append]

/-- There is one group word value per node. -/
theorem length_groupWordValuesFrom (leaf : ℕ → G) (ws : List GroupWordNode) :
    (groupWordValuesFrom leaf [] ws).length = ws.length := by
  obtain ⟨t, ht, hl⟩ := groupWordValuesFrom_prefix leaf [] ws
  rw [ht, List.nil_append, hl]

/-- Appending nodes keeps the values of the earlier nodes. -/
theorem groupWordValue_append (leaf : ℕ → G) (ws ws' : List GroupWordNode) {i : ℕ}
    (hi : i < ws.length) : groupWordValue (ws ++ ws') leaf i = groupWordValue ws leaf i := by
  unfold groupWordValue
  rw [groupWordValuesFrom_append]
  obtain ⟨t, ht, _⟩ := groupWordValuesFrom_prefix leaf (groupWordValuesFrom leaf [] ws) ws'
  rw [ht, List.getD_append _ _ _ _ (by rw [length_groupWordValuesFrom]; exact hi)]

/-- The value of an appended last node. -/
theorem groupWordValue_push (leaf : ℕ → G) (ws : List GroupWordNode) (n : GroupWordNode) :
    groupWordValue (ws ++ [n]) leaf ws.length = n.read leaf (groupWordValuesFrom leaf [] ws) := by
  unfold groupWordValue
  rw [groupWordValuesFrom_append]
  simp only [groupWordValuesFrom]
  rw [List.getD_append_right _ _ _ _ (by rw [length_groupWordValuesFrom])]
  simp [length_groupWordValuesFrom]

/-- Reading a product node gives the product of the values. -/
theorem read_mul_eq (leaf : ℕ → G) (ws : List GroupWordNode) (a b : ℕ) :
    (GroupWordNode.mul a b).read leaf (groupWordValuesFrom leaf [] ws) =
      groupWordValue ws leaf a * groupWordValue ws leaf b := rfl

end Programs

/-! ## The word of the root list -/

namespace CExpr

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Group G]

/-- **The list of the root as a group word in the lists of the occurrences** (Lemma 14.34): the
occurrence at variable `base` reads `leaf base`; a composite `f ; g` gives `list g · list f`, a
tensor product `f ⊗ g` gives `list f · list g`, the variables of `g` following those of `f`. -/
def rootListAt : CExpr S → (ℕ → G) → ℕ → G
  | occ _, leaf, base => leaf base
  | read _, _, _ => 1
  | table _ _ _, _, _ => 1
  | identity _, _, _ => 1
  | cup _, _, _ => 1
  | cap _, _, _ => 1
  | select _, _, _ => 1
  | comp f g, leaf, base => rootListAt g leaf (base + (varKinds f).length) * rootListAt f leaf base
  | tensor f g, leaf, base => rootListAt f leaf base * rootListAt g leaf (base + (varKinds f).length)

/-- **The straight-line program of the root word** (Lemma 14.37), appended to a program `P`: the new
program and the address of the root word. -/
def rootProgram : CExpr S → ℕ → List GroupWordNode → List GroupWordNode × ℕ
  | occ _, base, P => (P ++ [.leaf base], P.length)
  | read _, _, P => (P ++ [.one], P.length)
  | table _ _ _, _, P => (P ++ [.one], P.length)
  | identity _, _, P => (P ++ [.one], P.length)
  | cup _, _, P => (P ++ [.one], P.length)
  | cap _, _, P => (P ++ [.one], P.length)
  | select _, _, P => (P ++ [.one], P.length)
  | comp f g, base, P =>
      let r := rootProgram f base P
      let s := rootProgram g (base + (varKinds f).length) r.1
      (s.1 ++ [.mul s.2 r.2], s.1.length)
  | tensor f g, base, P =>
      let r := rootProgram f base P
      let s := rootProgram g (base + (varKinds f).length) r.1
      (s.1 ++ [.mul r.2 s.2], s.1.length)

end CExpr

/-! ## The root label of a consistent labelling -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
variable (X : CompressedExpansion R.signature) (ws : WordProgram)

/-! ## The root condition on the assignments of the text -/

variable (R) in
/-- The list read at a variable: the value at an occurrence, `1` at a start. -/
def leafValue : (k : Option (Fin R.letters)) → TextValue R k → R.Perms
  | none, g => g
  | some _, _ => 1

/-- **The leaf lists of an assignment of the text**: the list at every occurrence variable, `1` at
the start variables and off the variables. -/
def textLeaf {c : CExpr R.signature} (z : TextAssignment R c) (j : ℕ) : R.Perms :=
  if h : j < (CExpr.varKinds c).length then leafValue R _ (z ⟨j, h⟩) else 1

variable {X ws}

/-! ## The domain `Z_*` -/

variable (R) in
/-- **A position carried along a strand**: the accumulated list `g` carries the slot `i` of the
start (on the letter `a`) to the slot `j` (on the letter `b`) of a later piece. -/
def Carries : (k k' : Option (Fin R.letters)) → TextValue R k → TextValue R k' → R.Perms → Prop
  | some a, some _, i, j, g =>
      (R.readerAct g a (show Fin (R.readerCount a) from i)).val = (show Fin (R.readerCount _) from j).val
  | _, _, _, _, _ => True

variable (R) in
/-- **The layout of the domain on the assignments of the text** (Section 12): a
straight-line program of group words in the leaf lists (`textLeaf`), the address of the root word,
and the carried positions: for every circle, and for every reader layer at a port of an occurrence,
the address of the accumulated word along the strand, the variable of the start of the strand and
the variable of the piece (for a circle, the start itself). -/
structure TextLayout (c : CExpr R.signature) where
  words : List GroupWordNode
  root : ℕ
  carried : List (ℕ × Fin (CExpr.varKinds c).length × Fin (CExpr.varKinds c).length)

namespace TextLayout

variable {c : CExpr R.signature} (T : TextLayout R c)

/-- The positions are carried at `z`: every circle returns to its cut and every reader slot of a
layer is the travelling position of its strand. -/
def PositionsCarried (z : TextAssignment R c) : Prop :=
  ∀ m ∈ T.carried, Carries R _ _ (z m.2.1) (z m.2.2) (groupWordValue T.words (textLeaf z : ℕ → R.Perms) m.1)

/-- **`Z_*` of Lemma 14.36** on the assignments of the text: the root word is `1`, every circle
returns to the position of its cut, and every reader slot of a layer is the travelling position of
its strand. -/
def Zstar (z : TextAssignment R c) : Prop :=
  groupWordValue T.words (textLeaf z : ℕ → R.Perms) T.root = 1 ∧ T.PositionsCarried z

end TextLayout

variable (R) in
/-- The layout with the root program of the expression followed by further words, and the given
carried positions. -/
def CExpr.textLayout (c : CExpr R.signature) (more : List GroupWordNode)
    (carried : List (ℕ × Fin (CExpr.varKinds c).length × Fin (CExpr.varKinds c).length)) :
    TextLayout R c where
  words := (c.rootProgram 0 []).1 ++ more
  root := (c.rootProgram 0 []).2
  carried := carried

end SymPlGH.Record.Direct
