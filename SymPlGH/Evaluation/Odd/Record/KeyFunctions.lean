module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafKey
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes

/-!
# The expansions and the coordinates at the shape keys of a family of word programs

Sections 12 and 14: the tables of the leaves and of the turn slots of the island cores are read at the shape keys of
the subterms (`shapeKey`).

The turn coordinates of a word node are read off its label and its port words, over any word program
(`turnCoords_eq_of_shape₂`). Over a family of word programs whose coordinate maps read the word nodes off their shapes
and port words across the family, the expansion and the coordinates at a shape key realized by some member of the
family (`expOfKeyU`, `coordsOfKeyU`) are those of every expression with that key over every member
(`expOfKeyU_shapeKey`, `coordsOfKeyU_shapeKey`), so they agree with the expansion and the coordinates over each member
at the keys it realizes (`expOfKeyU_eq`, `coordsOfKeyU_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word Letter dualLetter
  expandVars_eq_of_shape)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The turn coordinates across word programs -/

section Turns

variable (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- The turn coordinates of a table entry at its port words. -/
def tableCoordsAt (l : ℕ) (u v : Word) : List ℕ :=
  match X.table l u v with
  | some e => readSlots e
  | none => []

/-- The turn coordinates of a cap at its port word. -/
def capCoordsAt (u : Word) : List ℕ :=
  match X.cap u with
  | some e => readSlots e
  | none => []

/-- The coordinates of a table key are the table coordinates at the port words of its two ports. -/
theorem turnCoords_table_at (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) :
    turnCoords X letterCup ws (.table l s t) =
      tableCoordsAt X l (SymPlGH.Record.Direct.portWordAt ws s) (SymPlGH.Record.Direct.portWordAt ws t) := by
  simp only [turnCoords, tableCoordsAt]
  cases X.table l (SymPlGH.Record.Direct.portWordAt ws s) (SymPlGH.Record.Direct.portWordAt ws t) <;> rfl

/-- The coordinates of a cap key are the cap coordinates at the port word of its port. -/
theorem turnCoords_cap_at (ws : WordProgram) (q : ℕ × Bool) :
    turnCoords X letterCup ws (.cap q) = capCoordsAt X (SymPlGH.Record.Direct.portWordAt ws q) := by
  simp only [turnCoords, capCoordsAt]
  cases X.cap (SymPlGH.Record.Direct.portWordAt ws q) <;> rfl

/-- **The turn coordinates of a word node are read off its label and its port words** over any two word programs. -/
alias turnCoords_eq_of_shape₂ := SymPlGH.Evaluation.Odd.Record.turnCoords_congr₂

/-- **The turn coordinates read the word nodes off their shapes and port words across a family of word programs.** -/
theorem turnCoords_hwpU {ι : Type} (wsF : ι → WordProgram) :
    ∀ i j (a b : CExpr R.signature), IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords (wsF i) a = CExpr.portWords (wsF j) b →
        turnCoords X letterCup (wsF i) a = turnCoords X letterCup (wsF j) b :=
  fun _ _ => turnCoords_eq_of_shape₂ X letterCup

end Turns

/-! ## The key functions of a family -/

section Family

variable (X : CompressedExpansion R.signature) {ι : Type} (wsF : ι → WordProgram)
  (wpF : ι → CExpr R.signature → List ℕ)

open Classical in
/-- **The expansion at a shape key over a family of word programs**: the expansion of an expression with that key
over a member of the family realizing it. -/
def expOfKeyU (k : List CToken × List (Word × Word)) : Option ((Σ u v, OExpr R.signature u v) × List ℕ) :=
  if h : ∃ i, ∃ c : CExpr R.signature, shapeKey (wsF i) c = k then
    CExpr.expandVars X (wsF h.choose) h.choose_spec.choose
  else none

open Classical in
/-- **The coordinates of the word nodes at a shape key over a family of word programs and coordinate maps**: those of
an expression with that key over a member of the family realizing it. -/
def coordsOfKeyU (k : List CToken × List (Word × Word)) : List ℕ :=
  if h : ∃ i, ∃ c : CExpr R.signature, shapeKey (wsF i) c = k then
    wordCoords (wsF h.choose) X (wpF h.choose) h.choose_spec.choose
  else []

/-- **The expansion at the key of an expression over a member of the family is its expansion.** -/
theorem expOfKeyU_shapeKey (i : ι) (c : CExpr R.signature) :
    expOfKeyU X wsF (shapeKey (wsF i) c) = CExpr.expandVars X (wsF i) c := by
  have h : ∃ i', ∃ c' : CExpr R.signature, shapeKey (wsF i') c' = shapeKey (wsF i) c := ⟨i, c, rfl⟩
  unfold expOfKeyU
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := shape_of_shapeKey h.choose_spec.choose_spec
  exact expandVars_eq_of_shape X _ _ h1 h2

/-- **The coordinates at the key of an expression over a member of the family are its coordinates**, when the
coordinate maps read the word nodes off their shapes and port words across the family. -/
theorem coordsOfKeyU_shapeKey
    (hwp : ∀ i j (a b : CExpr R.signature), IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords (wsF i) a = CExpr.portWords (wsF j) b → wpF i a = wpF j b)
    (i : ι) (c : CExpr R.signature) :
    coordsOfKeyU X wsF wpF (shapeKey (wsF i) c) = wordCoords (wsF i) X (wpF i) c := by
  have h : ∃ i', ∃ c' : CExpr R.signature, shapeKey (wsF i') c' = shapeKey (wsF i) c := ⟨i, c, rfl⟩
  unfold coordsOfKeyU
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := shape_of_shapeKey h.choose_spec.choose_spec
  exact wordCoords_eq_of_shape₂ X (hwp _ _) _ _ h1 h2

end Family

end SymPlGH.Evaluation.Odd.Record
