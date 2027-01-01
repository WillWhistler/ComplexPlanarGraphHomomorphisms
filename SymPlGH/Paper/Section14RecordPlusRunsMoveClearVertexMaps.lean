module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSeg

/-!
# The maps of letters between the diagram before and after the clearing (Theorem 14.10, Lemma 14.23)

The map back (`Record.cvBack`) from the cleared diagram to the diagram with the program of the clearing written first
(`Record.clearGrown`), and the map forward (`Record.cvFwd`). On the places that take part in the diagram (letters,
ends, and the ends of joins: `Record.WRegular`) they are: on the items of the chains, the old letter of the atom
(`Record.cvBackSide`) and the letter of the atom of an old letter (`Record.cvFwdSide`); on a content, the old letter a
letter traces back to through the placed cups, or the old letter read at a place of the letter of a cup; every other
letter stays. The other places are sent to places that take part in neither diagram, and back
(`cvFwd_cvBack_garb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

theorem clearFaces_fst_length (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      (clearFaces r ws x secs fs s).1.length = fs.length
  | [], _ => rfl
  | f :: fs, s => by simp [clearFaces, clearFaces_fst_length r ws x secs fs]

theorem clearVertex_faces_length (r : Record) (x : ℕ) : (r.clearVertex x).faces.length = r.faces.length := by
  unfold Record.clearVertex
  split
  · rfl
  · exact clearFaces_fst_length _ _ _ _ _ _

theorem clearGrown_faces (r : Record) (x : ℕ) : (r.clearGrown x).faces = r.faces := by
  unfold Record.clearGrown; split <;> rfl

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **A place that takes part in the diagram**: a letter, an end, or an end of a join. -/
def Record.WRegular (r : Record) (w : WPos) : Prop :=
  Record.WLetter Cat K r w ∨ Record.WEnd Cat K r w ∨ (∃ v, Record.WJoin Cat K r w v) ∨ ∃ v, Record.WJoin Cat K r v w

theorem Record.WRegular.code {r : Record} {κ c k : ℕ} (h : Record.WRegular Cat K r (.side κ c k)) : c ≤ 2 := by
  have hsc : ∀ it : RItem, it.sideCode ≤ 2 := fun it => by
    unfold RItem.sideCode; split <;> simp [nearSide, farSide, readSide]
  have hslot : ∀ (f j : ℕ) (t : ℕ × ℕ × ℕ), (Record.readingSlots Cat r f)[j]? = some t → t.2.1 ≤ 2 := by
    intro f j t ht
    have hm := List.mem_of_getElem? ht
    unfold Record.readingSlots at hm
    obtain ⟨it, -, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
    exact hsc it
  rcases h with h | h | ⟨v, h⟩ | ⟨v, h⟩
  · rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> omega
  · obtain ⟨_, _, _, h, _⟩ := h; omega
  · cases v with
    | content f y => exact absurd h (by simp [Record.WJoin])
    | side κ' c' k' =>
      obtain ⟨-, ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩⟩ := h <;> omega
  · cases v with
    | content f y =>
      obtain ⟨-, j, b, -, hj⟩ := h
      exact hslot f j _ hj
    | side κ' c' k' =>
      obtain ⟨-, ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩⟩ := h <;> omega

theorem Record.WRegular.face {r : Record} {f : ℕ} {y : ℕ × ℕ} (h : Record.WRegular Cat K r (.content f y)) :
    f < r.faces.length := by
  rcases h with h | h | ⟨v, h⟩ | ⟨v, h⟩
  · exact h.1
  · exact h.1
  · cases v with
    | content g z => exact h.2.1
    | side κ c k => exact h.1
  · cases v with
    | content g z => obtain ⟨rfl, h, -⟩ := h; exact h
    | side κ c k => exact absurd h (by simp [Record.WJoin])

/-- A place that takes part in neither diagram. -/
def cvGarb (N : ℕ) : WPos → WPos
  | .side κ c k => .side κ (c + 3) k
  | .content f y => .content (f + N) y

/-- **The cups of the content of the face `f` after the clearing**, as the statement of the face gives them. -/
def Record.cvSS (r : Record) (x : ℕ) (ws : WordProgram) (f : ℕ) : List PlusCatalogue.CupData :=
  if h : ClearFaceAlign Cat K r x ws f then h.choose else []

/-- The old content of the face `f`. -/
abbrev Record.cvE₀ (r : Record) (x f : ℕ) : CExpr Pd.R.signature :=
  Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)

/-- **A letter of a cup read at a place of the reading**: the slot `t` read at a place of the target where the letter
traces to the cup letter `u`. -/
def Record.CupRead (r : Record) (x : ℕ) (ws : WordProgram) (f : ℕ) (u : ℕ × ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ (j : ℕ) (vb : (ℕ × ℕ) × Bool), (Record.readingSlots Cat (r.clearVertex x) f)[j]? = some t ∧
    (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearVertex x)
      (Record.faceContent (r.clearVertex x) f)) 0)[j]? = some vb ∧
    Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse vb.1 = .inr u

/-- **A side of the cleared diagram, back**: through the atoms of its item of the chains; a place of no item that is
an image of an old letter takes part in neither diagram. -/
def Record.cvBackSide' (r : Record) (x : ℕ) (ws : WordProgram) (κ c k : ℕ) : WPos :=
  match r.cvChunk x κ (codeSide c) with
  | some Ch =>
    match backL Cat ws Ch k with
    | some a => oldPos r.freshKey a
    | none => cvGarb r.faces.length (.side κ c k)
  | none => if ∃ d, CvAtomAt r x κ c d then cvGarb r.faces.length (.side κ c k) else .side κ c k

/-- **A letter of a content after the clearing, back**: the old letter it traces to; at a letter of a cup, the old
letter read at a place of it. -/
def Record.cvBackContent (r : Record) (x : ℕ) (ws : WordProgram) (f : ℕ) (y : ℕ × ℕ) : WPos :=
  match Cat.traceR ws (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f).reverse y with
  | .inl y₀ => .content f y₀
  | .inr u =>
    if h : ∃ t, r.CupRead Cat K x ws f u t then r.cvBackSide' Cat x ws h.choose.1 h.choose.2.1 h.choose.2.2
    else .content f u

/-- **The map back from the cleared diagram.** -/
def Record.cvBack (r : Record) (x : ℕ) (ws : WordProgram) (w : WPos) : WPos :=
  if Record.WRegular Cat K (r.clearVertex x) w then
    match w with
    | .side κ c k => r.cvBackSide' Cat x ws κ c k
    | .content f y => r.cvBackContent Cat K x ws f y
  else cvGarb r.faces.length w

/-- **The map forward to the cleared diagram**: on the items of the tree of the vertex, the letter of the atom; every
other letter stays; the places that take part in neither diagram come back (`cvFwd_cvGarb`). -/
def Record.cvFwd (r : Record) (x : ℕ) (ws : WordProgram) : WPos → WPos
  | .side κ c k => if 3 ≤ c then .side κ (c - 3) k else r.cvFwdSide Cat x ws κ c k
  | .content f y => if r.faces.length ≤ f then .content (f - r.faces.length) y else .content f y

theorem cvFwd_cvGarb (r : Record) (x : ℕ) (ws : WordProgram) (w : WPos) :
    r.cvFwd Cat x ws (cvGarb r.faces.length w) = w := by
  cases w <;> simp [cvGarb, Record.cvFwd]

/-- **A place that takes part in neither diagram comes back to itself.** -/
theorem cvFwd_cvBack_garb (r : Record) (x : ℕ) (ws : WordProgram) {w : WPos}
    (h : ¬ Record.WRegular Cat K (r.clearVertex x) w) : r.cvFwd Cat x ws (r.cvBack Cat K x ws w) = w := by
  unfold Record.cvBack
  rw [if_neg h]
  exact cvFwd_cvGarb Cat r x ws w

end SymPlGH.Paper.Section14Record
