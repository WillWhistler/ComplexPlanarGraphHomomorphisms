module

public import SymPlGH.Even.Direct.Replay.ReplayOracleCap

/-!
# The strand starts of an instrumented state

Lemma 14.34 (every strand start is a global label `x_τ`). A strand
starts either at a variable of the text (a reader at an occurrence output, a withReads layer) or at a turn slot of a
word node (a chart rail, the read cup of a strip or of an owner recipe). The starts of a state (`StartMarks`) are
carried beside the instrumented state: the variables shift with the tensor products, the word-node keys like the
oracle values. A reading of the decorated words reads every start at its slot (`StartPrem`); the premise passes to
the arms of a tensor product and through the rotations and caps (`startPrem_tensor`, `startPrem_rot`,
`startPrem_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The strand starts of a state: (label, variable) at the variables, (label, word-node key, slot) at the turn slots
of the word nodes. -/
abbrev StartMarks := List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ × ℕ)

section Offsets

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The first turn slot of a word node** in the turn tuple of an expression. -/
def turnOff : CExpr R.signature → ℕ → ℕ
  | .comp f g, off =>
      if off < wordCount f then turnOff f off else nTurns X ws letterCup f + turnOff g (off - wordCount f)
  | .tensor f g, off =>
      if off < wordCount f then turnOff f off else nTurns X ws letterCup f + turnOff g (off - wordCount f)
  | _, _ => 0

/-- The marks of a state lie in its expression: every variable below its variables, every key below its word nodes,
every slot below its turn slots. -/
def MarksOK (c : CExpr R.signature) (mk : StartMarks) : Prop :=
  (∀ s ∈ mk.1, s.2 < nVars c) ∧
    ∀ s ∈ mk.2, s.2.1 < wordCount c ∧ turnOff X ws letterCup c s.2.1 + s.2.2 < nTurns X ws letterCup c

/-- **A reading reads every start of a state at its slot**, letter by letter. -/
def StartPrem {d : ℕ} (D : DecoReading R) (mk : StartMarks) (c : CExpr R.signature) (y t : List (Fin d)) : Prop :=
  (∀ s ∈ mk.1, ∀ a, (D.start s.1 a : ℕ) = slotVal y s.2 % R.readerCount a) ∧
    ∀ s ∈ mk.2, ∀ a, (D.start s.1 a : ℕ) = slotVal t (turnOff X ws letterCup c s.2.1 + s.2.2) % R.readerCount a

/-- The marks of a tensor product. -/
def tensorMarks (c : CExpr R.signature) (mx my : StartMarks) : StartMarks :=
  (mx.1 ++ my.1.map fun s => (s.1, s.2 + nVars c), mx.2 ++ my.2.map fun s => (s.1, s.2.1 + wordCount c, s.2.2))

/-- The marks of a rotated state: the keys after the read cup and the identity. -/
def rotMarks (mk : StartMarks) : StartMarks := (mk.1, mk.2.map fun s => (s.1, s.2.1 + 2, s.2.2))

/-- The turn offset of a tensor at a left word is that of the left factor. -/
theorem turnOff_tensor_lt (f g : CExpr R.signature) {off : ℕ} (h : off < wordCount f) :
    turnOff X ws letterCup (.tensor f g) off = turnOff X ws letterCup f off := by
  simp [turnOff, h]

/-- The turn offset of a tensor at a right word adds the turns of the left factor. -/
theorem turnOff_tensor_add (f g : CExpr R.signature) (off : ℕ) :
    turnOff X ws letterCup (.tensor f g) (off + wordCount f) =
      nTurns X ws letterCup f + turnOff X ws letterCup g off := by
  simp [turnOff]

/-- The turn offset of a rotated node at the word `off + 2` is twice the length of the port word of
    `p` plus the turn offset of the node at `off`. -/
theorem turnOff_rotNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature)
    {off : ℕ} (h : off < wordCount c) :
    turnOff X ws letterCup (rotNode e0 addr p row c) (off + 2) =
      (portWordAt ws (portAt addr p)).length + (portWordAt ws (portAt addr p)).length +
        turnOff X ws letterCup c off := by
  have hL : (portWordAt ws ((portAt addr p).1, !(portAt addr p).2)).length =
      (portWordAt ws (portAt addr p)).length := by
    rw [portWordAt_flip, length_dualWord]
  have e1 : off + 2 < 1 + (1 + wordCount c + 1) := by omega
  have e2 : ¬ off + 2 < 1 := by omega
  have e3 : off + 2 - 1 < 1 + wordCount c := by omega
  have e4 : ¬ off + 2 - 1 < 1 := by omega
  have e5 : off + 2 - 1 - 1 = off := by omega
  simp only [rotNode, rotateExpr, turnOff, wordCount, e1, e2, e3, e4, e5, ↓reduceIte, nTurns_cup, nTurns_identity,
    hL, Nat.zero_add]

/-- The turn offset of a capped node is that of the node. -/
theorem turnOff_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature)
    {off : ℕ} (h : off < wordCount c) :
    turnOff X ws letterCup (capNode e0 addr p row c) off = turnOff X ws letterCup c off := by
  simp [capNode, turnOff, h]

variable {X ws letterCup}

/-- The start premise of a tensor gives the start premise of a factor. -/
theorem startPrem_tensor {d : ℕ} {D : DecoReading R} {f g : CExpr R.signature} {mx my : StartMarks}
    (hx : MarksOK X ws letterCup f mx) {y t : List (Fin d)}
    (h : StartPrem X ws letterCup D (tensorMarks f mx my) (.tensor f g) y t) :
    StartPrem X ws letterCup D mx f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) ∧
      StartPrem X ws letterCup D my g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) := by
  obtain ⟨hv, ht⟩ := h
  refine ⟨⟨fun s hs a => ?_, fun s hs a => ?_⟩, ⟨fun s hs a => ?_, fun s hs a => ?_⟩⟩
  · rw [slotVal_take _ (hx.1 s hs)]
    exact hv s (by simp [tensorMarks, hs]) a
  · obtain ⟨h1, h2⟩ := hx.2 s hs
    rw [slotVal_take _ h2, ← turnOff_tensor_lt X ws letterCup f g h1]
    exact ht s (by simp [tensorMarks, hs]) a
  · rw [slotVal_drop, Nat.add_comm]
    exact hv (s.1, s.2 + nVars f)
      (by simp only [tensorMarks, List.mem_append, List.mem_map]; exact Or.inr ⟨s, hs, rfl⟩) a
  · rw [slotVal_drop, ← Nat.add_assoc, ← turnOff_tensor_add X ws letterCup f g]
    exact ht (s.1, s.2.1 + wordCount f, s.2.2)
      (by simp only [tensorMarks, List.mem_append, List.mem_map]; exact Or.inr ⟨s, hs, rfl⟩) a

/-- The tensor of nodes with admissible marks has admissible marks. -/
theorem marksOK_tensor {f g : CExpr R.signature} {mx my : StartMarks} (hx : MarksOK X ws letterCup f mx)
    (hy : MarksOK X ws letterCup g my) : MarksOK X ws letterCup (.tensor f g) (tensorMarks f mx my) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · simp only [tensorMarks, List.mem_append, List.mem_map] at hs
    have e : nVars (.tensor f g : CExpr R.signature) = nVars f + nVars g := by simp [nVars, CExpr.varKinds]
    rw [e]
    rcases hs with hs | ⟨s', hs', rfl⟩
    · have := hx.1 s hs; omega
    · have := hy.1 s' hs'; simp only; omega
  · simp only [tensorMarks, List.mem_append, List.mem_map] at hs
    rw [nTurns_tensor]
    rcases hs with hs | ⟨s', hs', rfl⟩
    · obtain ⟨h1, h2⟩ := hx.2 s hs
      rw [turnOff_tensor_lt X ws letterCup f g h1]
      exact ⟨by simp only [wordCount]; omega, by omega⟩
    · obtain ⟨h1, h2⟩ := hy.2 s' hs'
      simp only
      rw [turnOff_tensor_add]
      exact ⟨by simp only [wordCount]; omega, by omega⟩

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- The start premise of a rotated node gives that of the node. -/
theorem startPrem_rot {d : ℕ} {D : DecoReading R} {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R.signature}
    {mk : StartMarks} (hx : MarksOK X ws letterCup c mk) {y t : List (Fin d)}
    (h : StartPrem X ws letterCup D (rotMarks mk) (rotNode e0 addr p row c) y t) :
    StartPrem X ws letterCup D mk c (y.take (nVars c))
      ((t.drop ((portWordAt ws (portAt addr p)).length + (portWordAt ws (portAt addr p)).length)).take
        (nTurns X ws letterCup c)) := by
  obtain ⟨hv, ht⟩ := h
  refine ⟨fun s hs a => ?_, fun s hs a => ?_⟩
  · rw [slotVal_take _ (hx.1 s hs)]
    exact hv s hs a
  · obtain ⟨h1, h2⟩ := hx.2 s hs
    rw [slotVal_take _ h2, slotVal_drop, ← Nat.add_assoc, ← turnOff_rotNode X ws letterCup e0 addr p row c h1]
    exact ht (s.1, s.2.1 + 2, s.2.2) (List.mem_map.mpr ⟨s, hs, rfl⟩) a

/-- Rotating keeps the marks admissible. -/
theorem marksOK_rot {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R.signature} {mk : StartMarks}
    (hx : MarksOK X ws letterCup c mk) : MarksOK X ws letterCup (rotNode e0 addr p row c) (rotMarks mk) := by
  have hL : (portWordAt ws ((portAt addr p).1, !(portAt addr p).2)).length =
      (portWordAt ws (portAt addr p)).length := by
    rw [portWordAt_flip, length_dualWord]
  refine ⟨fun s hs => by rw [nVars_rotNode]; exact hx.1 s hs, fun s hs => ?_⟩
  obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
  obtain ⟨h1, h2⟩ := hx.2 s' hs'
  refine ⟨by simp only [rotNode, rotateExpr, wordCount]; omega, ?_⟩
  simp only
  rw [turnOff_rotNode X ws letterCup e0 addr p row c h1]
  simp only [rotNode, rotateExpr, nTurns_comp, nTurns_tensor, nTurns_cup, nTurns_identity, hL]
  omega

/-- The start premise of a capped node gives that of the node. -/
theorem startPrem_cap {d : ℕ} {D : DecoReading R} {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R.signature}
    {mk : StartMarks} (hx : MarksOK X ws letterCup c mk) {y t : List (Fin d)}
    (h : StartPrem X ws letterCup D mk (capNode e0 addr p row c) y t) :
    StartPrem X ws letterCup D mk c (y.take (nVars c)) (t.take (nTurns X ws letterCup c)) := by
  obtain ⟨hv, ht⟩ := h
  refine ⟨fun s hs a => ?_, fun s hs a => ?_⟩
  · rw [slotVal_take _ (hx.1 s hs)]
    exact hv s hs a
  · obtain ⟨h1, h2⟩ := hx.2 s hs
    rw [slotVal_take _ h2, ← turnOff_capNode X ws letterCup e0 addr p row c h1]
    exact ht s hs a

/-- Capping keeps the marks admissible. -/
theorem marksOK_cap {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R.signature} {mk : StartMarks}
    (hx : MarksOK X ws letterCup c mk) : MarksOK X ws letterCup (capNode e0 addr p row c) mk := by
  refine ⟨fun s hs => by rw [nVars_capNode]; exact hx.1 s hs, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hx.2 s hs
  refine ⟨by simp only [capNode, wordCount]; omega, ?_⟩
  rw [turnOff_capNode X ws letterCup e0 addr p row c h1]
  simp only [capNode, nTurns_comp]
  omega

end Offsets

end SymPlGH.Record.Direct
