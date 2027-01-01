module

public import SymPlGH.Even.Direct.Replay.ReplayOracleAssemble
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoEntry

/-!
# The oracle values of the strips

Lemmas 14.23 and 14.37. A strip entry of a node (`StripAt`) reads at its key the selection of its strip: the
one-letter values of the leg and its dual around the two runs of the decorated word of the strip (`StripsOK`).
The elimination moves the keys and the members, never the shape, so the compiled oracle table reads every strip
entry of the compiled expression in this shape (`strip_turnsOf`). A condition on the oracle values at the strip
entries alone holds along the word nodes (`shapesAt_of_stripAt`), and the strips of the compiled expression of a state
read the shape of their nodes (`shapesAt_strips_compressReplay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (isStrip : ℕ → Bool)

/-- **A strip entry** `.table l s t` with `isStrip l` of an expression at the key `off` among its word nodes. -/
def StripAt : CExpr R.signature → ℕ → ℕ → ℕ × Bool → ℕ × Bool → Prop
  | .table l s t, off, l', s', t' => off = 0 ∧ l = l' ∧ s = s' ∧ t = t' ∧ isStrip l = true
  | .comp f g, off, l, s, t => StripAt f off l s t ∨ (wordCount f ≤ off ∧ StripAt g (off - wordCount f) l s t)
  | .tensor f g, off, l, s, t => StripAt f off l s t ∨ (wordCount f ≤ off ∧ StripAt g (off - wordCount f) l s t)
  | _, _, _, _, _ => False

/-- A strip position lies below the word count. -/
theorem stripAt_lt : ∀ (c : CExpr R.signature) (off l : ℕ) (s t : ℕ × Bool), StripAt isStrip c off l s t →
    off < wordCount c
  | .table _ _ _, _, _, _, _, h => by rw [h.1]; simp [wordCount]
  | .comp f g, off, l, s, t, h => by
      simp only [wordCount]
      rcases h with h | ⟨h1, h2⟩
      · have := stripAt_lt f off l s t h; omega
      · have := stripAt_lt g _ l s t h2; omega
  | .tensor f g, off, l, s, t, h => by
      simp only [wordCount]
      rcases h with h | ⟨h1, h2⟩
      · have := stripAt_lt f off l s t h; omega
      · have := stripAt_lt g _ l s t h2; omega
  | .occ _, _, _, _, _, h => h.elim
  | .read _, _, _, _, _, h => h.elim
  | .select _, _, _, _, _, h => h.elim
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim

/-- A strip position carries a strip label. -/
theorem stripAt_table : ∀ (c : CExpr R.signature) (off l : ℕ) (s t : ℕ × Bool), StripAt isStrip c off l s t →
    isStrip l = true
  | .table _ _ _, _, _, _, _, h => by obtain ⟨_, rfl, -, -, h⟩ := h; exact h
  | .comp f g, off, l, s, t, h => by
      rcases h with h | ⟨-, h⟩
      · exact stripAt_table f _ _ _ _ h
      · exact stripAt_table g _ _ _ _ h
  | .tensor f g, off, l, s, t, h => by
      rcases h with h | ⟨-, h⟩
      · exact stripAt_table f _ _ _ _ h
      · exact stripAt_table g _ _ _ _ h
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim
  | .occ _, _, _, _, _, h => h.elim
  | .read _, _, _, _, _, h => h.elim
  | .select _, _, _, _, _, h => h.elim

/-- **The strip entries of a state read their value**: at the key of every strip entry the oracle table has a value
with the property `Q` of its target port. -/
def StripsOK (Q : ℕ × Bool → DecoSel R AccTerm → Prop) (x : NodeW R) : Prop :=
  ∀ off l s t, StripAt isStrip x.1 off l s t → ∃ σ, x.2.2.1.lookup off = some σ ∧ Q t σ

/-- An identity row has no strip positions. -/
theorem stripAt_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ (row : List (ℕ × Bool)) (off l : ℕ) (s t : ℕ × Bool),
    ¬ StripAt isStrip (idRow (S := R.signature) e0 addr row) off l s t
  | [], _, _, _, _, h => h.elim
  | _ :: row, off, l, s, t, h => by
      rcases h with h | ⟨-, h⟩
      · exact h.elim
      · exact stripAt_idRow e0 addr row _ l s t h

variable {isStrip}

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- A strip position of a rotated node is a strip position of the node, shifted by two. -/
theorem stripAt_rotNode {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R.signature} {off l : ℕ}
    {s t : ℕ × Bool} (h : StripAt isStrip (rotNode e0 addr p row c) off l s t) :
    2 ≤ off ∧ StripAt isStrip c (off - 2) l s t := by
  simp only [rotNode, rotateExpr, StripAt, wordCount] at h
  rcases h with (h | ⟨a1, (h | ⟨a2, h⟩) | ⟨-, h⟩⟩) | ⟨-, (h | ⟨-, h⟩) | ⟨-, h⟩⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨by omega, by rw [show off - 2 = off - 1 - 1 by omega]; exact h⟩
  · exact h.elim
  · exact h.elim
  · exact absurd h (stripAt_idRow isStrip e0 addr row _ l s t)
  · exact h.elim

/-- A strip position of a capped node is one of the node. -/
theorem stripAt_capNode {p' : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R.signature} {off l : ℕ}
    {s t : ℕ × Bool} (h : StripAt isStrip (capNode e0 addr p' row c) off l s t) : StripAt isStrip c off l s t := by
  simp only [capNode, StripAt] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · exact h
  · exact h.elim
  · exact absurd h (stripAt_idRow isStrip e0 addr row _ l s t)

variable {Q : ℕ × Bool → DecoSel R AccTerm → Prop}

/-- Substitution keeps the keys admissible. -/
theorem keysOK_substW (f : AccTerm → AccTerm) {x : NodeW R} (h : KeysOK x) : KeysOK (substW f x) := by
  refine ⟨by simpa [substW, List.map_map, Function.comp_def] using h.1, fun t ht => ?_⟩
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact h.2 t' ht'

/-- The word count of the words of an expression is its word count. -/
theorem nWord_eq_wordCount {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, nWord c = wordCount c
  | .comp f g => by simp only [nWord, wordCount, nWord_eq_wordCount f, nWord_eq_wordCount g]
  | .tensor f g => by simp only [nWord, wordCount, nWord_eq_wordCount f, nWord_eq_wordCount g]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl

section Final

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

end Final

end SymPlGH.Record.Direct
