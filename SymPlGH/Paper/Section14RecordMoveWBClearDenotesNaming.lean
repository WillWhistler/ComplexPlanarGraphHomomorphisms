module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesTrees

/-!
# The naming of the legs after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

After the pass at the corner `k` (`Record.passRec`) the legs of the record are named as follows (`passNaming`):

* the crossing of the pass, with the key `κ`, keeps its old near side (of `m` letters) and continues it with the
  old legs `OL` of the moved stretch; its far side starts with the strip legs `ys` reversed (one for each of the `n`
  letters of the string of the stretch) and continues with its old far side;
* the trees of the moved stretch keep their keys `IK`, and their legs are renamed from `OL` to `yf`;
* every other key keeps its names.

With this naming the crossing of the pass (`passCrossing`) is the old crossing with the strip of the pass joined
(`passCrossing_join`, `PassJoin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **The naming after the pass**, with the key `κ` of the crossing of the pass, `m` letters of its old string, `n`
letters of the string of the moved stretch, the keys `IK` of the moved stretch, its old legs `OL`, and the new names
`yf`, `ys`. -/
def passNaming (nm : Naming) (κ m n : ℕ) (IK OL yf ys : List ℕ) : Naming := fun κ' s i =>
  if κ' = κ then
    (if s = nearSide then (if i < m then nm κ s i else OL.getD (i - m) 0)
      else if s = farSide then (if i < n then ys.reverse.getD i 0 else nm κ s (i - n)) else nm κ s i)
  else if κ' ∈ IK then renameTo OL yf (nm κ' s i) else nm κ' s i

section Naming

variable (nm : Naming) (κ m n : ℕ) (IK OL yf ys : List ℕ)

theorem passNaming_of_ne {κ' : ℕ} (h : κ' ≠ κ) (hI : κ' ∉ IK) (s i : ℕ) :
    passNaming nm κ m n IK OL yf ys κ' s i = nm κ' s i := by
  simp [passNaming, h, hI]

theorem passNaming_moved {κ' : ℕ} (h : κ' ≠ κ) (hI : κ' ∈ IK) (s i : ℕ) :
    passNaming nm κ m n IK OL yf ys κ' s i = renameTo OL yf (nm κ' s i) := by
  simp [passNaming, h, hI]

theorem names_passNaming_near (hOL : OL.length = n) :
    names (passNaming nm κ m n IK OL yf ys) κ nearSide 0 (n + m) = names nm κ nearSide 0 m ++ OL := by
  apply List.ext_getElem
  · simp [length_names, hOL, Nat.add_comm]
  · intro i h₁ h₂
    simp only [length_names] at h₁
    simp only [names, List.getElem_map, List.getElem_range, Nat.zero_add, passNaming, ↓reduceIte]
    rw [List.getElem_append]
    by_cases hi : i < m
    · simp [hi, names]
    · have hl : (names nm κ nearSide 0 m).length = m := length_names _ _ _ _ _
      simp only [hi, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [hi]

theorem names_passNaming_far (hys : ys.length = n) :
    names (passNaming nm κ m n IK OL yf ys) κ farSide 0 (n + m) = ys.reverse ++ names nm κ farSide 0 m := by
  have hns : ¬ (farSide = nearSide) := by decide
  apply List.ext_getElem
  · simp [length_names, hys]
  · intro i h₁ h₂
    simp only [length_names] at h₁
    simp only [names, List.getElem_map, List.getElem_range, Nat.zero_add, passNaming, ↓reduceIte, hns]
    rw [List.getElem_append]
    by_cases hi : i < n
    · have hi' : i < ys.reverse.length := by simp [hys, hi]
      simp only [hi, ↓reduceIte, hi', dif_pos]
      rw [List.getD_eq_getElem _ _ hi']
    · have hi' : ¬ i < ys.reverse.length := by simp [hys, hi]
      simp only [hi, ↓reduceIte, hi', dif_neg, not_false_eq_true, List.length_reverse, hys]
      simp [names]

end Naming

/-! ## The crossing of the pass joins the strip -/

/-- The passage of the crossing of the pass: that of the old crossing, the inverse one for a new crossing. -/
def passInvOf : Option (ℕ × ℕ × Bool) → Bool
  | none => true
  | some x => x.2.2

/-- The letters of the old string of the crossing of the pass. -/
def passOldLen (ws : WordProgram) : Option (ℕ × ℕ × Bool) → ℕ
  | none => 0
  | some x => (crossWord ws x.2.1 x.2.2).length

theorem crossWord_append_of_lt (ws more : WordProgram) {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    crossWord (ws ++ more) p inv = crossWord ws p inv := by
  simp [crossWord, WordProgram.word_append ws more hp]

/-- **The string of the crossing of the pass** is the dual of the string `Y` followed by the old string. -/
theorem passCrossing_word (ws₀ more : WordProgram) (Y K' : ℕ)
    (found : Option (ℕ × ℕ × Bool)) (hp : ∀ x ∈ found, x.2.1 < ws₀.length) :
    crossWord (passCrossing (ws₀ ++ more) Y K' found).1 (passCrossing (ws₀ ++ more) Y K' found).2.2.1
        (passInvOf found) =
      WordNode.dualWord ((ws₀ ++ more).word Y) ++ (found.map (·.2.1)).elim [] (fun p => crossWord ws₀ p (passInvOf found)) := by
  rcases found with _ | ⟨κ, p, _ | _⟩
  · simp [passCrossing, passInvOf, crossWord]
  · have hp' : p < ws₀.length := hp _ rfl
    have hp'' : p < (ws₀ ++ more).length := by simp; omega
    simp only [passCrossing, passInvOf, crossWord, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.elim]
    rw [word_snoc_two']
    simp only [WordNode.read, ↓reduceIte, show p ≠ (ws₀ ++ more).length by omega]
    rw [WordProgram.word_append _ _ (show p < (ws₀ ++ more).length from hp''),
      WordProgram.word_append _ _ hp']
  · have hp' : p < ws₀.length := hp _ rfl
    simp only [passCrossing, passInvOf, crossWord, ↓reduceIte, Option.map_some, Option.elim]
    rw [word_snoc]
    simp only [WordNode.read, WordNode.dualWord_append]
    rw [WordProgram.word_append ws₀ more hp']

/-- **The crossing of the pass joins the strip** `(dual Y, OL, ys reversed)` under the naming after the pass. -/
theorem passCrossing_join (ws₀ more : WordProgram) (Y K' : ℕ)
    (found : Option (ℕ × ℕ × Bool)) (hp : ∀ x ∈ found, x.2.1 < ws₀.length)
    (nm : Naming) (IK OL yf ys : List ℕ) (hOL : OL.length = ((ws₀ ++ more).word Y).length)
    (hys : ys.length = ((ws₀ ++ more).word Y).length) :
    PassJoin ws₀ (passCrossing (ws₀ ++ more) Y K' found).1 nm
      (passNaming nm (passCrossing (ws₀ ++ more) Y K' found).2.1 (passOldLen ws₀ found)
        ((ws₀ ++ more).word Y).length IK OL yf ys)
      (passCrossing (ws₀ ++ more) Y K' found).2.1 (passCrossing (ws₀ ++ more) Y K' found).2.2.1
      (passInvOf found) (WordNode.dualWord ((ws₀ ++ more).word Y)) OL ys.reverse (found.map (·.2.1)) := by
  have hw := passCrossing_word ws₀ more Y K' found hp
  have hlen : (crossWord (passCrossing (ws₀ ++ more) Y K' found).1 (passCrossing (ws₀ ++ more) Y K' found).2.2.1
      (passInvOf found)).length = ((ws₀ ++ more).word Y).length + passOldLen ws₀ found := by
    rw [hw]
    rcases found with _ | ⟨κ, p, inv⟩ <;> simp [passOldLen, WordNode.dualWord, passInvOf]
  refine ⟨hw, ?_, ?_⟩
  · rw [hlen, names_passNaming_near _ _ _ _ _ _ _ _ hOL]
    rcases found with _ | ⟨κ, p, inv⟩
    · simp [passOldLen, names]
    · simp only [Option.map_some, Option.elim, passOldLen, passInvOf]
  · rw [hlen, names_passNaming_far _ _ _ _ _ _ _ _ hys]
    rcases found with _ | ⟨κ, p, inv⟩
    · simp [passOldLen, names]
    · simp only [Option.map_some, Option.elim, passOldLen, passInvOf]

end SymPlGH.Paper.Section14Record
