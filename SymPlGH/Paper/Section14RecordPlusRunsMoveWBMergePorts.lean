module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshOpt
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The ports of the steps of the merged content

The items of a rotation and of a closing (`RotItems`, `CloseItems`) give the ports of the targets that the
expression-level steps read: a rotation by `Y` (rest `C`) reads the ports `Y C` of the items before it and leaves
`C Y` (`rotItems_ports`); a closing reads `A M B` and leaves `A B`, the closed ports `M` having twice the letters of
the closed port `y` (`closeItems_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem splitItems_append : ∀ (n : ℕ) (t a b : List Item), splitItems ws n t = some (a, b) → t = a ++ b
  | n, [], a, b, h => by
      simp only [splitItems] at h
      split at h
      · cases h; rfl
      · cases h
  | n, it :: l, a, b, h => by
      simp only [splitItems] at h
      split at h
      · cases h; rfl
      · split at h
        · obtain ⟨⟨a', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
          cases he
          rw [splitItems_append _ l a' b' h']; rfl
        · cases h

theorem ports_append_items (a b : List Item) : Cat.ports ws (a ++ b) = Cat.ports ws a ++ Cat.ports ws b := by
  simp [PlusCatalogue.ports]

/-- **The ports of a rotation.** -/
theorem rotItems_ports {n : ℕ} {t t' : List Item} {o : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    (h : RotItems Cat ws n t o t') :
    (∀ YC, o = some YC → Cat.ports ws t = YC.1 ++ YC.2) ∧ rotOPorts o (Cat.ports ws t) = Cat.ports ws t' := by
  cases o with
  | none =>
    refine ⟨fun _ h' => absurd h' (by simp), ?_⟩
    simp only [RotItems] at h; rw [h]; rfl
  | some YC =>
    obtain ⟨cY, cC, hs, h1, h2, ht⟩ := h
    have e := splitItems_append n t cY cC hs
    refine ⟨fun YC' h' => ?_, ?_⟩
    · cases h'; rw [e, ports_append_items, h1, h2]
    · simp only [rotOPorts]; rw [ht, ports_append_items, h1, h2]

/-- **The ports of a closing.** -/
theorem closeItems_ports {pos : ℕ} {t t' : List Item}
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (h : CloseItems Cat ws pos t o t')
    (ht : ∀ it ∈ t, it.InProgram ws) :
    (∀ Ayb, o = some Ayb → ∃ M, Cat.ports ws t = Ayb.1 ++ M ++ Ayb.2.2 ∧ Cat.pLen ws M = 2 * Cat.plen ws Ayb.2.1) ∧
      closeOPorts o (Cat.ports ws t) = Cat.ports ws t' := by
  cases o with
  | none =>
    refine ⟨fun _ h' => absurd h' (by simp), ?_⟩
    simp only [CloseItems] at h; rw [h]; rfl
  | some Ayb =>
    obtain ⟨p, c₁, c₂, d₁, d₂, hp, hs1, hs2, hw, h1, h2, h3, ht'⟩ := h
    have e1 := splitItems_append pos t c₁ c₂ hs1
    have e2 := splitItems_append _ c₂ d₁ d₂ hs2
    refine ⟨fun Ayb' h' => ?_, ?_⟩
    · cases h'
      refine ⟨Cat.ports ws d₁, by rw [e1, e2, ports_append_items, ports_append_items, h1, h3, List.append_assoc], ?_⟩
      have hd : ∀ it ∈ d₁, it.InProgram ws := fun it hit => ht it (by rw [e1, e2]; simp [hit])
      have hl := length_tgtL_idPorts_items (Cat := Cat) (ws := ws) d₁ hd 0
      rw [length_tgtL_idPorts'] at hl
      rw [hl, flatLenItems, hw, h2]
      unfold PlusCatalogue.plen
      rw [portWordAt_length, Cat.word_flatAddr ws p hp]
      simp only [PlusCatalogue.flatW, List.flatMap_append, List.length_append]
      rw [Cat.flatMap_wl_dualWord, dualWord_length_same]
      omega
    · simp only [closeOPorts]; rw [ht', ports_append_items, h1, h3]

end SymPlGH.Paper.Section14Record
