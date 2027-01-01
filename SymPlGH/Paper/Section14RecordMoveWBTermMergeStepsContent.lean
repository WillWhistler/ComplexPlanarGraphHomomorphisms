module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsFaces

/-!
# The unshaded bigon on records: the value of the merged content (Theorem 14.10, `The diagram`)

The shape of the two faces of the merge (`MergeContentShape`): the face beyond and the disk are two faces, the dart of
the deleted `P` is a dart of the face beyond; the part `S` is the far side of the crossing of `P` exactly when `P` has
its crossing, and then the disk reads the items before the near side of that crossing, that near side, and the rest,
the items other than the near side being the near side of the root crossing; when `P` is bare the disk reads the near
side of the root crossing.

The content of the merged face (`Record.mgContent`) is then the content beyond rotated by the letters of `U S`, beside
the content of the disk rotated by the letters before the near side of `P`, closed at the letters of `V U` against the
string of `S`, and rotated by the letters of `V` (`Record.mgContent_spec`): the new content has a sound form with bank
wires and a generated map, the earlier nodes keep their values, and at most two program nodes for each item of the
two faces and seven more, and at most twenty-two expression nodes, are written.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The shape of the two faces of the merge** at the dart `i`. -/
structure MergeContentShape (r : Record) (i : ℕ) (vis : Bool) : Prop where
  fB_lt : r.faceIdx (r.graph.mgKz i) < r.faces.length
  fD_lt : r.faceIdx i < r.faces.length
  fB_ne : r.faceIdx (r.graph.mgKz i) ≠ r.faceIdx i
  kz_mem : r.graph.mgKz i ∈ (r.mgFB i).1
  s_iff : r.mgS i vis = [] ↔ r.mgHasP i vis = false
  far : ∀ it, r.mgS i vis = [it] → ∃ κ p, r.mgPKey i vis = some κ ∧ it = ⟨κ, some true, p⟩ ∧
    ∃ post, Record.faceReading (r.mgFD i) = r.mgDiskPre i vis ++ ⟨κ, some false, p⟩ :: post ∧
      (r.mgDiskPre i vis ++ post).Perm (rootItems (r.mgRoot i vis))
  bare : r.mgS i vis = [] → Record.faceReading (r.mgFD i) = rootItems (r.mgRoot i vis)

/-! ## The readings of the two faces -/

theorem reading_entries_split {E : List (List RItem)} {J : ℕ} (hJ : J < E.length) :
    E.reverse.flatten = (E.drop (J + 1)).reverse.flatten ++ E.getD J [] ++ (E.take J).reverse.flatten := by
  have e : E = E.take J ++ (E[J] :: E.drop (J + 1)) := by
    rw [← List.drop_eq_getElem_cons hJ, List.take_append_drop]
  rw [List.getD_eq_getElem _ _ hJ]
  conv_lhs => rw [e]
  simp only [List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

/-- **The face beyond reads `U S V`.** -/
theorem Record.reading_mgFB (r : Record) (i : ℕ) (vis : Bool) (hJ : r.mgJ i < (r.mgFB i).2.1.length) :
    Record.faceReading (r.mgFB i) = r.mgU i ++ r.mgS i vis ++ r.mgV i vis := by
  unfold Record.faceReading
  rw [reading_entries_split hJ]
  simp only [Record.mgU, Record.mgS, Record.mgV, Record.mgEntry]
  have e : ∀ (en : List RItem) (n k : ℕ), en = en.take n ++ ((en.drop n).take k ++ (en.drop n).drop k) := by
    intros; simp
  conv_lhs => rw [e ((r.mgFB i).2.1.getD (r.mgJ i) []) (r.mgN₀ i) (if r.mgHasP i vis then 1 else 0)]
  simp only [List.append_assoc]

theorem eq_of_perm_length_le_one' {α : Type} {l m : List α} (h : l.Perm m) (hm : m.length ≤ 1) : l = m := by
  rcases m with _ | ⟨a, _ | ⟨b, m⟩⟩
  · exact List.perm_nil.mp h
  · exact List.perm_singleton.mp h
  · simp at hm

theorem eq_of_perm_length_le_one {α : Type} {l₁ l₂ m : List α} (h : (l₁ ++ l₂).Perm m) (hm : m.length ≤ 1) :
    l₂ ++ l₁ = m := by
  have hl := h.length_eq
  simp only [List.length_append] at hl
  have e : l₂ ++ l₁ = l₁ ++ l₂ := by
    rcases l₁ with _ | ⟨a, l₁⟩
    · simp
    · rcases l₂ with _ | ⟨b, l₂⟩
      · simp
      · simp at hl; omega
  rw [e]; exact eq_of_perm_length_le_one' h hm

theorem rootItems_length (ρ : Option (ℕ × ℕ × Bool)) : (rootItems ρ).length ≤ 1 := by
  cases ρ <;> simp [rootItems]

end SymPlGH.Paper.Section14Record
