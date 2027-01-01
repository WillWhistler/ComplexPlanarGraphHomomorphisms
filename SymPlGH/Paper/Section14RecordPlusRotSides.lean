module

public import SymPlGH.Paper.Section14RecordFormsRotate
public import SymPlGH.Paper.Section14RecordPushExprs

/-!
# The sides of the maps of the rotations (Section 14.10, 'The expansion of the closed diagram')

The map of a rotation (`.rotMap tR tL j k`) reads the two sides of the rotated form at the earlier nodes `tR`, `tL`:
each is the identity of the string of a node of the program, or the inverse map `β` of that string past a wire
(`Record.RotSide`). A record whose rotation maps all read such sides is `Record.RotSides`; appending the nodes of a
rotation keeps it (`rotateNodes_rotSides`), as does appending nodes without maps of rotations (`pushExprs_rotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A side of the map of a rotation at the node `i`**: an earlier node, the identity of the string of a node of the
program, of the length `k` of the rotation, or the inverse map `β` of that string past a wire. -/
def Record.RotSide (r : Record) (i k t : ℕ) : Prop :=
  t < i ∧ ∃ p, p < r.program.length ∧ (r.program.word p).length = k ∧
    (r.exprs[t]? = some (.ident p) ∨ ∃ w, r.exprs[t]? = some (.transport p w true))

/-- **The maps of the rotations of a record read sides of rotations.** -/
def Record.RotSides (r : Record) : Prop :=
  ∀ i tR tL j k, r.exprs[i]? = some (.rotMap tR tL j k) → r.RotSide i k tR ∧ r.RotSide i k tL

theorem Record.RotSide.push {r : Record} {es : List ENode} {i k t : ℕ} (hi : i < r.exprs.length)
    (h : r.RotSide i k t) : (r.pushExprs es).RotSide i k t := by
  obtain ⟨ht, p, hpl, hk, hp⟩ := h
  have e : (r.pushExprs es).exprs[t]? = r.exprs[t]? := by
    rw [Record.pushExprs_exprs, List.getElem?_append_left (by omega)]
  exact ⟨ht, p, by rw [Record.pushExprs_program]; exact hpl, by rw [Record.pushExprs_program]; exact hk,
    by rw [e]; exact hp⟩

/-- **Appending nodes keeps the sides of the old maps of rotations**, and the new maps of rotations need sides. -/
theorem pushExprs_rotSides {r : Record} (h : r.RotSides) (es : List ENode)
    (hnew : ∀ idx tR tL j k, es[idx]? = some (.rotMap tR tL j k) →
      (r.pushExprs es).RotSide (r.exprs.length + idx) k tR ∧ (r.pushExprs es).RotSide (r.exprs.length + idx) k tL) :
    (r.pushExprs es).RotSides := by
  intro i tR tL j k hi
  rw [Record.pushExprs_exprs] at hi
  by_cases hlt : i < r.exprs.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨h1, h2⟩ := h i tR tL j k hi
    exact ⟨Record.RotSide.push hlt h1, Record.RotSide.push hlt h2⟩
  · rw [List.getElem?_append_right (by omega)] at hi
    have := hnew (i - r.exprs.length) tR tL j k hi
    rwa [show r.exprs.length + (i - r.exprs.length) = i by omega] at this

/-- **Appending nodes without maps of rotations keeps the sides of the maps of rotations.** -/
theorem pushExprs_rotSides_plain {r : Record} (h : r.RotSides) (es : List ENode)
    (hes : ∀ e ∈ es, ∀ tR tL j k, e ≠ .rotMap tR tL j k) : (r.pushExprs es).RotSides :=
  pushExprs_rotSides h es fun idx tR tL j k he =>
    absurd rfl (hes _ (List.mem_of_getElem? he) tR tL j k)

/-- **A record with appended program nodes and expressions keeps the sides of its old maps of rotations**, the new
maps of rotations having sides. -/
theorem rotSides_extend {r r' : Record} (h : r.RotSides) {more : WordProgram} (hp : r'.program = r.program ++ more)
    {new : List ENode} (he : r'.exprs = r.exprs ++ new)
    (hnew : ∀ idx tR tL j k, new[idx]? = some (.rotMap tR tL j k) →
      r'.RotSide (r.exprs.length + idx) k tR ∧ r'.RotSide (r.exprs.length + idx) k tL) : r'.RotSides := by
  have side : ∀ {i k t : ℕ}, i < r.exprs.length → r.RotSide i k t → r'.RotSide i k t := by
    intro i k t hi hs
    obtain ⟨ht, p, hpl, hk, hq⟩ := hs
    refine ⟨ht, p, by rw [hp, List.length_append]; omega, ?_, ?_⟩
    · rw [hp, WordProgram.word_append r.program more hpl]; exact hk
    · rw [he, List.getElem?_append_left (by omega)]; exact hq
  intro i tR tL j k hi
  rw [he] at hi
  by_cases hlt : i < r.exprs.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨h1, h2⟩ := h i tR tL j k hi
    exact ⟨side hlt h1, side hlt h2⟩
  · rw [List.getElem?_append_right (by omega)] at hi
    have := hnew (i - r.exprs.length) tR tL j k hi
    rwa [show r.exprs.length + (i - r.exprs.length) = i by omega] at this

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem rotSideNode_side (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (s : Bool) (Q : Word)
    (p : ℕ) (o : Option ℕ) :
    ∃ p', rotSideNode ops s Q p o = .ident p' ∨ ∃ w, rotSideNode ops s Q p o = .transport p' w true := by
  cases o with
  | none => exact ⟨p, Or.inl rfl⟩
  | some b => exact ⟨p, Or.inr ⟨ops.rotWire s Q b, by simp [rotSideNode, hinv]⟩⟩

/-- **The nodes of a rotation keep the sides of the maps of rotations**: the new map reads the two new sides. -/
theorem rotateNodes_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    (h : r.RotSides) (f : BVForm) (p k : ℕ) (hpl : p < r.program.length) (hk : (r.program.word p).length = k) :
    (r.pushExprs (rotateNodes ops r f p k)).RotSides := by
  refine pushExprs_rotSides h _ fun idx tR tL j k' he => ?_
  have hex : (r.pushExprs (rotateNodes ops r f p k)).exprs = r.exprs ++ rotateNodes ops r f p k :=
    Record.pushExprs_exprs r _
  have side : ∀ (t : ℕ) (s : Bool) (o : Option ℕ), t < 2 →
      (rotateNodes ops r f p k)[t]? = some (rotSideNode ops s (r.program.word p) p o) →
      (r.pushExprs (rotateNodes ops r f p k)).RotSide (r.exprs.length + 2) k (r.exprs.length + t) := by
    intro t s o ht hs
    have hp' : rotSideNode ops s (r.program.word p) p o = .ident p ∨
        ∃ w, rotSideNode ops s (r.program.word p) p o = .transport p w true := by
      cases o with
      | none => exact Or.inl rfl
      | some b => exact Or.inr ⟨ops.rotWire s (r.program.word p) b, by simp [rotSideNode, hinv]⟩
    refine ⟨by omega, p, by rw [Record.pushExprs_program]; exact hpl, by rw [Record.pushExprs_program]; exact hk, ?_⟩
    rw [hex, List.getElem?_append_right (by omega), show r.exprs.length + t - r.exprs.length = t by omega, hs]
    rcases hp' with e | ⟨w, e⟩
    · exact Or.inl (by rw [e])
    · exact Or.inr ⟨w, by rw [e]⟩
  simp only [rotateNodes] at he
  match idx, he with
  | 2, he =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, ENode.rotMap.injEq] at he
      obtain ⟨rfl, rfl, -, rfl⟩ := he
      exact ⟨by simpa using side 0 true f.right (by omega) rfl,
        side 1 false f.left (by omega) rfl⟩
  | 0, he => cases hr : f.right <;> simp [hr, rotSideNode] at he
  | 1, he => cases hl : f.left <;> simp [hl, rotSideNode] at he
  | 3, he => simp at he
  | 4, he => simp at he
  | n + 5, he => simp at he

end SymPlGH.Paper.Section14Record
