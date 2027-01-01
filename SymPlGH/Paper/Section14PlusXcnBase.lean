module

public import SymPlGH.Paper.Section14PlusWrapOwnRows

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- At a crossing, each letter of the block at its start in the cup of D⁺
is read at the cup of the wrap, and the cup has the indicated letters. -/
def CrossLetterBound (e : GeomEntry) (E : List LetterEntry) : Prop :=
  let x := bandKeyStart Cat K r e.2.2
  (∀ j < e.2.1.length, ∃ v ∈ E, v.1 ++ v.2.2.1 = e.1 ++ [Step.compL, Step.tens_r] ∧
    BandCov v (x.1, x.2 + j) j) ∧ BandT Cat K r x.1 x.2 e.2.1

variable {Cat K r} {e : GeomEntry} {E E' : List LetterEntry}

theorem CrossLetterBound.mono (h : CrossLetterBound Cat K r e E)
    (hE : ∀ v ∈ E, v ∈ E') : CrossLetterBound Cat K r e E' := by
  refine ⟨fun j hj => ?_, h.2⟩
  obtain ⟨v, hv, hp, hc⟩ := h.1 j hj
  exact ⟨v, hE v hv, hp, hc⟩

theorem CrossLetterBound.pref (h : CrossLetterBound Cat K r e E) (pre : List Step) :
    CrossLetterBound Cat K r (pre ++ e.1, e.2) (prefL pre E) := by
  refine ⟨fun j hj => ?_, h.2⟩
  obtain ⟨v, hv, hp, hc⟩ := h.1 j hj
  exact ⟨(pre ++ v.1, v.2), List.mem_map.mpr ⟨v, hv, rfl⟩, by simp only [List.append_assoc, hp], hc⟩

end SymPlGH.Paper.Section14Composite
