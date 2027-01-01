module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleStubCups
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The places of a tree map are the letters of its word (Lemma 14.40, Lemma 14.22)

A listed readout with absorbed crossings on a split node (`ReadoutShape`) has as many places as the letters of the
datum of its node (`readoutLen_of_shape`); so a tree whose nodes lie on the program and whose readout leaves are split
has the widths of `WidthOK` (`widthOK_of_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **A listed readout on a split node has the letters of its node as places.** -/
theorem readoutLen_of_shape : ∀ (d p : ℕ), p < ws.length → ReadoutShape ws d p →
    readoutLen Cat ws d p = Cat.bLam ws p
  | 0, _, _, _ => rfl
  | d + 1, p, hp, h => by
    obtain ⟨x, z, hs, hx, hz, hw, hr⟩ := (readoutShape_succ ws d p).mp h
    simp only [readoutLen, hs]
    rw [readoutLen_of_shape d z hz hr, bLam_eq_flat Cat hp, bLam_eq_flat Cat hx, bLam_eq_flat Cat hz, hw]
    have := lamW_dual (Cat := Cat) (ws.word x)
    simp only [lamW] at this
    simp only [List.flatMap_append, List.length_append, this]

mutual
/-- **A tree on the program with split readout leaves has the widths of its words.** -/
theorem widthOK_of_split : ∀ t : RTree, t.NodesBelow ws.length →
    (∀ o ∈ t.readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1) → WidthOK Cat ws t
  | .equality cs, hb, hr => widthOKF_of_split cs hb hr
  | .crossing _ _ _ c, hb, hr => ⟨hb.1, widthOK_of_split c hb.2 hr⟩
  | .readout key k p d, hb, hr =>
    ⟨hb, readoutLen_of_shape d p hb (hr (key, k, p, d) (by simp [RTree.readoutLeaves]))⟩
  | .corner _, _, _ => trivial

theorem widthOKF_of_split : ∀ cs : RForest, cs.NodesBelow ws.length →
    (∀ o ∈ cs.readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1) → WidthOKF Cat ws cs
  | .nil, _, _ => trivial
  | .cons t rest, hb, hr =>
    ⟨widthOK_of_split t hb.1 fun o ho => hr o (List.mem_append_left _ ho),
      widthOKF_of_split rest hb.2 fun o ho => hr o (List.mem_append_right _ ho)⟩
end

end SymPlGH.Paper.Section14Record
