module

public import SymPlGH.Even.Direct.RegionStepLabels
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsMoves

/-!
# The owner labels through a step in region form

Lemmas 14.23 and 14.34 (every owner recipe is typed by the labels
of its ports).

A step in region form keeps every node outside its region with its ports, the words of its ports and of its recipe,
and the labels of its ports (`RegionStep.kept_node`). So the owner labels pass the step when the new owners of the
region are typed by the labels of their ports after the step (`RegionStep.ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace RegionStep

variable {s s' : MacroState} {E : List WiringEvent} {more : WordProgram} {R R' : List MacroVertex} {I : List ℕ}
  {fresh : List (ℕ × ℕ)}

/-- **A step in region form keeps the owner labels** (Lemmas 14.23 and 14.34) when its new owners are typed by the
labels
of their ports after the step: an owner outside the region keeps its recipe on the same words and the same labels at
its ports. -/
theorem ownerLabels (h : RegionStep s s' E more R R' I fresh) {listOne : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (hs : OwnerLabels listOne tsrc s)
    (hnew : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe →
      OwnerTyped s'.1.1 listOne tsrc recipe (v.2.flatMap (portLabels s'))) :
    OwnerLabels listOne tsrc s' := by
  intro v hv recipe hrec
  have hv' := hv
  rw [h.nodes_eq, List.mem_append] at hv'
  rcases hv' with hvk | hvo
  · have hvS : v ∈ s.1.2.2 := (eraseAll_sublist' _ _).subset hvk
    obtain ⟨hports, hwords⟩ := h.kept_node hvS hv
    obtain ⟨lab', hT, hsrc, htgt⟩ := hs v hvS recipe hrec
    refine ⟨lab', (Expr.labelTypedOcc_congr recipe lab' fun w hw => (hwords recipe hrec w hw).symm).mp hT, hsrc, ?_⟩
    rw [htgt]
    exact List.flatMap_congr fun q hq => ((hports q hq).2).symm
  · exact hnew v hvo recipe hrec

/-- **A step in region form whose new nodes are coupons keeps the owner labels.** -/
theorem ownerLabels_of_inl (h : RegionStep s s' E more R R' I fresh) {listOne : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (hs : OwnerLabels listOne tsrc s) (hR' : ∀ v ∈ R', ∃ l, v.1 = .inl l) :
    OwnerLabels listOne tsrc s' :=
  h.ownerLabels hs fun v hv recipe hrec => by
    obtain ⟨l, hl⟩ := hR' v hv
    rw [hl] at hrec
    cases hrec

end RegionStep

end SymPlGH.Record.Direct
