module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvFaces
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveShadedCounts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareReading

/-!
# The bigon of a shaded doubled leaf with empty stretches (proof of Lemma 14.23)

When the stretches on the two edges of the leaf carry no items, the two stretches of the bigon are item-free; then the
graft at the hub carries no items (`Record.sl_gh_nil`, by `ygR_ritems_nil`), and the output list of the box of the leaf is empty
(`Record.sl_cfine_nil`). A tree with the empty contour has no keys (`RTree.keys_nil_of_contour`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
/-- **A tree with the empty contour has no keys.** -/
theorem RTree.keys_nil_of_contour : ∀ t : RTree, t.contour = [] → t.keys = []
  | .equality cs, h => RForest.keys_nil_of_contour cs h
  | .crossing _ _ _ _, h => by simp [RTree.contour] at h
  | .readout _ _ _ _, h => by simp [RTree.contour] at h
  | .corner _, _ => rfl

theorem RForest.keys_nil_of_contour : ∀ cs : RForest, cs.contour = [] → cs.keys = []
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.contour, List.append_eq_nil_iff] at h
    simp only [RForest.keys, RTree.keys_nil_of_contour t h.1, RForest.keys_nil_of_contour rest h.2, List.append_nil]
end

theorem ritems_nil_of_contour {t : RTree} (h : t.contour = []) : t.ritems = [] := by
  have := RTree.contour_length t
  rw [h] at this
  exact List.length_eq_zero_iff.mp this.symm

theorem contour_nil_of_ritems {t : RTree} (h : t.ritems = []) : t.contour = [] := by
  have := RTree.contour_length t
  rw [h] at this
  exact List.length_eq_zero_iff.mp this

namespace Record

variable {r : Record} {d : ℕ}

theorem stretchItemsOf_nil {fs : List (Bool × RTree)} (h : stretchItemsOf fs = []) : ∀ f ∈ fs, f.2.ritems = [] := by
  intro f hf
  exact List.eq_nil_of_subset_nil (fun x hx => h ▸ List.mem_flatMap.mpr ⟨f, hf, hx⟩)

/-- **The stretches of the bigon are item-free** when the stretches on the two edges of the leaf are. -/
theorem sl_stretches_nil (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d)
    (hA : r.slA d = []) (hB : r.slBs d = []) :
    ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.ritems = [] ∧ f.2.contour = [] := by
  have hA' : stretchItemsOf ((r.stretches.lookup (r.graph.F d)).getD []) = [] := by
    unfold Record.slA at hA; rwa [hRL] at hA
  have hB' : stretchItemsOf ((r.stretches.lookup d).getD []) = [] := hB
  have hI : (r.sbParts d).I = (r.stretches.lookup (r.graph.sbE₁ d)).getD [] := rfl
  have hJ : (r.sbParts d).J = (r.stretches.lookup (r.graph.sbE₂ d)).getD [] := rfl
  have key : stretchItemsOf (r.sbParts d).I = [] ∧ stretchItemsOf (r.sbParts d).J = [] := by
    rw [hI, hJ]
    unfold DartCode.sbE₂ DartCode.sbE₁
    split
    · rw [hFF]; exact ⟨hA', hB'⟩
    · exact ⟨hB', hA'⟩
  intro f hf
  have hr : f.2.ritems = [] := by
    rcases List.mem_append.mp hf with hf | hf
    · exact stretchItemsOf_nil key.2 f hf
    · exact stretchItemsOf_nil key.1 f hf
  exact ⟨hr, contour_nil_of_ritems hr⟩

/-- **With item-free stretches the graft at the hub carries no items.** -/
theorem sl_gh_nil (h : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.ritems = [] ∧ f.2.contour = []) :
    (r.slGh d).ritems = [] := by
  have hcI : stretchContour (r.sbParts d).I = [] := by
    unfold stretchContour
    exact List.flatMap_eq_nil_iff.mpr fun f hf => (h f (List.mem_append_right _ hf)).2
  unfold Record.slGh
  split
  · show (xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).ritems = []
    have hsI : (r.sbParts d).sI.1 = none := by
      show (stringNode r.program (stretchContour (r.sbParts d).I)).1 = none
      rw [hcI]; rfl
    rw [hsI]
    simp only [xgR, RTree.ritems, RForest.ritems_ofListS_eq]
    refine List.flatMap_eq_nil_iff.mpr fun t ht => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact (h f (List.mem_filter.mp hf).1).1
  · show (ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1).ritems = []
    exact ygR_ritems_nil _ _ _ (fun f hf => (h f hf).1) (leftNodes_none_of_contour _ _ fun f hf _ => (h f hf).2)

/-- **With item-free stretches the output list of the box of the leaf is empty.** -/
theorem sl_cfine_nil (h : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.ritems = [] ∧ f.2.contour = []) :
    r.slCfine d = [] := by
  have hc : ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
      stretchContour fs = [] := fun fs hfs =>
    List.flatMap_eq_nil_iff.mpr fun f hf => (h f (hfs f hf)).2
  have hI := hc (r.sbParts d).I fun f hf => List.mem_append_right _ hf
  have hL := hc (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) fun f hf => (List.mem_filter.mp hf).1
  unfold Record.slCfine
  have e₁ : (r.slParts d).I = (r.sbParts d).I := rfl
  have e₂ : (r.slParts d).J = (r.sbParts d).J := rfl
  rw [e₁, e₂, hI, hL]
  split <;> rfl

end Record

end SymPlGH.Paper.Section14Record
