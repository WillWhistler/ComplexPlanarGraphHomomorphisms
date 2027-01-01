module

public import SymPlGH.Paper.Section14RecordMoveShadedReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveShadedInvTrees
public import SymPlGH.Paper.Section14RecordMoveShadedFacesParts
public import SymPlGH.Paper.Section14RecordNormReadoutDepths

/-!
# The depths of the readout leaves after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

The trees after the shaded bigon are trees of the record before it and the normal forms of the two new trees of the
ends, whose readout leaves are those of the re-rooted trees and of the grafts (`Record.sbParts_readoutDepths`). The
normal forms keep the depths below their programs (`RTree.norm_readoutDepths`) and the stored forms only append
nodes. So the readout leaves of the record after the move have depths at most the length of its program
(`Record.sbF_readoutDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The shaded bigon keeps the readout depths below the program** (before the stored forms). -/
theorem Record.sb_readoutDepths {K : RecordKit} {r : Record} (hI : RunInv K r) (hD : r.ReadoutDepths) (d : ℕ) :
    (r.sb d).ReadoutDepths := by
  obtain ⟨hvx, hvy, hxg, hyg⟩ := Record.sbParts_readoutDepths hI hD d
  obtain ⟨⟨m₀, h₀⟩, -⟩ := Record.sb_sLL_spec hI d
  have hx : ∀ y ∈ (r.sbParts d).nx.1.readoutLeaves, y.2.2.2 ≤ (r.sbParts d).nx.2.1.1.length :=
    RTree.norm_readoutDepths _ _ fun y hy => by
      rcases RTree.readoutLeaves_sbSubstCorner_sub _ _ _ y hy with h | h
      · exact hvx y h
      · exact hxg y h
  obtain ⟨m₁, h₁⟩ := RTree.norm_grow
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
  have e₁ : (r.sbParts d).nx.2.1.1 = (r.sbParts d).sLL.2 ++ m₁ := h₁
  have hy : ∀ y ∈ (r.sbParts d).ny.1.readoutLeaves, y.2.2.2 ≤ (r.sbParts d).ny.2.1.1.length :=
    RTree.norm_readoutDepths _ _ fun y hy => by
      show y.2.2.2 ≤ (r.sbParts d).nx.2.1.1.length
      rw [e₁, List.length_append]
      rcases RTree.readoutLeaves_sbSubstCorner_sub _ _ _ y hy with h | h
      · have := hvy y h; omega
      · have := hyg y h; omega
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2)
    (r.sbParts d).nx.2.1
  have e₂ : (r.sbParts d).ny.2.1.1 = (r.sbParts d).nx.2.1.1 ++ m₂ := h₂
  intro t ht y hyt
  rw [Record.sb_program]
  rcases Record.sb_trees_cases r d t ht with rfl | rfl | ht
  · have := hx y hyt
    rw [e₂, List.length_append]
    omega
  · exact hy y hyt
  · have := hD t ht y hyt
    rw [e₂, e₁, h₀, List.length_append, List.length_append, List.length_append]
    omega

/-- **The shaded bigon with the stored forms keeps the readout depths below the program** (Lemma 14.9(a)). -/
theorem Record.sbF_readoutDepths {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {r : Record} (hI : RunInv K r)
    (hD : r.ReadoutDepths) (d : ℕ) : (r.sbF d ops).ReadoutDepths := by
  obtain ⟨more, hm, -⟩ := Record.sbF_program r d ops
  intro t ht y hy
  have := Record.sb_readoutDepths hI hD d t ht y hy
  rw [hm, List.length_append]
  omega

end SymPlGH.Paper.Section14Record
