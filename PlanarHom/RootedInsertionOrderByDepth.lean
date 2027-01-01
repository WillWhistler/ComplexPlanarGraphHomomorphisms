module

public import PlanarHom.PlanarRootedTreeExtraction

/-!
# Rooted insertion orders from depth-sorted edges

For edges that advance one depth, sorting by destination depth is enough to
turn a parent relation into a rooted insertion order, provided destinations
are distinct and none is the root. This applies to port-path forests whose
path lengths vary with the host depth.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {V E : Type*} (G : MultiGraph V E)

/-- A destination-depth sort gives the exact combinatorial order needed by
the separated-tree contraction theorem. -/
theorem rootedInsertionOrder_of_depth
    (depth : V → ℕ) (root : V) (es : List E)
    (hstep : ∀ e ∈ es, depth (G.dst e) = depth (G.src e) + 1)
    (hsorted : es.Pairwise (fun e f => depth (G.dst e) ≤ depth (G.dst f)))
    (hparent : ∀ e ∈ es,
      G.src e = root ∨ ∃ f ∈ es, G.dst f = G.src e)
    (hroot : ∀ e ∈ es, G.dst e ≠ root)
    (hnodup : (es.map G.dst).Nodup) :
    G.RootedInsertionOrder root es := by
  intro pre e post heq
  have he : e ∈ es := by rw [heq]; simp
  have hstepE := hstep e he
  have hsort : (pre ++ e :: post).Pairwise
      (fun a b => depth (G.dst a) ≤ depth (G.dst b)) := by
    simpa only [← heq] using hsorted
  have htail := (List.pairwise_append.mp hsort).2.1
  have hcross := (List.pairwise_append.mp hsort).2.2
  have hparentPre : G.src e = root ∨
      ∃ f ∈ pre, G.dst f = G.src e := by
    rcases hparent e he with hr | ⟨f, hf, hsrc⟩
    · exact Or.inl hr
    · right
      have hf' : f ∈ pre ++ e :: post := by simpa only [← heq] using hf
      rcases List.mem_append.mp hf' with hfpre | hfter
      · exact ⟨f, hfpre, hsrc⟩
      · rcases List.mem_cons.mp hfter with rfl | hfpost
        · have hh := congrArg depth hsrc
          omega
        · have hle := (List.pairwise_cons.mp htail).1 f hfpost
          have hh := congrArg depth hsrc
          omega
  refine ⟨hparentPre, hroot e he, ?_⟩
  intro f hf
  have hfmem : f ∈ es := by rw [heq]; exact List.mem_append_left _ hf
  have hstepF := hstep f hfmem
  have hle := hcross f hf e (by simp)
  have hsrcNe : G.dst e ≠ G.src f := by
    intro hh
    have hd := congrArg depth hh
    omega
  have hnd : (pre.map G.dst ++ (e :: post).map G.dst).Nodup := by
    simpa only [heq, List.map_append] using hnodup
  have hsep := (List.nodup_append.mp hnd).2.2
  have hdstNe : G.dst e ≠ G.dst f := by
    intro hh
    exact hsep (G.dst f) (List.mem_map.mpr ⟨f, hf, rfl⟩)
      (G.dst e) (by simp) hh.symm
  exact ⟨hsrcNe, hdstNe⟩

end PlanarHom.MultiGraph
