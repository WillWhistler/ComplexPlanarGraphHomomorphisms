module

public import PlanarHom.PlanarRootedTreeExtraction

/-!
# Rooted insertion order for two-level trees

All first-stage edges leave the root. Every second-stage edge starts at the
target of a first-stage edge and ends at a leaf. Distinct targets ensure the
fresh-vertex condition needed for geometric tree extraction.
-/

@[expose] public section

namespace PlanarHom.MultiGraph
variable {V E : Type*} (G : MultiGraph V E)

private theorem prefix_of_append_eq_append_cons_of_not_mem
    {α : Type*} (xs ys pre post : List α) (a : α)
    (h : xs ++ ys = pre ++ a :: post) (ha : a ∉ xs) : xs <+: pre := by
  have hlen : xs.length ≤ pre.length := by
    by_contra hn
    have hlt : pre.length < xs.length := Nat.lt_of_not_ge hn
    have heq := congrArg (fun zs : List α => zs[pre.length]?) h
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
      List.getElem?_append_right (Nat.le_refl _)] at heq
    simp at heq
    exact ha (heq ▸ List.getElem_mem hlt)
  apply List.prefix_iff_getElem.mpr
  refine ⟨hlen,?_⟩
  intro i hi
  have hipre : i < pre.length := lt_of_lt_of_le hi hlen
  have heq := congrArg (fun zs : List α => zs[i]?) h
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
    List.getElem?_append_left hipre, List.getElem?_eq_getElem hipre] at heq
  exact Option.some.inj heq

private theorem prefix_of_append_eq_append_cons_of_not_mem_right
    {α : Type*} (xs ys pre post : List α) (a : α)
    (h : xs ++ ys = pre ++ a :: post) (ha : a ∉ ys) : pre <+: xs := by
  have hlen : pre.length < xs.length := by
    by_contra hn
    have hge : xs.length ≤ pre.length := Nat.le_of_not_gt hn
    have heq := congrArg (fun zs : List α => zs[pre.length]?) h
    rw [List.getElem?_append_right hge,
      List.getElem?_append_right (Nat.le_refl _)] at heq
    simp at heq
    have hmem : a ∈ ys := by
      obtain ⟨hidx,hval⟩ := List.getElem?_eq_some_iff.mp heq
      exact hval ▸ List.getElem_mem hidx
    exact ha hmem
  apply List.prefix_iff_getElem.mpr
  refine ⟨hlen.le,?_⟩
  intro i hi
  have hixs : i < xs.length := lt_trans hi hlen
  have heq := congrArg (fun zs : List α => zs[i]?) h
  rw [List.getElem?_append_left hixs, List.getElem?_eq_getElem hixs,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at heq
  exact (Option.some.inj heq).symm

private theorem target_fresh_of_nodup (es : List E)
    (hnd : (es.map G.dst).Nodup)
    (pre : List E) (e : E) (post : List E)
    (heq : es = pre ++ e :: post) :
    ∀ f ∈ pre, G.dst e ≠ G.dst f := by
  have hnd' : (pre.map G.dst ++ (e :: post).map G.dst).Nodup := by
    simpa only [heq, List.map_append] using hnd
  have hsep := (List.nodup_append.mp hnd').2.2
  intro f hf
  exact (hsep (G.dst f) (List.mem_map.mpr ⟨f,hf,rfl⟩)
    (G.dst e) (by simp)).symm

/-- A first-stage star followed by second-stage leaves is a rooted insertion
order. The conditions concern only the selected edge occurrences. -/
theorem rootedInsertionOrder_twoStage (r : V) (stars middles : List E)
    (hsep : ∀ s ∈ stars, ∀ m ∈ middles, s ≠ m)
    (hstar : ∀ s ∈ stars, G.src s = r ∧ G.dst s ≠ r)
    (hmiddle : ∀ m ∈ middles, G.dst m ≠ r)
    (hparent : ∀ m ∈ middles, ∃ s ∈ stars, G.dst s = G.src m)
    (hleaf : ∀ m ∈ middles, ∀ f ∈ stars ++ middles,
      G.dst m ≠ G.src f)
    (hnd : ((stars ++ middles).map G.dst).Nodup) :
    G.RootedInsertionOrder r (stars ++ middles) := by
  intro pre e post heq
  have he : e ∈ stars ++ middles := by
    rw [heq]
    simp
  have hfresh := G.target_fresh_of_nodup (stars ++ middles) hnd pre e post heq
  rcases List.mem_append.mp he with hs | hm
  · have hnot : e ∉ middles := by
      intro hm'
      exact hsep e hs e hm' rfl
    have hpre := prefix_of_append_eq_append_cons_of_not_mem_right
      stars middles pre post e heq hnot
    obtain ⟨hsrc,hdst⟩ := hstar e hs
    refine ⟨Or.inl hsrc,hdst,?_⟩
    intro f hf
    have hfs : f ∈ stars := hpre.mem hf
    exact ⟨by rw [(hstar f hfs).1]; exact hdst,
      hfresh f hf⟩
  · have hnot : e ∉ stars := by
      intro hs'
      exact hsep e hs' e hm rfl
    have hpre := prefix_of_append_eq_append_cons_of_not_mem
      stars middles pre post e heq hnot
    obtain ⟨s,hs,hsrc⟩ := hparent e hm
    refine ⟨Or.inr ⟨s,hpre.mem hs,hsrc⟩,hmiddle e hm,?_⟩
    intro f hf
    exact ⟨hleaf e hm f (by rw [heq]; exact List.mem_append.mpr (Or.inl hf)),
      hfresh f hf⟩

end PlanarHom.MultiGraph
