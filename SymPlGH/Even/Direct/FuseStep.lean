module

public import SymPlGH.Even.Direct.DrawingStep
public import SymPlGH.Even.Direct.Degree.DegreeTwo

/-!
# Fusing two adjacent corners of one shore on the drawing

See Section 14. Two corners of one shore next to each other
on a host path, each on a bare leg of a COPY node, fuse their COPY nodes (`fuse_region`,
`P_i P_j = [i = j] P_i`); on the whole drawing this is one step of a writer.

* `ReplayTable.fuseRegion_count`, `ReplayTable.macroDenote_fuse`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The internal ribbons of a fusion are read twice by its region** (Section 14): the two legs and the host
ribbon between the two corners, when the five ribbons of the corners are distinct and the other legs avoid the three. -/
theorem fuseRegion_count (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ) (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,ℓ₂,h]) :
    ∀ e ∈ [ℓ₁,ℓ₂,h], (portList [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b]).count e = 2 := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨m1,m2,m3⟩,⟨k1,k2⟩,l1⟩ := distinct
  have notX : ∀ e ∈ [ℓ₁,ℓ₂,h], e ∉ X₁ ∧ e ∉ X₂ := fun e he =>
    ⟨fun hx => apart e (List.mem_append_left _ hx) he,fun hx => apart e (List.mem_append_right _ hx) he⟩
  intro e he
  obtain ⟨x₁,x₂⟩ := notX e he
  simp only [portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,ports_copyNode,
    cornerNode,List.map_cons,List.map_nil,List.count_cons,List.count_nil,List.count_eq_zero_of_not_mem x₁,
    List.count_eq_zero_of_not_mem x₂]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [*,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm m1,Ne.symm m2,
    Ne.symm m3,Ne.symm k1,Ne.symm k2]

/-- **Two adjacent corners of one shore fuse, on the drawing** (Section 14): the COPY nodes on
`ℓ₁ :: X₁` and `ℓ₂ :: X₂` with the corners `(ℓ₁; a → h)`, `(ℓ₂; h → b)` are replaced by the COPY node
on `ℓ₁ :: (X₁ ++ X₂)` with the corner `(ℓ₁; a → b)`. -/
theorem macroDenote_fuse (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ)
    (sub : [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b].Subperm m.2.2)
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wh : macroWord m h = [(T.L.host,false)]) (wa : macroWord m a = [(T.L.host,false)])
    (wb : macroWord m b = [(T.L.host,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.replaceRegion
      [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
        cornerNode (T.L.corner s) ℓ₂ h b]
      [copyNode T.L (ℓ₁ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₁ a b] [ℓ₁,ℓ₂,h]
      [(ℓ₁,(m.2.1.lookup ℓ₁).getD 0)]) := by
  set R := [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
    cornerNode (T.L.corner s) ℓ₂ h b] with hR
  set R' := [copyNode T.L (ℓ₁ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₁ a b] with hR'
  set m' := m.replaceRegion R R' [ℓ₁,ℓ₂,h] [(ℓ₁,(m.2.1.lookup ℓ₁).getD 0)] with hm'
  have distinct₀ := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨m1,m2,m3⟩,⟨k1,k2⟩,-⟩ := distinct
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have count : ∀ e ∈ [ℓ₁,ℓ₂,h], (portList R).count e = 2 := T.fuseRegion_count s ℓ₁ ℓ₂ h a b X₁ X₂ distinct₀ apart
  have ℓ₁Old : ℓ₁ ∈ m.2.1.map Prod.fst := regionPorts ℓ₁ (by simp [hR,portList,copyNode])
  have fresh_word : macroWord m' ℓ₁ = macroWord m ℓ₁ := by
    unfold macroWord
    simp only [hm',Macro.replaceRegion]
    rw [lookup_append_of_none _ _ ℓ₁ (lookup_eq_none_of_not_mem _ ℓ₁ (by simp))]
    simp [List.lookup]
  have oldWord : ∀ x ∈ m.2.1.map Prod.fst, x ∉ [ℓ₁,ℓ₂,h] → macroWord m' x = macroWord m x := fun x _ hx =>
    macroWord_replaceRegion m R R' [ℓ₁,ℓ₂,h] _ x hx (by simp; intro e; exact hx (by simp [e]))
  rw [← one_mul (macroDenote T.alphabet m')]
  refine macroDenote_replaceRegion T.alphabet m R R' [ℓ₁,ℓ₂,h] _ 1 sub wf.names
    (fun x hx => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ℓ₁Old
      · exact regionPorts _ (by simp [hR,portList,copyNode])
      · exact regionPorts _ (by simp [hR,portList,cornerNode]))
    (by simp [n1,n2,m1]) (fun x hx _ => by simp at hx; simp [hx]) (by simp)
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun hI => eraseAll_away m wf R sub p.1 (count p.1 hI) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe
        hr)
    ?_
  intro c valid
  rw [one_mul]
  have aOld : a ∈ m.2.1.map Prod.fst := regionPorts a (by simp [hR,portList,cornerNode])
  have bOld : b ∈ m.2.1.map Prod.fst := regionPorts b (by simp [hR,portList,cornerNode])
  have aI : a ∉ [ℓ₁,ℓ₂,h] := by simp [Ne.symm n3,Ne.symm m2,Ne.symm k1]
  have bI : b ∉ [ℓ₁,ℓ₂,h] := by simp [Ne.symm n4,Ne.symm m3,Ne.symm k2]
  have va : Valid T.alphabet.dim (macroWord m a) (c a) := valid a (List.mem_filter.mpr ⟨aOld,by simpa using aI⟩)
  have vb : Valid T.alphabet.dim (macroWord m b) (c b) := valid b (List.mem_filter.mpr ⟨bOld,by simpa using bI⟩)
  rw [T.fuse_region s m.1 (macroWord m) ℓ₁ ℓ₂ h a b X₁ X₂ distinct₀ apart w₁ w₂ wh c va vb wa wb]
  simp only [List.map_cons,List.map_nil]
  refine (regionValue_congr_word T.alphabet m.1 _ _ [ℓ₁] R' (fun x hx => ?_) c).symm
  by_cases hx₁ : x = ℓ₁
  · rw [hx₁]; exact fresh_word
  · have xR' : x ∈ portList R' := by
      rcases hx with hx | hx
      · simp at hx; exact absurd hx hx₁
      · exact hx
    have xI : x ∉ [ℓ₁,ℓ₂,h] := by
      simp only [hR',portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,ports_copyNode,cornerNode,
        List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at xR'
      intro hI
      rcases xR' with (h' | h') | (h' | h' | h')
      · exact hx₁ h'
      · exact apart x (List.mem_append.mpr h') hI
      · exact hx₁ h'
      · rw [h'] at hI; exact aI hI
      · rw [h'] at hI; exact bI hI
    have xOld : x ∈ m.2.1.map Prod.fst := by
      simp only [hR',portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,ports_copyNode,cornerNode,
        List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at xR'
      rcases xR' with (h' | h') | (h' | h' | h')
      · exact absurd h' hx₁
      · rcases h' with h'' | h''
        · exact regionPorts x (by simp [hR,portList,copyNode,h''])
        · exact regionPorts x (by simp [hR,portList,copyNode,h''])
      · exact absurd h' hx₁
      · rw [h']; exact aOld
      · rw [h']; exact bOld
    exact oldWord x xOld xI

end ReplayTable

end SymPlGH.Record.Direct
