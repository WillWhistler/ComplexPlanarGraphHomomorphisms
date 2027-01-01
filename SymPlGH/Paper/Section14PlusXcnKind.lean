module

public import SymPlGH.Paper.Section14PlusXcnMove
public import SymPlGH.Paper.Section14PlusC1BandComp

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type}

mutual
private theorem disc_xcn_kind : ∀ (d : Disc W A) {e : Disc W A × List Step}, e ∈ d.family →
    e.1.str.isSome → XcnWrap d e.2 ∨ ∃ S, BCup d e.2 S
  | .local _ none bd, e, he, hs => by
    rcases List.mem_cons.mp he with rfl | he
    · cases hs
    · rcases body_xcn_kind bd he hs with h|⟨S,h⟩
      · exact Or.inl (.body h)
      · exact Or.inr ⟨S,.body h⟩
  | .local _ (some _) bd, e, he, hs => by
    rcases List.mem_cons.mp he with rfl | he
    · cases hs
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases body_xcn_kind bd he' hs with h|⟨S,h⟩
      · exact Or.inl (.bodyL h)
      · exact Or.inr ⟨S,.bodyL h⟩
  | .bend _, e, he, _ => by
    obtain rfl := List.mem_singleton.mp he
    exact Or.inr ⟨_,.bend⟩
  | .wrap _ _ _ d, e, he, hs => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl .here
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases disc_xcn_kind d he' hs with h|⟨S,h⟩
      · exact Or.inl (.wrap h)
      · exact Or.inr ⟨S,.wrap h⟩
  | .pairing d _ _ _ _, e, he, hs => by
    rcases List.mem_cons.mp he with rfl | he
    · cases hs
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases disc_xcn_kind d he' hs with h|⟨S,h⟩
      · exact Or.inl (.pairing h)
      · exact Or.inr ⟨S,.pairing h⟩
  | .bendFront _ d _, e, he, hs => by
    rcases List.mem_cons.mp he with rfl | he
    · cases hs
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases disc_xcn_kind d he' hs with h|⟨S,h⟩
      · exact Or.inl (.bendFront h)
      · exact Or.inr ⟨S,.bendFront h⟩

private theorem body_xcn_kind : ∀ (b : Body W A) {e : Disc W A × List Step}, e ∈ b.family →
    e.1.str.isSome → XcnWrapB b e.2 ∨ ∃ S, BCupB b e.2 S
  | .nil, _, he, _ => by simp [Body.family] at he
  | .disc d b, _, he, hs => by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases disc_xcn_kind d he' hs with h|⟨S,h⟩
      · exact Or.inl (.disc h)
      · exact Or.inr ⟨S,.disc h⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases body_xcn_kind b he' hs with h|⟨S,h⟩
      · exact Or.inl (.discR h)
      · exact Or.inr ⟨S,.discR h⟩
  | .leg _ b, _, he, hs => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rcases body_xcn_kind b he' hs with h|⟨S,h⟩
    · exact Or.inl (.legR h)
    · exact Or.inr ⟨S,.legR h⟩
end

theorem famSized_xcn_kind {κ : Type} {d : Disc W A} {es : List (List Step × List W × κ)}
    (hc : FamCovered d.family es) (hs : FamSized d.family es) {e} (he : e ∈ es) :
    XcnWrap d e.1 ∨ ∃ S, BCup d e.1 S := by
  let keep : Disc W A × List Step → Bool := fun e => e.1.str.isSome
  have hn := nodup_discPrunedFamily (fun _ => false) d
  rw [discPrunedFamily_nopr] at hn
  have hnd : ((d.family.filter keep).map Prod.snd).Nodup :=
    hn.sublist ((List.filter_sublist (p := keep)).map _)
  have hsub : (d.family.filter keep).map Prod.snd ⊆ es.map Prod.fst := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨he, hkeep⟩ := List.mem_filter.mp he
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hkeep
    obtain ⟨k, hk⟩ := hc e he S hS
    exact List.mem_map.mpr ⟨(e.2, S, k), hk, rfl⟩
  have hlen : (d.family.filter keep).length = es.length := by
    rw [← List.countP_eq_length_filter]
    exact hs
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le
    (by rw [List.length_map, List.length_map, hlen])
  have hm := hperm.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) he)
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
  rw [← heq]
  exact disc_xcn_kind d (List.mem_filter.mp ha).1 (List.mem_filter.mp ha).2


end SymPlGH.Paper.Section14Composite
