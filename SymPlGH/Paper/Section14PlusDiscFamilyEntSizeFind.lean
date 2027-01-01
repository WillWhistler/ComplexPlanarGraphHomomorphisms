module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeBase
public import SymPlGH.Paper.Section14PlusDiscFamilySymbolic
public import SymPlGH.Paper.Section14PlusDiscFamilyLamRun

/-! # Uniqueness of the paths of covered bends and wraps -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- Each string-bearing disc requires a distinct position. If the list has exactly
that length, coverage accounts for every entry without repeating a position. -/
theorem famSized_nodup {W A κ : Type} {d : Disc W A} {es : List (List Step × List W × κ)}
    (hc : FamCovered d.family es) (hs : FamSized d.family es) : (es.map Prod.fst).Nodup := by
  let keep : Disc W A × List Step → Bool := fun e => e.1.str.isSome
  have hn := nodup_discPrunedFamily (fun _ => false) d
  rw [discPrunedFamily_nopr] at hn
  have hk : ((d.family.filter keep).map Prod.snd).Nodup :=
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
  exact ((List.subperm_of_subset hk hsub).perm_of_length_le
    (by rw [List.length_map, List.length_map, hlen])).nodup_iff.mp hk


end SymPlGH.Paper.Section14Composite
