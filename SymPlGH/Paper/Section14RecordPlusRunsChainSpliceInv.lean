module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSplice

@[expose] public section

attribute [local simp] Function.swap

/-!
# Greedy splicing keeps the invariant (Lemma 14.40, (R3))

Without any connectivity, greedy splicing keeps the invariant of splicing (`spliceChains_inv`): whatever chains it
returns are paths whose inner occurrences have all their neighbours on them, and they partition the occurrences.
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section SpliceInv

variable {adj : OccBlock → OccBlock → Bool} {base : PieceSrc → List OccBlock} {V : OccBlock → Prop}

/-- **An inner element of a path without repetitions has two distinct neighbours on it.** -/
theorem inner_nbrs {R : OccBlock → OccBlock → Prop} {l : List OccBlock} (hc : l.IsChain R) (hnd : l.Nodup)
    {v : OccBlock} (hv : v ∈ l) (h1 : l.head? ≠ some v) (h2 : l.getLast? ≠ some v) :
    ∃ u₁ ∈ l, ∃ u₂ ∈ l, u₁ ≠ u₂ ∧ u₁ ≠ v ∧ u₂ ≠ v ∧ R u₁ v ∧ R v u₂ := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hv
  have hpre : pre ≠ [] := by rintro rfl; simp at h1
  have hpost : post ≠ [] := by rintro rfl; simp at h2
  have hnd' := List.nodup_append.mp hnd
  have hnd2 := List.nodup_cons.mp hnd'.2.1
  have hc' := List.isChain_append.mp hc
  have hc2 : (v :: post).IsChain R := hc'.2.1
  obtain ⟨u₂, post', rfl⟩ := List.exists_cons_of_ne_nil hpost
  refine ⟨pre.getLast hpre, List.mem_append_left _ (List.getLast_mem hpre), u₂, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hnd'.2.2 _ (List.getLast_mem hpre) u₂ (by simp) he
  · intro he
    exact hnd'.2.2 _ (List.getLast_mem hpre) v (by simp) he
  · intro he
    exact hnd2.1 (by rw [he]; simp)
  · exact hc'.2.2 _ (List.getLast?_eq_getLast hpre) _ rfl
  · exact (List.isChain_cons_cons.mp hc2).1

theorem chainClosed_mono {V' : OccBlock → Prop} (hV : ∀ v, V' v → V v) {C : Chain}
    (h : ChainClosed adj base V C) : ChainClosed adj base V' C := fun v hv h1 h2 w hw hvw =>
  h v hv h1 h2 w (hV w hw) hvw

/-- **Greedy splicing keeps the invariant**, whatever it returns. -/
theorem spliceChains_inv (hs : AdjSymm adj) : ∀ (n : ℕ) {V : OccBlock → Prop}, Deg2 adj V → ∀ (cs : List Chain),
    SpliceInv adj base V cs → SpliceInv adj base V (spliceChains adj n cs)
  | 0, _, _, cs, h => h
  | n + 1, _, _, [], h => by rw [spliceChains_nil]; exact h
  | n + 1, V, hd, C :: rest, h => by
      simp only [spliceChains]
      cases hf : spliceFirst adj C rest with
      | some cs => exact spliceChains_inv hs n hd cs (spliceFirst_inv hs hd h hf)
      | none =>
          obtain ⟨hok, hnd, hcov⟩ := h
          rw [List.flatMap_cons] at hnd
          have hnd0 := List.nodup_append.mp hnd
          let V' : OccBlock → Prop := fun v => V v ∧ v ∉ chainPath base C
          have hd' : Deg2 adj V' := fun v w₁ w₂ w₃ hv h₁ h₂ h₃ => hd v w₁ w₂ w₃ hv.1 h₁.1 h₂.1 h₃.1
          have hrest : SpliceInv adj base V' rest := by
            refine ⟨fun D hD => ⟨(hok D (by simp [hD])).1,
              chainClosed_mono (fun v hv => (by exact hv.1)) (hok D (by simp [hD])).2⟩, hnd0.2.1, fun v => ⟨?_, ?_⟩⟩
            · rintro ⟨hv, hvC⟩
              have := (hcov v).mp hv
              rw [List.flatMap_cons] at this
              rcases List.mem_append.mp this with h' | h'
              · exact absurd h' hvC
              · exact h'
            · intro hv
              refine ⟨(hcov v).mpr (by rw [List.flatMap_cons]; exact List.mem_append_right _ hv), fun hvC => ?_⟩
              exact hnd0.2.2 v hvC v hv rfl
          obtain ⟨hok', hnd', hcov'⟩ := spliceChains_inv hs n hd' rest hrest
          refine ⟨?_, ?_, ?_⟩
          · intro D hD
            rcases List.mem_cons.mp hD with rfl | hD
            · exact hok D (by simp)
            refine ⟨(hok' D hD).1, ?_⟩
            intro v hv hv1 hv2 w hw hvw
            by_cases hwC : w ∈ chainPath base C
            · exfalso
              have hU : ∀ u ∈ chainPath base D, V' u := fun u hu =>
                (hcov' u).mpr (List.mem_flatMap.mpr ⟨D, hD, hu⟩)
              obtain ⟨hh, hl, hch⟩ := (hok' D hD).1
              obtain ⟨u₁, hu₁, u₂, hu₂, hne, -, -, a₁, a₂⟩ := inner_nbrs hch
                ((List.nodup_flatMap.mp hnd').1 D hD) hv
                  (by rw [hh]; intro he; exact hv1 (Option.some.inj he).symm)
                  (by rw [hl]; intro he; exact hv2 (Option.some.inj he).symm)
              have hvV := hU v hv
              rcases hd v u₁ u₂ w hvV.1 (hU u₁ hu₁).1 (hU u₂ hu₂).1 hw (by rw [hs]; exact a₁) a₂ hvw with
                e | e | e
              · exact hne e
              · exact (hU u₁ hu₁).2 (e ▸ hwC)
              · exact (hU u₂ hu₂).2 (e ▸ hwC)
            · exact (hok' D hD).2 v hv hv1 hv2 w ⟨hw, hwC⟩ hvw
          · rw [List.flatMap_cons]
            refine List.nodup_append.mpr ⟨hnd0.1, hnd', fun a ha b hb hab => ?_⟩
            exact ((hcov' b).mpr hb).2 (hab ▸ ha)
          · intro v
            rw [List.flatMap_cons]
            constructor
            · intro hv
              by_cases hvC : v ∈ chainPath base C
              · exact List.mem_append_left _ hvC
              · exact List.mem_append_right _ ((hcov' v).mp ⟨hv, hvC⟩)
            · intro hv
              rcases List.mem_append.mp hv with hv | hv
              · exact (hcov v).mpr (by rw [List.flatMap_cons]; exact List.mem_append_left _ hv)
              · exact ((hcov' v).mpr hv).1

end SpliceInv

end SymPlGH.Paper.Section14Record
