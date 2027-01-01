module

public import SymPlGH.Even.Direct.Degree.DegreeTwoMove

/-!
# Nodes carried by a move

See Section 14. A move carries a node of the old
drawing when the new drawing has a node of the same kind reading the same words at its ports; the other nodes of the
new drawing are its new nodes (`CarriedFrom`). The typing of the route (`routeTyped_of_nodes`) and the clause on the
ports of the old nodes of the shape (a renamed old node keeps its port words) are read on carried nodes. A region
replacement carries every node outside the region (`carriedFrom_replaceRegion`); a renaming by an injective map
carries every node (`carriedFrom_rename`); a merge of ribbons with equal words carries every node outside the merged
region (`carriedFrom_mergeRegion`); an extension of the word program carries every node (`carriedFrom_extendWords`);
and carried nodes compose (`CarriedFrom.trans`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The port words of a node in a drawing. -/
def portWords (d : Macro) (v : MacroVertex) : Word := v.2.flatMap (portWord (macroWord d))

/-- **The nodes of `d'` are carried from `d` or new** (satisfy `New`). -/
def CarriedFrom (d d' : Macro) (New : MacroVertex → Prop) : Prop :=
  ∀ v' ∈ d'.2.2, (∃ v ∈ d.2.2, v'.1 = v.1 ∧ portWords d' v' = portWords d v) ∨ New v'

/-- Carrying nodes from one state to another is monotone in the predicate on the nodes. -/
theorem CarriedFrom.mono {d d' : Macro} {N N' : MacroVertex → Prop} (h : CarriedFrom d d' N)
    (hN : ∀ v, N v → N' v) : CarriedFrom d d' N' := fun v hv => (h v hv).imp_right (hN v)

/-- **Carried nodes compose**: a node new at the first move and carried by the second is new at the second through
`Lift`, which says what a new node of the first move becomes when it is carried. -/
theorem CarriedFrom.trans {d₁ d₂ d₃ : Macro} {N₂ N₃ : MacroVertex → Prop} (h₁ : CarriedFrom d₁ d₂ N₂)
    (h₂ : CarriedFrom d₂ d₃ N₃) :
    CarriedFrom d₁ d₃ fun v' => N₃ v' ∨ ∃ v ∈ d₂.2.2, N₂ v ∧ v'.1 = v.1 ∧ portWords d₃ v' = portWords d₂ v := by
  intro v' hv'
  rcases h₂ v' hv' with ⟨v,hv,hk,hw⟩ | hn
  · rcases h₁ v hv with ⟨u,hu,hk',hw'⟩ | hn'
    · exact Or.inl ⟨u,hu,hk.trans hk',hw.trans hw'⟩
    · exact Or.inr (Or.inr ⟨v,hv,hn',hk,hw⟩)
  · exact Or.inr (Or.inl hn)

/-- The port words of a node depend only on the words of its ribbons. -/
theorem portWords_congr {d d' : Macro} (v : MacroVertex) (h : ∀ p ∈ v.2, macroWord d' p.1 = macroWord d p.1) :
    portWords d' v = portWords d v :=
  List.flatMap_congr fun p hp => by simp only [portWord,h p hp]

/-- **A renaming by an injective map carries every node.** -/
theorem carriedFrom_rename (m : Macro) (σ : ℕ → ℕ) (inj : Function.Injective σ) (N : MacroVertex → Prop) :
    CarriedFrom m (m.rename σ) N := by
  intro v' hv'
  simp only [Macro.rename,List.mem_map] at hv'
  obtain ⟨v,hv,rfl⟩ := hv'
  refine Or.inl ⟨v,hv,rfl,?_⟩
  simp only [portWords,renameNode,List.flatMap_map]
  refine List.flatMap_congr fun p hp => ?_
  simp only [portWord,macroWord_rename inj]

/-- **An extension of the word program carries every node.** -/
theorem carriedFrom_extendWords (m : Macro) (wf : m.WellFormed) (more : WordProgram) (N : MacroVertex → Prop) :
    CarriedFrom m (m.extendWords more) N := by
  intro v' hv'
  refine Or.inl ⟨v',hv',rfl,portWords_congr v' fun p hp => macroWord_extendWords m wf more p.1 (wf.ports v' hv' p hp)⟩

/-- **A merge of ribbons with equal words carries every node outside the merged region.** -/
theorem carriedFrom_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ)
    (pairs : List (ℕ × ℕ)) (sub : R.Subperm m.2.2)
    (restOut : ∀ v ∈ eraseAll m.2.2 R, ∀ p ∈ v.2, p.1 ∉ I)
    (words : ∀ p ∈ pairs, macroWord m p.2 = macroWord m p.1)
    (fstKept : ∀ p ∈ pairs, p.1 ∉ I ∧ p.1 ∉ pairs.map Prod.snd)
    (ndP : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup) (N : MacroVertex → Prop) :
    CarriedFrom m (m.mergeRegion R I pairs) N := by
  intro v' hv'
  simp only [Macro.mergeRegion,List.mem_map] at hv'
  obtain ⟨v,hv,rfl⟩ := hv'
  refine Or.inl ⟨v,(eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv),rfl,?_⟩
  simp only [portWords,renameNode,List.flatMap_map]
  refine List.flatMap_congr fun p hp => ?_
  have ey : ∀ e, e ∉ I → macroWord (m.mergeRegion R I pairs) (mergeRename pairs e) = macroWord m e := by
    intro e he
    rcases mergeRename_mem pairs e with h | ⟨q,hq,h₂,h₁⟩
    · rw [h]
      by_cases hs : e ∈ pairs.map Prod.snd
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
        rw [mergeRename_snd pairs ndP q hq] at h
        exact absurd (h ▸ List.mem_map_of_mem hq) (fstKept q hq).2
      · exact Macro.macroWord_mergeRegion m R I pairs e he hs
    · rw [h₁,Macro.macroWord_mergeRegion m R I pairs q.1 (fstKept q hq).1 (fstKept q hq).2,← h₂,words q hq]
  simp only [portWord,ey p.1 (restOut v hv p hp)]

end SymPlGH.Record.Direct
