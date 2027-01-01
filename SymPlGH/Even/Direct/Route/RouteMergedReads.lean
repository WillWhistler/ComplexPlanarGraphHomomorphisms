module

public import SymPlGH.Even.Direct.Route.RouteMergedRailLifts

/-!
# The letters read by a stretch piece of a rail key

Lemmas 14.36 and 14.37 (the rails are put back into the values of the keys).
A stretch piece of a key with a rail reads, block by block, a letter of the node of the piece under the unit, or,
at a block off the rails of a part with a reference, a letter of the node of that reference under its member, the
reference being a part of the compact value of the key (`mem_pieceReads`); a value reads, under its member, the
decorated letters of the node of every reference among its parts (`mem_expandM_of_ref_mem_partsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Parts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A value reads the decorated letters of each of its parts.** -/
theorem mem_expandM_of_mem_partsOf {G : Type} (P : DecoProgram) :
    ∀ (τ σ : DecoSel R₀ G), σ ∈ partsOf τ → ∀ x ∈ expandM P σ, x ∈ expandM P τ
  | .lit _, σ, h, x, hx => by
      rw [show σ = _ from List.mem_singleton.mp h] at hx
      exact hx
  | .ref _ _ _, σ, h, x, hx => by
      rw [show σ = _ from List.mem_singleton.mp h] at hx
      exact hx
  | .dupRef _ _ _ _, σ, h, x, hx => by
      rw [show σ = _ from List.mem_singleton.mp h] at hx
      exact hx
  | .cat a c, σ, h, x, hx => by
      simp only [partsOf, List.mem_append] at h
      simp only [expandM, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_expandM_of_mem_partsOf P a σ h x hx)
      · exact Or.inr (mem_expandM_of_mem_partsOf P c σ h x hx)

/-- **A value reads, under its member, every decorated letter of the node of a reference among its parts.** -/
theorem mem_expandM_of_ref_mem_partsOf {G : Type} (P : DecoProgram) (τ : DecoSel R₀ G) {j : ℕ} {m : G} {b : Bool}
    (h : DecoSel.ref j m b ∈ partsOf τ) {u : DecoLetter} (hu : u ∈ decoWordAt P j b) : (u, m) ∈ expandM P τ :=
  mem_expandM_of_mem_partsOf P τ _ h (u, m) (List.mem_map.mpr ⟨u, hu, rfl⟩)

end Parts

section Reads

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **A letter read by a stretch piece of a rail key** is a letter of the node of the piece under the unit, or a
letter of the node of a reference among the parts of the compact value under the member of the reference. -/
theorem mem_pieceReads (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) {w : ℕ} {b : Bool} {s e : ℕ} {p : Option ℕ}
    {v : (Letter × (ℕ × ℕ)) × G} (h : v ∈ pieceReads P dv rail τ (.inr (w, b, s, e, p))) :
    (∃ u ∈ decoWordAt P w b, letterValue dv (u, 1) = v) ∨
      ∃ j m b', DecoSel.ref j m b' ∈ partsOf τ ∧ ∃ u ∈ decoWordAt P j b', letterValue dv (u, dv m) = v := by
  simp only [pieceReads] at h
  obtain ⟨⟨f, x, n, k⟩, -, hv⟩ := List.mem_flatMap.mp h
  have hnode : v ∈ ((((decoWordAt P w b).map fun u => (u, (1 : G))).map (letterValue dv)).drop x).take n →
      ∃ u ∈ decoWordAt P w b, letterValue dv (u, 1) = v := fun hm => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact ⟨u, hu, rfl⟩
  cases f with
  | true => exact Or.inl (hnode hv)
  | false =>
      simp only [blockReads] at hv
      cases hr : p.bind (leafRef τ) with
      | none =>
          rw [hr] at hv
          exact Or.inl (hnode hv)
      | some r =>
          obtain ⟨j, m, b'⟩ := r
          rw [hr] at hv
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.mp hr
          unfold leafRef at hi
          split at hi
          · rename_i j' m' b'' hp
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            exact Or.inr ⟨j', m', b'', List.mem_of_getElem? hp, u, hu, rfl⟩
          · exact absurd hi (by simp)

end Reads

end SymPlGH.Record.Direct
