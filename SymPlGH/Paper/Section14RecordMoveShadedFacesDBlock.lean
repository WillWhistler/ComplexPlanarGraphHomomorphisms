module

public import SymPlGH.Paper.Section14RecordNormRecStubs

/-!
# The entries of a deletion block (proof of Lemma 14.23, `Trees`)

Every entry of a deletion block is a side of a crossing that a step of the normal form removes (`DBlock.items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **Every entry of a deletion block is a side of a removed crossing.** -/
theorem DBlock.items {steps : List NormStep} {B : List (RItem ⊕ ℕ)} (h : DBlock steps B) :
    ∀ y ∈ B, ∃ it, y = .inl it ∧ it.side.isSome ∧ ∃ p inv, NormStep.stub it.key p inv ∈ steps := by
  obtain ⟨t₀, rfl, hl, -, hk⟩ := h
  intro y hy
  obtain ⟨it, rfl, hs, hκ⟩ := RTree.citems_leafless t₀ hl y hy
  exact ⟨it, rfl, hs, hk it.key hκ⟩

/-- **The entries that a deletion removes are sides of removed crossings.** -/
theorem Del.removed {steps : List NormStep} : ∀ {L L₀ : List (RItem ⊕ ℕ)}, Del steps L L₀ →
    ∀ y ∈ L, y ∉ L₀ → ∃ it, y = .inl it ∧ it.side.isSome ∧ ∃ p inv, NormStep.stub it.key p inv ∈ steps
  | _, _, .nil, _, hy, _ => absurd hy List.not_mem_nil
  | _, _, .keep z h, y, hy, hn => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd List.mem_cons_self hn
    · exact Del.removed h y hy fun hm => hn (List.mem_cons_of_mem _ hm)
  | _, _, .drop B hB h, y, hy, hn => by
    rcases List.mem_append.mp hy with hy | hy
    · exact DBlock.items hB y hy
    · exact Del.removed h y hy hn

end SymPlGH.Paper.Section14Record
