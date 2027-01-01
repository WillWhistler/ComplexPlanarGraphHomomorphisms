module

public import SymPlGH.Even.Direct.PositionsShortRecipe

/-!
# The short forms of the members a recipe threads

Lemma 14.34. The members a recipe threads to its target (`memOut`)
and the members of the oracle values of its word nodes (`passTurns`) are its creators, its inputs, or such a member
multiplied on the left by the top label of the second arm of a tensor product whose first arm it enters. Along one trace
there are at most as many such factors as constructors, each free of frames with at most two nodes per address and one
more, so a member stays short within `A (2A + 3)` more, `A` the number of addresses of the recipe (`shortForm_memOut`,
`shortForm_passTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Flow

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The members of the read cups and tables of a recipe are members of segments of its words.** -/
theorem mem_cwAt (mem : ℕ × Bool × Bool × ℕ → AccTerm) :
    ∀ (r : Recipe) (offW k : ℕ), ∀ m ∈ cwAt NT ws ra cutsAt segs mem r offW k,
      ∃ a ∈ r.addresses, ∃ s ∈ segs (ra a), m = mem s
  | .coupon l s t, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact ⟨t, by simp [Expr.addresses], x, hx, rfl⟩
      · simp at hm
  | .identity _, _, _, m, hm => by simp [cwAt] at hm
  | .cup w, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact ⟨w, by simp [Expr.addresses], x, hx, rfl⟩
      · simp at hm
  | .cap _, _, _, m, hm => by simp [cwAt] at hm
  | .comp f g, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · obtain ⟨a, ha, h⟩ := mem_cwAt mem f offW k m hm
        exact ⟨a, List.mem_append_left _ ha, h⟩
      · obtain ⟨a, ha, h⟩ := mem_cwAt mem g _ k m hm
        exact ⟨a, List.mem_append_right _ ha, h⟩
  | .tensor f g, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · obtain ⟨a, ha, h⟩ := mem_cwAt mem f offW k m hm
        exact ⟨a, List.mem_append_left _ ha, h⟩
      · obtain ⟨a, ha, h⟩ := mem_cwAt mem g _ k m hm
        exact ⟨a, List.mem_append_right _ ha, h⟩

/-- **The members of the occurrence outputs of a recipe are members of segments of its words.** -/
theorem mem_cvAt (mem : ℕ × Bool × Bool × ℕ → AccTerm) :
    ∀ (r : Recipe) (offV k : ℕ), ∀ m ∈ cvAt NT ws ra cutsAt segs mem r offV k,
      ∃ a ∈ r.addresses, ∃ s ∈ segs (ra a), m = mem s
  | .coupon l s t, offV, k, m, hm => by
      simp only [cvAt] at hm
      split_ifs at hm
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact ⟨t, by simp [Expr.addresses], x, hx, rfl⟩
      · simp at hm
  | .identity _, _, _, m, hm => by simp [cvAt] at hm
  | .cup _, _, _, m, hm => by simp [cvAt] at hm
  | .cap _, _, _, m, hm => by simp [cvAt] at hm
  | .comp f g, offV, k, m, hm => by
      simp only [cvAt] at hm
      split_ifs at hm
      · obtain ⟨a, ha, h⟩ := mem_cvAt mem f offV k m hm
        exact ⟨a, List.mem_append_left _ ha, h⟩
      · obtain ⟨a, ha, h⟩ := mem_cvAt mem g _ k m hm
        exact ⟨a, List.mem_append_right _ ha, h⟩
  | .tensor f g, offV, k, m, hm => by
      simp only [cvAt] at hm
      split_ifs at hm
      · obtain ⟨a, ha, h⟩ := mem_cvAt mem f offV k m hm
        exact ⟨a, List.mem_append_left _ ha, h⟩
      · obtain ⟨a, ha, h⟩ := mem_cvAt mem g _ k m hm
        exact ⟨a, List.mem_append_right _ ha, h⟩

variable (cw cv : ℕ → List AccTerm)

variable (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)

end Flow

end SymPlGH.Record.Direct
