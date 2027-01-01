module

public import SymPlGH.Paper.Section14PlusDiscNodeChildExact
public import SymPlGH.Paper.Section14PlusDiscNodeChildBend
public import SymPlGH.Paper.Section14PlusDiscFamilyInnerE

/-!
# The history of a construction with a local tensor and one disc (Section 14.10, Lemma 14.47)

The disc of a detached tree is a construction (C1) with its last local tensor in its port and the disc of the tree.
After cups placed later in its front it is, inside cups placed at the ends of its front (`EndWrap`), the same local
tensor followed by the disc of the tree with a history of its own, the places of the front moved by the two maps one
after the other; the entries of the disc of the tree go along under `[compR, tens_l]`, those of the local tensor stay
under `[compL]` (`DiscInsE.localOne`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

/-- **The history of a construction with a local tensor and one disc.** -/
theorem DiscInsE.localOne {q : List W} {l : Term W A} {dt : Disc W A} {E : 𝓔} {F : Disc W A} {E' : 𝓔}
    {σ : ℕ → ℕ} (hins : DiscInsE K isDisc splitAt cutAt (.local q (some l) (.disc dt .nil)) E F E' σ)
    (Ed : 𝓔) (hub : ∀ e ∈ Ed, UnderE [Step.compR, Step.tens_l] e E)
    (El : 𝓔) (hul : ∀ e ∈ El, UnderE [Step.compL] e E) :
    ∃ (Fdt : Disc W A) (Ed' : 𝓔) (Wp : List Step) (s τ : ℕ → ℕ),
      EndWrap K (.local q (some l) (.disc Fdt .nil)) F Wp s ∧
      DiscInsE K isDisc splitAt cutAt dt Ed Fdt Ed' τ ∧
      (∀ j < (dt.front K).length, σ j = s (τ j)) ∧
      (∀ e ∈ Ed', UnderE (Wp ++ [Step.compR, Step.tens_l]) e E') ∧
      (∀ e ∈ El, UnderE (Wp ++ [Step.compL]) e E') := by
  obtain ⟨G, EG, Wp, s, τ, hwr, hinner, hστ, hunder⟩ := DiscInsE.inner hins
  have hub' : ∀ e ∈ prefG [Step.tens_l] Ed, UnderE [Step.compR] e E := by
    intro e he
    simp only [prefG, List.mem_map] at he
    obtain ⟨e1, he1, rfl⟩ := he
    obtain ⟨e0, he0, k1, k2, k3⟩ := hub e1 he1
    exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩
  obtain ⟨B, Eb, rfl, hB, hEb, hEl⟩ := DiscInnerE.localS hub' hul hinner
  obtain ⟨Fdt, Ed', rfl, hdt, rfl⟩ := BodyInsE.single (K := K) rfl rfl hB
  refine ⟨Fdt, Ed', Wp, s, τ, hwr, hdt, ?_, ?_, ?_⟩
  · intro j hj
    exact hστ j (by simpa [Disc.front, Body.front] using hj)
  · intro e he
    have h1 : UnderE [Step.compR, Step.tens_l] e EG := by
      obtain ⟨e0, he0, k1, k2, k3⟩ := hEb (([Step.tens_l] ++ e.1, e.2)) (by
        simp only [prefG, List.mem_map]; exact ⟨e, he, rfl⟩)
      exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩
    exact UnderE.trans h1 hunder
  · intro e he
    exact UnderE.trans (hEl e he) hunder

end SymPlGH.Paper.Section14Composite
