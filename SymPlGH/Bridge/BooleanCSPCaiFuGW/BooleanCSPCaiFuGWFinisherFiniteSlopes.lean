module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherProjectiveColors

/-!
# Finite slopes for the diagonal interpolation

The zero and vertical colours are excluded from the selected
finisher image. One additional polynomial batch of starter powers
supplies enough finite slopes for the degree-`n` interpolation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K]

private theorem guoWilliamsProjectiveColor2_eq_finite_iff (vector : Fin 2 → K) (slope : K) :
    guoWilliamsProjectiveColor2 vector = some (some slope) ↔
      vector 0 ≠ 0 ∧ vector 1 / vector 0 = slope := by
  by_cases first : vector 0 = 0
  · by_cases second : vector 1 = 0 <;> simp [guoWilliamsProjectiveColor2, first, second]
  · simp [guoWilliamsProjectiveColor2, first]

/-- Choose one finisher and a full interpolation set of `n+1`
distinct finite slopes from a batch of separated starter vectors. -/
theorem guoWilliamsFinisher_exists_distinct_finite_slopes (n : ℕ)
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) K)
    (starter : Fin ((n + 2) ^ 3 + 1) → Fin 3 → K)
    (normals : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (separated : ∀ i j, i ≠ j → starter i ⨯₃ starter j ≠ 0) :
    ∃ chosen : Fin 3, ∃ sample : Fin (n + 1) → Fin ((n + 2) ^ 3 + 1),
      (∀ i, (finisher chosen *ᵥ starter (sample i)) 0 ≠ 0) ∧
        Function.Injective (fun i => (finisher chosen *ᵥ starter (sample i)) 1 /
          (finisher chosen *ᵥ starter (sample i)) 0) := by
  let : DecidableEq (Option (Option K)) := Classical.decEq _
  let color (label : Fin 3) (i : Fin ((n + 2) ^ 3 + 1)) :=
    guoWilliamsFinisherColor finisher (starter i) label
  have large : ∃ label : Fin 3, n + 3 ≤ (Finset.univ.image (color label)).card := by
    rcases guoWilliamsFinisher_largeProjectiveImage (n + 1) finisher starter normals separated
      with left | middle | right
    · exact ⟨0, left⟩
    · exact ⟨1, middle⟩
    · exact ⟨2, right⟩
  obtain ⟨label, large⟩ := large
  let outputs := Finset.univ.image (color label)
  let bad : Finset (Option (Option K)) := {none, some none}
  let valid := outputs \ bad
  have atLeast : n + 1 ≤ valid.card := by
    have partition := Finset.card_sdiff_add_card_inter outputs bad
    have atMost : (outputs ∩ bad).card ≤ 2 := by
      apply (Finset.card_le_card (Finset.inter_subset_right : outputs ∩ bad ⊆ bad)).trans
      simp [bad]
    change n + 3 ≤ outputs.card at large
    change valid.card + (outputs ∩ bad).card = outputs.card at partition
    omega
  obtain ⟨chosen, subset, size⟩ := Finset.exists_subset_card_eq atLeast
  let order : Fin (n + 1) ≃ ↥chosen :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)).symm
  have source (c : ↥chosen) : ∃ i, color label i = c.val := by
    have occurs : c.val ∈ outputs := (Finset.mem_sdiff.mp (subset c.property)).1
    obtain ⟨i, _, same⟩ := Finset.mem_image.mp occurs
    exact ⟨i, same⟩
  let sample (i : Fin (n + 1)) : Fin ((n + 2) ^ 3 + 1) := (source (order i)).choose
  have colorAt (i : Fin (n + 1)) : color label (sample i) = (order i).val :=
    (source (order i)).choose_spec
  have finite (i : Fin (n + 1)) : ∃ slope, color label (sample i) = some (some slope) := by
    have outside : (order i).val ∉ bad := (Finset.mem_sdiff.mp (subset (order i).property)).2
    rw [colorAt]
    rcases same : (order i).val with _ | (_ | slope)
    · exact False.elim (outside (same ▸ by simp [bad]))
    · exact False.elim (outside (same ▸ by simp [bad]))
    · exact ⟨slope, rfl⟩
  have nonzero (i : Fin (n + 1)) : (finisher label *ᵥ starter (sample i)) 0 ≠ 0 :=
    ((guoWilliamsProjectiveColor2_eq_finite_iff _ _).mp (finite i).choose_spec).1
  refine ⟨label, sample, nonzero, ?_⟩
  intro i j equal
  apply order.injective
  apply Subtype.ext
  rw [← colorAt i, ← colorAt j]
  change guoWilliamsProjectiveColor2 (finisher label *ᵥ starter (sample i)) =
    guoWilliamsProjectiveColor2 (finisher label *ᵥ starter (sample j))
  simp only [guoWilliamsProjectiveColor2, ite_eq_right (nonzero i), ite_eq_right (nonzero j), equal]

end

end SymPlGH.Bridge
