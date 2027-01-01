module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossingSites

/-!
# Uniform abscissa spacing for trimming the chord passages

Distinct real abscissas of the finite endpoints and crossing sites
have a positive minimum separation. Two local half-widths bounded
by one third of this separation leave a positive intervening span.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein.ParabolicBoundary

noncomputable section
open scoped Classical

variable {n : ℕ} (boundary : ParabolicBoundary n)

def abscissas : Finset ℝ :=
  (Finset.univ.image boundary.position) ∪ (Finset.univ.image boundary.crossingAbscissa)

@[simp] theorem position_mem_abscissas (point : Fin n) : boundary.position point ∈ boundary.abscissas :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ point))

@[simp] theorem crossingAbscissa_mem_abscissas (site : BoundaryCrossing n) :
    boundary.crossingAbscissa site ∈ boundary.abscissas :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ site))

/-- All distinct coordinates from the endpoints and crossing sites
leave room for two independently chosen local half-widths. -/
theorem exists_passageSpacing : ∃ width : ℝ, 0 < width ∧
    ∀ first ∈ boundary.abscissas, ∀ second ∈ boundary.abscissas,
      first < second → first + 2 * width < second := by
  let pairs := (boundary.abscissas ×ˢ boundary.abscissas).filter (fun pair => pair.1 < pair.2)
  let positiveGaps := pairs.image (fun pair => pair.2 - pair.1)
  let gaps := insert (1 : ℝ) positiveGaps
  have nonempty : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let least := gaps.min' nonempty
  have positive : 0 < least := by
    have member := Finset.min'_mem gaps nonempty
    rcases Finset.mem_insert.mp member with one | other
    · simpa only [← one] using (zero_lt_one : (0 : ℝ) < 1)
    · obtain ⟨pair, ordered, equal⟩ := Finset.mem_image.mp other
      change 0 < gaps.min' nonempty
      rw [← equal]
      exact sub_pos.mpr (Finset.mem_filter.mp ordered).2
  refine ⟨least / 3, by linarith, ?_⟩
  intro first firstMem second secondMem ordered
  have member : second - first ∈ gaps := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(first, second),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨firstMem, secondMem⟩, ordered⟩, rfl⟩)
  have lower : least ≤ second - first := Finset.min'_le _ _ member
  linarith

/-- Every open intersection of distinct chords is one of the indexed
crossing sites, with either orientation allowed in the input. -/
theorem exists_crossingSite_of_meet {first second : BoundaryChord n} {x : ℝ}
    (different : first ≠ second) (meet : (boundary.chord first).Meets (boundary.chord second) x) :
    ∃ site : BoundaryCrossing n,
      ((site.val.1 = first ∧ site.val.2 = second) ∨ (site.val.1 = second ∧ site.val.2 = first)) ∧
        boundary.crossingAbscissa site = x := by
  have chordNe : boundary.chord first ≠ boundary.chord second := by
    intro same
    apply different
    apply Subtype.ext
    exact Prod.ext (boundary.position.injective (congrArg ParabolicChord.left same))
      (boundary.position.injective (congrArg ParabolicChord.right same))
  have samePosition (site : BoundaryCrossing n)
      (atX : (boundary.chord site.val.1).Meets (boundary.chord site.val.2) x) :
      boundary.crossingAbscissa site = x := by
    have alternating : (boundary.chord site.val.1).Alternates (boundary.chord site.val.2) :=
      Or.inl ⟨boundary.position.strictMono site.property.1, boundary.position.strictMono site.property.2.1,
        boundary.position.strictMono site.property.2.2⟩
    obtain ⟨_, _, unique⟩ := ParabolicChord.existsUnique_meets_of_alternating alternating
    exact (unique _ (boundary.crossingAbscissa_meets site)).trans (unique x atX).symm
  rcases ParabolicChord.alternating_of_meets chordNe meet with ⟨left, middle, right⟩ | ⟨left, middle, right⟩
  · let site : BoundaryCrossing n := ⟨(first, second),
      ⟨boundary.position.lt_iff_lt.mp left, boundary.position.lt_iff_lt.mp middle,
        boundary.position.lt_iff_lt.mp right⟩⟩
    exact ⟨site, Or.inl ⟨rfl, rfl⟩, samePosition site meet⟩
  · let site : BoundaryCrossing n := ⟨(second, first),
      ⟨boundary.position.lt_iff_lt.mp left, boundary.position.lt_iff_lt.mp middle,
        boundary.position.lt_iff_lt.mp right⟩⟩
    exact ⟨site, Or.inr ⟨rfl, rfl⟩, samePosition site meet.symm⟩

end

end SymPlGH.Bridge.CaiGorenstein.ParabolicBoundary
