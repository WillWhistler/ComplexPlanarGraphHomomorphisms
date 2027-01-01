module

public import SymPlGH.Paper.Section13SortsPrinted

/-!
# Lemma 13.31 (several sorts of labels), for the complex tables

Lemma 13.31 at the generality of the print: the tables of Section 12 are complex functions of the
labels, and the tables of the sorted diagrams of a family of label wires (Lemma 13.29), on the
disjoint union `L` of the sets of their numbers, are closed under the four operations of a closed
family: the constant table `1`, entrywise products, reindexing along any map of positions, and
summing the last position out. With finitely many lines at the boundaries of at most `m` label legs
the tables with `m` positions lie on finitely many complex lines (finite type at `|L|²`); with
finitely many lines at all boundaries the sorted diagrams form a scheme of label tables whose
tables are theirs.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SortsPrinted

open SymPlGH.Evaluation.Frames SymPlGH.Problem.CaiChen SymPlGH.Paper.LabelTables
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
  SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.SortedFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (D : FamilyDiagrams F)
  (W : Wedderburn (famAlg R)) (b : W.B)

local notation "nL" => Fintype.card (SortedLabels.LabelSet (F.slotCount sort))
local notation "Tab[" m "]" => Set.range
  (SortedLabels.SortedLegDiagrams.SortedDiagram.tableFin (S := sortedLegDiagrams R full D W b) (k := m))

/-- **Lemma 13.31 (several sorts of labels)**, for the complex tables of the sorted diagrams of a
family of label wires, on the disjoint union `L` of the sets of their numbers:
(a) the sets `Tab m` of the tables of the sorted diagrams with `m` positions form a closed family:
they contain the constant table `1` and are closed under entrywise products, reindexing along every
map of positions and summing the last position over `L`;
(b) for every `m`, if the diagrams at each boundary of the list wire and at most `m` label legs lie on
finitely many lines, `Tab m` lies on finitely many lines; for `m = |L|²` the family has finite type;
(c) if the diagrams at all these boundaries lie on finitely many lines, the sorted diagrams form a
scheme of label tables on `L` whose table at every diagram is its table, so that the tables of the
scheme with `m` positions are `Tab m`. -/
theorem lemma_13_31_complex :
    ((∀ m, (fun _ => (1 : ℂ)) ∈ Tab[m]) ∧
      (∀ m (f g : (Fin m → Fin nL) → ℂ), f ∈ Tab[m] → g ∈ Tab[m] → (fun a => f a * g a) ∈ Tab[m]) ∧
      (∀ m m' (f : (Fin m → Fin nL) → ℂ), f ∈ Tab[m] → ∀ index : Fin m → Fin m',
        (fun a => f (a ∘ index)) ∈ Tab[m']) ∧
      (∀ m (f : (Fin (m + 1) → Fin nL) → ℂ), f ∈ Tab[m + 1] →
        (fun a => ∑ c : Fin nL, f (Fin.snoc a c)) ∈ Tab[m])) ∧
    (∀ m : ℕ, (∀ m' ≤ m, ∀ w : Fin m' → σ, (projectiveRay ℂ '' D.real (sortWord w)).Finite) →
      (projectiveRay ℂ '' Tab[m]).Finite) ∧
    ((∀ m' ≤ nL * nL, ∀ w : Fin m' → σ, (projectiveRay ℂ '' D.real (sortWord w)).Finite) →
      (projectiveRay ℂ '' Tab[nL * nL]).Finite) ∧
    (∀ hfin : ∀ (m : ℕ) (w : Fin m → σ), (projectiveRay ℂ '' D.real (sortWord w)).Finite,
      (∀ m (d : (sortedLegDiagrams R full D W b).SortedDiagram m),
        (familyScheme R full D W b hfin).tableC m d = d.tableFin) ∧
      ∀ m, Set.range ((familyScheme R full D W b hfin).tableC m) = Tab[m]) := by
  set S := sortedLegDiagrams R full D W b
  have hb : ∀ m : ℕ, (∀ m' ≤ m, ∀ w : Fin m' → σ, (projectiveRay ℂ '' D.real (sortWord w)).Finite) →
      (projectiveRay ℂ '' Tab[m]).Finite := fun m hfin =>
    S.tableFin_rays_finite m fun m' hm' w => by rw [range_value]; exact hfin m' hm' w
  have hc : ∀ hfin : ∀ (m : ℕ) (w : Fin m → σ), (projectiveRay ℂ '' D.real (sortWord w)).Finite,
      ∀ m (d : S.SortedDiagram m), (familyScheme R full D W b hfin).tableC m d = d.tableFin :=
    fun _ m d => S.schemeRead_value m d
  refine ⟨⟨fun m => ?_, fun m f g hf hg => ?_, fun m m' f hf index => ?_, fun m f hf => ?_⟩, hb,
    hb _, fun hfin => ⟨hc hfin, fun m => ?_⟩⟩
  · obtain ⟨E, hE⟩ := SortedLabels.SortedLegDiagrams.SortedDiagram.exists_one (S := S) m
    exact ⟨E, funext fun a => hE _⟩
  · obtain ⟨E, rfl⟩ := hf
    obtain ⟨E', rfl⟩ := hg
    obtain ⟨G, hG⟩ := SortedLabels.SortedLegDiagrams.SortedDiagram.exists_mul E E'
    exact ⟨G, funext fun a => hG _⟩
  · obtain ⟨E, rfl⟩ := hf
    obtain ⟨G, hG⟩ := SortedLabels.SortedLegDiagrams.SortedDiagram.exists_reindex E index
    exact ⟨G, funext fun a => hG _⟩
  · obtain ⟨E, rfl⟩ := hf
    obtain ⟨G, hG⟩ := SortedLabels.SortedLegDiagrams.SortedDiagram.exists_sum E
    refine ⟨G, funext fun a => ?_⟩
    show G.table _ = _
    rw [hG]
    exact (Fintype.sum_equiv (SortedLabels.labelEquiv _).symm _ _ (fun c => by
      show E.table _ = _
      rw [Fin.comp_snoc])).symm
  · ext t
    constructor
    · rintro ⟨d, rfl⟩; exact ⟨d, (hc hfin m d).symm⟩
    · rintro ⟨d, rfl⟩; exact ⟨d, hc hfin m d⟩

end SymPlGH.Paper.SortsPrinted
