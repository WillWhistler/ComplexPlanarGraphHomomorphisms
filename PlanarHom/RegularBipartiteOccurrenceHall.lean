module

public import PlanarHom.OccurrenceMatchings
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hall counting for occurrence-labelled cubic bipartite graphs

The two endpoint maps retain parallel edge occurrences.  Each shore
vertex has exactly three incident occurrences.  Counting the edges
leaving a left subset and entering its right neighbourhood gives
Hall's condition without replacing the multigraph by a simple graph.
-/

@[expose] public section

namespace PlanarHom

open scoped Classical

variable {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]

noncomputable def cubicLeftFiber (left : E → L) (l : L) : Finset E :=
  Finset.univ.filter (fun e => left e = l)

noncomputable def cubicRightFiber (right : E → R) (r : R) : Finset E :=
  Finset.univ.filter (fun e => right e = r)

omit [Fintype L] in
private theorem cubicLeftFibers_pairwiseDisjoint (left : E → L)
    (S : Finset L) :
    (S : Set L).PairwiseDisjoint (cubicLeftFiber left) := by
  intro l _ l' _ hne
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hl : left e = l := (Finset.mem_filter.mp he).2
  have hl' : left e = l' := (Finset.mem_filter.mp he').2
  exact hne (hl.symm.trans hl')

omit [Fintype R] in
private theorem cubicRightFibers_pairwiseDisjoint (right : E → R)
    (T : Finset R) :
    (T : Set R).PairwiseDisjoint (cubicRightFiber right) := by
  intro r _ r' _ hne
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hr : right e = r := (Finset.mem_filter.mp he).2
  have hr' : right e = r' := (Finset.mem_filter.mp he').2
  exact hne (hr.symm.trans hr')

omit [Fintype L] in
private theorem cubicLeftFibers_card (left : E → L)
    (hdegree : ∀ l, (cubicLeftFiber left l).card = 3)
    (S : Finset L) :
    (S.biUnion (cubicLeftFiber left)).card = 3 * S.card := by
  rw [Finset.card_biUnion (cubicLeftFibers_pairwiseDisjoint left S)]
  simp [hdegree, mul_comm]

omit [Fintype R] in
private theorem cubicRightFibers_card (right : E → R)
    (hdegree : ∀ r, (cubicRightFiber right r).card = 3)
    (T : Finset R) :
    (T.biUnion (cubicRightFiber right)).card = 3 * T.card := by
  rw [Finset.card_biUnion (cubicRightFibers_pairwiseDisjoint right T)]
  simp [hdegree, mul_comm]

omit [Fintype L] in
/-- Cubic incidence on both shores implies the finite Hall
inequality, with parallel occurrences still counted separately. -/
theorem cubicBipartiteOccurrence_hall
    (left : E → L) (right : E → R)
    (hleft : ∀ l, (cubicLeftFiber left l).card = 3)
    (hright : ∀ r, (cubicRightFiber right r).card = 3)
    (S : Finset L) :
    S.card ≤
      (Finset.univ.filter (fun r : R =>
        ∃ e : E, left e ∈ S ∧ right e = r)).card := by
  classical
  let N : Finset R := Finset.univ.filter (fun r : R =>
    ∃ e : E, left e ∈ S ∧ right e = r)
  let LE : Finset E := S.biUnion (cubicLeftFiber left)
  let RE : Finset E := N.biUnion (cubicRightFiber right)
  have hsubset : LE ⊆ RE := by
    intro e he
    have he' : left e ∈ S := by
      rcases Finset.mem_biUnion.mp he with ⟨l, hl, hel⟩
      have hle : left e = l := (Finset.mem_filter.mp hel).2
      exact hle ▸ hl
    apply Finset.mem_biUnion.mpr
    refine ⟨right e, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e, he', rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcard := Finset.card_le_card hsubset
  rw [cubicLeftFibers_card left hleft S,
    cubicRightFibers_card right hright N] at hcard
  change S.card ≤ N.card
  omega

/-- A cubic bipartite occurrence list has equally many vertices on
its two shores, including the empty case. -/
theorem cubicBipartiteOccurrence_equalShoreCard
    (left : E → L) (right : E → R)
    (hleft : ∀ l, (cubicLeftFiber left l).card = 3)
    (hright : ∀ r, (cubicRightFiber right r).card = 3) :
    Fintype.card L = Fintype.card R := by
  classical
  have hleftCover :
      (Finset.univ : Finset L).biUnion (cubicLeftFiber left) =
        (Finset.univ : Finset E) := by
    ext e
    simp [cubicLeftFiber]
  have hrightCover :
      (Finset.univ : Finset R).biUnion (cubicRightFiber right) =
        (Finset.univ : Finset E) := by
    ext e
    simp [cubicRightFiber]
  have hl := cubicLeftFibers_card left hleft Finset.univ
  have hr := cubicRightFibers_card right hright Finset.univ
  rw [hleftCover] at hl
  rw [hrightCover] at hr
  simp only [Finset.card_univ] at hl hr
  omega

/-- Finite Hall supplies an injective left-to-right neighbour map.
The chosen edge occurrence is retained as a witness for each left
vertex. -/
theorem cubicBipartiteOccurrence_hallInjection
    (left : E → L) (right : E → R)
    (hleft : ∀ l, (cubicLeftFiber left l).card = 3)
    (hright : ∀ r, (cubicRightFiber right r).card = 3) :
    ∃ f : L → R, Function.Injective f ∧
      ∀ l, ∃ e : E, left e = l ∧ right e = f l := by
  classical
  let neighbours : L → Finset R := fun l =>
    Finset.univ.filter (fun r : R =>
      ∃ e : E, left e = l ∧ right e = r)
  have hHall : ∀ S : Finset L,
      S.card ≤ (S.biUnion neighbours).card := by
    intro S
    have h := cubicBipartiteOccurrence_hall
      left right hleft hright S
    have heq : S.biUnion neighbours =
        Finset.univ.filter (fun r : R =>
          ∃ e : E, left e ∈ S ∧ right e = r) := by
      ext r
      simp only [neighbours, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, hl, e, hle, hre⟩
        exact ⟨e, hle ▸ hl, hre⟩
      · rintro ⟨e, he, hre⟩
        exact ⟨left e, he, e, rfl, hre⟩
    simpa only [heq] using h
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      neighbours).mp hHall
  refine ⟨f, hfinj, ?_⟩
  intro l
  exact (Finset.mem_filter.mp (hf l)).2

/-- The Hall injection is a bijection at cubic degree. -/
theorem cubicBipartiteOccurrence_hallBijection
    (left : E → L) (right : E → R)
    (hleft : ∀ l, (cubicLeftFiber left l).card = 3)
    (hright : ∀ r, (cubicRightFiber right r).card = 3) :
    ∃ f : L ≃ R, ∀ l, ∃ e : E,
      left e = l ∧ right e = f l := by
  obtain ⟨f, hfinj, hf⟩ :=
    cubicBipartiteOccurrence_hallInjection left right hleft hright
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj,
        cubicBipartiteOccurrence_equalShoreCard
          left right hleft hright⟩
  exact ⟨Equiv.ofBijective f hbij, hf⟩

/-- The Hall bijection chooses one literal edge occurrence at each
vertex on both shores. This incidence form is independent of any
edge orientation or serialization. -/
theorem cubicBipartiteOccurrence_existsPerfectSelection
    (left : E → L) (right : E → R)
    (hleft : ∀ l, (cubicLeftFiber left l).card = 3)
    (hright : ∀ r, (cubicRightFiber right r).card = 3) :
    ∃ selected : Finset E,
      (∀ l : L, (selected.filter (fun e => left e = l)).card = 1) ∧
      (∀ r : R, (selected.filter (fun e => right e = r)).card = 1) := by
  classical
  obtain ⟨f, hf⟩ :=
    cubicBipartiteOccurrence_hallBijection left right hleft hright
  let chosen : L → E := fun l => Classical.choose (hf l)
  have hchosenLeft (l : L) : left (chosen l) = l :=
    (Classical.choose_spec (hf l)).1
  have hchosenRight (l : L) : right (chosen l) = f l :=
    (Classical.choose_spec (hf l)).2
  let selected : Finset E := Finset.univ.image chosen
  refine ⟨selected, ?_, ?_⟩
  · intro l
    have hfilter :
        selected.filter (fun e => left e = l) = {chosen l} := by
      ext e
      simp only [selected, Finset.mem_filter,
        Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨l', _, rfl⟩, hl'⟩
        have heq : l' = l := by
          simpa only [hchosenLeft] using hl'
        subst l'
        rfl
      · intro heq
        subst e
        exact ⟨⟨l, rfl⟩, hchosenLeft l⟩
    rw [hfilter]
    simp
  · intro r
    have hfilter :
        selected.filter (fun e => right e = r) =
          {chosen (f.symm r)} := by
      ext e
      simp only [selected, Finset.mem_filter,
        Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨l', _, rfl⟩, hr'⟩
        have heq : l' = f.symm r := by
          apply f.injective
          simpa only [hchosenRight, f.apply_symm_apply] using hr'
        subst l'
        rfl
      · intro heq
        subst e
        exact ⟨⟨f.symm r, rfl⟩, by
          rw [hchosenRight, f.apply_symm_apply]⟩
    rw [hfilter]
    simp

end PlanarHom
