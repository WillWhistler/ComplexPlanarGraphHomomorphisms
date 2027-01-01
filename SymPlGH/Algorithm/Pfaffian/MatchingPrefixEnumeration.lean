module

public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationFiber

/-!
# Prescribing a prefix of an ordered matching

An injective list of selected edge labels can be made the first part of
an enumeration of any perfect selected set. This lets an alternating
cycle occupy the front pair slots while the remaining matching edges
are placed in the tail. No choice of endpoint orientations is forced by
this result.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

/-- Extend an injective prescribed prefix to an enumeration of an
entire finite selected edge set. -/
theorem selectedEdges_has_prefixEnumeration
    {m e k : ℕ}
    (selected : Finset (Fin e)) (hcard : selected.card = m)
    (hk : k ≤ m) (front : Fin k → Fin e)
    (hmem : ∀ i, front i ∈ selected)
    (hinj : Function.Injective front) :
    ∃ enumeration : Fin m ≃ {row : Fin e // row ∈ selected},
      ∀ i : Fin k,
        (enumeration (Fin.castLE hk i)).val = front i := by
  let base : Fin m ≃ {row : Fin e // row ∈ selected} :=
    (Fintype.equivFinOfCardEq
      (by simpa only [Fintype.card_coe] using hcard)).symm
  let target : Fin k → Fin m :=
    fun i => base.symm ⟨front i, hmem i⟩
  have htarget : Function.Injective target := by
    intro i j h
    apply hinj
    have hsub := base.symm.injective h
    exact congrArg Subtype.val hsub
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hk) target (Fin.castLE_injective hk) htarget
  refine ⟨π.trans base, ?_⟩
  intro i
  change (base (π (Fin.castLE hk i))).val = front i
  rw [hπ]
  exact congrArg Subtype.val (base.apply_symm_apply _)

/-- Choose the orientation bit that starts a labelled edge at the
given incident vertex. -/
def edgeOrientationFrom
    {K : Type} {m : ℕ} (edge : Edge K (2 * m))
    (start : Fin (2 * m)) : Fin 2 :=
  if start = edge.source then 0 else 1

/-- A fitting pair determines both endpoints from the chosen bit. -/
theorem orientedEndpoints_edgeOrientationFrom_fits
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (row : Fin e)
    (start stop : Fin (2 * m))
    (hfits : (edges row).Fits start stop) :
    orientedSource edges row (edgeOrientationFrom (edges row) start) = start ∧
      orientedTarget edges row (edgeOrientationFrom (edges row) start) = stop := by
  rcases hfits with ⟨hstart, hstop⟩ | ⟨hstart, hstop⟩
  · simp [edgeOrientationFrom, orientedSource, orientedTarget, hstart, hstop]
  · simp [edgeOrientationFrom, orientedSource, orientedTarget,
      hstart, hstop, (edges row).distinct.symm]

/-- Prescribe both the edge labels and the endpoint order of an
initial sequence of pairs in a full perfect-matching representation. -/
theorem perfectSelection_has_orientedRepresentation_prefix
    {K : Type} {m e k : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (hk : k ≤ m) (front : Fin k → Fin e)
    (hmem : ∀ i, front i ∈ selected)
    (hinj : Function.Injective front)
    (start stop : Fin k → Fin (2 * m))
    (hfits : ∀ i, (edges (front i)).Fits (start i) (stop i)) :
    ∃ representation : OrderedRepresentation edges selected,
      ∀ i : Fin k,
        representation.val.2 (Fin.castLE hk i) = front i ∧
          representation.val.1 (blockFirst (Fin.castLE hk i)) = start i ∧
          representation.val.1 (blockSecond (Fin.castLE hk i)) = stop i := by
  obtain ⟨enumeration, hprefix⟩ :=
    selectedEdges_has_prefixEnumeration selected
      (perfectSelection_card edges selected hperfect)
      hk front hmem hinj
  let flip : Fin m → Fin 2 := fun j =>
    if h : j.val < k then
      edgeOrientationFrom (edges (enumeration j).val) (start ⟨j.val, h⟩)
    else 0
  refine ⟨representationOf edges selected hperfect enumeration flip, ?_⟩
  intro i
  have hflip : flip (Fin.castLE hk i) =
      edgeOrientationFrom (edges (front i)) (start i) := by
    simp [flip, hprefix i]
  have hendpoints := orientedEndpoints_edgeOrientationFrom_fits
    edges (front i) (start i) (stop i) (hfits i)
  refine ⟨hprefix i, ?_, ?_⟩
  · change orderedPermutation edges selected hperfect enumeration flip
      (blockFirst (Fin.castLE hk i)) = start i
    rw [orderedPermutation_first, hflip, hprefix i]
    exact hendpoints.1
  · change orderedPermutation edges selected hperfect enumeration flip
      (blockSecond (Fin.castLE hk i)) = stop i
    rw [orderedPermutation_second, hflip, hprefix i]
    exact hendpoints.2

end
end SymPlGH.Algorithm.Pfaffian
