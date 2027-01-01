module

public import PlanarHom.HomogeneousSourceOrientationComponents

/-!
# Read the original paid domains after component extraction

A component can renumber old vertices in a different order. Its
ordinary unary occurrences stay in place, and each retained
intrinsic domain is reissued at its own new vertex number.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.GraphComponentCode PlanarHom.HomogeneousSourceOrientation
open PlanarHom.PrescribedDomains
open scoped Classical

set_option backward.isDefEq.respectTransparency false

def qrimOrdinary (u : ℕ) (g : MixedCode) : List (ℕ × ℕ) :=
  g.unaries.filter (fun j => decide (j.2 < u))

def qrimReserved (u : ℕ) (g : MixedCode) : MixedCode :=
  ⟨g.vertices,g.edges,
    (g.unaries.filter (fun j => decide (u ≤ j.2))).map (fun j => (j.1,j.2-u))⟩

/-- Reorder only the reserved marks of a numbered component. -/
def qrimCanonicalComponent (u : ℕ) (g : MixedCode) : MixedCode :=
  ⟨g.vertices,g.edges, qrimOrdinary u g ++
    (canonicalDomains (qrimReserved u g)).unaries.map (fun j => (j.1,u+j.2))⟩

theorem qrimExtract_typed {b u : ℕ} {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}
    (g : MixedCode) (valid : g.Valid b u) (δ : Fin g.vertices → Fin 2) (typed : Typed B T g valid δ)
    (xs : List ℕ) (bound : ∀ v ∈ xs, v < g.vertices) :
    Typed B T (extract g xs) (extract_valid g valid xs) (fun v => δ (localVertex g xs bound v)) := by
  constructor
  · intro e seen
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp seen
    obtain ⟨ha, kept⟩ := List.mem_filter.mp ha
    have ends : a.1 ∈ xs ∧ a.2.1 ∈ xs := of_decide_eq_true kept
    have fits := valid.1 a ha
    change B ⟨a.2.2,fits.2.2⟩
      (δ (localVertex g xs bound ⟨xs.idxOf a.1,List.idxOf_lt_length_iff.mpr ends.1⟩))
      (δ (localVertex g xs bound ⟨xs.idxOf a.2.1,List.idxOf_lt_length_iff.mpr ends.2⟩))
    rw [localVertex_index g xs bound ⟨a.1,fits.1⟩ ends.1,
      localVertex_index g xs bound ⟨a.2.1,fits.2.1⟩ ends.2]
    exact typed.1 a ha
  · intro j seen
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp seen
    obtain ⟨ha, kept⟩ := List.mem_filter.mp ha
    have loc : a.1 ∈ xs := of_decide_eq_true kept
    have fits := valid.2 a ha
    change T ⟨a.2,fits.2⟩
      (δ (localVertex g xs bound ⟨xs.idxOf a.1,List.idxOf_lt_length_iff.mpr loc⟩))
    rw [localVertex_index g xs bound ⟨a.1,fits.1⟩ loc]
    exact typed.2 a ha

theorem qrimCanonicalComponent_atExtract {b u : ℕ}
    (g : MixedCode) (valid : g.Valid b u) (δ : Fin g.vertices → Fin 2)
    (xs : List ℕ) (unique : xs.Nodup) (bound : ∀ v ∈ xs, v < g.vertices) :
    let original := extract (withDomains (unaryTypes := u) g δ) xs
    let c := qrimCanonicalComponent u original
    let tag := fun v : Fin xs.length => δ (localVertex g xs bound v)
    c = withDomains (unaryTypes := u) (extract g xs) tag ∧ c.unaries.Perm original.unaries := by
  intro original c tag
  let bare : MixedCode := ⟨g.vertices,g.edges,[]⟩
  let port (j : ℕ × ℕ) := decide (j.1 ∈ xs)
  let move (j : ℕ × ℕ) := (xs.idxOf j.1,j.2)
  let shift (j : ℕ × ℕ) := (j.1,j.2-u)
  let offset (j : ℕ × ℕ) := (j.1,u+j.2)
  let old := extract g xs
  let saved (us : List (ℕ × ℕ)) := (us.filter port).map move
  let reserved := saved (domainOccurrences (unaryTypes := u) g δ)
  let reservedZero := extract (withDomains (unaryTypes := 0) bare δ) xs
  have taken : original.unaries = old.unaries ++ reserved := by
    simp [original,old,reserved,saved,withDomains,extract,List.filter_append,List.map_append,port,move]
  have ordinarySmall (j : ℕ × ℕ) (seen : j ∈ old.unaries) : j.2 < u :=
    (extract_valid g valid xs).2 j seen |>.2
  have reservedLarge (j : ℕ × ℕ) (seen : j ∈ reserved) : u ≤ j.2 := by
    obtain ⟨original,parked,rfl⟩ := List.mem_map.mp seen
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp parked).1
    exact Nat.le_add_right _ _
  have ordinaryRead : qrimOrdinary u original = old.unaries := by
    unfold qrimOrdinary
    rw [taken,List.filter_append]
    have kept : (old.unaries.filter fun j => decide (j.2 < u)) = old.unaries :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true (ordinarySmall j hj))
    have dropped : (reserved.filter fun j => decide (j.2 < u)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact (Nat.not_lt.mpr (reservedLarge j (List.mem_filter.mp hj).1))
        (of_decide_eq_true (List.mem_filter.mp hj).2)
    rw [kept,dropped,List.append_nil]
  have shiftRead : (qrimReserved u original).unaries = reserved.map shift := by
    unfold qrimReserved
    change ((original.unaries.filter fun j => decide (u ≤ j.2)).map shift) = _
    rw [taken,List.filter_append]
    have dropped : (old.unaries.filter fun j => decide (u ≤ j.2)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact (Nat.not_le.mpr (ordinarySmall j (List.mem_filter.mp hj).1))
        (of_decide_eq_true (List.mem_filter.mp hj).2)
    have kept : (reserved.filter fun j => decide (u ≤ j.2)) = reserved :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true (reservedLarge j hj))
    rw [dropped,kept,List.nil_append]
  have sameReserved : reserved.map shift = reservedZero.unaries := by
    have unshifted : domainOccurrences (unaryTypes := u) g δ =
        (domainOccurrences (unaryTypes := 0) bare δ).map offset := by
      simp only [domainOccurrences,List.map_ofFn,Nat.zero_add,offset]
      rfl
    change ((saved (domainOccurrences (unaryTypes := u) g δ)).map shift) =
      saved (domainOccurrences (unaryTypes := 0) bare δ)
    rw [unshifted]
    simp only [saved,List.filter_map,List.map_map]
    have samePort : port ∘ offset = port := rfl
    rw [samePort]
    apply List.map_congr_left
    intro j _
    simp [shift,move,offset]
  have reserveEq : qrimReserved u original = reservedZero :=
    congrArg (MixedCode.mk original.vertices original.edges) (shiftRead.trans sameReserved)
  have zeros : Tags (withDomains (unaryTypes := 0) bare δ) δ := by
    exact List.Perm.refl _
  have correct : Tags reservedZero tag :=
    extract_tags (withDomains (unaryTypes := 0) bare δ) δ zeros xs unique bound
  have typedTags : (canonicalDomains reservedZero).unaries = domainOccurrences (unaryTypes := 0) reservedZero tag :=
    canonicalDomains_unaries reservedZero tag correct
  have canonical :
      c.unaries = old.unaries ++ domainOccurrences (unaryTypes := u) old tag := by
    change qrimOrdinary u original ++ ((canonicalDomains (qrimReserved u original)).unaries.map offset) = _
    rw [ordinaryRead,reserveEq,typedTags]
    simp only [domainOccurrences,List.map_ofFn,Nat.zero_add,offset]
    rfl
  refine ⟨?_,?_⟩
  · exact congrArg (MixedCode.mk old.vertices old.edges) canonical
  · rw [taken]
    have rebuilt : c.unaries = old.unaries ++ ((canonicalDomains reservedZero).unaries.map offset) := by
      change qrimOrdinary u original ++ ((canonicalDomains (qrimReserved u original)).unaries.map offset) = _
      rw [ordinaryRead,reserveEq]
    rw [rebuilt,typedTags]
    apply List.Perm.append_left
    have fromOriginal : (reservedZero.unaries.map offset) = reserved := by
      rw [← sameReserved,List.map_map]
      conv_rhs => rw [← List.map_id reserved]
      apply List.map_congr_left
      intro j seen
      exact Prod.ext rfl (Nat.add_sub_of_le (reservedLarge j seen))
    rw [← fromOriginal]
    exact correct.symm.map offset

end SymPlGH.TwoSorted
