module

public import SymPlGH.Core.PartitionDistinctExpansion

/-!
# The extra wire in the distinct-tuple summand

On the distinct-prefix summand the tests equating the extra wire
with different prefix positions are orthogonal. If the distinct
projector on the extended tuple vanishes, those tests exhaust the
summand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical

variable {I A : Type*} [Fintype I] [CommRing A]

omit [Fintype I] in
private theorem supported_complements_eq_sub_sum (O : A) (F : I → A)
    (disjoint : ∀ i j, i ≠ j → O * F i * F j = 0) (s : Finset I) :
    O * ∏ i ∈ s, (1 - F i) = O - ∑ i ∈ s, O * F i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hnotMem ih =>
    have zero : (∑ j ∈ s, O * F j) * F i = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => disjoint j i (fun h => hnotMem (h ▸ hj))
    rw [Finset.prod_insert hnotMem, Finset.sum_insert hnotMem, mul_comm (1 - F i), ← mul_assoc, ih]
    rw [mul_sub, mul_one, sub_mul, zero, sub_zero]
    ring

/-- Orthogonal tests of an idempotent sum to the full idempotent
when their complementary product vanishes on it. -/
theorem supported_tests_sum (O : A) (F : I → A)
    (disjoint : ∀ i j, i ≠ j → O * F i * F j = 0)
    (exhaust : O * ∏ i : I, (1 - F i) = 0) :
    ∑ i : I, O * F i = O :=
  sub_eq_zero.mp ((supported_complements_eq_sub_sum O F disjoint Finset.univ).symm.trans exhaust) |>.symm

/-- A pair test at distinct positions vanishes on the distinct
projector. -/
theorem distinctTupleProjection_mul_eq_zero (E : I → I → A)
    (idem : ∀ i j, E i j * E i j = E i j) {i j : I} (hij : i ≠ j) :
    distinctTupleProjection E * E i j = 0 := by
  let s := differentPositionPairs I
  have mem : (i, j) ∈ s := by simp [s, differentPositionPairs, hij]
  change (∏ ij ∈ s, (1 - E ij.1 ij.2)) * E i j = 0
  rw [← Finset.mul_prod_erase _ _ mem, mul_right_comm, sub_mul, one_mul, idem, sub_self, zero_mul]

private theorem distinctTupleProjection_prod_all (E : I → I → A) :
    distinctTupleProjection E = ∏ i : I, ∏ j : I, if i ≠ j then (1 - E i j) else 1 := by
  unfold distinctTupleProjection
  rw [Finset.prod_filter, Fintype.prod_prod_type]

/-- Appending one position adds the complements of its equality
tests against each earlier position. -/
theorem distinctTupleProjection_sumUnit (E : I ⊕ Unit → I ⊕ Unit → A)
    (symm : ∀ i j, E i j = E j i) (idem : ∀ i j, E i j * E i j = E i j) :
    distinctTupleProjection E =
      distinctTupleProjection (fun i j => E (Sum.inl i) (Sum.inl j)) *
        ∏ i : I, (1 - E (Sum.inl i) (Sum.inr ())) := by
  rw [distinctTupleProjection_prod_all, distinctTupleProjection_prod_all]
  have unit : (default : Unit) = () := rfl
  simp [Fintype.prod_sum_type, unit]
  rw [Finset.prod_mul_distrib, mul_assoc]
  have mirror : (∏ i : I, (1 - E (Sum.inr ()) (Sum.inl i))) =
      ∏ i : I, (1 - E (Sum.inl i) (Sum.inr ())) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [symm (Sum.inr ()) (Sum.inl i)]
  rw [mirror, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_mul, one_mul, mul_sub, mul_one, idem, sub_self, sub_zero]

/-- A test of the extra position against one position is disjoint
from every other such test on the distinct-prefix summand. -/
theorem distinctPrefix_extra_tests_disjoint (E : I ⊕ Unit → I ⊕ Unit → A)
    (symm : ∀ i j, E i j = E j i) (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k)
    {i j : I} (hij : i ≠ j) :
    distinctTupleProjection (fun a b => E (Sum.inl a) (Sum.inl b)) *
      E (Sum.inl i) (Sum.inr ()) * E (Sum.inl j) (Sum.inr ()) = 0 := by
  let O := distinctTupleProjection (fun a b => E (Sum.inl a) (Sum.inl b))
  let f := E (Sum.inl i) (Sum.inr ())
  let g := E (Sum.inl j) (Sum.inr ())
  let e := E (Sum.inl i) (Sum.inl j)
  have h : f * g * e = f * g := by
    simpa only [f, g, e, symm (Sum.inr ()) (Sum.inl j)] using
      trans (Sum.inl i) (Sum.inr ()) (Sum.inl j)
  have gone : O * e = 0 :=
    distinctTupleProjection_mul_eq_zero (fun a b => E (Sum.inl a) (Sum.inl b))
      (fun a b => idem _ _) hij
  change O * f * g = 0
  calc
    O * f * g = O * (f * g * e) := by rw [h, mul_assoc]
    _ = (O * e) * f * g := by ac_rfl
    _ = _ := by rw [gone, zero_mul, zero_mul]

/-- If extending the tuple by a distinct value is impossible, the
extra slot splits the distinct-prefix summand by which old position
it copies. -/
theorem distinctPrefix_sum_supported_extra (E : I ⊕ Unit → I ⊕ Unit → A)
    (symm : ∀ i j, E i j = E j i) (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k)
    (noExtra : distinctTupleProjection E = 0) :
    (∑ i : I, distinctTupleProjection (fun a b => E (Sum.inl a) (Sum.inl b)) *
      E (Sum.inl i) (Sum.inr ())) =
      distinctTupleProjection (fun a b => E (Sum.inl a) (Sum.inl b)) := by
  apply supported_tests_sum
  · exact fun i j h => distinctPrefix_extra_tests_disjoint E symm idem trans h
  · exact (distinctTupleProjection_sumUnit E symm idem).symm.trans noExtra

/-- Distinctness on the ports is invariant under relabelling the
ports by a bijection. -/
theorem distinctTupleProjection_reindex {J : Type*} [Fintype J] (e : I ≃ J)
    (E : J → J → A) :
    distinctTupleProjection (fun i j => E (e i) (e j)) = distinctTupleProjection E := by
  unfold distinctTupleProjection
  exact Finset.prod_equiv (e.prodCongr e)
    (fun ab => by simp) (fun _ _ => rfl)

/-- Two algebra maps agreeing on each equality test agree on
the entire distinct-tuple projector. -/
theorem map_distinctTupleProjection_eq {B T : Type*} [CommRing B] [Ring T]
    (first : A →+* T) (second : B →+* T) (E : I → I → A) (F : I → I → B)
    (agree : ∀ i j, first (E i j) = second (F i j)) :
    first (distinctTupleProjection E) = second (distinctTupleProjection F) := by
  unfold distinctTupleProjection
  generalize Finset.univ.filter (fun ij : I × I => ij.1 ≠ ij.2) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert ij s hnotMem ih =>
    rw [Finset.prod_insert hnotMem, Finset.prod_insert hnotMem, map_mul, map_mul,
      map_sub, map_sub, map_one, map_one, agree, ih]

end SymPlGH.CopyPartition
