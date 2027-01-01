module

public import SymPlGH.Evaluation.Odd.Record.GlobalSlotTwist
public import SymPlGH.Evaluation.Odd.Record.TypedSorts

/-!
# The twist of the copies on the global slots of the typed datum

Section 14 (the copy permutation restores the local order by the code symmetries carrying
`(r,i)` to `(σ_X r,i)`; a typed name is read at the lift `μ` by the copy of global sort `μ⁻¹ v`).

On the even record datum of the typed names (`typedDatum`) the twist of the lift `t` acts on the global slots by the
copy permutation `copySigma` of `t` (`typedDatum_slotTwist`): it moves the sorts by the relabelling of the local codes,
it carries the slots read by a lifted letter at the lift `l` to those read at `l t⁻¹` (`routeLifted_letterSort_lift`),
the copy reorders carry the readers accordingly (`typedTwist_twistsReaders`), it conjugates every slot permutation into
its conjugate by the copy permutation (`copySlotConj_relabel`), and the copy permutations compose as the lifts
(`copySigma_one`, `copySigma_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)

section TypedDatum

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The twist of the copies on the global slots of the typed datum** (Section 14): the copy
permutation of the lift `t` is the action of the twist `A_t` (the copy reorder `typedTwist`) on the global slots, for
the lifted letters of the route with the conjugation by the copy permutations as the action of the lifts on the slot
permutations. -/
theorem typedDatum_slotTwist (s : Letter → Equiv.Perm R)
    (hf : ∀ z ∈ (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.entries,
        L.complexEmbedding (f z) = z)
    (hfA : ∀ t i j, L.complexEmbedding (f (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j)) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j) :
    SlotTwist (routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s)
      (typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj)
      (copySlotConj sort (slotCount_relabel_of_full sort F₀ full))
      (fun a => Fintype.card (F₀.X (LocalCode.forget (s₀ names[nameOf a]))))
      (typedDatum_readerCount σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s)
      (fun t => copySigma sort (slotCount_relabel_of_full sort F₀ full) t) := by
  refine SlotTwist.of_twistsReaders
    (typedTwist_twistsReaders σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s hf hfA)
    (fun t => ⟨relabelEquiv t, fun x => rfl⟩) (fun t l a i => ?_) (fun t g => ?_)
    (copySigma_one sort (slotCount_relabel_of_full sort F₀ full))
    (fun t u => (copySigma_mul sort (slotCount_relabel_of_full sort F₀ full) t u).symm)
  · have hs := routeLifted_letterSort_lift σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact
      f conj s l (l * t⁻¹) a
    have ht : (l * t⁻¹)⁻¹ * l = t := by group
    rw [ht] at hs
    refine Sigma.ext hs.symm ?_
    exact (Fin.heq_ext_iff (congrArg (slotCount sort) hs.symm)).mpr rfl
  · refine Equiv.ext fun x => ?_
    obtain ⟨c, i⟩ := x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change finCongr (slotCount_relabel_of_full sort F₀ full t c).symm (g c i) =
      copySlotConj sort (slotCount_relabel_of_full sort F₀ full) t g (LocalCode.relabel t c)
        (finCongr (slotCount_relabel_of_full sort F₀ full t c).symm i)
    exact (copySlotConj_relabel F₀ sort (slotCount_relabel_of_full sort F₀ full) t g c i).symm

end TypedDatum

end SymPlGH.Record.Direct
