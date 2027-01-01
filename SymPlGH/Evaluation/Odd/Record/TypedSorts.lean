module

public import SymPlGH.Evaluation.Odd.Record.TypedTwist
public import SymPlGH.Evaluation.Odd.Record.TypedLines

/-!
# The lifts act on the sorts of the typed datum

Lemma 13.27 and Section 14. The conjugation of the slot permutations
by the copy permutation of `u` reads a slot permutation of the code `c` at the relabelled code `u c`
(`copySlotConj_relabel`). A typed name is read at the lift `μ` by the code `μ⁻¹ s₀` (`LabelledName.typed_sort`), so
the sorts of a lifted letter of the typed datum at two lifts `b`, `d` differ by the relabelling by `d⁻¹ b`
(`routeLifted_letterSort`), and the lifts act on the sorts of the typed datum as on the slot permutations
(`routeLifted_actsOnSorts`): this is the instance at the typed datum of `LiftedLetters.ActsOnSorts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)

section CopySlots

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode) {n : ℕ}
  (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

/-- **The conjugated slot permutation at a relabelled code** (Section 14): the slot permutation `g` conjugated by
the copy permutation of `u` moves the slot `i` of `u c` as `g` moves the slot `i` of `c`. -/
theorem copySlotConj_relabel (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) (c : LocalCode R)
    (i : Fin ((localFamily (R := R) F₀).slotCount sort c)) :
    copySlotConj sort hcount u g (LocalCode.relabel u c) (finCongr (hcount u c).symm i) =
      finCongr (hcount u c).symm (g c i) := by
  apply (localFamily (R := R) F₀).slotAt_injective (sort := sort) (LocalCode.relabel u c)
  rw [← CodeFamily.slotPerm_slotAt, ← copySlotPerm_slotAt F₀ sort hcount u c i, slotPerm_copySlotConj]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  rw [CodeFamily.slotPerm_slotAt, copySlotPerm_slotAt]

/-- The conjugated slot permutation at a relabelled code, on the numbers of the slots. -/
theorem copySlotConj_val (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) (c c' : LocalCode R)
    (hc : c' = LocalCode.relabel u c) (i : Fin ((localFamily (R := R) F₀).slotCount sort c))
    (i' : Fin ((localFamily (R := R) F₀).slotCount sort c')) (hi : (i : ℕ) = i') :
    ((copySlotConj sort hcount u g c' i' : Fin _) : ℕ) = (g c i : ℕ) := by
  subst hc
  have h : i' = finCongr (hcount u c).symm i := Fin.ext (by simp [hi])
  subst h
  rw [copySlotConj_relabel F₀ sort hcount u g c i]
  simp

end CopySlots

/-- **A typed name is read at the lift `μ` by the code `μ⁻¹ s₀`** (Section 14; the pointed codes are
fixed by the relabellings). -/
theorem LabelledName.typed_sort {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {n : ℕ}
    {σ'' : Equiv.Perm R} : ∀ {s₀' : LocalCode R} (Nn : LabelledName F₀ n σ'' s₀') (μ : Equiv.Perm R) (o : Bool),
      (Nn.typed μ).sort o = LocalCode.relabel μ⁻¹ s₀'
  | .inl _, _, _, _ => rfl
  | .inr _, _, _, _ => rfl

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

/-- **The sort of a lifted letter of the typed datum** (Section 14): the letter `a` at the left lift `l`
is read by the code of its name relabelled by the inverse of the left lift of its forward orientation. -/
theorem routeLifted_letterSort (s : Letter → Equiv.Perm R) (l : Equiv.Perm R) (a : Fin (2 * names.length)) :
    ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).letterSort
        ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).lo l
            a) =
      LocalCode.relabel (if orientOf a then s (untypedLetter a) * l else l)⁻¹ (s₀ names[nameOf a]) := by
  have hi : (typedNames R names)[nameOf ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic
      ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable
        table_algebraic Aact) f conj s).lo l a)] =
      typedName R names[nameOf a] (if orientOf a then s (untypedLetter a) * l else l) := by
    show (typedNames R names)[nameOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
        Aact).lo (typedLetter s (untypedLetter a) l))] = _
    simp only [EvenDatumCore.lo, nameOf_nameLetter, typedLetter]
    exact typedDatum_getElem_nameIdx σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact
      (List.getElem_mem _) _
  change ((N _ _).typed (typedLift R (Nat.unpair (typedNames R names)[nameOf ((routeLifted (typedDatum σ' s₀ N
    names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons
    couponWords couponTable table_algebraic Aact) f conj s).lo l a)]).2)).sort _ = _
  rw [LabelledName.typed_sort, hi, typedName_lift, typedName_name]

/-- **The sorts of a lifted letter at two lifts** differ by the relabelling by the quotient of the lifts. -/
theorem routeLifted_letterSort_lift (s : Letter → Equiv.Perm R) (b d : Equiv.Perm R) (a : Fin (2 * names.length)) :
    ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).letterSort
        ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).lo d
            a) =
      LocalCode.relabel (d⁻¹ * b)
        (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).letterSort
          ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
            reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).lo
              b a)) := by
  rw [routeLifted_letterSort, routeLifted_letterSort, ← LocalCode.relabel_mul]
  congr 1
  split_ifs <;> group

/-- **The lifts act on the sorts of the typed datum as on the slot permutations** (Section 14): the instance of
`LiftedLetters.ActsOnSorts` for the lifted letters of the route on the typed datum, with the conjugation by the copy
permutations, the action of the twist laws of the typed datum. -/
theorem routeLifted_actsOnSorts (s : Letter → Equiv.Perm R) :
    (routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).ActsOnSorts
      (fun a => Fintype.card (F₀.X (LocalCode.forget (s₀ names[nameOf a]))))
      (typedDatum_readerCount σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s)
      (copySlotConj sort (slotCount_relabel_of_full sort F₀ full)) := by
  intro b d h a i
  symm
  exact copySlotConj_val F₀ sort (slotCount_relabel_of_full sort F₀ full) (d⁻¹ * b) h _ _
    (routeLifted_letterSort_lift σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s b d a) _ _
    (by simp)

end TypedDatum

end SymPlGH.Record.Direct
