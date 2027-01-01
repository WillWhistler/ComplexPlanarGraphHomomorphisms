module

public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteProbeGraph
public import SymPlGH.Evaluation.Odd.Record.TypedSorts

/-!
# Every sort of the route is read by an old letter at some lift

Lemmas 14.24, 14.34 and 14.35: the probe of local sort `r` at slot `i`; a carry read on the left at the lift `λ` has the
sort `λ⁻¹ v_a`, a current the global sort `Q_s`; the labels; and the action graphs at each input sort `c`.

The old letters of the route are the numbers of all keys (`EvenTableLetters.oldLetters`), and the typed datum has a
typed letter of each name at every lift. The forward letter of a key (`routeKeyLetter`) is an old letter, read at the
lift `l` by the code of its key relabelled by `l⁻¹` (`routeKeyLetter_sort`). So every sort of the datum is read by an
old letter at some lift (`routeTD_sorts_read`): a variant `v` by the carry of the key of the tag `(0, (1, 1))` at the
lift exchanging `v` with the variant of its start, the two pointed codes by the identity currents of the two banks at
the lift `1`. With the probes at all lifts (`routeActionGraph_preserved_all`), the action graphs of the permitted
lists of the route are preserved at every sort (`routeTD_actionGraph_preserved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Problem.CaiChen

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- The number of a key is a position of the names of the route. -/
theorem tableLetterIndex_lt_names (k : EntranceTableKey D period phasePeriod DL DR) :
    tableLetterIndex D DL DR k < (routeKeyData X R).names.length := by
  rw [routeKeyData_names]
  have h : tableLetterIndex D DL DR k < Fintype.card (EntranceTableKey D period phasePeriod DL DR) :=
    (Fintype.equivFin _ k).isLt
  change tableLetterIndex D DL DR k <
    (List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR)) ++ _).length
  simp only [List.length_append, List.length_range]
  omega

/-- **The forward letter of a key** among the letters of the names of the route. -/
def routeKeyLetter (k : EntranceTableKey D period phasePeriod DL DR) : Fin (2 * (routeKeyData X R).names.length) :=
  nameLetter ⟨tableLetterIndex D DL DR k, tableLetterIndex_lt_names X R k⟩ false

/-- The name of the forward letter of a key is the number of the key. -/
theorem untypedLetter_routeKeyLetter (k : EntranceTableKey D period phasePeriod DL DR) :
    untypedLetter (routeKeyLetter X R k) = (tableLetterIndex D DL DR k, false) := by
  have hi : (routeKeyData X R).names[(⟨tableLetterIndex D DL DR k, tableLetterIndex_lt_names X R k⟩ :
      Fin (routeKeyData X R).names.length)] = tableLetterIndex D DL DR k := by
    have h : tableLetterIndex D DL DR k < Fintype.card (EntranceTableKey D period phasePeriod DL DR) :=
      (Fintype.equivFin _ k).isLt
    have hr : (routeTable X R).oldLetters = List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR)) :=
      rfl
    have hl : tableLetterIndex D DL DR k < (routeTable X R).oldLetters.length := by
      rw [hr, List.length_range]
      exact h
    rw [Fin.getElem_fin, List.getElem_of_eq (routeKeyData_names X R), List.getElem_append_left hl,
      List.getElem_of_eq hr, List.getElem_range]
  simp only [untypedLetter, routeKeyLetter, nameOf_nameLetter, orientOf_nameLetter, hi]

/-- **The forward letter of a key is an old letter.** -/
theorem routeKeyLetter_old (k : EntranceTableKey D period phasePeriod DL DR) :
    (untypedLetter (routeKeyLetter X R k)).1 ∈ (routeTable X R).oldLetters := by
  rw [untypedLetter_routeKeyLetter]
  exact ((routeLetters X).mem_oldLetters _).mpr ⟨k, rfl⟩

/-- **The forward letter of a key at a lift is read by the code of the key relabelled by the inverse
lift** (Lemma 14.24). -/
theorem routeKeyLetter_sort (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (k : EntranceTableKey D period phasePeriod DL DR)
    (l : Equiv.Perm (ClassVariant D DL DR C)) :
    ((routeTD X R).datum f conj).letterSort ((routeLifted (routeTD X R) f conj s).lo l (routeKeyLetter X R k)) =
      LocalCode.relabel l⁻¹ (routeKeySort C k) := by
  have key := routeLifted_letterSort (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) f conj s l (routeKeyLetter X R k)
  refine key.trans ?_
  have hn : (routeKeyData X R).names[nameOf (routeKeyLetter X R k)] = tableLetterIndex D DL DR k :=
    congrArg Prod.fst (untypedLetter_routeKeyLetter X R k)
  have hold : tableLetterIndex D DL DR k ∈ (routeLetters X).oldLetters :=
    ((routeLetters X).mem_oldLetters _).mpr ⟨k, rfl⟩
  rw [hn, routeNameSort_old X hold, show routeKeyLetter X R k = nameLetter _ false from rfl, orientOf_nameLetter]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 2
  exact keyAt_index _ _ (tableLetterIndex_injective D DL DR) k

/-- **Every sort of the route is read by an old letter at some lift** (Lemmas 14.24 and 14.34): a variant by the
carry of the tag `(0, (1, 1))` at the lift exchanging it with the variant of the start of the tag, the pointed codes by
the identity currents of the two banks. -/
theorem routeTD_sorts_read (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (x : ((routeTD X R).datum f conj).sorts) :
    ∃ (l : Equiv.Perm (ClassVariant D DL DR C)) (j : Fin (2 * (routeKeyData X R).names.length)),
      (untypedLetter j).1 ∈ (routeTable X R).oldLetters ∧
        ((routeTD X R).datum f conj).letterSort ((routeLifted (routeTD X R) f conj s).lo l j) = x := by
  rcases x with v | b
  · let one : NativeSourceUnit period phasePeriod := nativeSourceOne C.large
    let tag : RightCarryLabel period phasePeriod :=
      ⟨(⟨0, by have := C.large; omega⟩, (one, one)), by simp [Nat.ModEq]⟩
    refine ⟨Equiv.swap v (sourceVariant D DL DR C one), routeKeyLetter X R (.inl (.inl tag)),
      routeKeyLetter_old X R _, ?_⟩
    rw [routeKeyLetter_sort]
    simp [routeKeySort, LocalCode.relabel, tag]
    rfl
  · cases b
    · refine ⟨1, routeKeyLetter X R (.inl (.inr (.inl DL.identityBankLabel))), routeKeyLetter_old X R _, ?_⟩
      rw [routeKeyLetter_sort]
      rfl
    · refine ⟨1, routeKeyLetter X R (.inl (.inr (.inr DR.identityBankLabel))), routeKeyLetter_old X R _, ?_⟩
      rw [routeKeyLetter_sort]
      rfl

/-- **The action graphs of the permitted lists of the route are preserved at every sort**
(Lemmas 14.24 and 14.35, at each
input sort `c`): at the typed datum of the route, with the old letters as the read letters, whose
readers have lines ending at every block; every sort is read by an old letter at some lift (`routeTD_sorts_read`). -/
theorem routeTD_actionGraph_preserved (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (laws : ((routeTD X R).datum f conj).Laws)
    (A : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X R).datum f conj).readerCount ((routeLifted (routeTD X R) f conj s).lo l a) =
      readers a)
    (M : MoritaLines ((routeTD X R).datum f conj) laws) (laws₀ : ((routeDatumAt X R).datum f conj).Laws) {q d : ℕ}
    (hq : ((routeTD X R).datum f conj).slotWidth ≤ q)
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X R).datum f conj).Perms →
      ((routeTD X R).datum f conj).Perms}
    (hA : TwistLaws ((routeTD X R).datum f conj) A act)
    (hT : TwistsLetters A (routeLifted (routeTD X R) f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (H : TypedCouponsOf (routeTD X R) s (routeDatumAt X R)) (code : ((routeTD X R).datum f conj).Perms ↪ Fin d)
    (hrd : ∀ b, ((routeTD X R).datum f conj).readerCount b ≤ d)
    (hdim : ∀ a, 0 < (routeLifted (routeTD X R) f conj s).dim a)
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ x, Fin (((routeTD X R).datum f conj).slots x))}
    (hτ : SlotTwist (routeLifted (routeTD X R) f conj s) A act readers hreaders τ)
    {op : Fin q → Fin q → Fin q → Fin q}
    (hop : ∀ m (F : (Fin m → Fin q) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots ((routeTD X R).datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hTotal : ∀ l a, (untypedLetter a).1 ∈ (routeTable X R).oldLetters → ∀ (i : Fin (readers a)) (c : Fin M.blocks),
      ∃ b, 0 < M.mult ((routeLifted (routeTD X R) f conj s).lo l a) (Fin.cast (hreaders l a).symm i) b c)
    (k : Fin (routeSignature (routeDatumAt X R) f conj).coupons)
    (β : (routeLifted (routeTD X R) f conj s).ExtClass M) (x : ((routeTD X R).datum f conj).sorts) :
    PreservesRelation op (ActionGraphRel ((routeTD X R).datum f conj) hq τ
      ((routeLifted (routeTD X R) f conj s).permitted M (routeMat (routeDatumAt X R) f conj) A readers
        ((routeLifted (routeTD X R) f conj s).liftedReader readers hreaders) k β)
      (nodeTwist (routeLifted (routeTD X R) f conj s).σ ((routeSignature (routeDatumAt X R) f conj).input k)
        ((routeSignature (routeDatumAt X R) f conj).output k) β.lift) x) :=
  routeActionGraph_preserved_all (routeTD X R) (routeDatumAt X R) f conj s laws A readers hreaders M laws₀ hq hA hT
    mate hA1 hf₀ hf (RingHom.id _) (fun _ => rfl) H code hrd hdim hτ hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X R).oldLetters) hTotal (routeTD_sorts_read X R f conj s) k β x

end SymPlGH.Record.Direct
