module

public import SymPlGH.Even.Direct.Route.RouteDatumAt
public import SymPlGH.Even.Direct.Route.RouteDecoderKeys
public import SymPlGH.Even.Direct.Route.RouteClosureKeys
public import SymPlGH.Even.Direct.Route.RouteSortsRead
public import SymPlGH.Even.Direct.Route.RouteTypedCopy
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.Route.RouteTransportCode
public import SymPlGH.Even.Direct.Route.RouteVisitPositions

/-!
# The shapes of the occurrence types of the route

Lemmas 14.13, 14.34 and 14.37 and Section 14: every occurrence type of the route catalogue has an empty input
word (the old labels, the decoders), or one input letter and two output letters (the closures)
(`routeTypes_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.Decision.Even.Exist FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **An occurrence type of the route catalogue has no input letter, or one input letter and two output letters**
(Lemmas 14.13 and 14.37 and Section 14): the type of an old label is `([], w)`, those of the decoders are `([], w)`,
those of
the closures `([n], [x, y])`. -/
theorem routeTypes_shape {l : ℕ} {u v : Word}
    (h : (u, v) ∈ routeTypes (routeTable X R) (routeKeyData X R).couponType (routeKeyData X R).extraTypes l) :
    u = [] ∨ (u.length = 1 ∧ v.length = 2) := by
  unfold routeTypes at h
  split at h
  · rw [List.mem_singleton] at h
    left
    have h1 := congrArg Prod.fst h
    simp only at h1
    rw [h1]
    show ((routeTableInputs X).couponType l).1 = []
    unfold EvenTableInputs.couponType oldType
    split <;> rfl
  · simp only [routeKeyData, RouteKeyData.withClosures, RouteKeyData.withDecoders, routeKeyData₀, List.nil_append,
      List.mem_append] at h
    rcases h with h | h
    · left
      unfold decoderTypesAt at h
      split at h
      · unfold EvenTableInputs.decoderTypes at h
        split at h <;> simp_all
      · simp at h
    · right
      unfold closureTypes at h
      simp only [List.mem_flatMap] at h
      obtain ⟨s, -, ch, -, hch⟩ := h
      split at hch
      · obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hch
        unfold closureType at ht
        split at ht
        · simp only [Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact ⟨rfl, rfl⟩
        · cases ht
      · simp at hch

variable (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)

/-- **The sort of a typed letter of the route at a lift** (Lemma 14.24): the code of its name relabelled by the inverse
of the lift of its name. -/
theorem routeTD_letterSort_lo (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X R).names.length)) :
    ((routeTD X R).datum f conj).letterSort
        ((routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).lo l j) =
      LocalCode.relabel (if orientOf j then tablePerm D DL DR C X.fixed X.finite (untypedLetter j) * l else l)⁻¹
        (routeNameSort X (routeKeyData X R).names[nameOf j]) :=
  routeLifted_letterSort (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) f conj (tablePerm D DL DR C X.fixed X.finite) l j

/-- **A letter of the names of the route read by a code of a shore is read by that code at every lift.** -/
theorem routeTD_letterSort_inr {x : Letter} (hx : x.1 ∈ (routeKeyData X R).names) {b : Bool}
    (hb : routeNameSort X x.1 = .inr b) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    ((routeTD X R).datum f conj).letterSort
        ((routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).lo l ((routeDatumAt X R).lo x)) =
      .inr b := by
  rw [routeTD_letterSort_lo]
  have hn : (routeKeyData X R).names[nameOf ((routeDatumAt X R).lo x)] = x.1 :=
    congrArg Prod.fst (untypedLetter_lo (routeDatumAt X R) hx)
  rw [hn, hb]
  rfl

/-- **A name off the old letters is read by a code of a shore.** -/
theorem routeNameSort_of_not_old {n : ℕ} (h : n ∉ (routeLetters X).oldLetters) : ∃ b, routeNameSort X n = .inr b := by
  by_cases hR : n = (routeLetters X).letterCount + 1
  · exact ⟨true, routeNameSort_strandR X h hR⟩
  · exact ⟨false, routeNameSort_strandL X h hR⟩

/-- **The coupons of the route whose transports move bank currents**: every coupon of the table whose key is a
transport `[x, M] → [tr x M, x]` has a bank current `M`. -/
def RouteTransCurrent (k : Fin ((routeDatumAt X R).datum f conj).signature.coupons) : Prop :=
  ∀ k' x M, k = (routeDatumAt X R).tableCoupon f conj k' → (routeCouponsAt X R).idxKey k' = .trans x M →
    M ∈ (routeLetters X).bankLetterList

/-- **The coupons of the typed datum of the route keep the sorts of the letters they move** (Lemmas 14.13 and 14.24; the
hypothesis `hkinds` of `posNodes_coupon_kindOut`) at every coupon whose transports move bank currents:
the words of the occurrence types, the units and the duplications of COPY, the genuine cups and caps have no passage
and no single letter to a single letter; a rail passage moves its letter past a strand of permutation one, a dual rail
passage moves a strand, read by the code of its shore at every lift, and the transport of a bank current gives a
current of the same bank, read by the code of that bank. -/
theorem routeTD_kindSorts {mat : ∀ k, Matrix
      (WordIdx (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).dim
        (((routeDatumAt X R).datum f conj).signature.output k))
      (WordIdx (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).dim
        (((routeDatumAt X R).datum f conj).signature.input k)) (routeLetters X).K.K}
    (I : (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).CouponImage mat)
    (k : Fin ((routeDatumAt X R).datum f conj).signature.coupons) (hk : RouteTransCurrent X R f conj k)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    KindSorts ((routeTD X R).datum f conj) (((routeTD X R).datum f conj).signature.input (I.coupon ρ k))
      (((routeTD X R).datum f conj).signature.output (I.coupon ρ k)) := by
  rw [I.input ρ k, I.output ρ k]
  rcases routeCoupon_cases k with ⟨k', rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hmem := (routeCouponsAt X R).idxKey_mem k'
    have hk' : ∀ x M, (routeCouponsAt X R).idxKey k' = .trans x M → M ∈ (routeLetters X).bankLetterList :=
      fun x M h => hk k' x M rfl h
    rw [(routeCouponsAt X R).idxKey_input f conj k', (routeCouponsAt X R).idxKey_output f conj k']
    generalize (routeCouponsAt X R).idxKey k' = key at hmem hk'
    cases key with
    | occ l u v =>
        rcases routeTypes_shape X R ((mem_keys_occ _).mp hmem).2 with rfl | ⟨hu, hv⟩
        · trivial
        · match u, v, hu, hv with
          | [_], [_, _], _, _ => trivial
    | rail s x =>
        have hσ : (routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).σ
            ((routeDatumAt X R).lo ((routeTable X R).L.strand s, false)) = 1 := by
          show tablePerm D DL DR C X.fixed X.finite (untypedLetter ((routeDatumAt X R).lo _)) = 1
          rw [untypedLetter_lo _ (routeStrand_names X R s).1]
          exact tablePerm_of_not_old X (routeStrand_names X R s).2 false
        intro _ _
        simp only [RouteKeyData.words, List.map_cons, List.map_nil, leftLift, wordPerm, hσ, one_mul, mul_one]
    | rot s z =>
        obtain ⟨b, hb⟩ := routeNameSort_of_not_old X (routeStrand_names X R s).2
        intro _ _
        show ((routeTD X R).datum f conj).letterSort
            ((routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).lo _
              ((routeDatumAt X R).lo ((routeTable X R).L.strand s, true))) =
          ((routeTD X R).datum f conj).letterSort
            ((routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).lo _
              ((routeDatumAt X R).lo ((routeTable X R).L.strand s, true)))
        rw [routeTD_letterSort_inr X R f conj (routeStrand_names X R s).1 hb,
          routeTD_letterSort_inr X R f conj (routeStrand_names X R s).1 hb]
    | one a => trivial
    | dup a b => trivial
    | trans x M =>
        have hM := hk' x M rfl
        obtain ⟨sh, A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hM
        have hms : M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR)
            sh := ⟨A, hA⟩
        have htm := (routeLetters X).letterTr_mem sh x M hms
        have hMn : M ∈ (routeKeyData X R).names := routeNames_old X R _ (routeBankLetter_old X R hM)
        have hTn : (routeLetters X).letterTr x M ∈ (routeKeyData X R).names :=
          routeNames_old X R _ (routeBankLetter_old X R ((routeLetters X).letterTr_mem_bankLetterList x hM))
        intro _ _
        show ((routeTD X R).datum f conj).letterSort
            ((routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).lo _
              ((routeDatumAt X R).lo ((routeLetters X).letterTr x M, false))) =
          ((routeTD X R).datum f conj).letterSort
            ((routeLifted (routeTD X R) f conj (tablePerm D DL DR C X.fixed X.finite)).lo _
              ((routeDatumAt X R).lo (M, false)))
        rw [routeTD_letterSort_inr X R f conj (x := ((routeLetters X).letterTr x M, false)) hTn
            (routeNameSort_bank X sh htm),
          routeTD_letterSort_inr X R f conj (x := (M, false)) hMn (routeNameSort_bank X sh hms)]
  · have h0 : ((routeDatumAt X R).datum f conj).signature.input (datumCup ((routeDatumAt X R).datum f conj) b) = [] :=
      datumCup_input ((routeDatumAt X R).datum f conj) b
    rw [h0]
    trivial
  · have h0 : ((routeDatumAt X R).datum f conj).signature.input (datumCap ((routeDatumAt X R).datum f conj) b) =
        [((routeDatumAt X R).datum f conj).dual b, b] := datumCap_input ((routeDatumAt X R).datum f conj) b
    have h1 : ((routeDatumAt X R).datum f conj).signature.output (datumCap ((routeDatumAt X R).datum f conj) b) = [] :=
      datumCap_output ((routeDatumAt X R).datum f conj) b
    rw [h0, h1]
    trivial

end SymPlGH.Record.Direct
