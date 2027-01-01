module

public import SymPlGH.Even.Direct.Typed.TypedCouponMem
public import SymPlGH.Even.Direct.Route.RouteMemCoupon
public import SymPlGH.Even.Direct.Route.RouteFrameTwist
public import SymPlGH.Even.Direct.Route.RouteActual
public import SymPlGH.Even.Direct.Route.RouteTypedCopy
public import SymPlGH.Even.Direct.Table.TableTransportRoute
public import SymPlGH.Even.Direct.Even.EvenDecoderActual
public import SymPlGH.Even.Direct.ShoreUnitState
public import SymPlGH.Even.Direct.Route.RouteRotKeys
public import SymPlGH.Even.Direct.Route.RouteTypedClosure

/-!
# The coupons of the datum of the typed names of the route are zero or bank members

Lemma 14.35 (the coupons of the probe bank are actual), (Section 14, Theorem 14.1 and Lemma 14.37), with the typed
coupons of Lemma 14.24.

Place every name of the route on its physical word: an old letter on the physical word of its letter, with its
loosened currents and its coordinates read in `ℂ`, a strand and the host on one port of a shore (`routeNameFine`,
`routeNameCur`, `routeNameEmbed`). Then every coupon of the datum of the route reads zero or is a bank member
(`RouteCoupons.memCoupon_route`), from the actual table, the placements of the old letters and of the strands, and
the placed gadgets and memberships of the catalogue keys: the unit state and the duplication of a strand, the letter
transports through old letters, the occurrences of the further labels, the dual rails and the passages and
transports through physical letters (`RouteUnitState`, `RouteDupGadget`, `RouteTransActual`, `RouteExtraMem`,
`RouteRotMem`, `RouteRailMem`, `RouteTransMem`). So does every coupon of the datum of the typed names, the typed names
placed at the placements of their names (`couponsZeroOrMem_typed`): `routeTD_couponsZeroOrMem`.

The strand blocks vanish off the old letters, so the rail passages and the passages of the dual rails through a
physical name read zero (`routeRailMem`); a current off the banks has no transport, a bank current passes an old
letter onto an old letter, and the transports through a physical letter vanish, so every transport outside the old
letters reads zero (`routeTransMem`); the passage of a dual rail through an old letter is a bank member by the turn of
the crossing of the letter (`EvenDatumCore.couponMem_rot`, `routeRotMem`). What remains are the occurrences of the
further labels: `routeTD_couponsZeroOrMem_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The physical word of a name of the route** (Theorem 14.1): that of its letter for an old letter, one port
of the shore `R` for `A_R`, one port of the shore `L` for `A_L` and the host. -/
def routeNameFine (n : ℕ) : List Bool :=
  if n ∈ (routeTable X R).oldLetters then (routeLetters X).fine n else [decide (n = (routeTable X R).L.strandR)]

/-- The currents of a name of the route: the loosened currents of its letter for an old letter, the current `0` on
the one port of a strand or the host. -/
def routeNameCur (n : ℕ) : List (localExt D.residuePalette period (routeLetters X).ι).PortCurrent :=
  if n ∈ (routeTable X R).oldLetters then ((routeLetters X).current n).map (D.residuePalette.loosenCurrent period)
  else [0]

/-- The coordinates of a name of the route read in `ℂ`: those of its letter for an old letter, the colours of the
shore on the one port of a strand or the host. -/
def routeNameEmbed (n : ℕ) : ℕ → List (Fin q ⊕ Fin q) → ℂ :=
  if n ∈ (routeTable X R).oldLetters then fun a c => (routeLetters X).K.complexEmbedding ((routeLetters X).embed n a c)
  else railEmbed (decide (n = (routeTable X R).L.strandR))

/-- **The placements of the codes of the datum of the route**: the local codes, each through its physical code. -/
abbrev routeFamilyPl (s : (routeDatumAt X R).sorts) :
    PortPlacement (localExt D.residuePalette period (routeLetters X).ι) ((routeDatumAt X R).family.X s) :=
  ExchangeFamily.localPlacement (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C))
    period (routeLetters X).ι (routeLetters X).ι_emb s

/-! ## The placed gadgets and the named memberships of the catalogue keys -/

/-- **The unit state of a strand** (Theorem 14.1): a nonzero placed gadget on one port of the shore `s`, constant on the
colours of the shore. -/
def RouteUnitState (D : FramedProductData P₀ R₀) : Prop :=
  ∀ s, ∃ (G : MarkedRectangularOperator D.residuePalette (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0)
    (c0 : D.presentation.field.K), c0 ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c0 else 0

/-- **The duplication of a strand** (Theorem 14.1): a nonzero placed gadget from one port of the
shore `s` to two, nonzero
exactly on one colour of the shore at the three ports. -/
def RouteDupGadget (D : FramedProductData P₀ R₀) : Prop :=
  ∀ s, ∃ (G : MarkedRectangularOperator D.residuePalette (fun _ : Fin 1 => s)
      (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0
      (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0))
    (c0 : D.presentation.field.K), c0 ≠ 0 ∧
      ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c0 else 0

/-- **The letter transports through old letters are zero or placed** (Section 14): the transport of an old current
through an old letter onto an old letter is zero or a nonzero multiple of the compression of a placed gadget between
the physical words of its two words. -/
def RouteTransActual : Prop :=
  ∀ (x : Letter) (M : ℕ), x.1 ∈ (routeTable X R).oldLetters → M ∈ (routeTable X R).oldLetters →
    (routeKeyData X R).tr x M ∈ (routeTable X R).oldLetters →
    (routeKeyData X R).transE x M = 0 ∨
      ∃ (G : MarkedRectangularOperator D.residuePalette (wordFine (routeLetters X).fine [x, (M, false)]).get
          (wordFine (routeLetters X).fine [((routeKeyData X R).tr x M, false), x]).get
          (currentAt D.residuePalette (wordCurrent D.residuePalette (routeLetters X).current [x, (M, false)]))
          (currentAt D.residuePalette
            (wordCurrent D.residuePalette (routeLetters X).current [((routeKeyData X R).tr x M, false), x])))
        (s : (routeLetters X).K.K), s ≠ 0 ∧ ∀ o i,
          Valid (routeTable X R).alphabet.dim [((routeKeyData X R).tr x M, false), x] o →
          Valid (routeTable X R).alphabet.dim [x, (M, false)] i →
          (routeKeyData X R).transE x M o i = s * compress (routeLetters X).ι (routeLetters X).fine
            (routeLetters X).embed [x, (M, false)] [((routeKeyData X R).tr x M, false), x] G.table o i

variable (plN : ∀ n ∈ (routeKeyData X R).names,
  PortPlacement (localExt D.residuePalette period (routeLetters X).ι) (Fin ((routeTable X R).alphabet.dim n)))

/-- **The occurrences of the further labels are bank members** (Lemma 14.35): the decoders at their decoder types and
the closures of the charts at their closure types, the names at their placements. -/
def RouteExtraMem : Prop :=
  ∀ l ∈ (routeKeyData X R).extraLabels, l ∉ (routeTable X R).oldLabels → ∀ t ∈ (routeKeyData X R).extraTypes l,
    ∀ k : Fin (routeDatumAt X R).coupons, (routeDatumAt X R).couponWords k = t →
      (routeDatumAt X R).couponTable k = (routeTable X R).alphabet.coupon l t.1 t.2 →
      (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
        k

/-- **The passages of the dual rails from the right read zero or are bank members** (Lemmas 14.35 and 14.37). -/
def RouteRotMem : Prop :=
  ∀ (s : Bool) (z : Letter), z.1 ∈ (routeKeyData X R).names → ∀ k : Fin (routeDatumAt X R).coupons,
    (routeDatumAt X R).couponWords k = (routeKeyData X R).rotW s z →
    (routeDatumAt X R).couponTable k = (routeKeyData X R).rotE s z →
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).alph.read
        (DatumTensors.Gen.coupon k) = 0 ∨
      (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
        k

/-- **The passages of a rail through a physical name read zero or are bank members** (Theorem 14.1 and Lemma 14.35). -/
def RouteRailMem : Prop :=
  ∀ (s : Bool) (x : Letter), x.1 ∈ (routeKeyData X R).names → x.1 ∉ (routeTable X R).oldLetters →
    ∀ k : Fin (routeDatumAt X R).coupons,
    (routeDatumAt X R).couponWords k = (routeKeyData X R).words (T := routeTable X R) (.rail s x) →
    (routeDatumAt X R).couponTable k = (routeKeyData X R).table (T := routeTable X R) (.rail s x) →
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).alph.read
        (DatumTensors.Gen.coupon k) = 0 ∨
      (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
        k

/-- **The transports with a physical letter or a physical current read zero or are bank members**
(Section 14 and Lemma 14.35). -/
def RouteTransMem : Prop :=
  ∀ (x : Letter) (M : ℕ), x.1 ∈ (routeKeyData X R).names → M ∈ (routeKeyData X R).names →
    ¬ (x.1 ∈ (routeTable X R).oldLetters ∧ M ∈ (routeTable X R).oldLetters ∧
      (routeKeyData X R).tr x M ∈ (routeTable X R).oldLetters) → ∀ k : Fin (routeDatumAt X R).coupons,
    (routeDatumAt X R).couponWords k = (routeKeyData X R).words (T := routeTable X R) (.trans x M) →
    (routeDatumAt X R).couponTable k = (routeKeyData X R).transE x M →
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).alph.read
        (DatumTensors.Gen.coupon k) = 0 ∨
      (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
        k

/-! ## The coupons of the datum of the typed names -/

variable {X R plN}

/-- The placement of an old name is placed as the physical word of its letter. -/
theorem placedAs_old (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) {n : ℕ} (hn : n ∈ (routeKeyData X R).names) (ho : n ∈ (routeTable X R).oldLetters) :
    (plN n hn).PlacedAs ((routeLetters X).fine n) (((routeLetters X).current n).map
      (D.residuePalette.loosenCurrent period)) (fun a c => (routeLetters X).K.complexEmbedding
        ((routeLetters X).embed n a c)) :=
  (hplaced n hn).congr_data (by simp [routeNameFine, ho]) (by simp [routeNameCur, ho])
    (by simp [routeNameEmbed, ho])

/-- The placement of a strand is placed as one port of its shore. -/
theorem placedAs_strand (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) (s : Bool) {n : ℕ} (hn : n ∈ (routeKeyData X R).names)
    (hs : n = (routeTable X R).L.strand s) : (plN n hn).PlacedAs [s] [0] (railEmbed s) := by
  subst hs
  have hno := (routeStrand_names X R s).2
  have hd : decide ((routeTable X R).L.strand s = (routeTable X R).L.strandR) = s := by
    cases s
    · exact decide_eq_false (routeStrands_ne X R)
    · exact decide_eq_true rfl
  exact (hplaced _ _).congr_data (by simp [routeNameFine, hno, hd]) (by simp [routeNameCur, hno])
    (by simp [routeNameEmbed, hno, hd])

/-- The name at the index of a route name is the name. -/
theorem routeName_getElem {x : ℕ} (hx : x ∈ (routeKeyData X R).names) :
    (routeKeyData X R).names[((routeDatumAt X R).nameIdx x).val] = x :=
  ((routeDatumAt X R).getElem_nameIdx_val _).trans (canonName_of_mem hx)

/-- **The old letters are placed as their physical words** at the placements of their names. -/
theorem routePlaced_old (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) (x : ℕ) (hx : x ∈ (routeTable X R).oldLetters) :
    (namePl D.residuePalette (routeLetters X).ι period plN ((routeDatumAt X R).nameIdx x)).PlacedAs
      ((routeLetters X).fine x) (((routeLetters X).current x).map (D.residuePalette.loosenCurrent period))
      (fun a c => (routeLetters X).K.complexEmbedding ((routeLetters X).embed x a c)) := by
  have he := routeName_getElem (routeNames_old X R x hx)
  exact (placedAs_old hplaced (List.getElem_mem _) (by rw [he]; exact hx)).congr_data (by rw [he]) (by rw [he])
    (by rw [he])

/-- **The strands are placed on one port of their shores** at the placements of their names. -/
theorem routePlaced_strand (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) (s : Bool) :
    (namePl D.residuePalette (routeLetters X).ι period plN
      ((routeDatumAt X R).nameIdx ((routeTable X R).L.strand s))).PlacedAs [s] [0] (railEmbed s) :=
  placedAs_strand hplaced s (List.getElem_mem _) (routeName_getElem (routeStrand_names X R s).1)

variable (X R plN)

include X in
/-- **The coupons of the datum of the typed names of the route read zero or are bank members** (Lemmas 14.24 and 14.35),
the names placed at placements placed as their physical words, from the placed gadgets of the unit state, the
duplication and the letter transports, the memberships of the further labels, and the dual rails and the passages and
transports through physical names reading zero or bank members. -/
theorem routeTD_couponsZeroOrMem (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n)
      (routeNameCur X R n) (routeNameEmbed X R n))
    (hunit : RouteUnitState D) (hdup : RouteDupGadget D) (htransA : RouteTransActual X R)
    (hextra : RouteExtraMem X R plN) (hrot : RouteRotMem X R plN) (hrail : RouteRailMem X R plN)
    (htrans : RouteTransMem X R plN) :
    (routeTD X R).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (typedNamePl D.residuePalette (routeLetters X).ι period plN) := by
  refine couponsZeroOrMem_typed (routeDatumAt X R) (routeTD X R) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) hplaced (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R)
    (routeDatum_rangeSection X R) (routeTD_rangeSection X R) (routeFamilyPl X R)
    (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb) ?_
  have hrl : (routeKeyData X R).railLetters = [((routeTable X R).L.strandL, false),
      ((routeTable X R).L.strandL, true), ((routeTable X R).L.strandR, false), ((routeTable X R).L.strandR, true)] :=
    rfl
  intro k₀
  refine RouteCoupons.memCoupon_route D.residuePalette (routeLetters X).ι period (routeLetters X).ι_emb
    (routeLetters X).star_emb (routeTable X R) (routeKeyData X R) (routeDatumAt X R) (routeCouponsAt X R)
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeDatum_rangeSection X R)
    (routeActualFor X R) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
    (routePlaced_old hplaced) (routeNames_old X R) rfl (fun s => (routeStrand_names X R s).1)
    (routePlaced_strand hplaced) (fun a ha => ?_) hunit hdup htransA hextra hrot hrail htrans k₀
  · rw [hrl] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨true, rfl⟩

/-! ## The placed gadgets of the route -/

/-- The fold of one letter transport vanishes with its letter coupon. -/
theorem tableTransportFold_single_zero {K : Type} [CommRing K] (dimOf : ℕ → ℕ) (tr : Letter → ℕ → ℕ)
    {leaf : Letter → ℕ → List ℕ → List ℕ → K} (x : Letter) (M : ℕ) (h : leaf x M = 0) :
    tableTransportFold dimOf tr leaf [x] M = 0 := by
  funext o i
  unfold tableTransportFold
  split
  · simp [trW, h]
  · rfl

/-- **The fold of one letter transport has the entries of its letter coupon.** -/
theorem tableTransportFold_single {K : Type} [CommRing K] (dimOf : ℕ → ℕ) (tr : Letter → ℕ → ℕ)
    (leaf : Letter → ℕ → List ℕ → List ℕ → K) (x : Letter) (M n a' a m : ℕ) (hm : m < dimOf M) :
    tableTransportFold dimOf tr leaf [x] M [n, a'] [a, m] = leaf x M [n, a'] [a, m] := by
  simp only [tableTransportFold, trW, List.cons.injEq, and_true]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro b _ hb
    have : ¬ b.val = m := fun e => hb (Fin.ext e)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The transport coupon of the route is the fold of one letter transport** (Section 14): the letter
transport of the table at the letter and the current. -/
theorem routeTransE_eq (x : Letter) (M : ℕ) : (routeKeyData X R).transE x M =
    tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry [x] M := by
  change (routeTable X R).alphabet.coupon (routeTable X R).transportLabel ([x] ++ [(M, false)])
    ((trW (routeLetters X).letterTr [x] M, false) :: [x]) = _
  rw [(routeTableInputs X).alphabet_coupon_transport (routeTable X R)
    ((routeTableInputs X).replayTable_fit (route_fd X) R) rfl]
  rw [show (routeTableInputs X).transportEntry = (routeLetters X).tableTransport from rfl,
    (routeLetters X).tableTransport_of_ne_nil (by simp), tableTransportEntry_shape]

/-- **The letter transports through old letters of the route are zero or placed** (Section 14): the
transport coupon of the catalogue is the fold of one letter transport, the letter transport of the table, which is
zero off the banks and the compression of a placed gadget on a bank current. -/
theorem routeTransActual : RouteTransActual X R := by
  intro x M hx hM _
  have hT := routeTransE_eq X R x M
  have hdim : ∀ y : Letter, y.1 ∈ (routeTable X R).oldLetters →
      (routeTable X R).alphabet.dim y.1 = (routeLetters X).dim y.1 :=
    fun y hy => routeTable_dim_old X R hy
  have hval : ∀ (w : Word) (l : List ℕ), (∀ y ∈ w, y.1 ∈ (routeTable X R).oldLetters) →
      Valid (routeTable X R).alphabet.dim w l → Valid (routeLetters X).dim w l := by
    intro w l hw hv
    induction hv with
    | nil => exact List.Forall₂.nil
    | @cons y j w' l' hj _ ih =>
      refine List.Forall₂.cons ?_ (ih fun z hz => hw z (List.mem_cons_of_mem _ hz))
      rw [← hdim y (hw y List.mem_cons_self)]
      exact hj
  rcases (routeLetters X).letterTransportEntry_zero_or_actual x hx M with h0 | ⟨G, c, hc, hE⟩
  · left
    rw [hT]
    exact tableTransportFold_single_zero _ _ x M h0
  · right
    refine ⟨G, c, hc, fun o i ho hi => ?_⟩
    have hold : ∀ y ∈ [((routeKeyData X R).tr x M, false), x], y.1 ∈ (routeTable X R).oldLetters := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · assumption
      · exact hx
    have hold' : ∀ y ∈ [x, (M, false)], y.1 ∈ (routeTable X R).oldLetters := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact hM
    have ho' := hval _ _ hold ho
    have hi' := hval _ _ hold' hi
    obtain ⟨n, a', rfl⟩ : ∃ n a', o = [n, a'] := by
      rcases ho' with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
      exact ⟨_, _, rfl⟩
    obtain ⟨a, m, rfl, hm⟩ : ∃ a m, i = [a, m] ∧ m < (routeLetters X).dim M := by
      rcases hi' with _ | ⟨_, _ | ⟨hm, _ | _⟩⟩
      exact ⟨_, _, rfl, hm⟩
    rw [hT, tableTransportFold_single _ _ _ x M n a' a m hm]
    exact hE [n, a'] [a, m] ho' hi'

/-! ## The keys that read zero and the passages of the dual rails -/

/-- **The strand blocks of the table of the route vanish off its old letters** (Theorem 14.1). -/
theorem routeTable_pass_of_not_old (s : Bool) (x : Letter) (hx : x.1 ∉ (routeTable X R).oldLetters)
    (j i a' a : ℕ) : (routeTable X R).pass s x j i a' a = 0 :=
  (routeLetters X).pass_of_not_old s x hx j i a' a

/-- A coupon of the datum of the route with zero entries reads zero. -/
theorem routeRead_zero (k : Fin (routeDatumAt X R).coupons) (h : ∀ o i, (routeDatumAt X R).couponTable k o i = 0) :
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).alph.read
      (DatumTensors.Gen.coupon k) = 0 :=
  (routeDatumAt X R).alphRead_coupon_eq_zero _ _ (routeDatum_rangeSection X R) k h

/-- **The rail passages through a physical name read zero** (Theorem 14.1): the strand blocks vanish off the old
letters. -/
theorem routeRailMem : RouteRailMem X R plN := by
  intro s x _ hx k _ htk
  refine Or.inl (routeRead_zero X R k fun o i => ?_)
  rw [htk]
  exact routeTable_pass_of_not_old X R s x hx _ _ _ _

/-- **The passages of the dual rails through a physical name read zero** (Theorem 14.1). -/
theorem routeRotRead_zero (s : Bool) (z : Letter) (hz : z.1 ∉ (routeTable X R).oldLetters)
    (k : Fin (routeDatumAt X R).coupons) (htk : (routeDatumAt X R).couponTable k = (routeKeyData X R).rotE s z) :
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).alph.read
      (DatumTensors.Gen.coupon k) = 0 :=
  routeRead_zero X R k fun o i => by
    rw [htk]
    exact routeTable_pass_of_not_old X R s (dualLetter z) hz _ _ _ _

/-- A current of a bank is an old letter. -/
theorem routeBank_old {s : Bool} {M : ℕ}
    (hM : M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    M ∈ (routeTable X R).oldLetters := by
  obtain ⟨M₀, rfl⟩ := hM
  exact ((routeLetters X).mem_oldLetters _).mpr ⟨_, rfl⟩

/-- **The letter transport through a physical letter is zero** (Section 14): the strand blocks of the letter
vanish, and with them its cables. -/
theorem routeLetterTransport_phys (x : Letter) (hx : x.1 ∉ (routeTable X R).oldLetters) (M : ℕ) :
    (routeLetters X).letterTransportEntry x M = 0 := by
  have hp : ∀ s j i a' a, (routeLetters X).pass s x j i a' a = 0 := fun s => (routeLetters X).pass_of_not_old s x hx
  funext o i
  unfold EvenTableLetters.letterTransportEntry
  split
  · simp [EvenTableLetters.letterBeta, EvenTableLetters.shoreBeta, TransportLabel.letterTransport,
      TransportLabel.letterCable, hp]
  · rfl

/-- **The transports with a physical letter or a physical current read zero** (Section 14): a current off the banks
has no transport, a bank current passes an old letter onto an old letter, and the transports through a physical
letter vanish. -/
theorem routeTransMem : RouteTransMem X R plN := by
  intro x M _ _ hnot k _ htk
  have h0 : (routeLetters X).letterTransportEntry x M = 0 := by
    by_cases hx : x.1 ∈ (routeTable X R).oldLetters
    · by_cases hL :
        M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false
      · have hMo := routeBank_old X R hL
        exact (hnot ⟨hx, hMo, (routeLetters X).letterTr_oldLetters x M hMo⟩).elim
      by_cases hR :
        M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true
      · have hMo := routeBank_old X R hR
        exact (hnot ⟨hx, hMo, (routeLetters X).letterTr_oldLetters x M hMo⟩).elim
      exact (routeLetters X).letterTransportEntry_eq_zero x M hL hR
    · exact routeLetterTransport_phys X R x hx M
  exact Or.inl (routeRead_zero X R k fun o i => congrFun (congrFun (htk.trans
    ((routeTransE_eq X R x M).trans (tableTransportFold_single_zero _ _ x M h0))) o) i)

variable {X R plN} in
/-- **The passages of the dual rails from the right read zero or are bank members** (Section 14 and Lemma 14.37): zero
through a physical name; through an old letter a bank member by the turn of the crossing of the letter. -/
theorem routeRotMem (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) : RouteRotMem X R plN := by
  intro s z _ k hwk htk
  by_cases ho : z.1 ∈ (routeTable X R).oldLetters
  · exact Or.inr ((routeDatumAt X R).couponMem_rot D.residuePalette (routeLetters X).ι period
      (routeLetters X).ι_emb (routeLetters X).star_emb (routeTable X R) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeDatum_rangeSection X R) (routeActualFor X R) (routeFamilyPl X R)
      (namePl D.residuePalette (routeLetters X).ι period plN) (routePlaced_old hplaced) (routeNames_old X R) s
      (routeStrand_names X R s).1 (routePlaced_strand hplaced s) rfl z ho k hwk (fun o i => by rw [htk]; rfl))
  · exact Or.inl (routeRotRead_zero X R s z ho k htk)

include X in
/-- **The coupons of the datum of the typed names of the route read zero or are bank members** (Lemmas 14.24 and 14.35),
the names placed at placements placed as their physical words, from the memberships of the occurrences of the
further labels: the unit state, the duplication and the letter transports of the route are placed
(`shoreUnitGadget`, `EvenTableInputs.dup_gadget`, `routeTransActual`), and the dual rails and the passages and
transports through physical names read zero or are bank members (`routeRotMem`, `routeRailMem`, `routeTransMem`). -/
theorem routeTD_couponsZeroOrMem_of (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n)
      (routeNameCur X R n) (routeNameEmbed X R n)) (hextra : RouteExtraMem X R plN) :
    (routeTD X R).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (typedNamePl D.residuePalette (routeLetters X).ι period plN) :=
  routeTD_couponsZeroOrMem X R plN hplaced (fun s => shoreUnitGadget D.residuePalette s)
    (fun s => EvenTableInputs.dup_gadget (D := D) (DL := DL) (DR := DR) s) (routeTransActual X R) hextra
    (routeRotMem hplaced) (routeRailMem X R plN) (routeTransMem X R plN)

end Route

end SymPlGH.Record.Direct
