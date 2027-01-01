module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkBankRecoupon
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsCloseMem
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines

/-!
# The bank of the probe rows at the lifts at the coupon matrix of the islands of the expansion

The coupons of the datum of the expansion read at its islands are the coupons read by the transports and the closures
of the orthonormal charts of the bank currents (`PlusIslandIdx`). They are zero or bank members (`plusIslandIdx_mem`).
The datum of the expansion with every other coupon set to zero (`plusCoreKI`) has its coupons zero or bank members, and
so has its typed datum (`plusTDKI`), on the coupon words of the typed datum of the expansion. Its coupon matrices
(`plusMatP`) are those of the datum of the expansion at the coupons of the islands and at the genuine cups and caps
(`plusMatP_keeps`).

At a finite raw type of the cyclic presentation, the probe rows at the lifts of the typed datum of the expansion at the
matrices `plusMatP` and the twists of the expansion lie in one finite bank at every bound of the input words
(`plusIslandProbeRowBankL`; Section 14.10, 'The table'; Lemma 14.43): the bank of the typed datum `plusTDKI`
(`typedRouteAt_twistedProbeRowBankL`) does not read its coupons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Decision.Even.Exist (SeedCat)

/-- **The matrices of a coupon of an even datum with its table replaced are kept** where the two tables agree, and at
the genuine cups and caps. -/
theorem routeMat_evenDatumWithTable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
    (C₀ : EvenDatumCore K' e names dimOf) (t : Fin C₀.coupons → List ℕ → List ℕ → K')
    {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {f : ℂ → L₀.K} {conj : L₀.K →+* L₀.K}
    (hf : ∀ z ∈ C₀.complexData.entries, L₀.complexEmbedding (f z) = z)
    (hf' : ∀ z ∈ (evenDatumWithTable C₀ t).complexData.entries, L₀.complexEmbedding (f z) = z)
    (φ : K' →+* L₀.K) (hφ : ∀ x, L₀.complexEmbedding (φ x) = e x) (k : Fin (routeSignature C₀ f conj).coupons)
    (hk : ∀ h : k.val < C₀.coupons, t ⟨k.val, h⟩ = C₀.couponTable ⟨k.val, h⟩) :
    routeMat (evenDatumWithTable C₀ t) f conj k = routeMat C₀ f conj k := by
  have hkeep : RecordDatum.KeepsCoupon (R := C₀.datum f conj)
      (fun k => ((evenDatumWithTable C₀ t).datum f conj).coupon k) k := by
    intro h
    funext o i
    refine ((evenDatumWithTable C₀ t).coupon_entry hf' φ hφ ⟨k.val, h⟩ o i).trans ?_
    refine Eq.trans ?_ (C₀.coupon_entry hf φ hφ ⟨k.val, h⟩ o i).symm
    show φ (t ⟨k.val, h⟩ _ _) = φ (C₀.couponTable ⟨k.val, h⟩ _ _)
    rw [hk h]
    rfl
  exact RecordDatum.signatureMat_recoupon hkeep

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The placements of the names of the route. -/
local notation "𝐏𝐋" => routeNamePl₀ X R (routeLetters X).ι (routeLetters X).ι_emb
/-- The permutations of the lifts of the letters. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
/-- The coupon count of the typed datum of the expansion. -/
local notation "𝐧𝐓" =>
  Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-! ## The coupons of the islands -/

/-- **The closures of the orthonormal charts of the bank currents among the coupons of the expansion**: the fixed
tensor of the island label of the closure of the chart of a bank current, from the dual current to the two colour
letters of its shore. -/
def PlusCloseIdx (k₀ : Fin (plusCore X R ex).coupons) : Prop :=
  ∃ (s : Bool) (M : TableBank DL DR s)
    (h : PlusKey.tab ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0
        (EvenTableInputs.labelNumber
          (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))))
      [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] false ∈ plusKeysAt X R ex),
    k₀ = plusKeyIdx X R ex _ h

/-- **The coupons of the expansion read at its islands**: the coupons read by the transports and the closures of the
orthonormal charts of the bank currents. -/
def PlusIslandIdx (k₀ : Fin (plusCore X R ex).coupons) : Prop :=
  PlusProbeIdx X R ex k₀ ∨ PlusCloseIdx X R ex k₀

/-- **The coupons of the expansion read at its islands are zero or bank members.** -/
theorem plusIslandIdx_mem (k₀ : Fin (plusCore X R ex).coupons) (hk : PlusIslandIdx X R ex k₀) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k₀) = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k₀ := by
  rcases hk with hk | ⟨s, M, h, rfl⟩
  · exact plusProbeIdx_mem X R ex k₀ hk
  · refine Or.inr (plusCloseChart_mem X R ex (routeNamePl₀_placedAs X R) s M _ ?_ ?_)
    · rw [plusKeyIdx_words]
      rfl
    · rw [plusKeyIdx_table]
      rfl

/-! ## The datum of the islands -/

open Classical in
/-- **The entries of the coupons of the expansion read at its islands**, zero at the other coupons. -/
def plusTable₀KI (k₀ : Fin (plusCore X R ex).coupons) : List ℕ → List ℕ → (routeLetters X).K.K :=
  if PlusIslandIdx X R ex k₀ then (plusCore X R ex).couponTable k₀ else fun _ _ => 0

/-- **The datum of the expansion with the coupons not read at its islands set to zero.** -/
def plusCoreKI : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
    (routeTable X R).alphabet.dim :=
  evenDatumWithTable (plusCore X R ex) (plusTable₀KI X R ex)

theorem plusCoreKI_entries_range : ∀ z ∈ (plusCoreKI X R ex).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN := routeNameCarriers_range X R
  intro z hz
  exact oldFrameDatumAt_entries_mem (plusCoreKI X R ex).resolution (2 * (routeKeyData X R).names.length)
    (plusCoreKI X R ex).dim (plusCoreKI X R ex).letterCarrier dualAt (plusCoreKI X R ex).inputs
    (plusCoreKI X R ex).letterReader (routeRange X) (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

theorem plusCoreKI_rangeSection : ∀ z ∈ (plusCoreKI X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (plusCoreKI_entries_range X R ex z hz)

attribute [local irreducible] plusCore

/-- **The coupons of the datum of the islands are zero or bank members**: a coupon read at the islands has the words
and entries of the coupon of the expansion (`plusIslandIdx_mem`), the others are zero. -/
theorem plusCoreKI_couponsMem :
    (plusCoreKI X R ex).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (plusFamilyPl X R ex)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) := by
  classical
  have hplaced := routeNamePl₀_placedAs X R
  intro k
  by_cases hk : PlusIslandIdx X R ex k
  · have ht : (plusCoreKI X R ex).couponTable k = (plusCore X R ex).couponTable k := by
      show (if PlusIslandIdx X R ex k then (plusCore X R ex).couponTable k else fun _ _ => 0) = _
      rw [ite_eq_left hk]
    have hw : (plusCoreKI X R ex).couponWords k = (plusCore X R ex).couponWords k := rfl
    have hdim : ∀ a : Letter, (plusCoreKI X R ex).fullDim 𝐟 𝐜 (some ((plusCoreKI X R ex).lo a)) =
        (plusCore X R ex).fullDim 𝐟 𝐜 (some ((plusCore X R ex).lo a)) := fun a =>
      ((plusCoreKI X R ex).dim_lo_canon a).trans ((plusCore X R ex).dim_lo_canon a).symm
    have TR := (plusCore X R ex).couponMem_transfer D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (plusCoreKI X R ex) (plusCore_rangeSection X R ex) (plusCoreKI_rangeSection X R ex) (plusFamilyPl X R ex)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) (plusFamilyPl X R ex)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k k
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (fun a _ => physicalLetter_named (plusCoreKI X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (fun a _ => physicalLetter_named (plusCoreKI X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (by rw [hw]) (by rw [hw]) (by rw [hw]) (by rw [hw]) (fun _ _ => by rw [hw]) (fun _ _ => by rw [hw])
      (by rw [hw]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun a _ => hdim a)))
      (by rw [hw]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun a _ => hdim a)))
      (fun o i => by rw [ht])
    rcases plusIslandIdx_mem X R ex k hk with h | h
    · exact Or.inl (TR.1 h)
    · exact Or.inr (TR.2 h)
  · refine Or.inl ((plusCoreKI X R ex).alphRead_coupon_eq_zero 𝐟 𝐜 (plusCoreKI_rangeSection X R ex) k fun o i => ?_)
    show (if PlusIslandIdx X R ex k then (plusCore X R ex).couponTable k else fun _ _ => 0) o i = 0
    rw [ite_eq_right hk]

/-- The entries of the coupons of the typed datum of the islands. -/
abbrev plusTypedTableKI : Fin 𝐧𝐓 → List ℕ → List ℕ → (routeLetters X).K.K := fun c =>
  typedCouponTable (plusTable₀KI X R ex)
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c)

/-- **The typed datum of the islands of the expansion**: the typed coupons of `plusCoreKI`, with the coupon count and
the words of the typed datum of the expansion. -/
abbrev plusTDKI : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding
    (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names) (typedDimOf (routeTable X R).alphabet.dim) :=
  typedRouteAt X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTableKI X R ex) (plusCore X R ex).table_algebraic

theorem plusCoreKI_coupons : (plusCoreKI X R ex).coupons = (plusCore X R ex).coupons := by
  unfold plusCoreKI evenDatumWithTable
  rfl

theorem plusTypedCouponsOfKI : TypedCouponsOf (plusTDKI X R ex) 𝐬 (plusCoreKI X R ex) where
  coupons := (card_typedCoupon_congr X R (plusCoreKI_coupons X R ex)).trans
    (typedRouteAt_coupons X R _ _ _ _).symm
  words _ := rfl
  table _ := rfl

theorem plusTDKI_entries_range : ∀ z ∈ (plusTDKI X R ex).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN : ∀ i, NameCarriers.EntriesIn (routeRange X) (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R) i) :=
    fun _ => LabelledName.typed_entriesIn _ _ (routeLabelledName_range X R _ _) _
  intro z hz
  exact oldFrameDatumAt_entries_mem (plusTDKI X R ex).resolution
    (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) (plusTDKI X R ex).dim
    (plusTDKI X R ex).letterCarrier dualAt (plusTDKI X R ex).inputs (plusTDKI X R ex).letterReader (routeRange X)
    (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

theorem plusTDKI_rangeSection : ∀ z ∈ (plusTDKI X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (plusTDKI_entries_range X R ex z hz)

/-! ## The coupon matrix of the islands -/

/-- **The coupon matrix of the islands of the expansion**: the matrices of the untyped signature of the datum of the
islands, on the untyped signature of the datum of the expansion. -/
def plusMatP : ∀ k : Fin (routeSignature (plusCore X R ex) 𝐟 𝐜).coupons,
    Matrix (WordIdx (plusCore X R ex).dim ((routeSignature (plusCore X R ex) 𝐟 𝐜).output k))
      (WordIdx (plusCore X R ex).dim ((routeSignature (plusCore X R ex) 𝐟 𝐜).input k)) (routeLetters X).K.K :=
  routeMat (plusCoreKI X R ex) 𝐟 𝐜

/-- **The coupon matrix of the islands is that of the expansion at the coupons of the islands and at the genuine cups
and caps.** -/
theorem plusMatP_keeps (k : Fin (routeSignature (plusCore X R ex) 𝐟 𝐜).coupons)
    (hk : ∀ h : k.val < (plusCore X R ex).coupons, PlusIslandIdx X R ex ⟨k.val, h⟩) :
    plusMatP X R ex k = routeMat (plusCore X R ex) 𝐟 𝐜 k :=
  routeMat_evenDatumWithTable (plusCore X R ex) (plusTable₀KI X R ex) (plusCore_rangeSection X R ex)
    (plusCoreKI_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) k fun h => by
      classical
      show (if PlusIslandIdx X R ex ⟨k.val, h⟩ then (plusCore X R ex).couponTable ⟨k.val, h⟩ else fun _ _ => 0) = _
      rw [ite_eq_left (hk h)]

/-! ## The bank -/

/-- **The probe rows at the lifts at the coupon matrix of the islands lie in one finite bank** (Section 14.10, 'The
table'; Lemma 14.43): at a finite raw type of the cyclic presentation, the probe rows at the
lifts of the typed datum of the expansion, at the coupon matrix of the islands `plusMatP`, the twists of the expansion
and its lines, at the input words of length at most `N`, lie in one finite bank. -/
theorem plusIslandProbeRowBankL (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType) (N : ℕ) :
    (𝐓𝐋𝐔).ProbeRowBankL (plusMatP X R ex) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex) N := by
  have hcm := typedRouteAt_couponsMem X R _ _ _ _ (plusTypedCouponsOfKI X R ex) (plusCoreKI_rangeSection X R ex)
    (plusTDKI_rangeSection X R ex) (plusFamilyPl X R ex) (plusCoreKI_couponsMem X R ex)
  exact typedRouteAt_twistedProbeRowBankL X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTable X R ex)
    (plusCore X R ex).table_algebraic (plusTypedTableKI X R ex) (plusCoreKI X R ex) (plusTypedCouponsOfKI X R ex)
    (plusCoreKI_rangeSection X R ex) (plusTDKI_rangeSection X R ex) Cp finite hcm (plusMLs X R ex)
    (A := plusTwist X R ex)
    (embMat_typedTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R) 𝐧𝐓 (plusTypedWords X R ex)
      (plusTypedTable X R ex) (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))
    (plusTwist_laws X R ex) (𝐫𝐝) (𝐡𝐫) N

end SymPlGH.Paper.Section14Record
