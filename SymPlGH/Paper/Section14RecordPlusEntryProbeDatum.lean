module

public import SymPlGH.Paper.Section14RecordPlusEntryProbeMembers
public import SymPlGH.Even.Direct.Route.RouteProbeRowBank

/-!
# The probe bank of the transports of the expansion exists

The typed datum of the expansion with every coupon replaced by zero except the typed coupons of the coupons read by
the transports and the retypings (`plusTDK`) has the coupon count and words, the letters, frame, readers and lines of
the typed datum of the expansion. Its coupons are zero or bank members (`plusCoreK_couponsMem`, `typedRouteAt_couponsMem`),
so its full alphabet has finite type at a finite raw type of the cyclic presentation (`typedRouteAt_rays_finite`, as at
the route), and its probe rows lie in one finite bank. On the expressions whose coupons keep their matrices its probe
rows are those of the typed datum of the expansion (`typedRouteAt_probeRowBankIn`), so the expressions of probe coupons
have a bank at the input words of length at most `3` (`plusProbeRowBankIn`, Section 14.10, 'The table'; Lemma 14.37).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator

/-- **An even datum with its coupon table replaced**: the same frame, names, readers, coupons and coupon words. -/
def evenDatumWithTable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
    (C : EvenDatumCore K' e names dimOf) (t : Fin C.coupons → List ℕ → List ℕ → K') :
    EvenDatumCore K' e names dimOf :=
  { C with couponTable := t }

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

/-! ## The typed data of the route with any coupons -/

section Typed

variable (cpn : ℕ) (words : Fin cpn → Word × Word) (table : Fin cpn → List ℕ → List ℕ → (routeLetters X).K.K)
  (alg : ∀ x, IsAlgebraic ℚ ((routeLetters X).K.complexEmbedding x))

/-- **The typed datum of the labelled names of the route on its frame with given coupons.** -/
abbrev typedRouteAt : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding
    (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names) (typedDimOf (routeTable X R).alphabet.dim) :=
  typedDatum (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R) cpn words table alg (routeActualsAt X)

/-- **The placements of the local codes at a typed datum of the route**: those of the route. -/
abbrev typedCodePl (s : (typedRouteAt X R cpn words table alg).sorts) :
    PortPlacement (localExt D.residuePalette period (routeLetters X).ι)
      ((typedRouteAt X R cpn words table alg).family.X s) :=
  ExchangeFamily.localPlacement (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C))
    period (routeLetters X).ι (routeLetters X).ι_emb s

/-- **The passages of the codes through the typed names are members** at a typed datum of the route, as at the route. -/
theorem typedRouteAt_name_passMem (i : Fin (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)
    (o : Bool) (s : (typedRouteAt X R cpn words table alg).sorts) :
    PassMem (typedCodePl X R cpn words table alg s)
      (cond o (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb i).mate
        (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb i))
      (((typedRouteAt X R cpn words table alg).carrier i o).pass s) := by
  have hn : (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1 ∈
      (routeKeyData X R).names := name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem i.isLt)
  obtain ⟨μ, hcar⟩ : ∃ μ : Equiv.Perm (ClassVariant D DL DR C),
      (typedRouteAt X R cpn words table alg).carrier i o = globalCarrier ((routeLabelledName X R _ hn).carrier o) μ :=
    ⟨_, LabelledName.typed_carrier _ _ o⟩
  have key := routeName_passMem X R (routeLetters X).ι (routeLetters X).ι_emb _ hn o
  rw [hcar]
  rcases s with v | b
  · rw [globalCarrier_pass_inl]
    exact key (.inl (μ v))
  · rw [globalCarrier_pass_inr]
    exact key (.inr b)

/-- **The coupons of a typed datum of the route are zero or bank members when its untyped coupons are**, at the placements of the codes and of the names of the route. -/
theorem typedRouteAt_couponsMem
    {C₀ : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
      (routeTable X R).alphabet.dim} (H : TypedCouponsOf (typedRouteAt X R cpn words table alg) 𝐬 C₀)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (hf : ∀ z ∈ (typedRouteAt X R cpn words table alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (codePl₀ : ∀ s, PortPlacement (localExt D.residuePalette period (routeLetters X).ι) (C₀.family.X s))
    (h₀ : C₀.CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 codePl₀
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋)) :
    (typedRouteAt X R cpn words table alg).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (typedCodePl X R cpn words table alg) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb) :=
  couponsZeroOrMem_typed C₀ (typedRouteAt X R cpn words table alg) 𝐟 𝐜 (routeNamePl₀_placedAs X R) 𝐬 H hf₀ hf
    codePl₀ (typedCodePl X R cpn words table alg) h₀

/-- **The full alphabet of a typed datum of the route has finite type** when its coupons are zero or bank members, at a finite raw type of the cyclic presentation. -/
theorem typedRouteAt_rays_finite
    (hf : ∀ z ∈ (typedRouteAt X R cpn words table alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : (typedRouteAt X R cpn words table alg).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (typedCodePl X R cpn words table alg) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)) :
    ∀ X' Y' : SymPlGH.Decision.Spaces.Word
        (Option (Fin ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).tensorsR.letters)),
      (projectiveRay ℂ '' Set.range (((typedRouteAt X R cpn words table alg).fullAlphabet 𝐟 𝐜).read' :
        SymPlGH.Decision.Spaces.Diagram _ X' Y' → _)).Finite := by
  obtain ⟨rootL, rootR, rootW, readL, readR, readW⟩ := D.exists_originalBankRootCoefficients DL DR C X.fixed
  exact (typedRouteAt X R cpn words table alg).fullAlphabet_rays_finite hf
    (fun X' Y' => typedPaletteFiniteType_coefficientExtend Cp finite (routeLetters X).ι (routeLetters X).ι_emb X' Y')
    (typedCodePl X R cpn words table alg)
    (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb) (routeTD_dim_pos X R)
    (fun s => ExchangeFamily.localMul_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left X.right X.conjK X.keep s)
    (fun s t => ExchangeFamily.localCross_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb s t)
    (fun s => ExchangeFamily.localUnit_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb s
      (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s))
    (fun a s => typedRouteAt_name_passMem X R cpn words table alg (nameOf a) (orientOf a) s)
    ((typedRouteAt X R cpn words table alg).memCoaction_of_names (typedCodePl X R cpn words table alg)
      (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (fun i o => routeName_coactionMem X R (routeLetters X).ι (routeLetters X).ι_emb rootW readW rootL readL rootR
        readR (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1
        (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem i.isLt))
        (typedLift (ClassVariant D DL DR C)
          (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).2) o))
    hcoupon


theorem typedRouteAt_coupons : (typedRouteAt X R cpn words table alg).coupons = cpn := rfl

set_option smartUnfolding false in
/-- **The probe rows of the expressions whose coupons keep their matrices lie in one finite bank** at a typed datum of
the route, when the typed datum with another table has a full alphabet of finite type. -/
theorem typedRouteAt_probeRowBankIn (table' : Fin cpn → List ℕ → List ℕ → (routeLetters X).K.K)
    (hf' : ∀ z ∈ (typedRouteAt X R cpn words table' alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (hFT' : ∀ X' Y' : SymPlGH.Decision.Spaces.Word
        (Option (Fin ((typedRouteAt X R cpn words table' alg).datum 𝐟 𝐜).tensorsR.letters)),
      (projectiveRay ℂ '' Set.range (((typedRouteAt X R cpn words table' alg).fullAlphabet 𝐟 𝐜).read' :
        SymPlGH.Decision.Spaces.Diagram _ X' Y' → _)).Finite)
    {laws : ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Laws}
    {M : MoritaLines ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize) (N : ℕ) :
    ProbeRowBankIn ML N (RecordDatum.KeepsCoupon (R := (typedRouteAt X R cpn words table alg).datum 𝐟 𝐜)
      (fun k => ((typedRouteAt X R cpn words table' alg).datum 𝐟 𝐜).coupon k)) :=
  probeRowBankIn_of_recoupon ML ((typedRouteAt X R cpn words table' alg).probeRowBank_of_fullFiniteType hf' hFT'
    (RecordDatum.laws_recoupon laws) (ML.recoupon) N)

/-- **A coupon with the same entries in the two tables keeps its matrix.** -/
theorem typedRouteAt_keeps (table' : Fin cpn → List ℕ → List ℕ → (routeLetters X).K.K)
    (hf : ∀ z ∈ (typedRouteAt X R cpn words table alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (hf' : ∀ z ∈ (typedRouteAt X R cpn words table' alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (n : Fin cpn) (hn : table' n = table n) :
    RecordDatum.KeepsCoupon (R := (typedRouteAt X R cpn words table alg).datum 𝐟 𝐜)
      (fun k => ((typedRouteAt X R cpn words table' alg).datum 𝐟 𝐜).coupon k)
      ((typedRouteAt X R cpn words table alg).tableCoupon 𝐟 𝐜 n) := by
  intro h
  funext o i
  refine ((typedRouteAt X R cpn words table' alg).coupon_entry hf' (RingHom.id _) (fun _ => rfl) n o i).trans ?_
  refine Eq.trans ?_ ((typedRouteAt X R cpn words table alg).coupon_entry hf (RingHom.id _) (fun _ => rfl) n o
    i).symm
  show (RingHom.id _) (table' n _ _) = (RingHom.id _) (table n _ _)
  rw [hn]
  rfl

end Typed

/-! ## The auxiliary datum of the expansion -/

open Classical in
/-- **The entries of the coupons of the datum of the expansion read by the transports**, zero at the other coupons. -/
def plusTable₀K (k₀ : Fin (plusCore X R ex).coupons) : List ℕ → List ℕ → (routeLetters X).K.K :=
  if PlusProbeIdx X R ex k₀ then (plusCore X R ex).couponTable k₀ else fun _ _ => 0

/-- **The datum of the expansion with the coupons not read by the transports set to zero.** -/
def plusCoreK : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
    (routeTable X R).alphabet.dim :=
  evenDatumWithTable (plusCore X R ex) (plusTable₀K X R ex)

theorem plusCoreK_entries_range : ∀ z ∈ (plusCoreK X R ex).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN := routeNameCarriers_range X R
  intro z hz
  exact oldFrameDatumAt_entries_mem (plusCoreK X R ex).resolution (2 * (routeKeyData X R).names.length)
    (plusCoreK X R ex).dim (plusCoreK X R ex).letterCarrier dualAt (plusCoreK X R ex).inputs
    (plusCoreK X R ex).letterReader (routeRange X) (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

theorem plusCoreK_rangeSection : ∀ z ∈ (plusCoreK X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (plusCoreK_entries_range X R ex z hz)

/-- The placements of the codes of the datum of the expansion: those of the route. -/
abbrev plusFamilyPl (s : (plusCore X R ex).sorts) :
    PortPlacement (localExt D.residuePalette period (routeLetters X).ι) ((plusCore X R ex).family.X s) :=
  routeFamilyPl X R s

attribute [local irreducible] plusCore

/-- The coupon count of the typed datum of the expansion. -/
local notation "𝐧𝐓" =>
  Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names)

/-- The words of the coupons of the typed datum of the expansion. -/
abbrev plusTypedWords : Fin 𝐧𝐓 → Word × Word := fun c =>
  typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c)

/-- The entries of the coupons of the typed datum of the expansion. -/
abbrev plusTypedTable : Fin 𝐧𝐓 → List ℕ → List ℕ → (routeLetters X).K.K := fun c =>
  typedCouponTable (plusCore X R ex).couponTable
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c)

/-- The entries of the coupons of the auxiliary typed datum. -/
abbrev plusTypedTableK : Fin 𝐧𝐓 → List ℕ → List ℕ → (routeLetters X).K.K := fun c =>
  typedCouponTable (plusTable₀K X R ex)
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c)

/-- **The typed datum of the expansion with the coupons not read by the transports set to zero**: the typed coupons of
`plusCoreK`, with the coupon count and the words of the typed datum of the expansion. -/
abbrev plusTDK : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding
    (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names) (typedDimOf (routeTable X R).alphabet.dim) :=
  typedRouteAt X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTableK X R ex) (plusCore X R ex).table_algebraic

theorem card_typedCoupon_congr {a b : ℕ} (h : a = b) :
    Fintype.card (TypedCoupon (ClassVariant D DL DR C) a (routeKeyData X R).names) =
      Fintype.card (TypedCoupon (ClassVariant D DL DR C) b (routeKeyData X R).names) := by
  subst h
  rfl

theorem plusCoreK_coupons : (plusCoreK X R ex).coupons = (plusCore X R ex).coupons := by
  unfold plusCoreK evenDatumWithTable
  rfl

theorem plusTypedCouponsOfK : TypedCouponsOf (plusTDK X R ex) 𝐬 (plusCoreK X R ex) where
  coupons := (card_typedCoupon_congr X R (plusCoreK_coupons X R ex)).trans
    (typedRouteAt_coupons X R _ _ _ _).symm
  words _ := rfl
  table _ := rfl

theorem plusTDK_entries_range : ∀ z ∈ (plusTDK X R ex).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN : ∀ i, NameCarriers.EntriesIn (routeRange X) (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R) i) :=
    fun _ => LabelledName.typed_entriesIn _ _ (routeLabelledName_range X R _ _) _
  intro z hz
  exact oldFrameDatumAt_entries_mem (plusTDK X R ex).resolution
    (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) (plusTDK X R ex).dim
    (plusTDK X R ex).letterCarrier dualAt (plusTDK X R ex).inputs (plusTDK X R ex).letterReader (routeRange X)
    (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

theorem plusTDK_rangeSection : ∀ z ∈ (plusTDK X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (plusTDK_entries_range X R ex z hz)

/-- **The coupons of the auxiliary datum of the expansion are zero or bank members**: a coupon read by the transports
has the words and entries of the coupon of the expansion (`plusProbeIdx_mem`), the others are zero. -/
theorem plusCoreK_couponsMem :
    (plusCoreK X R ex).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (plusFamilyPl X R ex)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) := by
  classical
  have hplaced := routeNamePl₀_placedAs X R
  intro k
  by_cases hk : PlusProbeIdx X R ex k
  · have ht : (plusCoreK X R ex).couponTable k = (plusCore X R ex).couponTable k := by
      show (if PlusProbeIdx X R ex k then (plusCore X R ex).couponTable k else fun _ _ => 0) = _
      rw [if_pos hk]
    have hw : (plusCoreK X R ex).couponWords k = (plusCore X R ex).couponWords k := rfl
    have hdim : ∀ a : Letter, (plusCoreK X R ex).fullDim 𝐟 𝐜 (some ((plusCoreK X R ex).lo a)) =
        (plusCore X R ex).fullDim 𝐟 𝐜 (some ((plusCore X R ex).lo a)) := fun a =>
      ((plusCoreK X R ex).dim_lo_canon a).trans ((plusCore X R ex).dim_lo_canon a).symm
    have TR := (plusCore X R ex).couponMem_transfer D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (plusCoreK X R ex) (plusCore_rangeSection X R ex) (plusCoreK_rangeSection X R ex) (plusFamilyPl X R ex)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) (plusFamilyPl X R ex)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k k
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (fun a _ => physicalLetter_named (plusCoreK X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (fun a _ => physicalLetter_named (plusCoreK X R ex) 𝐟 𝐜 hplaced (plusFamilyPl X R ex) a)
      (by rw [hw]) (by rw [hw]) (by rw [hw]) (by rw [hw]) (fun _ _ => by rw [hw]) (fun _ _ => by rw [hw])
      (by rw [hw]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun a _ => hdim a)))
      (by rw [hw]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun a _ => hdim a)))
      (fun o i => by rw [ht])
    rcases plusProbeIdx_mem X R ex k hk with h | h
    · exact Or.inl (TR.1 h)
    · exact Or.inr (TR.2 h)
  · refine Or.inl ((plusCoreK X R ex).alphRead_coupon_eq_zero 𝐟 𝐜 (plusCoreK_rangeSection X R ex) k fun o i => ?_)
    show (if PlusProbeIdx X R ex k then (plusCore X R ex).couponTable k else fun _ _ => 0) o i = 0
    rw [if_neg hk]

/-- **The probe coupons keep their matrices in the auxiliary typed datum.** -/
theorem plusProbeCoupon_keeps (k : Fin (plusTDatum X R ex).signature.coupons) (hk : PlusProbeCoupon X R ex k) :
    RecordDatum.KeepsCoupon (R := (typedRouteAt X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTable X R ex)
      (plusCore X R ex).table_algebraic).datum 𝐟 𝐜) (fun k => ((plusTDK X R ex).datum 𝐟 𝐜).coupon k) k := by
  classical
  rcases hk with hle | ⟨k₀, ρ, hidx, rfl⟩
  · exact fun h => absurd h (Nat.not_lt.mpr hle)
  · refine typedRouteAt_keeps X R _ _ _ _ (plusTypedTableK X R ex) (plusTD_rangeSection X R ex)
      (plusTDK_rangeSection X R ex) _ ?_
    have hc : typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names
        ((plusTypedCouponsOf X R ex).num (.inl (k₀, ρ))) = .inl (k₀, ρ) := by
      simp only [TypedCouponsOf.num]
      exact Equiv.apply_symm_apply _ _
    show typedCouponTable (plusTable₀K X R ex) _ = typedCouponTable (plusCore X R ex).couponTable _
    rw [hc]
    show (if PlusProbeIdx X R ex k₀ then (plusCore X R ex).couponTable k₀ else fun _ _ => 0) = _
    rw [if_pos hidx]
    rfl

/-- **The probe bank of the transports of the expansion exists** (Section 14.10, 'The table'; Lemma 14.37): at a finite
raw type of the cyclic presentation, the probe rows of the expressions of probe coupons of the typed datum of the
expansion at the input words of length at most `3` lie in one finite bank. -/
theorem plusProbeRowBankIn (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType) :
    ProbeRowBankIn (plusMLs X R ex) 3 (PlusProbeCoupon X R ex) := by
  have hcm := typedRouteAt_couponsMem X R _ _ _ _ (plusTypedCouponsOfK X R ex) (plusCoreK_rangeSection X R ex)
    (plusTDK_rangeSection X R ex) (plusFamilyPl X R ex) (plusCoreK_couponsMem X R ex)
  have hFT := typedRouteAt_rays_finite X R _ _ _ _ (plusTDK_rangeSection X R ex) Cp finite hcm
  exact probeRowBankIn_of_imp (plusProbeCoupon_keeps X R ex)
    (typedRouteAt_probeRowBankIn X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTable X R ex)
      (plusCore X R ex).table_algebraic (plusTypedTableK X R ex) (plusTDK_rangeSection X R ex) hFT (plusMLs X R ex) 3)

end SymPlGH.Paper.Section14Record
