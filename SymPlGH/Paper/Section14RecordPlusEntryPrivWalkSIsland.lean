module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsWords

/-!
# The data of the island cores of `D⁺` at the kit (Section 14.10)

The data of the island cores of the private expression of an entry of `D⁺` at the kit (`plusIslandC`): the label
classes of the island cores of the route, the gate family of the strips of `D⁺` with its laws at the lifts and forced
at the typed datum of `D⁺`, the strip entries of the island table as read gates of their strip words, the forced
entries, the entries determined by their datum words, the closure, local and leaf entries of the kit and the bound of
the ports. A strip label is no transport label (`plusIslandC_strip_ne_trLabel`), the labels of the kit have their
classes (`plusIslandC_closeL_labCl`, `plusIslandC_localL_labCu`, `plusIslandC_localL_labDp`,
`plusIslandC_stripL_labSl`, `plusIslandC_leafL_labDl`), and the gate law of the strips holds at the coupon outputs
off the summed letters (`plusIslandC_gateMid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))

attribute [local irreducible] plusCore in
/-- **The data of the island cores of `D⁺` at the kit**: over the island table of the probes `plusIslandTableI`, at no state. -/
def plusIslandC (NT : NodeTables (plusRD X (𝐑) (𝐱)).signature) :
    RouteIslandC (plusCore X (𝐑) (𝐱)) (plusTD X (𝐑) (𝐱)) 𝐟 𝐜 (routePerm X) (plusTD_laws X (𝐑) (𝐱))
      (plusTwist X (𝐑) (𝐱)) (plusML X (𝐑) (𝐱)) (routeRail X) (plusIslandTableI X B V) (𝕋) NT ∅ where
  closeL := coreCloseL (𝐤)
  localL := coreLocalL (𝐤)
  stripL := coreStripL (𝐤)
  leafL := coreLeafL (𝐤)
  strip_disj := coreStrip_disj _
  leaf_disj := coreLeaf_disj _
  far := farOf (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
  dualL := dualOf (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
  nextPort := portNext (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
    (SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋))
  gate := plusStripGate X (𝐑) (𝐱)
  leg P := P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)
  good := coreGood (𝕋)
  ℓ₀ := (𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))
  line_ℓ₀ := plusML_lineOld X (𝐑) (𝐱) 1 _ (by
    show (untypedLetter ((routeDatumAt X (𝐑)).lo (0, false))).1 ∈ (𝕋).oldLetters
    have h0 : 0 ∈ (𝕋).oldLetters := List.mem_range.mpr (routeOldLetters_pos X)
    rw [untypedLetter_lo (routeDatumAt X (𝐑)) (routeNames_old X (𝐑) _ h0)]
    exact h0)
  gateLaws := plusGateLaws X (𝐑) (𝐱)
  gateForced := plusStripGate_forced X (𝐑) (𝐱)
  stripOf := coreStripOf (loD (routeDatumAt X (𝐑)) 𝐟 𝐜) (𝐤)
  strip := plusIslandTableI_stripEntry X B V
  forced := plusIslandI_forced X B V
  datumWords := plusIslandI_datumWords X B V
  closed := plusIslandI_closed X B V
  locals := plusIslandI_locals X B V
  locals_mem := plusIslandI_locals_mem X B V
  Zs := plusIslandI_Zs X B
  leafEntries := plusIslandI_leafEntries X B
  leafEntries_mem := plusIslandI_leafEntries_mem X B V
  K := coreK (plusIslandI_Zs X B)
  one_le_K := one_le_coreK _
  K_leg P hP := by
    have h3 : P.length = 3 := by
      simp only [SymPlGH.Record.Direct.legPorts, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> simp [legW, enlargedLegWord]
    unfold coreK
    omega
  K_leaf := coreK_leaf _
  hout := plusIslandI_hout X B V _
  leafWords := fun _ hp => hp.elim

variable (NT : NodeTables (plusRD X (𝐑) (𝐱)).signature)

/-- **A strip label of the island data of `D⁺` is no transport label.** -/
theorem plusIslandC_strip_ne_trLabel (l : ℕ) (hl : (plusIslandC X B V NT).stripL l = true) : l ≠ plusTrLabel X (𝐑) :=
  plusStripL_ne_trLabel X l hl

/-- The unit of the enlarged COPY of a side is a local label. -/
theorem plusIslandC_localL_labCu (s : Bool) :
    (plusIslandC X B V NT).localL (coreLabel (𝕋) (𝕋).islandLabel (.cu s)) = true := by
  show coreLocalL (𝐤) _ = true
  unfold coreLocalL
  rw [routeCoreOf_coreLabel (routeCoreNodup X (𝐑)) (by cases s <;> simp [coreKinds])]

/-- The split of the enlarged COPY of a side is a local label. -/
theorem plusIslandC_localL_labDp (s : Bool) :
    (plusIslandC X B V NT).localL (coreLabel (𝕋) (𝕋).islandLabel (.dp s)) = true := by
  show coreLocalL (𝐤) _ = true
  unfold coreLocalL
  rw [routeCoreOf_coreLabel (routeCoreNodup X (𝐑)) (by cases s <;> simp [coreKinds])]

/-- The enlarged strip of a side is a strip label. -/
theorem plusIslandC_stripL_labSl (s : Bool) :
    (plusIslandC X B V NT).stripL (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = true := by
  show coreStripL (𝐤) _ = true
  unfold coreStripL
  rw [routeCoreOf_coreLabel (routeCoreNodup X (𝐑)) (by cases s <;> simp [coreKinds])]

/-- The enlarged leaf of a side is a leaf label. -/
theorem plusIslandC_leafL_labDl (s : Bool) :
    (plusIslandC X B V NT).leafL (coreLabel (𝕋) (𝕋).islandLabel (.dl s)) = true := by
  show coreLeafL (𝐤) _ = true
  unfold coreLeafL
  rw [routeCoreOf_coreLabel (routeCoreNodup X (𝐑)) (by cases s <;> simp [coreKinds])]

/-- The closure of the chart of the vacuum of a bank wire is a closure label. -/
theorem plusIslandC_closeL_labCl (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    (plusIslandC X B V NT).closeL (kitCloseLabel X B V s b) = true :=
  kitCloseLabel_closeL X B V s hb

/-- **The gate law of the strips of the island data of `D⁺` at the coupon outputs off the summed letters** (the hypothesis `GateMid` of `RouteIslandC.stripOP_run_sel`). -/
theorem plusIslandC_gateMid :
    (plusIslandC X B V NT).GateMid (plusTypedImage X (𝐑) (𝐱)) (plusCouponOutS X (𝐑) (𝐱))
      (fun a => (plusRD X (𝐑) (𝐱)).readerCount a)
      (fun l a => plusTD_readerCount_lifted X (𝐑) (𝐱) 𝐟 𝐜 (routePerm X) l a) (routeUntyped X (𝐑))
      (fun b => (plusUntyped_readerCountT X (𝐑) (𝐱) b).symm) :=
  RouteIslandC.gateMid_congr (plusIslandC X B V NT) (plusTypedImage X (𝐑) (𝐱)) _ _ _ _
    (kindCouponOut (plusTDatum X (𝐑) (𝐱)) (plusTD_readerCount_posT X (𝐑) (𝐱))) (plusCouponOutS X (𝐑) (𝐱))
    (fun a _ P _ => plusStripGate_couponsKind X (𝐑) (𝐱) a P)
    (RouteIslandC.gateMid_of_gateMidL (plusTwist_unit X (𝐑) (𝐱)) (plusUntyped_loT X (𝐑) (𝐱))
      (RouteIslandC.gateMidL_of_stripGate (routeNames_nodup X (𝐑)) (plusRotIdx X (𝐑) (𝐱)) (plusRotIn X (𝐑) (𝐱))
        (plusRotOut X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
        (fun sh => (routeStrand_names X (𝐑) sh).1)
        (fun sh => tablePerm_of_not_old X (routeStrand_names X (𝐑) sh).2 true) (plusUntyped_loT X (𝐑) (𝐱))
        (fun _ h => h) (fun _ _ _ => rfl)))

end SymPlGH.Paper.Section14Record
