module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandLive
public import SymPlGH.Paper.Section14RecordKitTypes
public import SymPlGH.Even.Direct.Route.RouteChartsUnlisted
public import SymPlGH.Paper.Section14RecordPlusEntryKitForced
public import SymPlGH.Paper.Section14RecordKitDetachedReadsTree

/-!
# The decoder coupon of a listed readout at the route (Section 14.10)

The decoder coupon of the label of a listed readout of the kit of the route, read from the empty word, has the string
of the readout wire followed by the strand of its side as its target (`kitDec_output`): the key of the label from the
empty word is listed at a type of a decoder (no island label is a decoder, so no closure type intervenes), and a decoder
has one type, the string of its readout wire followed by the strand.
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

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

theorem decoderTypes_subsingleton (l : ℕ) {t t' : Word × Word}
    (ht : t ∈ (routeTableInputs X).decoderTypes l) (ht' : t' ∈ (routeTableInputs X).decoderTypes l) : t = t' := by
  revert ht ht'
  unfold EvenTableInputs.decoderTypes
  split <;> simp_all

/-- **The decoder coupon of a listed readout of the kit of the route** has the string of the readout wire followed by
the strand of its side as its target. -/
theorem kitDec_output (s : Bool) {d : ℕ} (hd : d ∈ (routeBlocks X).decs s)
    {kd : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (h : kitDec X (routeBlocks X) (routeBanks X) ((routeBlocks X).label s d) = some kd) :
    (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output kd =
      ((routeBlocks X).wl ((routeBlocks X).block s d) ++ [((𝕋).L.strand s, false)]).map
        (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) := by
  obtain ⟨v, hmem, hk⟩ := kitDec_eq_some X (routeBlocks X) (routeBanks X) h
  have hout := (oldAt_words X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) hk).2
  rw [hout]
  have hl := (routeBlocks X).labelMem s d hd
  have hold : (routeBlocks X).label s d ∉ (𝕋).oldLabels := by
    obtain ⟨x, hx, hxe⟩ := (TableLabel.mem_numbersWhere _ _).mp hl
    rw [← hxe]
    exact TableLabel.not_mem_numbersWhere_of (EvenTableInputs.decoder_not_old) (hxe ▸ hl)
  rw [mem_keys_occ] at hmem
  have hty := hmem.2
  unfold routeTypes at hty
  rw [ite_eq_right hold] at hty
  have hcl : closureTypes (𝕋) (𝕋).islandLabel (routeChartTypes X (routeTyping X)) ((routeBlocks X).label s d) = [] :=
    closureTypes_eq_nil fun s' ch _ he => ((𝕋).islandLabel_apart _).2.2.2.2.2.2 s |>.2.1 (he ▸ hl)
  simp only [routeKeyData, RouteKeyData.withClosures, RouteKeyData.withDecoders, routeKeyData₀, hcl,
    List.append_nil, List.nil_append, decoderTypesAt_of_mem hl] at hty
  have := decoderTypes_subsingleton X _ hty (routeBlocks_labelTyped X s hd)
  simp only [Prod.mk.injEq] at this
  show (v.map _) = _
  rw [this.2]

section Forced

variable (B : KitBlocks X) (V : KitBanks B)

theorem kit_output_ne_colour {kk : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons} {Zw W : Word}
    (hZ : ∀ z ∈ Zw, z.1 ∈ (𝕋).oldLetters) (hW : ∀ w ∈ W, ∃ s, w.1 = (𝕋).L.strand s) (hne : W ≠ [])
    (h₁ : (plusRD X (routeTyping X) (kitExtra X B V)).signature.output kk =
      Zw.map (plusLo X (routeTyping X) (kitExtra X B V)))
    (h₂ : (plusRD X (routeTyping X) (kitExtra X B V)).signature.output kk =
      W.map (plusLo X (routeTyping X) (kitExtra X B V))) : False := by
  have hZn : ∀ z ∈ Zw, z.1 ∈ (κR).names := fun z hz => routeNames_old X (routeTyping X) _ (hZ z hz)
  have hWn : ∀ w ∈ W, w.1 ∈ (κR).names := fun w hw => by
    obtain ⟨s, hs⟩ := hW w hw
    rw [hs]; exact (routeStrand_names X (routeTyping X) s).1
  have he := map_lo_injOn (plusCore X (routeTyping X) (kitExtra X B V)) hZn hWn (h₁.symm.trans h₂)
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil W hne
  obtain ⟨s, hs⟩ := hW w hw
  have := hZ w (he ▸ hw)
  rw [hs] at this
  exact (routeStrand_names X (routeTyping X) s).2 this

set_option maxHeartbeats 1600000 in
/-- **No listed readout of the kit is a forced coupon.** -/
theorem kit_readout_not_forced : ∀ (s : Bool) (k : ℕ)
    (kk : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons),
    (plusCatalogue X B V).readout s k = some kk → kitForced X B V kk = false := by
  intro s k kk h
  have h' : keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s k) [kitColour X s]
      (flatLetter B.wl (B.block s k, false)) = some kk := h
  have hw := keyAt_words X (routeTyping X) (kitExtra X B V) h'
  have hZ : ∀ z ∈ flatLetter B.wl (B.block s k, false), z.1 ∈ (𝕋).oldLetters :=
    fun z hz => flatLetter_old X B _ z hz
  have hcol : ∀ (s' c : Bool), ∃ s'', (colourAt X (routeTyping X) s' c).1 = (𝕋).L.strand s'' := fun s' _ => ⟨s', rfl⟩
  unfold kitForced
  refine decide_eq_false fun hmem => ?_
  unfold kitForcedList at hmem
  obtain ⟨s', -, hs'⟩ := List.mem_flatMap.mp hmem
  rcases List.mem_append.mp hs' with hi | he
  · obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp hi
    have hiw := (plusCatalogue X B V).inclusion_words s' (b, false) kk hb
    refine kit_output_ne_colour X B V hZ (W := [colourAt X (routeTyping X) s' true, kitColour X s']) ?_ (by simp)
      hw.2 hiw.2
    intro x hx
    rcases List.mem_pair.mp hx with rfl | rfl
    · exact hcol s' true
    · exact hcol s' false
  · obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.mp he
    have hoe' : o = some kk := hoe
    subst hoe'
    rcases List.mem_cons.mp ho with ho | ho
    · have h1 := (plusCatalogue X B V).eqOne_words s' kk ho.symm
      exact kit_output_ne_colour X B V hZ (W := [kitColour X s']) (fun x hx => by
        rw [List.mem_singleton.mp hx]; exact hcol s' false) (by simp) hw.2 h1.2
    rcases List.mem_cons.mp ho with ho | ho
    · have h1 := (plusCatalogue X B V).eqDup_words s' kk ho.symm
      exact kit_output_ne_colour X B V hZ (W := [kitColour X s', kitColour X s']) (fun x hx => by
        rcases List.mem_pair.mp hx with rfl | rfl <;> exact hcol s' false) (by simp) hw.2 h1.2
    rcases List.mem_cons.mp ho with ho | ho
    · have h1 := (plusCatalogue X B V).eqTwo_words s' kk ho.symm
      have hl := congrArg List.length (hw.1.symm.trans h1.1)
      simp only [List.length_map] at hl
      change 1 = 2 at hl
      omega
    · exact absurd ho List.not_mem_nil

set_option maxHeartbeats 1600000 in
/-- **A readout of the catalogue is a listed readout of its side up to its label and its string**: some listed readout
of the side has the same label and the same wire string. -/
theorem kit_readout_listed {s : Bool} {k : ℕ} {kk : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).readout s k = some kk) :
    ∃ d ∈ B.decs s, B.label s d = B.label s k ∧ B.wl (B.block s d) = B.wl (B.block s k) := by
  have h' : keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s k) [kitColour X s]
      (flatLetter B.wl (B.block s k, false)) = some kk := h
  unfold keyAt at h'
  split_ifs at h' with hk
  have hmem : readoutKey X B s k ∈ plusKeys (𝕋) (κR) (kitExtra X B V) := hk.1
  unfold plusKeys at hmem
  simp only [List.mem_append, or_assoc] at hmem
  obtain h | h | h | h | h := hmem
  · simp [readoutKey] at h
  · simp [readoutKey] at h
  · simp [readoutKey] at h
  · simp only [List.mem_flatMap] at h
    obtain ⟨k', -, hk'⟩ := h
    split at hk' <;> simp [readoutKey] at hk'
  unfold kitExtra at h
  simp only [List.mem_append, or_assoc] at h
  obtain h | h | h | h | h | h := h
  · simp [readoutKey, transportKey] at h
  · simp [readoutKey, closureKey, closureKeyU] at h
  · simp [readoutKey, entKeys] at h
  · simp [readoutKey, gatherKeys] at h
  · simp [readoutKey, unitKey] at h
  simp only [readoutKeys, List.mem_flatMap, List.mem_map] at h
  obtain ⟨s', -, d', hd', he⟩ := h
  unfold readoutKey at he
  simp only [PlusKey.flip.injEq] at he
  obtain ⟨hl, hw, -⟩ := he
  have hcol := congrArg List.getLast? hw
  simp only [List.getLast?_append, List.getLast?_singleton] at hcol
  have hss : s' = s := by
    by_contra hne
    have := routeStrands_ne X (routeTyping X)
    cases s <;> cases s' <;> simp_all [PhysicalLabels.strand, colourAt, colourLetter]
  subst hss
  exact ⟨d', hd', hl, List.append_cancel_right hw⟩

end Forced

end SymPlGH.Paper.Section14Record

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

/-- **The decoder coupon of the label of a readout of the catalogue at the route** has the string of the readout wire
followed by the strand of its side as its target. -/
theorem kitDec_output_of_readout (s : Bool) {k : ℕ}
    {kk : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (h : (plusCatalogue X (routeBlocks X) (routeBanks X)).readout s k = some kk)
    {kd : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (hd : kitDec X (routeBlocks X) (routeBanks X) ((routeBlocks X).label s k) = some kd) :
    (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output kd =
      ((routeBlocks X).wl ((routeBlocks X).block s k) ++ [((routeTable X (routeTyping X)).L.strand s, false)]).map
        (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) := by
  obtain ⟨d, hdm, hl, hw⟩ := kit_readout_listed X (routeBlocks X) (routeBanks X) h
  rw [← hl] at hd
  rw [← hw]
  exact kitDec_output X s hdm hd

end SymPlGH.Paper.Section14Record
