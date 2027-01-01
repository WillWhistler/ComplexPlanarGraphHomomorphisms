module

public import SymPlGH.Paper.Section14RecordPlusDatumBendMembers
public import SymPlGH.Paper.Section14RecordKitGatherReal
public import SymPlGH.Even.Direct.Route.RouteExtraKeys

/-!
# The bent states of the expansion are zero or bank members

Every occurrence of the route catalogue on the empty input is a realisable state on a word of old letters and strands
(`occState_realisable`): an old coupon at its type (Lemma 14.21), or a decoder at its type, actual there (the field
decoders by the choice of the inputs of the seed, the decoders of the bank currents and the constant decoders by the
bent duplication and the unit state of the strand); a closure has a nonempty input. So every bend of such a state
along a split of its word, its leading letters or its last letters bent to the input, is zero or a bank member, and so
is its adjoint (`plusBend_mem`, Section 14.10, 'The expansion of the closed diagram').
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Exist (SeedCat)
open scoped BigOperators Matrix

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)
/-- The key data of the route at its typing. -/
local notation "κR" => routeKeyData X (routeTyping X)

/-- **A decoder of the route is actual at its types**, on old letters and strands. -/
theorem routeDecoder_actualAt (s : Bool) (l : ℕ) (hl : l ∈ (𝕋).decoders s) (t : Word × Word)
    (ht : t ∈ (routeTableInputs X).decoderTypes l) :
    (𝕋).ActualAt D.residuePalette (routeLetters X).ι (routeLetters X).fine (routeLetters X).embed
        (routeLetters X).current l t ∧
      ∀ a ∈ t.1 ++ t.2, a.1 ∈ (𝕋).oldLetters ∨ ∃ s, a.1 = (𝕋).L.strand s := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  have hstr : ∀ s', ((routeLetters X).strandLetter s', false).1 = (𝕋).L.strand s' :=
    fun s' => (fit.strand s').symm
  have hl' : l ∈ TableLabel.numbersWhere
      (TableLabel.IsDecoder (Bank := TableBank DL DR) (St := NormalState D period) (Cat := SeedCat D period) s) := hl
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl'
  cases x with
  | fieldDecoder s' m =>
    rw [(routeTableInputs X).decoderTypes_fieldDecoder, List.mem_singleton] at ht
    subst ht
    refine ⟨(routeInputs_spec X (routeTyping X)).1 s' m, ?_⟩
    intro a ha
    simp only [List.nil_append, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨b, hb, hab⟩ := mem_dualWord_fst ha
      exact Or.inl (hab ▸ ((routeDD X) s' m).old b hb)
    · exact Or.inr ⟨s', hstr s'⟩
  | vacuumDecoder s' M =>
    rw [(routeTableInputs X).decoderTypes_vacuumDecoder, List.mem_singleton] at ht
    subst ht
    refine ⟨(routeTableInputs X).vacuumDecoder_actualAt (𝕋) fit rfl (fun _ => rfl) s' M, ?_⟩
    intro a ha
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ((routeLetters X).bankKey_mem s' M)
    · exact Or.inr ⟨s', hstr s'⟩
  | unitDecoder s' =>
    rw [(routeTableInputs X).decoderTypes_unitDecoder, List.mem_singleton] at ht
    subst ht
    refine ⟨(routeTableInputs X).unitDecoder_actualAt (𝕋) fit rfl (fun _ => rfl) s', ?_⟩
    intro a ha
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact Or.inr ⟨s', hstr s'⟩
  | _ => simp [TableLabel.IsDecoder] at hx

theorem railLetters_of_cases {n : ℕ} (h : n ∈ (𝕋).oldLetters ∨ ∃ s, n = (𝕋).L.strand s) : n ∈ railLetters X := by
  rcases h with h | ⟨s, rfl⟩
  · exact List.mem_append_left _ h
  · exact (routeRailCoords X).strand s

/-- **Every occurrence of the route catalogue on the empty input is a realisable state** on a word of old letters and
strands (Lemmas 14.13 and 14.21): an old coupon at its type, or a decoder at its type; a closure has a nonempty input. -/
theorem occState_realisable {l : ℕ} {w : Word} (h : CouponKey.occ l [] w ∈ (κR).keys (T := 𝕋)) :
    (∀ a ∈ w, a.1 ∈ railLetters X) ∧ IsRealisableMap X [] w ((𝕋).alphabet.coupon l [] w) := by
  obtain ⟨-, ht⟩ := (mem_keys_occ (κR)).mp h
  unfold routeTypes at ht
  by_cases ho : l ∈ (𝕋).oldLabels
  · rw [ite_eq_left ho, List.mem_singleton] at ht
    have hlet := ((routeActualFor X (routeTyping X)).typeLetters l ho).2
    have hw : ((routeTableInputs X).couponType l).2 = w := (congrArg Prod.snd ht).symm
    rw [hw] at hlet
    exact ⟨fun a ha => List.mem_append_left _ (hlet a ha), Section14RecordKit.isRealisableMap_oldLabel ho [] w⟩
  · rw [ite_eq_right ho] at ht
    have ht' : (([] : Word), w) ∈ decoderTypesAt (𝕋) (routeTableInputs X).decoderTypes l ∨
        (([] : Word), w) ∈ closureTypes (𝕋) (𝕋).islandLabel (routeChartTypes X (routeTyping X)) l := by
      have h' := ht
      change (([] : Word), w) ∈ ([] ++ decoderTypesAt (𝕋) (routeTableInputs X).decoderTypes l) ++
        closureTypes (𝕋) (𝕋).islandLabel (routeChartTypes X (routeTyping X)) l at h'
      rw [List.nil_append, List.mem_append] at h'
      exact h'
    rcases ht' with hd | hcl
    · unfold decoderTypesAt at hd
      by_cases hdl : l ∈ decoderLabels (𝕋)
      · rw [ite_eq_left hdl] at hd
        obtain ⟨s, hs⟩ : ∃ s, l ∈ (𝕋).decoders s := by
          rcases List.mem_append.mp hdl with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨hact, hlet⟩ := routeDecoder_actualAt X s l hs _ hd
        have hW : ∀ a ∈ w, a.1 ∈ railLetters X := fun a ha => railLetters_of_cases X (hlet a (by simpa using ha))
        exact ⟨hW, Or.inl (hact.rangeMap (routeRailCoords X) (by simp) hW)⟩
      · rw [ite_eq_right hdl] at hd
        exact absurd hd List.not_mem_nil
    · obtain ⟨s, M, -, e⟩ := routeClosure_type hcl
      exact absurd (congrArg Prod.fst e) (by simp)

set_option maxHeartbeats 800000 in
/-- **A bend of a state of the route catalogue, or its adjoint, is zero or a bank member** (Section 14.10, 'The
expansion of the closed diagram'): the leading letters or the last letters of the word of a realisable state bent to
the input are realisable; the adjoint by the closure of the bank under adjoints. -/
theorem plusBend_mem (l : ℕ) (w : Word) (n : ℕ) (left adj : Bool)
    (hocc : CouponKey.occ l [] w ∈ (κR).occKeys (T := 𝕋)) (hn : n ≤ w.length)
    (k : Fin (plusCore X (routeTyping X) ex).coupons)
    (hw : (plusCore X (routeTyping X) ex).couponWords k = plusWords (𝕋) (κR) (.bend l w n left adj))
    (ht : (plusCore X (routeTyping X) ex).couponTable k = plusTable (𝕋) (κR) (.bend l w n left adj)) :
    ((plusCore X (routeTyping X) ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X (routeTyping X) ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X))
        (namePl D.residuePalette (routeLetters X).ι period (routeNamePl₀ X (routeTyping X) (routeLetters X).ι
          (routeLetters X).ι_emb)) k := by
  have hkeys : CouponKey.occ l [] w ∈ (κR).keys (T := 𝕋) := by
    unfold RouteKeyData.keys
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hocc))))
  obtain ⟨hlet, hreal⟩ := occState_realisable X hkeys
  have hreal' : IsRealisableMap X [] (w.take n ++ w.drop n) ((𝕋).alphabet.coupon l [] w) := by
    rw [List.take_append_drop]; exact hreal
  have hT : ∀ a ∈ w.take n, a.1 ∈ railLetters X := fun a ha => hlet a (List.mem_of_mem_take ha)
  have hD : ∀ a ∈ w.drop n, a.1 ∈ railLetters X := fun a ha => hlet a (List.mem_of_mem_drop ha)
  have base : ∀ (left : Bool) (k : Fin (plusCore X (routeTyping X) ex).coupons),
      (plusCore X (routeTyping X) ex).couponWords k = plusWords (𝕋) (κR) (.bend l w n left false) →
      (plusCore X (routeTyping X) ex).couponTable k = plusTable (𝕋) (κR) (.bend l w n left false) →
      ((plusCore X (routeTyping X) ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
        (plusCore X (routeTyping X) ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
          (routeFamilyPl X (routeTyping X))
          (namePl D.residuePalette (routeLetters X).ι period (routeNamePl₀ X (routeTyping X) (routeLetters X).ι
            (routeLetters X).ι_emb)) k := by
    intro left k hw ht
    cases left
    · exact plusMem_of_realisable X ex k (U := WordNode.dualWord (w.drop n)) (V := w.take n) (by rw [hw]; rfl)
        (dualWord_railLetters hD) hT (isRealisableMap_bendRight hT hD hreal') fun o i _ _ => by rw [ht]; rfl
    · exact plusMem_of_realisable X ex k (U := WordNode.dualWord (w.take n)) (V := w.drop n) (by rw [hw]; rfl)
        (dualWord_railLetters hT) hD (isRealisableMap_bendLeft hT hD hreal') fun o i _ _ => by rw [ht]; rfl
  cases adj
  · exact base left k hw ht
  · have hk₀ := bend_mem_plusKeys (𝕋) (κR) ex hocc hn left false
    refine plusAdjoint_mem X (routeTyping X) ex (plusKeyIdx X (routeTyping X) ex _ hk₀) k ?_ (fun o i => ?_)
      (base left _ (plusKeyIdx_words X (routeTyping X) ex _ hk₀) (plusKeyIdx_table X (routeTyping X) ex _ hk₀))
    · rw [hw, plusKeyIdx_words]
      cases left <;> rfl
    · rw [ht, plusKeyIdx_table]
      cases left <;> rfl

end Route

end SymPlGH.Paper.Section14Record
