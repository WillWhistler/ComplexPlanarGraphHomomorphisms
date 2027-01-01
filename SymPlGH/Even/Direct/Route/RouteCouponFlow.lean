module

public import SymPlGH.Even.Direct.Typed.TypedSelections
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted

/-!
# The coupons of the typed datum of the route carry the positions off the summed letters

Lemmas 14.13, 14.24 and 14.37 and Section 14.

At the datum of the typed names of the route every coupon carries the positions off the summed letters
(`routeTD_couponFlowS`, `typedCouponFlowS` at the route):

* every occurrence key of the route has no input word, or an input word of another length than its output word
  (`routeOcc_lengths`): the old labels are states of their words, the decoders states of their output words, and the
  closures of the charts take one letter `[Nᵛ]` to the two rails `[Aᵛ, A]`;
* the transport of a summed letter is summed (`routeSm_routeTr`): a summed letter is a strand letter, no bank
  current, so every letter transport fixes it;
* the passages of the dual rails pass a strand letter from the right.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)

/-- **Every occurrence key of the route has no input word or an input word of another length than its output
word** (Lemmas 14.13 and 14.37 and Section 14): an old label is a state of its word, a decoder a state of its output
word, and
the closure of a chart takes `[Nᵛ]` to the two rails `[Aᵛ, A]`. -/
theorem routeOcc_lengths (l : ℕ) (u v : Word) (h : CouponKey.occ l u v ∈ 𝛋.keys (T := routeTable X 𝐑)) :
    u = [] ∨ u.length ≠ v.length := by
  have h' : CouponKey.occ l u v ∈ 𝛋.occKeys (T := routeTable X 𝐑) := by
    unfold RouteKeyData.keys at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · exact h
    all_goals
      first
      | (obtain ⟨_, _, _, _, h⟩ := h; cases h)
      | (obtain ⟨_, _, h⟩ := h; cases h)
  unfold RouteKeyData.occKeys at h'
  obtain ⟨l', -, ht⟩ := List.mem_flatMap.mp h'
  obtain ⟨t, htt, he⟩ := List.mem_map.mp ht
  cases he
  unfold routeTypes at htt
  split_ifs at htt with hold
  · left
    rw [List.mem_singleton] at htt
    subst htt
    change ((routeTableInputs X).couponType l).1 = []
    unfold EvenTableInputs.couponType oldType
    split <;> rfl
  · change t ∈ ([] ++ decoderTypesAt (routeTable X 𝐑) (routeTableInputs X).decoderTypes l) ++
      closureTypes (routeTable X 𝐑) (routeTable X 𝐑).islandLabel (routeChartTypes X 𝐑) l at htt
    rcases List.mem_append.mp htt with htt | htt
    · left
      rw [List.nil_append] at htt
      unfold decoderTypesAt at htt
      split_ifs at htt
      · unfold EvenTableInputs.decoderTypes at htt
        split at htt <;> simp only [List.mem_singleton, List.not_mem_nil] at htt <;> rw [htt]
      · exact absurd htt List.not_mem_nil
    · right
      unfold closureTypes at htt
      obtain ⟨s, -, htt⟩ := List.mem_flatMap.mp htt
      obtain ⟨ch, -, htt⟩ := List.mem_flatMap.mp htt
      split_ifs at htt
      · obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp htt
        unfold closureType at hp
        split at hp
        · cases hp
          simp
        · cases hp
      · exact absurd htt List.not_mem_nil

/-- **The transport of a summed letter of the route is summed** (Lemmas 14.13 and 14.37): a summed letter is a strand
letter, which is no bank current, so the letter transports fix it. -/
theorem routeSm_routeTr (x : Letter) (M : ℕ)
    (hM : RouteCoupons.routeSm 𝛋 ((routeDatumAt X 𝐑).lo (M, false)) = true) :
    RouteCoupons.routeSm 𝛋 ((routeDatumAt X 𝐑).lo (routeTr 𝛋 x M, false)) = true := by
  rw [routeSm_lo_eq] at hM ⊢
  have hm := (mem_routeRailLetters X 𝐑).mp (of_decide_eq_true hM)
  obtain ⟨sh, hsh⟩ : ∃ sh, canonName 𝛋.names M = (routeTable X 𝐑).L.strand sh := by
    rcases hm with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hnb : (routeTable X 𝐑).L.strand sh ∉ (routeLetters X).bankLetterList := fun hb =>
    (routeStrand_names X 𝐑 sh).2 (routeBankLetter_old X 𝐑 hb)
  have hL : (routeTable X 𝐑).L.strand sh ∉ EvenTableLetters.strandBank (period := period)
      (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false :=
    fun ⟨A, hA⟩ => hnb ((routeLetters X).mem_bankLetterList.mpr ⟨false, A, hA⟩)
  have hR : (routeTable X 𝐑).L.strand sh ∉ EvenTableLetters.strandBank (period := period)
      (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true :=
    fun ⟨A, hA⟩ => hnb ((routeLetters X).mem_bankLetterList.mpr ⟨true, A, hA⟩)
  have htr : routeTr 𝛋 x M = (routeTable X 𝐑).L.strand sh := by
    unfold routeTr
    rw [hsh]
    exact (routeLetters X).letterTr_of_not_mem _ _ hL hR
  rw [htr, show canonLetter 𝛋.names ((routeTable X 𝐑).L.strand sh, false) = ((routeTable X 𝐑).L.strand sh, false) from
    Prod.ext (canonName_of_mem (routeStrand_names X 𝐑 sh).1) rfl]
  exact decide_eq_true (routeStrand_rail X 𝐑 sh false)

/-- **Every coupon of the typed datum of the route carries the positions off the summed letters**
(Lemmas 14.24 and 14.37): `typedCouponFlowS` at the route, with the occurrence keys by
`routeOcc_lengths`, the transports by
`routeSm_routeTr` and the passages of the dual rails through a strand letter. -/
theorem routeTD_couponFlowS {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    (hpos : ∀ a, 0 < ((routeTD X 𝐑).datum f conj).readerCount a) :
    CouponFlowS (typedSm 𝛋 (ClassVariant D DL DR C)) (typedCouponOut (routeTD X 𝐑) f conj hpos) :=
  typedCouponFlowS (routeTD X 𝐑) f conj (routeCouponsAt X 𝐑) (routeTypedCouponsOf X 𝐑) hpos (routeSm_routeTr X)
    (routeOcc_lengths X) fun sh _ _ => ⟨_, routeStrand_rail X 𝐑 sh true, rfl⟩

end Route

end SymPlGH.Record.Direct
