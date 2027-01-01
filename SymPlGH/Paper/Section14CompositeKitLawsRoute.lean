module

public import SymPlGH.Paper.Section14CompositeKitLaws

/-!
# The laws of the kit for the discs of the transports at the route (Section 14.10, Lemma 14.43)

At the kit of the route the crossings of the colour and of the dual colour with a concatenation of strings of old
letters are the crossings with the parts, one after the other (`route_crossAppend`): the entries of both are the
blocks of the passage of the strand (`crossRight1V_f`, `crossDualV_f`), and the block of a concatenation is the
product of the blocks (`wordBlock_append`). The law of `β` through the crossings of the colour holds (`recordKit_betaLaw`): the inverse
transport of the kit at a bank wire is the bent transport to the bank wire of the transported current
(`recordKit_bent`), and there the composite through the crossings is the bent transport (`betaInvRV_eqOn_bend`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14Composite
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)
local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)

/-- The two crossings of the colour, with a concatenation, from the entries of their blocks. -/
theorem cross_append_of_f (s : Bool) (R : Word → NVal) (A : Letter) (hA : (𝕋).alphabet.dim A.1 = (𝕋).q)
    (hs : ∀ Y, (R Y).src = A :: Y) (ht : ∀ Y, (R Y).tgt = Y ++ [A])
    (hf : ∀ Y y z v x, (∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) → Valid (𝕋).alphabet.dim Y y → Valid (𝕋).alphabet.dim Y z →
      v < (𝕋).q → x < (𝕋).q →
      (R Y).f (y ++ [v]) ([x] ++ z) = (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((𝕋).pass s) Y v x y z))
    (Y₁ Y₂ : Word) (h₁ : ∀ a ∈ Y₁, a.1 ∈ (𝕋).oldLetters) (h₂ : ∀ a ∈ Y₂, a.1 ∈ (𝕋).oldLetters) :
    NVal.EqOn (𝕋).alphabet.dim (R (Y₁ ++ Y₂))
      (NVal.comp (𝕋).alphabet.dim (NVal.tensor (R Y₁) (NVal.idOn Y₂)) (NVal.tensor (NVal.idOn Y₁) (R Y₂))) := by
  have h12 : ∀ a ∈ Y₁ ++ Y₂, a.1 ∈ (𝕋).oldLetters := fun a ha => (List.mem_append.mp ha).elim (h₁ a) (h₂ a)
  refine ⟨by simp [hs, NVal.comp, NVal.tensor, NVal.idOn], by simp [ht, NVal.comp, NVal.tensor, NVal.idOn],
    fun o i ho hi => ?_⟩
  rw [ht] at ho
  rw [hs] at hi
  obtain ⟨y, vv, rfl, hy, hvv⟩ := valid_split _ ho
  obtain ⟨y1, y2, rfl, hy1, hy2⟩ := valid_split _ hy
  obtain ⟨v, rfl, hv⟩ := valid_single hvv
  obtain ⟨xx, z, rfl, hxx, hz⟩ := valid_split (A := [A]) _ hi
  obtain ⟨x, rfl, hx⟩ := valid_single hxx
  obtain ⟨z1, z2, rfl, hz1, hz2⟩ := valid_split _ hz
  rw [hA] at hv hx
  rw [hf _ _ _ _ _ h12 (valid_append_iff.mpr ⟨_, _, rfl, hy1, hy2⟩) (valid_append_iff.mpr ⟨_, _, rfl, hz1, hz2⟩) hv hx]
  rw [List.append_assoc]
  rw [show [x] ++ (z1 ++ z2) = x :: (z1 ++ z2) from rfl, seqCross_f (R Y₁) (R Y₂) A Y₁ Y₂ (hs _) (ht _) (hs _) (ht _) hy1 hz1 hz2]
  rw [wordBlock_append (𝕋).q ((𝕋).pass s) Y₂ v y2 z2 Y₁ x y1 z1 hx (valid_length hy1) (valid_length hz1)]
  rw [map_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => (R Y₁).f (y1 ++ [k]) (x :: z1) * (R Y₂).f (y2 ++ [v]) (k :: z2)),
    Fin.sum_univ_eq_sum_range (fun k => (routeLetters X).K.complexEmbedding
      (wordBlock (𝕋).q ((𝕋).pass s) Y₁ k x y1 z1 * wordBlock (𝕋).q ((𝕋).pass s) Y₂ v k y2 z2)), hA]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < (𝕋).q := Finset.mem_range.mp hk
  rw [map_mul, ← hf _ _ _ _ _ h₁ hy1 hz1 hk' hx, ← hf _ _ _ _ _ h₂ hy2 hz2 hv hk']
  rfl

/-- **The dual colour passing a string from its left is the passage of the strand**, at the output `y ++ [v]` and
the input `[x] ++ z`. -/
theorem crossDualV_f (s : Bool) (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) {y z : List ℕ} {v x : ℕ}
    (vy : Valid (𝕋).alphabet.dim Y y) (vz : Valid (𝕋).alphabet.dim Y z) (hv : v < (𝕋).q) (hx : x < (𝕋).q) :
    ((𝒞).crossDualV (𝕋).alphabet.dim s Y).f (y ++ [v]) ([x] ++ z) =
      (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((𝕋).pass s) Y v x y z) := by
  have hdA : (𝕋).alphabet.dim (kitColour X s).1 = (𝕋).q := (𝕋).dim_strand s
  have hcol : (𝒞).colour s = ((kitColour X s).1, false) := rfl
  have hTs : ((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]).src = Y ++ [(((𝒞).colour s).1, false)] := by
    simp [PlusCatalogue.crossLeftV, PlusCatalogue.crossLeftRevV, PlusCatalogue.crossLeft1V, PlusCatalogue.passV,
      tableVal, NVal.comp, NVal.tensor, idPortsV, NVal.idOn, PlusCatalogue.colourLetter, hcol]
  have hTt : ((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]).tgt = (((𝒞).colour s).1, false) :: Y := by
    simp [PlusCatalogue.crossLeftV, PlusCatalogue.crossLeftRevV, PlusCatalogue.crossLeft1V, PlusCatalogue.passV,
      tableVal, NVal.comp, NVal.tensor, idPortsV, NVal.idOn, PlusCatalogue.colourLetter, hcol]
  have hN : x < (𝕋).alphabet.dim ((𝒞).colour s).1 := by rw [hcol]; exact hdA ▸ hx
  have hM : v < (𝕋).alphabet.dim ((𝒞).colour s).1 := by rw [hcol]; exact hdA ▸ hv
  unfold PlusCatalogue.crossDualV
  rw [show [x] ++ z = x :: z from rfl, currentBendV_f _ _ Y _ _ hTs hTt hN hM vz vy]
  -- the crossing with one string is the crossing coupon
  have e := passV_eqOn X (routeBlocks X) (routeBanks X) s Y hold
  have eT : NVal.EqOn (𝕋).alphabet.dim ((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]) ((𝒞).passV s false Y) := by
    show NVal.EqOn _ (NVal.comp _ (NVal.tensor (idPortsV []) ((𝒞).passV s false Y))
      (NVal.tensor ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false []) (NVal.idOn Y))) _
    simp only [idPortsV, PlusCatalogue.crossLeftRevV]
    refine (NVal.EqOn.comp (NVal.unit_tensor_eqOn _) (tensor_idOn_eqOn _ _)
      (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.passV, tableVal])).trans ?_
    exact comp_idOn_right' _ (by simp [PlusCatalogue.passV, tableVal, PlusCatalogue.colourLetter])
  have ly := valid_length vy
  have lz := valid_length vz
  have vo : Valid (𝕋).alphabet.dim (((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]).tgt) (x :: y) := by
    rw [hTt]; exact List.Forall₂.cons hN vy
  have vi : Valid (𝕋).alphabet.dim (((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]).src) (z ++ [v]) := by
    rw [hTs]; exact valid_append_iff.mpr ⟨z, [v], rfl, vz, List.Forall₂.cons hM List.Forall₂.nil⟩
  rw [eT.2.2 _ _ vo vi, e.2.2 _ _ (eT.2.1 ▸ vo) (eT.1 ▸ vi)]
  have hg : (z ++ [v]).getD Y.length 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [lz]), lz, Nat.sub_self]; rfl
  unfold crossG
  dsimp only [List.headD_cons, List.tail_cons]
  rw [hg, List.take_left' lz]

/-- **The crossings of the colour with a concatenation, at the route.** -/
theorem route_crossAppend :
    CrossAppendLaw 𝒞 (𝕋).alphabet.dim (fun Y => ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) := by
  intro s Y₁ Y₂ h₁ h₂
  refine ⟨cross_append_of_f X s (fun Y => (𝒞).crossRight1V (𝕋).alphabet.dim s false Y) (kitColour X s)
    ((𝕋).dim_strand s) (fun Y => crossRight1V_src s false Y) (fun Y => crossRight1V_tgt s false Y)
    (fun Y y z v x hY vy vz hv hx => crossRight1V_f X (routeBlocks X) (routeBanks X) s Y hY vy vz hv hx) Y₁ Y₂ h₁ h₂,
    cross_append_of_f X s (fun Y => (𝒞).crossDualV (𝕋).alphabet.dim s Y) ((𝒞).colourLetter s true)
    ((𝕋).dim_strand s) (fun Y => ?_) (fun Y => ?_)
    (fun Y y z v x hY vy vz hv hx => crossDualV_f X s Y hY vy vz hv hx) Y₁ Y₂ h₁ h₂⟩
  · have hc2 : ((𝒞).colour s).2 = false := rfl
    simp [PlusCatalogue.crossDualV, currentBendV_src, PlusCatalogue.colourLetter, hc2]
  · have hc2 : ((𝒞).colour s).2 = false := rfl
    simp [PlusCatalogue.crossDualV, currentBendV_tgt, PlusCatalogue.colourLetter, hc2]


variable (r : ℕ)

/-- **The law of `β` through the crossings of the colour holds at the kit of the route.** -/
theorem recordKit_betaLaw :
    KitBetaLaw 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) := by
  intro W w N hin hw hbk hrt nn hnn
  have hwb : w ∈ bankWires X := inclusion_bankWires X hin
  obtain ⟨s, hs⟩ : ∃ s, w ∈ (routeBanks X).banks s := by
    rcases List.mem_append.1 hwb with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hs
  have hvω : (routeBanks X).vacOf (bankBlock s ω) = ω := (bankBlock_digits s ω).2.1
  have hNω : (routeExtraction X).vacLetter ω = N := by
    have e : (routeBlocks X).wl (bankBlock s ω) = [(N, true)] := hw
    rw [(routeBanks X).bankWord s _ hs, hvω] at e
    simpa using e
  set Y := (𝒞).flatW W with hYdef
  have hYe : Y = expandW (routeBlocks X).wl W := flatW_expandW X W
  have hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    rw [hYe]; exact expandW_old (routeBlocks X) W
  have hYdo : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨⟨a', o⟩, hm2, rfl⟩ := ha
    exact hYo (a', o) hm2
  set M := (𝒞).trW (WordNode.dualWord Y) N with hMdef
  have hbM : M ∈ (routeLetters X).bankLetterList := hbk
  have hbN : N ∈ (routeLetters X).bankLetterList := hrt ▸ trW_bank X Y hbM
  obtain ⟨b', hb', hb'M⟩ := exists_bankWire X hbM
  obtain ⟨s', hs'⟩ : ∃ s', b' ∈ (routeBanks X).banks s' := by
    rcases List.mem_append.1 hb' with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨ω', hω', rfl⟩ := List.mem_map.1 hs'
  rw [show (routeBanks X).vacOf (bankBlock s' ω') = ω' from (bankBlock_digits s' ω').2.1] at hb'M
  have eF : trW (routeTr (routeKeyData X (routeTyping X))) Y M = trW (routeLetters X).letterTr Y M :=
    (routeTrW X (routeTyping X) Y hYo M hbM).1
  have eD : trW (routeTr (routeKeyData X (routeTyping X))) (WordNode.dualWord Y) N =
      trW (routeLetters X).letterTr (WordNode.dualWord Y) N :=
    (routeTrW X (routeTyping X) _ hYdo N hbN).1
  obtain ⟨hmem, -⟩ := (routeExtraction X).transportMem s' ω' hω' (expandW (routeBlocks X).wl W)
    (expandW_old (routeBlocks X) W) (expandW_based (routeBlocks X) W)
  have hTN : (routeExtraction X).transported (expandW (routeBlocks X).wl W) ((routeExtraction X).vacLetter ω') = N := by
    rw [hb'M, ← hYe]
    show trW (routeLetters X).letterTr Y M = N
    rw [← eF]; exact hrt
  rw [hTN, ← hNω, (routeExtraction X).vacuumOf_letter s ω hω] at hmem
  have hss : s' = s := (vacua_side X hω hmem).symm
  subst hss
  have hrv : rotTargetVac X W (bankBlock s' ω) = ω' := by
    unfold rotTargetVac
    rw [hvω, hNω, ← hYe]
    show (routeExtraction X).vacuumOf (trW (routeLetters X).letterTr (WordNode.dualWord Y) N) = ω'
    rw [← eD, show trW (routeTr (routeKeyData X (routeTyping X))) (WordNode.dualWord Y) N = M from rfl, ← hb'M,
      (routeExtraction X).vacuumOf_letter s' ω' hω']
  have hrt' : rotTarget X W (bankBlock s' ω) = bankBlock s' ω' := by
    unfold rotTarget
    rw [hrv, (bankBlock_digits s' ω).2.2]
  rw [recordKit_transport_bank X r hwb W] at hnn
  have hnn' : nn = (bankBlock s' ω', false) := by
    have e : W ++ [(rotTarget X W (bankBlock s' ω), false)] = W ++ [nn] := hnn
    rw [hrt'] at e
    exact (List.singleton_inj.mp (List.append_cancel_left e)).symm
  subst hnn'
  have wlN : (routeBlocks X).wl (bankBlock s' ω) = [(trW (routeTr (routeKeyData X (routeTyping X))) Y M, true)] := by
    rw [(routeBanks X).bankWord s' _ hs, hvω, hNω]
    exact congrArg (fun x => [(x, true)]) hrt.symm
  have wlM : (routeBlocks X).wl (bankBlock s' ω') = [(M, true)] := by
    rw [(routeBanks X).bankWord s' _ (List.mem_map_of_mem hω'),
      show (routeBanks X).vacOf (bankBlock s' ω') = ω' from (bankBlock_digits s' ω').2.1, hb'M]
  have := betaInvRV_eqOn_bend X Y hYo s' hs (List.mem_map_of_mem hω') wlM wlN
  rw [show trW (routeTr (routeKeyData X (routeTyping X))) Y M = N from hrt] at this
  exact this

end Route

end SymPlGH.Paper.Section14RecordKit
