module

public import SymPlGH.Paper.Section14PlusCrossDualWordStep
public import SymPlGH.Paper.Section14PlusCrossDualWordOne

/-! # The colour crossing an arbitrary string of old letters -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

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
/-- The range section of the field of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The typed letter of a letter at a lift. -/
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)


local notation "𝐑" => plusTDatum X R ex
local notation "𝐒" => (plusRD X R ex).signature
local notation "𝐀" => colourAt X R s false
local notation "𝐜₀" => plusLo X R ex 𝐀
local notation "𝐜₁" => plusLo X R ex (dualLetter 𝐀)
local notation "𝐓" => (fun _ : ℕ => true)
local notation "𝐈" => plusTypedImage X R ex
local notation "𝐂" => dropReads 𝐓 (plusRC X R ex 𝐀)
local notation "𝐊" => dropReads 𝐓 (plusRK X R ex 𝐀)

set_option maxHeartbeats 2400000 in
theorem plusTypedCrossWord_bent (s : Bool) (Y : Word)
    (hY : ∀ y ∈ Y, y.1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr 𝐒 ((Y ++ [𝐀]).map (plusLo X R ex)) ((𝐀 :: Y).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false Y = some ew) :
    PlainBentAt 𝐈 𝐜 ew := by
  induction Y with
  | nil =>
    rw [crossWordR] at hew
    cases hew
    refine plainBentAt_sigma 𝐈 𝐜 (SymPlGH.Record.Direct.sigma_castSource _ _).symm ?_
    exact fun κ h => plainBent_typedImage_id_single 𝐈 𝐜 κ _ h
  | cons y Y ih =>
    rw [crossWordR] at hew
    obtain ⟨e₁, h₁, e⟩ := Option.bind_eq_some_iff.mp hew
    obtain ⟨e₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp e
    have hp₁ : PlainBentAt 𝐈 𝐜 e₁ := plusTypedCrossOne_pair X R ex s y (hY y List.mem_cons_self) h₁
    have hp₂ := ih (fun x hx => hY x (List.mem_cons_of_mem _ hx)) h₂
    have hσ : (𝐓𝐋𝐔).σ 𝐜₀ = 1 := plusX_σ_strand X R ex s _ rfl
    have hstep := plainBentAt_chain_of 𝐈 𝐜 (Y := Y.map (plusLo X R ex)) e₁ e₂ (List.map_append ..) hσ hp₁ hp₂
    refine plainBentAt_sigma 𝐈 𝐜 ?_ hstep
    symm
    refine (SymPlGH.Record.Direct.sigma_castSource _ _).trans
      ((SymPlGH.Record.Direct.sigma_castTarget _ _).trans ?_)
    exact sigma_comp rfl (SymPlGH.Record.Direct.sigma_castSource _ _)

end SymPlGH.Paper.Section14Record
