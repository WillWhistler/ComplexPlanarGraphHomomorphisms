module

public import SymPlGH.Paper.Section14PlusCrossDualWordEntry

/-! # Right inverse for a typed dual colour crossing a word -/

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

/- Only the middle crossing remains. Its input colour is read at the final lift,
and the output colour at the lift preceding the word. -/
set_option maxHeartbeats 3000000 in
theorem plusCrossDualXW_rightInv_of (s : Bool) {Y : List (Fin (plusRD X R ex).letters)}
    (Lx : OExpr 𝐒 ([] ++ (Y ++ [𝐜₀])) ([𝐜₀] ++ Y))
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hC : Expr.Untwisted (𝐓𝐋𝐔).σ 𝐂) (hL : Expr.Untwisted (𝐓𝐋𝐔).σ Lx)
    (hK : Expr.Untwisted (𝐓𝐋𝐔).σ 𝐊)
    (hp : ∀ (LS : OExpr (𝐑).signature ([] ++ ((𝐓𝐋𝐔).word Y (leftLift (𝐓𝐋𝐔).σ Y κ) ++ [(𝐓𝐋𝐔).lo κ 𝐜₀]))
      ([(𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ Y κ) 𝐜₀] ++ (𝐓𝐋𝐔).word Y (leftLift (𝐓𝐋𝐔).σ Y κ))),
      (⟨_, _, LS⟩ : Σ u v, OExpr (𝐑).signature u v) = ⟨_, _, LiftedLetters.typedImage 𝐈 κ Lx hL⟩ →
        Expr.PlainPass 𝐑 LS ∧ BentLawW (𝐑).letterDim 𝐜 (Expr.value (𝐑).letterDim (𝐑).signatureMat LS)) :
    RightInvProp 𝐑 (plusTD_laws X R ex) _ _
      (LiftedLetters.typedImage 𝐈 κ (crossDualXW (Y := Y) 𝐂 Lx 𝐊) (untwisted_crossDualXW hC hL hK)) := by
  have h0 : (𝐓𝐋𝐔).σ 𝐜₀ = 1 := plusX_σ_strand X R ex s _ rfl
  have h1 : (𝐓𝐋𝐔).σ 𝐜₁ = 1 := plusX_σ_strand X R ex s _ rfl
  obtain ⟨cAS, LS, kAS, hcA, hLS, hkA, hsig⟩ :=
    exists_sigma_typedImage_crossDualXW 𝐈 (Y := Y) 𝐂 Lx 𝐊 κ h0 h0 h1 h1 hC hL hK
  refine transfer_sigma (fun u v E => RightInvProp 𝐑 (plusTD_laws X R ex) u v E) hsig.symm ?_
  obtain ⟨hc, hcv⟩ := plusTypedDropCup_entry X R ex s κ hC hcA
  obtain ⟨hk, hkv⟩ := plusTypedDropCap_entry X R ex s (leftLift (𝐓𝐋𝐔).σ Y κ) hK hkA
  obtain ⟨hl, hb⟩ := hp LS hLS
  exact rightInvProp_crossDualXW (plusTD_laws X R ex) 𝐜 cAS LS kAS hc hl hk hcv hkv
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm)
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm) hb

end SymPlGH.Paper.Section14Record
