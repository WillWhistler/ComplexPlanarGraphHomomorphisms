module

public import SymPlGH.Paper.Section14PlusCrossDualDrop
public import SymPlGH.Paper.Section14PlusCrossDualWordTyped
public import SymPlGH.Paper.Section14PlusCrossDualWordDelta

/-! # The two typed bends for the dual-colour crossing -/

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

set_option maxHeartbeats 1900000 in
theorem plusTypedDropCup_entry (s : Bool) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ  𝐂) {e : OExpr (𝐑).signature [] [(𝐓𝐋𝐔).lo κ 𝐜₀, (𝐓𝐋𝐔).lo κ 𝐜₁]}
    (hs : (⟨_, _, e⟩ : Σ u v, OExpr (𝐑).signature u v) = ⟨_, _, LiftedLetters.typedImage 𝐈 κ 𝐂 h⟩) :
    Expr.PlainPass 𝐑 e ∧ ∀ i j, Expr.value (𝐑).letterDim (𝐑).signatureMat e (i,(j,())) () =
      if i.val = j.val then 1 else 0 := by
  have hσA : (𝐓𝐋𝐔).σ 𝐜₀ = 1 := plusX_σ_strand X R ex s _ rfl
  have hd := plusX_lo_dual_lift X R ex 𝐀 κ
  rw [hσA, one_mul] at hd
  have hp := transfer_sigma (fun _ _ E => Expr.PlainPass 𝐑 E ∧
      HEq (Expr.value (𝐑).letterDim (𝐑).signatureMat E)
        (letterCupMat 𝐑 ((plusTD X R ex).lo (𝐭𝐋 𝐀 κ)))) hs.symm
      (plusTypedWordCup_plainValue X R ex 𝐀 κ _
        (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCup_of (readSlots_letterCupOf _ _) _)) _
        (idOnly_dropReads_true _ (couponFree_readsOn _)) h)
  exact ⟨hp.1, value_cup_delta ((plusTD X R ex).cupsGenuine (plusTD_rangeSection X R ex))
    (plusX_lo_typed X R ex _ _) hd hp.2⟩

set_option maxHeartbeats 1900000 in
theorem plusTypedDropCap_entry (s : Bool) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ  𝐊) {e : OExpr (𝐑).signature [(𝐓𝐋𝐔).lo κ 𝐜₁, (𝐓𝐋𝐔).lo κ 𝐜₀] []}
    (hs : (⟨_, _, e⟩ : Σ u v, OExpr (𝐑).signature u v) = ⟨_, _, LiftedLetters.typedImage 𝐈 κ 𝐊 h⟩) :
    Expr.PlainPass 𝐑 e ∧ ∀ i j, Expr.value (𝐑).letterDim (𝐑).signatureMat e () (i,(j,())) =
      if i.val = j.val then 1 else 0 := by
  have hσA : (𝐓𝐋𝐔).σ 𝐜₀ = 1 := plusX_σ_strand X R ex s _ rfl
  have hd := plusX_lo_dual_lift X R ex 𝐀 κ
  rw [hσA, one_mul] at hd
  have hp := transfer_sigma (fun _ _ E => Expr.PlainPass 𝐑 E ∧
      HEq (Expr.value (𝐑).letterDim (𝐑).signatureMat E)
        (letterCapMat 𝐑 ((plusTD X R ex).lo (𝐭𝐋 𝐀 (leftLift (𝐓𝐋𝐔).σ ([𝐀].map (plusLo X R ex)) κ))))) hs.symm
      (plusTypedWordCap_plainValue X R ex 𝐀 κ _
        (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCap_of (readSlots_letterCapOf _ _) _)) _
        (idOnly_dropReads_true _ (couponFree_readsOn _)) h)
  rw [show leftLift (𝐓𝐋𝐔).σ ([𝐀].map (plusLo X R ex)) κ = κ by
    simp [leftLift, wordPerm_cons, wordPerm_nil, hσA]] at hp
  exact ⟨hp.1, value_cap_delta ((plusTD X R ex).capsGenuine (plusTD_rangeSection X R ex))
    (plusX_lo_typed X R ex _ _) hd hp.2⟩

end SymPlGH.Paper.Section14Record
