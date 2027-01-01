module

public import SymPlGH.Paper.Section14PlusCrossDualWordSquareAt
public import SymPlGH.Paper.Section14PlusCrossDualWordLaws

/-! # The two laws for a dual crossing from the original table lookup -/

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

local notation "𝐘" => Y.map (plusLo X R ex)
local notation "𝐋𝐱" => crossLeftXW (Y := 𝐘) E

set_option maxHeartbeats 2500000 in
theorem plusCrossDualXW_table_laws (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, y.1 ∈ (routeLetters X).oldLetters)
    (l : ℕ) {E₂ : OExpr 𝐒 ((Y ++ [𝐀]).map (plusLo X R ex)) ((𝐀 :: Y).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l (Y ++ [𝐀]) (𝐀 :: Y) = some E₂)
    {E : OExpr 𝐒 (Y.map (plusLo X R ex) ++ [𝐜₀]) ([𝐜₀] ++ Y.map (plusLo X R ex))}
    (hE : HEq E E₂) (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (crossDualXW (plusRC X R ex 𝐀) 𝐋𝐱 (plusRK X R ex 𝐀)), Q i = true)
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q (crossDualXW (plusRC X R ex 𝐀) 𝐋𝐱 (plusRK X R ex 𝐀)))) :
    (∀ p : ℕ → Option ℕ, SquareProp 𝐑 (plusTD_laws X R ex) (appPos 1 (fun _ => none) (appPos (𝐘).length p fun _ => none))
      (appPos (𝐘).length p fun _ => none) _ _ (LiftedLetters.typedImage 𝐈 κ _ h)) ∧
      RightInvProp 𝐑 (plusTD_laws X R ex) _ _ (LiftedLetters.typedImage 𝐈 κ _ h) := by
  have hp := plusTypedCrossLeftWord_bent X R ex s Y hY l hE₂ hE
  refine plusCrossDualXW_drop_laws X R ex s (Y := 𝐘) 𝐋𝐱 Q hQ κ h ?_ ?_
  · exact fun hL LS hLS => plainBentAt_rep 𝐈 𝐜 hp κ hL LS hLS
  · exact fun p hL => plusTypedCrossLeftWord_square X R ex s Y hY l hE₂ hE p κ hL

end SymPlGH.Paper.Section14Record
