module

public import SymPlGH.Paper.Section14PlusCrossDualWordSquareRead

/-! # The reader square of a table crossing after erasure -/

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

theorem plusTypedTableRead_square (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, y.1 ∈ (routeLetters X).oldLetters)
    (l : ℕ) {E₂ : OExpr 𝐒 ((Y ++ [𝐀]).map (plusLo X R ex)) ((𝐀 :: Y).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l (Y ++ [𝐀]) (𝐀 :: Y) = some E₂) (p : ℕ → Option ℕ) :
    TSq 𝐈 (plusTD_laws X R ex) (appPos Y.length p fun _ => none) (appPos 1 (fun _ => none) p) (dropReads 𝐓 E₂) := by
  obtain ⟨s', ew, heq, hew, hE⟩ := plusX_table_crossRead_word X R ex s Y hY l hE₂
  have he : TSq 𝐈 (plusTD_laws X R ex) (appPos Y.length p fun _ => none) (appPos 1 (fun _ => none) p) (dropReads 𝐓 ew) := by
    erw [dropReads_eq_self_of_nil 𝐓 ew (readSlots_crossWordR_nil X R ex s' false false Y hew)]
    exact (plusTypedCrossWordR_square X R ex s' false Y hY hew).1 p
  refine tsqDrop_of_heq 𝐈 (plusTD_laws X R ex) ?_ ?_ hE
    (tsqDrop_comp 𝐈 (plusTD_laws X R ex) ew _ he ⟨⟨trivial, trivial⟩, trivial⟩)
  · rw [heq]
  · simp only [heq, List.map_cons, List.singleton_append]


theorem plusTypedCrossLeftWord_square (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, y.1 ∈ (routeLetters X).oldLetters)
    (l : ℕ) {E₂ : OExpr 𝐒 ((Y ++ [𝐀]).map (plusLo X R ex)) ((𝐀 :: Y).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l (Y ++ [𝐀]) (𝐀 :: Y) = some E₂)
    {E : OExpr 𝐒 (Y.map (plusLo X R ex) ++ [𝐜₀]) ([𝐜₀] ++ Y.map (plusLo X R ex))}
    (hE : HEq E E₂) (p : ℕ → Option ℕ) :
    TSq 𝐈 (plusTD_laws X R ex) (appPos (Y.map (plusLo X R ex)).length p fun _ => none) (appPos 1 (fun _ => none) p) (dropReads 𝐓 (crossLeftXW (Y := Y.map (plusLo X R ex)) E)) := by
  rw [List.length_map]
  apply tsqDrop_left 𝐈 (plusTD_laws X R ex) E 𝐜
  · exact plainBentDrop_of_heq 𝐈 𝐜 (by simp) rfl hE (plusTypedTableRead_bent X R ex s Y hY l hE₂)
  · exact tsqDrop_of_heq 𝐈 (plusTD_laws X R ex) (by simp) rfl hE
      (plusTypedTableRead_square X R ex s Y hY l hE₂ p)

end SymPlGH.Paper.Section14Record
