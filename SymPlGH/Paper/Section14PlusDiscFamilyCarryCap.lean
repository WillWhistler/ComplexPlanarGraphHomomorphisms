module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotDen
public import SymPlGH.Paper.Section14PlusDiscFamilyCarryCapLift
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesPlus
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesWordCap

/-!
# The two single-reader prescriptions at a bank cap

At every lift a read cap in the expansion is the read cap of one typed
letter. Its off-diagonal selections vanish by the genuine cup law. Thus
the two prescriptions agree for the same numerical slot, with the same
bijection at every lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

attribute [local instance] Classical.propDecidable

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

open SymPlGH.Paper.StepsDiscs

local notation "𝐥" => plusLo X R ex
local notation "𝐞" => plusRD X R ex
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐡" => plusTD_laws X R ex
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex 𝐟 𝐜 (routePerm X) l a
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)

set_option maxHeartbeats 2000000 in
/-- The two orientations have the same number of readers. -/
theorem plusCap_readerCount (y : Letter) :
    (𝐞).readerCount (𝐥 y) = (𝐞).readerCount (𝐥 (dualLetter y)) := by
  have hd : 𝐥 (dualLetter y) = (𝐞).dual (𝐥 y) :=
    (plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜) y
  rw [hd]
  exact congrArg (𝐞).slots ((plusCore X R ex).letterSort_dual (𝐥 y))

set_option maxHeartbeats 2000000 in
/-- The typed image of the expansion cap has no off-diagonal term. -/
theorem plusRK_capKills (x : Letter) (ρ : 𝐇) :
    capKills (𝐡) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) ρ
      (plusRK X R ex x) (untwisted_plusRK X R ex x)) := by
  refine transfer_sigma (capKills (𝐡)) (sigma_typedImage_plusRK X R ex x ρ).symm ?_
  exact readCap_single_kill (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (𝐡) (routeTypedLetter (routeKeyData X R).names (routePerm X) x
      (leftLift (routeLifted (plusTD X R ex) 𝐟 𝐜 (routePerm X)).σ ([x].map 𝐥) ρ))

set_option maxHeartbeats 3000000 in
/-- The expansion carries the name across a cap at every lift, by numerical slot identity. -/
theorem plusCapCarries : CapCarries X R ex := by
  intro N _ capE hcap
  rw [plusX_cap_eq] at hcap
  obtain rfl := Option.some.inj hcap
  let τ := finCongr (plusCap_readerCount X R ex (N, false))
  refine ⟨τ, fun ρ j => ?_⟩
  exact partTerm_cap_of_typed (𝐡) (plusTypedImage X R ex) (𝐡𝐫) (plusTwist X R ex)
    (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex)
    (plusPartDen_complete X R ex) (plusTwist_laws X R ex).one ρ (𝐥 (N, true)) (𝐥 (N, false))
    (plusRK X R ex (N, false)) (untwisted_plusRK X R ex (N, false))
    (plusRK_capKills X R ex (N, false) ρ) (τ j) j rfl

end SymPlGH.Paper.Section14Record
