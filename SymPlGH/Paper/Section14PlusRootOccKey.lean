module

public import SymPlGH.Paper.Section14PlusRootOcc

/-! # Transport of the occurrence labels through the root keys -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)


/-- The codes of the labels of the expansion. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X R ex))

local notation "𝐗" => plusX X R ex
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐔" => plusRD X R ex
local notation "𝐜𝐨𝐝𝐞" => textLabelCode 𝐓𝐃
local notation "𝐍𝐚𝐭" => fun (k : Fin (𝐔).signature.coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)) =>
  (𝐓𝐃).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
    (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (plusTwist X R ex) ρ k


variable {wsT wsD : WordProgram} {cT cD : CExpr (𝐔).signature}
  {ET ED : Expr (𝐔).signature [] []} {psT psD : List ℕ}
  (hT : CExpr.expandVars 𝐗 wsT cT = some (⟨[], [], ET⟩, psT))
  (hD : CExpr.expandVars 𝐗 wsD cD = some (⟨[], [], ED⟩, psD))
  {keysT keysD : List PlusVarKey}

local notation "𝐅𝐓" => Fin (Fintype.card ((𝐓𝐋𝐔).OccVar ET (CExpr.selectOf 𝐗 wsT hT)))
local notation "𝐅𝐃" => Fin (Fintype.card ((𝐓𝐋𝐔).OccVar ED (CExpr.selectOf 𝐗 wsD hD)))
local notation "𝐯𝐓" => (𝐓𝐋𝐔).occIdx ET (CExpr.selectOf 𝐗 wsT hT)
local notation "𝐯𝐃" => (𝐓𝐋𝐔).occIdx ED (CExpr.selectOf 𝐗 wsD hD)
local notation "𝐤𝐓" => occCoupon (𝐓𝐋𝐔) 𝐗 wsT (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsT) hT
local notation "𝐤𝐃" => occCoupon (𝐓𝐋𝐔) 𝐗 wsD (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsD) hD
local notation "𝐥𝐓" => occLift (𝐓𝐋𝐔) 𝐗 wsT (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsT) hT
local notation "𝐥𝐃" => occLift (𝐓𝐋𝐔) 𝐗 wsD (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsD) hD
local notation "𝐭𝐓" => plusOccTwist 𝐗 wsT hT
local notation "𝐭𝐃" => plusOccTwist 𝐗 wsD hD
local notation "𝐫" => keyRelabel (X := X) (R := R) (ex := ex) (psT := psT) (psD := psD) keysT keysD
    (fun _ _ => 𝐜𝐨𝐝𝐞 1)

set_option maxHeartbeats 1000000 in
/-- The twists of a common coupon are conjugate by the change of lift. -/
theorem rootOcc_conj (fD : 𝐅𝐃) (fT : 𝐅𝐓) (hk : 𝐤𝐓 fT = 𝐤𝐃 fD) :
    𝐭𝐃 fD = ((𝐥𝐃 fD)⁻¹ * 𝐥𝐓 fT) * 𝐭𝐓 fT * ((𝐥𝐃 fD)⁻¹ * 𝐥𝐓 fT)⁻¹ := by
  unfold plusOccTwist
  rw [occTwist_eq _ _ _ _ (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) 𝐗 wsD g hg) hD,
      occTwist_eq _ _ _ _ (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) 𝐗 wsT g hg) hT,
      hk, nodeTwist_eq, nodeTwist_eq]
  simp [mul_assoc]

variable (hcoupon : ∀ v v' k, keyVarMap (psT := psT) keysT keysD v = some v' →
    Expr.coordCoupon ED (psD.get v) = some k →
    Expr.coordCoupon ET (psT.get v') = some k ∧
      (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v) = coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v') ∨ ∀ ρ, (𝐍𝐚𝐭) k ρ))

include hcoupon in
set_option maxHeartbeats 1000000 in
/-- A keyed occurrence refers to a fixed occurrence of the text. Different twists
force the permitted text label to be the identity. -/
theorem rootOcc_keyed (fD : 𝐅𝐃) (v' : Fin psT.length)
    (hv : keyVarMap (psT := psT) keysT keysD (𝐯𝐃 fD) = some v') :
    ∃ fT : 𝐅𝐓, 𝐯𝐓 fT = v' ∧ 𝐤𝐓 fT = 𝐤𝐃 fD ∧
      (∀ ℓ, 𝐫 ℓ (𝐯𝐃 fD) = ℓ (𝐯𝐓 fT)) ∧
      (𝐭𝐃 fD = 𝐭𝐓 fT ∨ ∀ g ∈ plusOccPermitted hT fT, g = 1) := by
  obtain ⟨hkD, hlD⟩ := rootOcc_coord hD fD
  obtain ⟨hk, hl⟩ := hcoupon _ _ _ hv hkD
  obtain ⟨fT, hf, hkT, hlT⟩ := rootOcc_of_coupon hT v' hk
  refine ⟨fT, hf, hkT, fun ℓ => ?_, ?_⟩
  · rw [hf, keyRelabel_of_some hv]
  rcases hl with h | h
  · left
    have he : 𝐥𝐃 fD = 𝐥𝐓 fT := hlD.symm.trans (h.trans hlT.symm)
    rw [rootOcc_conj hT hD fD fT hkT, he, inv_mul_cancel, one_mul, inv_one, mul_one]
  · right
    exact rootOcc_forced hT fT (by rw [hkT]; exact h)

/-- Each disc occurrence has constant unit code on the domain of the text, or
copies a fixed text occurrence at the same twist. -/
def RootOccFrom (rel : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (words : List GroupWordNode) : Prop :=
  ∀ fD : 𝐅𝐃,
    (∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨),
      plusInv (le_refl _) 𝐗 wsT hT words z → plusLab wsT hT z = some ℓ →
        rel ℓ (𝐯𝐃 fD) = 𝐜𝐨𝐝𝐞 1) ∨
    ∃ fT : 𝐅𝐓, 𝐭𝐃 fD = 𝐭𝐓 fT ∧ ∀ ℓ, rel ℓ (𝐯𝐃 fD) = ℓ (𝐯𝐓 fT)

include hcoupon in
set_option maxHeartbeats 1000000 in
/-- Transport only requires the domain of the original text. -/
theorem rootOccFrom_keyRelabel (words : List GroupWordNode) : RootOccFrom hT hD 𝐫 words := by
  intro fD
  cases hv : keyVarMap (psT := psT) keysT keysD (𝐯𝐃 fD) with
  | none =>
    exact .inl fun _ _ _ _ => keyRelabel_of_none hv
  | some v' =>
    obtain ⟨fT, -, -, he, ht | hforce⟩ := rootOcc_keyed hT hD hcoupon fD v' hv
    · exact .inr ⟨fT, ht, he⟩
    left
    intro z ℓ hz hl
    obtain ⟨g, hg, hℓ⟩ := plusLab_permitted wsT hT words hz hl fT
    rw [he, hℓ, hforce g hg]

end Plus


end SymPlGH.Paper.Section14Record
