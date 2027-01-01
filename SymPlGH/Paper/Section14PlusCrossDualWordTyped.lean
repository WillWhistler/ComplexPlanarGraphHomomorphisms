module

public import SymPlGH.Paper.Section14PlusCrossDualWordSingle
public import SymPlGH.Paper.Section14PlusCrossDualWordId

/-! # Passing and values of the typed genuine cup and cap with identities -/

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


set_option maxHeartbeats 1900000 in
theorem plusTypedWordCup_plainValue (x : Letter) (κ : Equiv.Perm (ClassVariant D DL DR C))
    {v : List (Fin (plusRD X R ex).letters)}
    (W : OExpr (plusRD X R ex).signature [] (([x] ++ WordNode.dualWord [x]).map (plusLo X R ex)))
    (hW : W = wordCup (plusLo X R ex) (letterCupOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x])
    (Dd : OExpr (plusRD X R ex).signature (([x] ++ WordNode.dualWord [x]).map (plusLo X R ex)) v)
    (hD : Expr.IdOnly Dd) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp W Dd)) :
    Expr.PlainPass (plusTDatum X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp W Dd) h) ∧
    HEq (Expr.value (plusTDatum X R ex).letterDim (plusTDatum X R ex).signatureMat
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp W Dd) h))
      (letterCupMat (plusTDatum X R ex) ((plusTD X R ex).lo (𝐭𝐋 x κ))) := by
  subst hW
  have hs := typedImage_wordCup (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)
      y l)
    (plusTypedImage X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (plusX_cup_coupon X R ex) [x] κ h.1
  have hp := transfer_sigma (fun _ _ E => Expr.PlainPass (plusTDatum X R ex) E ∧
      HEq (Expr.value (plusTDatum X R ex).letterDim (plusTDatum X R ex).signatureMat E)
        (letterCupMat (plusTDatum X R ex) ((plusTD X R ex).lo (𝐭𝐋 x κ)))) hs.symm
      (plainValue_wordCup_single_heq (plusTD X R ex) (plusTD_laws X R ex) _)
  obtain ⟨hp', hval⟩ := plainValue_comp_idOnly_right _ _
    (idOnly_typedImage (plusTypedImage X R ex) κ Dd h.2 hD) hp.1
  exact ⟨hp', hval.trans hp.2⟩

set_option maxHeartbeats 1900000 in
theorem plusTypedWordCap_plainValue (x : Letter) (κ : Equiv.Perm (ClassVariant D DL DR C))
    {u : List (Fin (plusRD X R ex).letters)}
    (W : OExpr (plusRD X R ex).signature ((WordNode.dualWord [x] ++ [x]).map (plusLo X R ex)) [])
    (hW : W = wordCap (plusLo X R ex) (letterCapOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x])
    (Dd : OExpr (plusRD X R ex).signature u ((WordNode.dualWord [x] ++ [x]).map (plusLo X R ex)))
    (hD : Expr.IdOnly Dd) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp Dd W)) :
    Expr.PlainPass (plusTDatum X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp Dd W) h) ∧
    HEq (Expr.value (plusTDatum X R ex).letterDim (plusTDatum X R ex).signatureMat
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp Dd W) h))
      (letterCapMat (plusTDatum X R ex) ((plusTD X R ex).lo (𝐭𝐋 x (leftLift (𝐓𝐋𝐔).σ ([x].map (plusLo X R ex)) κ)))) := by
  subst hW
  have hs := typedImage_wordCap (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)
      y l)
    (plusTypedImage X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (plusX_cap_coupon X R ex) [x] κ h.2
  have hp := transfer_sigma (fun _ _ E => Expr.PlainPass (plusTDatum X R ex) E ∧
      HEq (Expr.value (plusTDatum X R ex).letterDim (plusTDatum X R ex).signatureMat E)
        (letterCapMat (plusTDatum X R ex) ((plusTD X R ex).lo (𝐭𝐋 x (leftLift (𝐓𝐋𝐔).σ ([x].map (plusLo X R ex)) κ))))) hs.symm
      (plainValue_wordCap_single_heq (plusTD X R ex) (plusTD_laws X R ex) _)
  obtain ⟨hp', hval⟩ := plainValue_comp_idOnly_left _ _
    (idOnly_typedImage (plusTypedImage X R ex) κ Dd h.1 hD) hp.1
  exact ⟨hp', hval.trans hp.2⟩

end SymPlGH.Paper.Section14Record
