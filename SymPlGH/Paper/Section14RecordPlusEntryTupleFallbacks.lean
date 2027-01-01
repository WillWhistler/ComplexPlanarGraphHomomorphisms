module

public import SymPlGH.Paper.Section14RecordPlusEntryTablesPrograms
public import SymPlGH.Paper.Section14RecordPlusEntryStrandFallbacks
public import SymPlGH.Paper.Section14RecordPlusEntryEvalStates

/-!
# The fallback tables of the walk of an entry of `D⁺` at every typed decorated program (Lemma 14.37)

The fixed fallback tables of the read cups, the read caps and the transports of the states of the currents of `D⁺`
over the typed letters give the fallbacks at every typed decorated program of `D⁺` (`plusFbOKS_td`, from
`fbOKS_typedTables`): the typed letters lie in the alphabet (`plusAlpha_mem`) and the last current of every port word
is a current of the walk (`plusGl_last`). So the fallback program of the read cups reads the read cup at every late
node (`plusCupFbP_run`, the hypothesis `hfbC` of the walk) and that of the read caps the fallback of the read cap
(`plusCapFbP_run`, the hypothesis `hfbA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits)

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



local notation "𝐑𝐓" => plusTDatum X R ex
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The alphabet of the typed letters. -/
local notation "α𝐏" => (routeTypedLetterTable (routeKeyData X R).names (routePerm X)).flatten

attribute [local irreducible] plusCore plusTD

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X R).names (routePerm X)

variable {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  (Tb : EvenTables (plusML X R ex) (plusML_size_pos X R ex) Λ val) (LB : LedgerOps Λ)
  (carries : Fin (𝐑𝐓).signature.coupons → Bool) (lo' : Letter → Fin (𝐑𝐓).letters)
  (hd' : ∀ a, lo' (dualLetter a) = (𝐑𝐓).dual (lo' a)) 
  (hF' : ∀ a, Forced (𝐑𝐓) (plusTD_laws X R ex) (letterCapOf lo' hd' a))
  (P₁ : DecoProgram) (DT : DecoReading 𝐑𝐓)

set_option maxHeartbeats 800000 in
/-- **The fixed tables give the fallbacks at every typed decorated program of `D⁺`** (`fbOKS_typedTables`). -/
theorem plusFbOKS_td :
    EvenProg.FbOKS (datumExpansion lo' hd' fun _ _ _ => none) (plusLoS X R ex) (plusClStrand X R ex) (plusTrStrand X
      R) (plusStateTpS X R ex)
      (plusStateTpS_input X R ex) (plusStateTpS_output X R ex) (typedDecoProgram 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 P₁) DT
      (letterCupOf lo' hd') (letterCapOf lo' hd') hF' Tb (plusCouponOutS X R ex) carries (plusLeafTD X R ex Tb)
      (letterCupH lo' (decoAlg (typedDecoProgram 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 P₁) DT) Tb
        (plusLeafTD X R ex Tb)) LB (plusGl X R)
      (plusCupFbP X R ex Tb LB carries lo' hd' (fun _ _ _ => none))
      (plusCapFbP X R ex Tb LB carries lo' hd' hF' (fun _ _ _ => none))
      (plusTrFbStrandP X R ex Tb LB (plusStateTpS X R ex) (plusStateTpS_input X R ex) (plusStateTpS_output X R ex)
        (plusCouponOutS X R ex) carries (plusLeafTD X R ex Tb)) :=
  fbOKS_typedTables 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 P₁ (plusAlpha X R) lo' hd' hF' (fun _ _ _ => none)
    (plusLoS X R ex) (plusClStrand X R ex) (plusTrStrand X R) (plusStateTpS X R ex) (plusStateTpS_input X R ex)
    (plusStateTpS_output X R ex) DT Tb (plusCouponOutS X R ex) carries (plusLeafTD X R ex Tb) LB (plusGl X R)
    (plusAlpha_mem X R) (fun i _ b => plusGl_last X R ex P₁ i b)

end SymPlGH.Paper.Section14Record
