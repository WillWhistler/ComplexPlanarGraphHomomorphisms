module

public import SymPlGH.Paper.Section14RecordPlusEntryTablesFacts
public import SymPlGH.Even.Direct.Route.RouteLeafTablesTD

/-!
# The leaf programs and the fallback tables of the entries of the expansion

On the tables of the entries of `D⁺` on a covering ledger (`plusTabsAt`; Lemma 14.37):

* the leaf handle of the typed datum (`plusLeafTD`) and its program (`plusLeafP`), which computes the column of the
  identity leaf (`plusLeafP_run`, the fact `hleafP` of the walk), of weight linear in the size of the selected word
  (`plusLeafCol_cw`, the fact `hleafW`), this column being the identity leaf of the handle at the label `1`
  (`plusLeafCol_eq`, the fact `hleafCol`);
* the fixed fallback tables of the read cups and of the read caps over the typed letters (`plusCupFbP`, `plusCapFbP`);
  the read caps of the typed letters are forced (`plusTD_capsForced`).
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

attribute [local irreducible] plusCore plusTD

local notation "𝐑𝐓" => plusTDatum X R ex
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The alphabet of the typed letters. -/
local notation "α𝐏" => (routeTypedLetterTable (routeKeyData X R).names (routePerm X)).flatten

set_option maxHeartbeats 800000 in
/-- **The read caps of the typed letters of the expansion are forced** (`forced_letterCapOf`). -/
theorem plusTD_capsForced : ∀ a, Forced (𝐑𝐓) (plusTD_laws X R ex) (letterCapOf (plusTD X R ex).lo
    ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) :=
  fun a => forced_letterCapOf (R := 𝐑𝐓) (laws := plusTD_laws X R ex) _ _ a

variable {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  (Tb : EvenTables (plusML X R ex) (plusML_size_pos X R ex) Λ val) (LB : LedgerOps Λ)

/-! ## The leaf handle and its program -/

/-- **The leaf handle of the typed datum of the expansion** at the coupon outputs by kind (`routeLeafTD`). -/
abbrev plusLeafTD : ∀ {u v : List (Fin (𝐑𝐓).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (𝐑𝐓).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount e → (𝐑𝐓).Perms → SelWord (𝐑𝐓) →
      Fin (plusML X R ex).blocks → Tb.Entry :=
  fun e => routeLeafTD Tb (plusWL X R ex) (plusCouponOutS X R ex) e

/-- **The leaf program of the typed datum of the expansion** (`routeLeafTDP`). -/
abbrev plusLeafP := routeLeafTDP Tb (plusWL X R ex) LB

/-- The constant of the weight of the identity leaves. -/
abbrev plusLK : ℕ := routeLeafTDLK Tb (plusWL X R ex) LB

/-- **The leaf program computes the column of the identity leaf** (the fact `hleafP` of the walk). -/
theorem plusLeafP_run (h : (𝐑𝐓).Perms) (s : SelWord (𝐑𝐓)) :
    (plusLeafP X R ex Tb LB).run (h, s) = routeLeafTDCol Tb (plusWL X R ex) h s :=
  routeLeafTDP_run Tb (plusWL X R ex) LB h s

/-- **The weight of the column of the identity leaf is linear in the size of the selected word** (the fact `hleafW`). -/
theorem plusLeafCol_cw (h : (𝐑𝐓).Perms) (s : SelWord (𝐑𝐓)) :
    EvenProg.cw Tb LB (routeLeafTDCol Tb (plusWL X R ex) h s) ≤
      plusLK X R ex Tb LB * ((swBits (R := 𝐑𝐓)).size s + 1) :=
  routeLeafTDCol_cw Tb (plusWL X R ex) LB h s

/-- **The column of the identity leaf is the identity leaf of the handle at the label `1`** (the fact `hleafCol`). -/
theorem plusLeafCol_eq (h : (𝐑𝐓).Perms) (s : SelWord (𝐑𝐓)) :
    routeLeafTDCol Tb (plusWL X R ex) h s = fun col =>
      plusLeafTD X R ex Tb (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : (𝐑𝐓).Perms) h s col :=
  routeLeafTDCol_eq Tb (plusWL X R ex) (plusCouponOutS X R ex) h s

/-! ## The fallback tables of the read cups and the read caps -/

variable (carries : Fin (𝐑𝐓).signature.coupons → Bool) (lo' : Letter → Fin (𝐑𝐓).letters)
  (hd' : ∀ a, lo' (dualLetter a) = (𝐑𝐓).dual (lo' a)) (hF' : ∀ a, Forced (𝐑𝐓) (plusTD_laws X R ex) (letterCapOf lo' hd' a))
  (table : ℕ → (u v : Word) → Option (OExpr (𝐑𝐓).signature (u.map lo') (v.map lo')))

/-- **The fallback program of the read cups**: the fixed table of the read cups over the typed letters, the read cup
of a letter read as one leaf. -/
abbrev plusCupFbP : Program (Word × (𝐑𝐓).Perms × SelWord (𝐑𝐓) × Fin (plusML X R ex).blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding (plusML X R ex).blocks)))) (eBits Tb LB) :=
  EvenProg.cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb (plusCouponOutS X R ex) carries
    (plusLeafTD X R ex Tb) (letterCupH lo' (SelAlg.explicit (𝐑𝐓)) Tb (plusLeafTD X R ex Tb)) LB α𝐏

set_option maxHeartbeats 300000 in
/-- **The fallback program of the read caps**: the fixed table of the read caps over the typed letters. -/
abbrev plusCapFbP : Program (Word × (𝐑𝐓).Perms × SelWord (𝐑𝐓) × SelWord (𝐑𝐓) × Fin (plusML X R ex).blocks)
    Tb.Entry (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding (plusML X R ex).blocks))))) (eBits Tb LB) :=
  EvenProg.capTableProgram (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb (plusCouponOutS X R ex) carries
    (plusLeafTD X R ex Tb) LB α𝐏

end SymPlGH.Paper.Section14Record
