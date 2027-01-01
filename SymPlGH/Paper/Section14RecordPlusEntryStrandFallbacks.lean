module

public import SymPlGH.Paper.Section14RecordPlusEntryStrandPrograms

/-!
# The fallbacks of the transports of the states of the currents of `D⁺` (Section 14.10, Lemma 14.37)

The fallback program of the transports (`plusTrFbStrandP`, the fixed table of the transports of the states over the
typed letters on the currents of the walk) and the weight of the fallbacks (`plusFbStrandW`) at the currents of `D⁺`,
the bank letters and the strands.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits eBits)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

attribute [local irreducible] plusCore plusTD

variable {laws : (plusTDatum X R ex).Laws} {M : MoritaLines (plusTDatum X R ex) laws} {hsize : ∀ b, 0 < M.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  (tp : Letter → ℕ → Fin (plusTDatum X R ex).signature.coupons)
  (tin : ∀ x N, (plusTDatum X R ex).signature.input (tp x N) = [plusLoS X R ex N x, plusClStrand X R ex N])
  (tout : ∀ x N, (plusTDatum X R ex).signature.output (tp x N) =
    [plusClStrand X R ex (plusTrStrand X R x N), plusLoS X R ex N x])
  (couponOut : Fin (plusTDatum X R ex).signature.coupons → (plusTDatum X R ex).Perms → SelWord (plusTDatum X R ex) →
    SelWord (plusTDatum X R ex))
  (carries : Fin (plusTDatum X R ex).signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin (plusTDatum X R ex).letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr (plusTDatum X R ex).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount e →
    (plusTDatum X R ex).Perms → SelWord (plusTDatum X R ex) → Fin M.blocks → Tb.Entry)

/-- **The fallback program of the transports** at the currents of `D⁺`: the fixed table of the transports of the
states over the typed letters, on the currents of the walk. -/
abbrev plusTrFbStrandP : Program (Word × ℕ × (plusTDatum X R ex).Perms × SelWord (plusTDatum X R ex) × Fin M.blocks)
    Tb.Entry (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB) :=
  EvenProg.trTablePS (plusLoS X R ex) (plusClStrand X R ex) (plusTrStrand X R) tp tin tout Tb couponOut carries leaf LB
    (plusAlpha X R) (plusGl X R)

/-- **The weight of the fallbacks** at the currents of `D⁺`: that of the fixed tables of the read cups, the read caps
and the transports over the typed letters. -/
abbrev plusFbStrandW (hF' : ∀ a, Forced (plusTDatum X R ex) laws (letterCapOf (plusTD X R ex).lo
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    a)) : ℕ :=
  fbWTyped (plusAlpha X R) (plusTD X R ex).lo
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    hF' (fun _ _ _ => none) (plusLoS X R ex) (plusClStrand X R ex) (plusTrStrand X R) tp tin tout Tb couponOut carries
    leaf LB (plusGl X R)

end SymPlGH.Paper.Section14Record
