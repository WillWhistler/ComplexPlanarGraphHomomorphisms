module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleProg
public import SymPlGH.Paper.Section14RecordPlusEntryWalkLaws
public import SymPlGH.Paper.Section14RecordPlusEntryWalkVacuous
public import SymPlGH.Paper.Section14RecordPlusEntryTransportFactsS

/-!
# The premises of the data of an entry of `D⁺` at a tuple from the laws of the walk (Lemma 14.37)

The walk of an entry of `D⁺` reads its expression at the condition of the walk at the typed datum (`routeQt`), at the
oracle values `Or`, `Ir` and the turn coordinates of the expansion. At that condition the laws of the walk hold
(`plusTDWalkLaws`, at the facts of the typed datum `plusTransportFactsT`; the condition along the outputs of the island
cores is `False`), every node where it holds expands, no node is an island core (`coreFactsL_noIsland`), every coupon
carries positions (`occReadOI_carriesAll`), the hypotheses of the probe evaluator hold without local maps, strips and
leaf coupons at the coupon matrices of the datum (`probeHypsL_noFlags`), and the transports are those of the states of
the currents: `PlusTupWalk`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.UnitEquation
  SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X R ex).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram) (cOf : Ctx → CExpr (plusRD X R ex).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X R ex).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (fun _ => false)
    (plusTableT X R ex)).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X R ex
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X R ex Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X R ex Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X R ex Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X R ex) 𝐡𝐝₀ (fun _ => false) (plusTableT X R ex))
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭)
    (plusTwist X R ex) ρ k) exprDecoP

section Open

attribute [local irreducible] plusCore plusTD

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X R).names (routePerm X)
/-- The expansion of the datum letters with read caps. -/
local notation "𝐗𝐃" => datumExpansionAt (plusLo X R ex) 𝐡𝐝₀ (fun _ => false) (plusTableT X R ex)
/-- The word program of the decorated program of the input. -/
local notation "𝐖𝐒" => eraseDecorated (exprDecoP.run x).2
/-- The typed decorated program of the input. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 (exprDecoP.run x).2
/-- The reading at the typed datum. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X R ex) slot0 (marksProgram.run (x, ys)) ys vals₀) (plusTD X R ex).lo
  (routeUntyped X R) (plusUntyped_readerCountT X R ex) (fun h => (vzP.run (x, ys)).getD h 1) (exprDecoP.run x).2
  (plusAct X R ex) (fun i => (kappaP.run (x, ys)).getD i 1)
/-- The turn coordinates of the word nodes. -/
local notation "𝐰𝐩" => turnCoords 𝐗𝐃 (letterCupOf (plusLo X R ex) 𝐡𝐝₀) 𝐖𝐒
/-- The facts of the typed datum asked by the walk. -/
local notation "𝐅" => plusTransportFactsT X R ex 𝐖𝐒 𝐏𝐓
/-- The condition of the walk at the typed datum. -/
local notation "𝐐𝐭" => routeQt 𝐓𝐋𝐔 (𝐫𝐝) (plusAct X R ex) 𝐏𝐓 𝐃𝐓 (plusLo X R ex) 𝐡𝐝₀ (fun _ => false) (plusTableT X R ex)
  𝐖𝐒 (plusTrLabel X R) (readerCount_le_textLabelCount 𝐑𝐓) 𝐜𝐨𝐝𝐞 (plusTwist X R ex) (plusTD X R ex).lo 𝐭𝐥
  (plusReaders_le X R ex) 𝐰𝐩 (laws := plusTD_laws X R ex) (mat := 𝐦𝐚𝐭) Or Ir

/-- **The premises of the data of an entry of `D⁺` at a tuple, beyond the laws of the walk**: `PlusTupProg` at the
condition of the walk at the typed datum (`routeQt`), with its laws (`plusTDWalkLaws`), the expansions of the nodes
where it holds, no island cores, every coupon carrying positions, the hypotheses of the probe evaluator without local
maps, strips and leaf coupons, at one key, and the transports of the states of the currents. -/
def PlusTupWalk (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (Ks KB : ℕ) (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X R ex).letters) → Fin ((plusRD X R ex).readerCount a)) (loProgram : _) (hlo : _) (vzP : _)
    (kappaP : _) (marksProgram : _) (turnsProgram : _) (insP : _) (tvP : _) (ivProgram : _) (vals₀ : ℕ → (plusRD X R ex).Perms)
    (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝)) (Or Ir : ℕ → DecoSel 𝐑𝐓 𝐑𝐓.Perms)
    (Qb : CExpr (plusRD X R ex).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop) (hy : _) (hHO : _) (Qr : _) (LH : _)
    (SH : _) (PH : _) (htop : _) (hbrP : _) (hout : _) (hC0 : _) (hLWout : _) (hLWtab : _) (hir : _) (hOr : _)
    (hCw : _) (hew : _) (hturnsE : _) (hbank : _) (hCwB : _) (hlay : _) :=
  PlusTupProg X R ex (plusTableT X R ex) (fun _ => false) Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run
    (constant _ _ (fun _ => none))
    ((tabOPK (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (routeUntyped X R)
      (plusClStrandP X R ex) s₀ (plusTrLabel X R) (constant _ _ false) (constant _ _ []) (constant _ _ [])).comp
      (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R)
        (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusAct X R ex)))
    (constant _ _ false) (fun _ => true) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
    s₀ KT Cw ew Ks KB hKs slot0 loProgram hlo vzP kappaP marksProgram turnsProgram insP tvP ivProgram (constant _ BB false) vals₀ hexpP0 x ys
    Or Ir
    𝐐𝐭 Qb (fun _ _ _ _ => False) hy (fun _ => false) hHO (plusTableT X R ex) Qr 1 LH SH PH
    ⟨routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K),
      probeHypsL_noFlags (hcupX := fun _ => rfl) .., htop, fun _ _ _ h => absurd h (by simp)⟩
    (fun c _ _ h => inPC_eq_wordPerm _ _ _ c h) (fun c _ _ h => outPC_eq_wordPerm _ _ _ c h) le_rfl
    (by intro l h; exact absurd h (by simp)) htop
    (fun c' _ _ => coreFactsL_noIsland _ _ _ _ _ _ c') hbrP (by intro s; simp [constant_run])
    (TDWalkLaws.mono (plusTDWalkLaws 𝐅 Or Ir (fun _ _ => rfl) (plusLo X R ex) (exprDecoP.run x).2 _
      (letters_den_retypeRef (T := 𝐓𝐋𝐔) (lo := plusLo X R ex) (tl := 𝐭𝐥) (loT := (plusTD X R ex).lo)
        (P := (exprDecoP.run x).2) (D₀ := marksReading (plusLo X R ex) slot0 (marksProgram.run (x, ys)) ys vals₀)
        (untyped := routeUntyped X R) (hcount := plusUntyped_readerCountT X R ex)
        (vals := fun h => (vzP.run (x, ys)).getD h 1) (κ := fun i => (kappaP.run (x, ys)).getD i 1)
        (hun := fun b => (plusUntyped_readerCountT X R ex b).symm) (hunlo := plusUntyped_loT X R ex)
        (hlo := plusWord_hlo X R ex) (hdual := plusWord_hdual X R ex) (hmate := plusWord_hmate X R ex)))
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.elim))
    hout hC0 hLWout hLWtab (by intro l a b q v _ _ h; exact absurd h (by simp)) hir hOr (fun _ _ => rfl)
    (by intro s q v _ _ _ _ off ρ t τ h; exact (NodesFit.here _ _ _ _ _ h.1).elim)
    (by intro f g q v _ h; exact absurd h (by simp)) hCw hew hturnsE hbank hCwB (occReadOI_carriesAll _ _)
    (fun _ _ _ _ h => ⟨h.1.choose, h.1.choose_spec.choose, h.1.choose_spec.choose_spec.1⟩) (fun _ _ _ _ h => h.elim)
    hlay (by intro l a b q v _ off ρ τ h; exact (NodesFit.here _ _ _ _ _ h.1).elim) (constant _ _ false)
    (constant _ _ []) (constant _ _ []) (by intro l; simp [constant_run]) rfl
    (by intro l a b q v _ off ρ t τ h; exact (NodesFit.here _ _ _ _ _ h.1).elim)
    (by intro l a b q v _ off ρ t τ h; exact (NodesFit.here _ _ _ _ _ h.1).elim)

end Open

end SymPlGH.Paper.Section14Record
