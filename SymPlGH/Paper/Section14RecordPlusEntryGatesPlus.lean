module

public import SymPlGH.Paper.Section14RecordPlusEntryGatesIndexed
public import SymPlGH.Paper.Section14RecordPlusEntryStrandPrograms
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines

/-!
# The gates of the transports of `D⁺` (Section 14.10, Lemma 14.37)

The gates of the transports of the states of the currents of `D⁺` (the bank letters and the strands; `plusCurS`,
`plusTIdxS`), at any probe tables of the lines of `D⁺`: their entries (`plusGateES`), the program of the entries
(`plusGateEPS`, `plusGateEPS_run`) and the bound of their weights (`plusGateWBS`, `plw_plusGateES_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits plBits)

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

variable {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  (Pt : ProbeTables (plusML X R ex) (plusML_size_pos X R ex) Λ val) (LB : LedgerOps Λ)

/-- **The gate of the transport of the states of `D⁺`** at a typed letter and a state. -/
abbrev plusGateS (y : Letter) (M : ℕ) :=
  gateI (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R) y M

/-- **The entry of the gate of `D⁺`** at a typed letter, a state and a label. -/
abbrev plusGateES : Letter → ℕ → (plusTDatum X R ex).Perms → Pt.LEntry :=
  gateIE (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R)
    (plusMLs X R ex) Pt LB

/-- **The program of the entries of the gates of `D⁺`.** -/
abbrev plusGateEPS : Program (Letter × ℕ × (plusTDatum X R ex).Perms) Pt.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits Pt LB) :=
  gateIEP (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R)
    (plusMLs X R ex) Pt LB (plusCurSP X R)

/-- **The bound of the weights of the entries of the gates of `D⁺`.** -/
abbrev plusGateWBS : ℕ :=
  gateIWB (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R)
    (plusMLs X R ex) Pt LB

/-- **The program gives the entries of the gates of `D⁺`** (the hypothesis `hgate` of the walk). -/
theorem plusGateEPS_run (y : Letter) (M : ℕ) (h : (plusTDatum X R ex).Perms) :
    (plusGateEPS X R ex Pt LB).run (y, M, h) = plusGateES X R ex Pt LB y M h :=
  gateIEP_run (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) (plusTIdxS_canon X R ex) 𝐬
    (plusTypedCouponsOf X R ex) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R)
    (plusCurS_tr X R) (plusCurS_m₀ X R) (plusCurS_canon X R) (plusMLs X R ex) Pt LB (plusCurSP_run X R) y M h

/-- **The entries of the gates of `D⁺` weigh at most `plusGateWBS`** (the hypothesis `hGw` of the walk). -/
theorem plw_plusGateES_le (y : Letter) (M : ℕ) (h : (plusTDatum X R ex).Perms) :
    Pt.plw LB.wt (plusGateES X R ex Pt LB y M h) ≤ plusGateWBS X R ex Pt LB :=
  plw_gateIE_le (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) (plusTIdxS_canon X R ex) 𝐬
    (plusTypedCouponsOf X R ex) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R)
    (plusCurS_tr X R) (plusCurS_m₀ X R) (plusCurS_canon X R) (plusMLs X R ex) Pt LB y M h

end SymPlGH.Paper.Section14Record
