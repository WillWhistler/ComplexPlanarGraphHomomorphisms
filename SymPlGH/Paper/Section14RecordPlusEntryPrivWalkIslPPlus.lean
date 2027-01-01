module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPWalk

/-!
# The program of the hook of the island cores of an entry of `D⁺` (Lemma 14.43)

At the datum of `D⁺`, its tables and probe tables chosen in the ledger (`plusTabsAt`, `plusPtAt`, `plusRdAt`), the
lifted letters of its typed datum on its letters, its slot twists, its Morita lines and the island data `D` over a
table of the probes, the program of the hook of the island cores of the walk of an entry is the program of the hook at
the caps of the probe fold, with the keyed handle programs of `D` and the label programs of the closure, local and
strip labels of the island cores of the route (`plusIslP`). At every composite of the expression of the walk passing
the island test it computes the hook of the island cores at the lifts (`plusIslP_walk`, from `routeIslPLK_walk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)
  {rail : Letter → Bool}
  {tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))}
  {TR : ReplayTable (routeLetters X).K.K} {NT : NodeTables (plusRD X R ex).signature} {states : Set MacroState}
  (Dp : RouteIslandC (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex) (plusML X R ex) rail tbl
    TR NT states)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X R ex).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)

set_option quotPrecheck false
set_option hygiene false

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
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X R ex Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X R ex Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X R ex Gx val hval
/-- The untyped letter of a typed slot. -/
local notation "𝐔𝐋" => untypeLetter (R := plusTDatum X R ex) (R₀ := plusRD X R ex)
  (fun a => (plusRD X R ex).readerCount a)
  (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex b).symm)
/-- The table of the route. -/
local notation "𝕋" => routeTable X R

/-- **The program of the hook of the island cores of an entry of `D⁺`**: `routeIslPLK` at
the datum, the tables and the lifted letters of `D⁺`, the island data `Dp` and the label programs of the closure, local
and strip labels of the island cores of the route. The program `islP` of the tuple of an entry. -/
def plusIslP := routeIslPLK (D := Dp) (railT := routeRail X) (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k)
    (Gl := plusGl X R) (d := 𝐝) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X R)
    (hun := fun b => (plusUntyped_readerCountT X R ex b).symm) (act := plusAct X R ex) (Pt := 𝐏𝐭) (Rd := 𝐑𝐝)
    (code₀ := textLabelCode (plusRD X R ex)) (locLP := routeLocLP (𝕋) (𝕋).islandLabel)
    (stripLP := routeStripLP (𝕋) (𝕋).islandLabel) (hr := readerCount_le_textLabelCount (𝐑𝐓))
    (code := textLabelCode (plusTDatum X R ex)) (hrL := plusReaders_le X R ex)
    (wt := (EvenProg.scalarLedgerOps Γ k).wt)
    (Cons := (𝐓𝐋𝐔).consTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝)) (lift := (𝐓𝐋𝐔).σ)
    (ty := fun w l => (𝐓𝐋𝐔).word w l)
    (lmatL := (𝐓𝐋𝐔).lmatTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex))
    (prowL := (𝐓𝐋𝐔).prowTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex))
    (eS := EvenProg.slotLBits (plusRD X R ex).letters (𝐫𝐝)) (sF := 𝐔𝐋) (sD := 𝐔𝐋) (mat := 𝐦𝐚𝐭) (A := plusTwist X R ex)
    (ML := plusMLs X R ex)
    (gl := fun a Q => Dp.gateLabelsL (act := plusAct X R ex) (𝐫𝐝) (fun t => by
      unfold plusAct; exact copySlotConj_apply_one _ _ t) a Q)

/-- **The island equation of the walk of an entry of `D⁺`** (Lemma 14.43):
`routeIslPLK_walk` at the data of `plusIslP`, at the slot twists, the readers, the typed letters and the duals of the
typed datum of `D⁺`. -/
theorem plusIslP_walk :
    type_of% (routeIslPLK_walk (D := Dp) (railT := routeRail X) (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k)
      (Gl := plusGl X R) (d := 𝐝) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X R)
      (hun := fun b => (plusUntyped_readerCountT X R ex b).symm) (act := plusAct X R ex) (Pt := 𝐏𝐭) (Rd := 𝐑𝐝)
      (code₀ := textLabelCode (plusRD X R ex)) (locLP := routeLocLP (𝕋) (𝕋).islandLabel)
      (stripLP := routeStripLP (𝕋) (𝕋).islandLabel) (hr := readerCount_le_textLabelCount (𝐑𝐓))
      (code := textLabelCode (plusTDatum X R ex)) (hrL := plusReaders_le X R ex)
      (wt := (EvenProg.scalarLedgerOps Γ k).wt)
      (Cons := (𝐓𝐋𝐔).consTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝)) (lift := (𝐓𝐋𝐔).σ)
      (ty := fun w l => (𝐓𝐋𝐔).word w l)
      (lmatL := (𝐓𝐋𝐔).lmatTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex))
      (prowL := (𝐓𝐋𝐔).prowTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex))
      (eS := EvenProg.slotLBits (plusRD X R ex).letters (𝐫𝐝)) (sF := 𝐔𝐋) (sD := 𝐔𝐋) (mat := 𝐦𝐚𝐭) (A := plusTwist X R ex)
      (ML := plusMLs X R ex)
      (gl := fun a Q => Dp.gateLabelsL (act := plusAct X R ex) (𝐫𝐝) (fun t => by
        unfold plusAct; exact copySlotConj_apply_one _ _ t) a Q) (loT := (plusTD X R ex).lo)
      (hτ := plusSlotTwist X R ex)
      (hcount := plusUntyped_readerCountT X R ex) (hunlo := plusUntyped_loT X R ex) (hlo := plusWord_hlo X R ex)
      (hS := plusActsOnSorts X R ex) (mate := tablePerm_dual D DL DR C X.fixed X.finite)) :=
  routeIslPLK_walk (D := Dp) (railT := routeRail X) (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k)
      (Gl := plusGl X R) (d := 𝐝) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X R)
      (hun := fun b => (plusUntyped_readerCountT X R ex b).symm) (act := plusAct X R ex) (Pt := 𝐏𝐭) (Rd := 𝐑𝐝)
      (code₀ := textLabelCode (plusRD X R ex)) (locLP := routeLocLP (𝕋) (𝕋).islandLabel)
      (stripLP := routeStripLP (𝕋) (𝕋).islandLabel) (hr := readerCount_le_textLabelCount (𝐑𝐓))
      (code := textLabelCode (plusTDatum X R ex)) (hrL := plusReaders_le X R ex)
      (wt := (EvenProg.scalarLedgerOps Γ k).wt)
      (Cons := (𝐓𝐋𝐔).consTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝)) (lift := (𝐓𝐋𝐔).σ)
      (ty := fun w l => (𝐓𝐋𝐔).word w l)
      (lmatL := (𝐓𝐋𝐔).lmatTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex))
      (prowL := (𝐓𝐋𝐔).prowTL (plusTD_laws X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex))
      (eS := EvenProg.slotLBits (plusRD X R ex).letters (𝐫𝐝)) (sF := 𝐔𝐋) (sD := 𝐔𝐋) (mat := 𝐦𝐚𝐭) (A := plusTwist X R ex)
      (ML := plusMLs X R ex)
      (gl := fun a Q => Dp.gateLabelsL (act := plusAct X R ex) (𝐫𝐝) (fun t => by
        unfold plusAct; exact copySlotConj_apply_one _ _ t) a Q) (loT := (plusTD X R ex).lo)
      (hτ := plusSlotTwist X R ex)
      (hcount := plusUntyped_readerCountT X R ex) (hunlo := plusUntyped_loT X R ex) (hlo := plusWord_hlo X R ex)
      (hS := plusActsOnSorts X R ex) (mate := tablePerm_dual D DL DR C X.fixed X.finite)

end SymPlGH.Paper.Section14Record
