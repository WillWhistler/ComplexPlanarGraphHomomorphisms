module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksValues
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksLive

/-!
# The evaluation expression of `D⁺` vanishes off the values at the legs read backwards (Lemma 14.37)

At the datum of `D⁺` over the typed datum at the root lift, with values printed at the legs read backwards
(`PrintsLegs`), the evaluation expression vanishes at every private tuple agreeing with a public tuple of `D⁺` at the
kept positions and differing from the printed values at an added position (`liftSum_evalWith_eq_zero_of_chains_plus`): the hypothesis `hUsome` of the conversion, with the
propagation `fun z => some (addedVal pvU src z)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐦𝐚𝐭𝐞" => tablePerm_dual D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐓𝐃𝐃" => (plusTD X R ex).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a


/-- **The evaluation expression of `D⁺` vanishes off the values proposed at the legs read backwards** (Lemma
14.37; the hypothesis `hUsome` of the conversion for the propagation
`fun z => some (addedVal pvU src z)`), at the datum of
`D⁺` over the typed datum at the root lift. -/
theorem liftSum_evalWith_eq_zero_of_chains_plus (Cat : PlusCatalogue (plusDataAt X R ex)) (Ev : EvalData (P := plusDataAt X R ex))
    (K : RecordKit) (r : Record) (pvU : List (Fin (plusDataAt X R ex).labels) → ℕ → Fin (plusDataAt X R ex).labels)
    (hpv : PrintsLegs Cat K r (𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (plusDataAt X R ex).code pvU)
    (fc : Fin (plusDataAt X R ex).R.signature.coupons → Bool)
    (c₁ : Fin (plusDataAt X R ex).labels) (L : ℕ → Prop)
    (tbl : ℕ → (u v : Word) → Option (OExpr (plusDataAt X R ex).R.signature (u.map (plusDataAt X R ex).X.letterOf) (v.map (plusDataAt X R ex).X.letterOf)))
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin (plusDataAt X R ex).R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr (plusDataAt X R ex).R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr (plusDataAt X R ex).R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r)
        (Record.addStarts Cat K r (Record.runStarts Cat K r))) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {E : OExpr (plusDataAt X R ex).R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusDataAt X R ex).X (Cat.plusProgram r.program) (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 =
      some (⟨[], [], E⟩, ps))
    {Ep : OExpr (plusDataAt X R ex).R.signature [] []} {psp : List ℕ}
    (hEp : CExpr.expandVars (plusDataAt X R ex).X (Cat.plusProgram r.program)
      (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 = some (⟨[], [], Ep⟩, psp))
    {E' : OExpr (plusDataAt X R ex).R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars { (plusDataAt X R ex).X with table := tbl } (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).1
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 = some (⟨[], [], E'⟩, ps'))
    (hm : MatchAt ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (plusDataAt X R ex).readers ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) (plusDataAt X R ex).code (plusDataAt X R ex).readers_le (plusDataAt X R ex).X { (plusDataAt X R ex).X with table := tbl }
      (Cat.plusProgram r.program) (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).1
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2
      (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1
      (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).2)
    (hmp : MatchAt ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (plusDataAt X R ex).readers ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) (plusDataAt X R ex).code (plusDataAt X R ex).readers_le (plusDataAt X R ex).X { (plusDataAt X R ex).X with table := tbl }
      (Cat.plusProgram r.program) (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).1
      (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2
      (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2
        (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1
      (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2
        (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).2)
    (hnames : ∀ n, n ∈ Cat.oldNames → n ∈ (routeTable X R).oldLetters) (htr : Cat.TransColour)
    (hcov : r.Covered Cat K) (hold : Cat.OldWords r.program)
    (hwireO : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames)
    (z : Fin ps.length → Fin (plusDataAt X R ex).labels)
    (hz : ∀ i c, forcedFin (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).2 i = some c → z i = c)
    (t : Fin ps'.length → Fin (plusDataAt X R ex).labels)
    (ht : ∀ j i, srcFin (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 j = some i → t j = z i)
    (hne : ∃ j, srcFin (N := ps.length) (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 j = none ∧
        t j ≠ addedVal pvU (siteFrom (plusDataAt X R ex).X (Cat.plusProgram r.program) L
          (islandSitesB fc c₁) (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
          (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 z j) :
    liftSum ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (plusDataAt X R ex).readers ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) (plusDataAt X R ex).code (plusDataAt X R ex).readers_le 1 E' ps' (List.ofFn t) = 0 := by
  refine liftSum_evalWith_eq_zero_of_chains Cat Ev K r (𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (plusDataAt X R ex).code pvU hpv fc c₁ L tbl
    ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
    (routeMat (plusCore X R ex) 𝐟 𝐜) (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) _ 1 hK hfc hfcE hfcR
    hwire hlen hc hc' hE hEp hE' hm hmp ?_ ?_ z hz t ht hne
  · intro y hy
    unfold liftSum at hy
    obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    split_ifs at hℓ with hag
    · exact readsRange_of_agrees (plusDataAt X R ex).code (plusDataAt X R ex).readers_le (plusX X R ex)
        (Cat.plusProgram r.program) hEp ℓ (List.ofFn y) hag
    · exact absurd rfl hℓ
  intro y hy k hk j hj s x₀ i h0 hchk
  exact plusLive_bwdLeg_of_liftSum X R ex (plusDataAt X R ex).code (plusDataAt X R ex).readers_le Cat K r hnames htr hcov
    hold hwireO hEp (List.ofFn y) hy hk h0 hchk hj

end SymPlGH.Paper.Section14Record
