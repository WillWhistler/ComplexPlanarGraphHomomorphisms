module

public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.RouteSlotKinds

/-!
# The strip entries of the route read two runs

See Lemma 14.37: the strip entry of an island core is the read fold of its far word through the
gate of the enlarged leg, which reads no slot.

So the strip entry reads its far word and the dual word in two runs of equal length (`coreAt_sl_twoRuns`, from
`readsInTwoRuns_readFold`), and every table of the expansion of the route at a strip label does
(`routeStrip_twoRuns`): the premise `hstripE` of the lifts followed at the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Cores

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} (H : RouteCoupons κ (T := T) C)

/-- **A strip entry of the island cores reads two runs of equal length** (Lemma 14.37): its far word and
the dual word, at every right lift. -/
theorem coreAt_sl_twoRuns {G : Type} [Group G] {RT : RecordDatum L} (TL : LiftedLetters RT (C.datum f conj).letters G)
    {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
      (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}
    {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {sh : Bool} {us vs : Word} {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt (.sl sh) us vs =
      some e) :
    ReadsInTwoRuns TL e := by
  simp only [RouteCoupons.coreAt] at he
  by_cases h : us = enlargedLegWord (T.L.strand sh) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · rw [dite_eq_left h] at he
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := slAtOf_readFold he'
    exact readsInTwoRuns_castSource TL _ (readsInTwoRuns_castTarget TL _ (readsInTwoRuns_castTarget TL _
      (readsInTwoRuns_readFold TL _ _ _ _ (fun a Q => readSlots_of_forcedBy _ (forcedBy_stripGate
        (good := fun _ => True) (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) a Q)) _ _)))
  · rw [dite_eq_right h] at he
    cases he

end Cores

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every table of the expansion of the route at a strip label reads two runs of equal length**
(Lemma 14.37), at every
word program. -/
theorem routeStrip_twoRuns {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL : LiftedLetters RT ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).letters H) (ws : WordProgram) :
    ∀ l s t e, routeStripL X l = true →
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table).table l (portWordAt ws s)
        (portWordAt ws t) = some e → ReadsInTwoRuns TL e := by
  intro l s t e hl he
  obtain ⟨sh, hk⟩ := routeStripL_sl X l hl
  change (routeTableSide X).table l _ _ = some e at he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he
  exact coreAt_sl_twoRuns _ TL he

end Route

end SymPlGH.Record.Direct
