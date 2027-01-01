module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportFactsS
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableT
public import SymPlGH.Paper.Section14RecordPlusEvalTable

/-!
# The facts of the typed datum of `D⁺` asked by the walk of a private expression (Section 14.10; Lemma 14.37)

A private expression of an entry of `D⁺` is expanded by a table `tbl` with the transports of `D⁺` at the transport
label. When the entries of `tbl` are untwisted and forced by the natural laws of the lifts (the laws `RouteLiftNat`
of the crossings and transports of `D⁺`), the facts of the typed datum asked by the walk hold at `tbl`
(`privTransportFacts`): the transports are those of `D⁺` (`plusTransportNodeTS`), the other entries are forced at every
lift (`forcedR_typedImage`). The evaluation table of `D⁺` has the transports of `D⁺` (`plusEvalTableT_tr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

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
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)

/-- **The facts of the typed datum of `D⁺` asked by the walk of an expression expanded by a table `tbl`**
(Lemma 14.37): `tbl` has the transports of `D⁺` at the transport label, and its entries are
untwisted and forced by the natural laws of the lifts. -/
def privTransportFacts
    (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (htr : ∀ u v, tbl (plusTrLabel X R) u v = plusTableT X R ex (plusTrLabel X R) u v)
    (htabU : ∀ l u v e, tbl l u v = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (hforced : ∀ l, l ≠ plusTrLabel X R → ∀ u v e, tbl l u v = some e → ForcedRBy (𝐋𝐍) e)
    (ws : WordProgram) (PT : DecoProgram) :
    PlusTransportFacts (laws := plusTD_laws X R ex) (T := 𝐓𝐋𝐔) (readers := fun a => (plusRD X R ex).readerCount a)
      (hreaders := 𝐡𝐫𝐝) (act := 𝐚𝐜𝐭) (PT := PT)
      (I := plusTypedImage X R ex) (lo₀ := plusLo X R ex) (table₀ := tbl) (ws := ws)
      (couponOut := plusCouponOutS X R ex) (cl := stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
      (tr := stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) (trLabel := plusTrLabel X R)
      (couponOutL := plusCouponOutLS X R ex) (A := plusTwist X R ex) (lo' := (plusTD X R ex).lo)
      (tl := routeTypedLetter 𝐍 (routePerm X)) where
  hd' := (plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)
  hlo := lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)
  hmate := routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite)
  hdual := routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite)
  hcup := plusHcupT X R ex
  couponLetters := plusCouponOutS_letters X R ex
  hco := plusCouponOutLS_spec X R ex
  hcoL := plusCouponOutLS_letters X R ex
  hA1 := plusTwist_unit X R ex
  hact := fun g => copySlotConj_one _ _ g
  htabU := htabU
  forcedT := fun l hl u v e he ρ hU => LiftedLetters.forcedR_typedImage (plusTypedImage X R ex) (plusTD_laws X R ex)
    (plusTwist X R ex) (plusTwist_unit X R ex) ρ e hU (hforced l hl u v e he)
  lo := stateLoT (plusTD X R ex) 𝐬
  tp := plusStateTpS X R ex
  tin := plusStateTpS_input X R ex
  tout := plusStateTpS_output X R ex
  capG := stateCapG (plusTD X R ex) 𝐬 𝐟 𝐜 (cur := plusCurS X R) (m₀ := routeM₀ X)
    (tablePerm_dual D DL DR C X.fixed X.finite)
  Q := fun y => ∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL y = canonLetter 𝐍 x
  natural := plusStateTpS_natural X R ex
  keeps := plusTransportKeepsS X R ex
  htrans := fun s t e he ρ hU i fb hpw =>
    plusTransportNodeTS X R ex (plusTypedImage X R ex) (plusTypedImage_coupon X R ex) ws PT s t e
      ((htr _ _).symm.trans he) ρ hU i fb hpw

/-- **The evaluation table of `D⁺` has the transports of `D⁺` at the transport label.** -/
theorem plusEvalTableT_htr
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (u v : Word) :
    plusEvalTableT X R ex isl (plusTrLabel X R) u v = plusTableT X R ex (plusTrLabel X R) u v :=
  plusEvalTableT_tr X R ex isl u v

/-- **The entries of the evaluation table of `D⁺` are untwisted** when those of the island table are. -/
theorem plusEvalTableT_untwisted
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (hisl : ∀ l, l ≠ plusTrLabel X R → ∀ u v e, isl l u v = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e) :
    ∀ l u v e, plusEvalTableT X R ex isl l u v = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e := by
  intro l u v e he
  by_cases hl : l = plusTrLabel X R
  · subst hl
    rw [plusEvalTableT_tr] at he
    exact plusTableT_untwistedT X R ex _ u v e he
  · rw [plusEvalTableT_ne X R ex isl hl] at he
    exact hisl l hl u v e he

/-- **The entries of the evaluation table of `D⁺` off the transport label are forced by the natural laws of the
lifts** when those of the island table are. -/
theorem plusEvalTableT_forced
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (hisl : ∀ l, l ≠ plusTrLabel X R → ∀ u v e, isl l u v = some e → ForcedRBy (𝐋𝐍) e) :
    ∀ l, l ≠ plusTrLabel X R → ∀ u v e, plusEvalTableT X R ex isl l u v = some e → ForcedRBy (𝐋𝐍) e := by
  intro l hl u v e he
  rw [plusEvalTableT_ne X R ex isl hl] at he
  exact hisl l hl u v e he

end SymPlGH.Paper.Section14Record
