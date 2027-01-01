module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomR
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryZstar
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields

/-!
# The lifted record of the route vanishes off the gate of the carried positions

Lemmas 14.34, 14.36 and 14.37 (computing the reading directly also returns zero off `Z_*`); Section 14.

At an input whose closed text expands to `E` with positions `ps`, and a tuple of the domain the gate of the carried
positions rejects, the lifted records of the labellings agreeing with the tuple sum to zero (`routeEntry_offZ`): a
labelling with a nonzero record is consistent at the lifts (`LiftedLetters.cons_of_twRecord_ne_zero`), the text and the
expression of the walk have one expansion (`routeEnv_hexp`, `routeEnv_closed`), the tuple lies in the domain at the
expression of the walk (`routeDomPAt_dom`), and the gate passes every tuple read by such a labelling (`hgate`, given
by `routeFam_gate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open scoped BigOperators

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)
/-- The final states of the replay of the design of the route. -/
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
/-- The word programs of the final states of the replay with the readers at the cuts. -/
local notation "WSOF" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X)
  (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The compressed expressions of the final states of the replay with the readers at the cuts. -/
local notation "COF" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)

/-- The lifted record of the route. -/
local notation "RECOF" => fun E ℓ => routeLiftRecord (routeTD X (routeTyping X)) (routePerm X)
  (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X))) (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 1 E ℓ
/-- The closed expansions of the expressions of the walks. -/
local notation "𝐞𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose
/-- The positions of the closed expansions of the expressions of the walks. -/
local notation "𝐩𝐬𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose

attribute [local instance] routeLabelsFintype

open Classical in
/-- **The lifted record of the route sums to zero off the gate of the carried positions**
(Lemmas 14.34, 14.36 and 14.37): at an input whose text expands to `E` with positions `ps` and a tuple of the domain
that a gate `zstarProgram` rejects, when the gate passes every tuple of the domain at the expression of the walk read by a
labelling consistent at the lifts, agreeing with the tuple and with a nonzero record (`hgate`, `routeFam_gate`). A
labelling agreeing with the tuple and with a nonzero record is consistent (`cons_of_twRecord_ne_zero`); the text and
the expression of the walk have one closed expansion (`routeEnv_hexp`, `routeEnv_closed`), and the tuple lies in the
domain there (`routeDomPAt_dom`). -/
theorem routeEntry_offZ
    (zstarProgram : Program (Input D × List (Fin dX)) Bool (prodBitEncoding (InputBits D) (listBitEncoding
      (finBitEncoding dX))) BB)
    (hgate : ∀ (x : Input D) (Y : List (Fin dX)),
      RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (RouteNatural X)
        (EvenProg.outPC (TX) (XX) (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y →
      ∀ ℓ, (routeTDatum X).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TX).dim (TX).σ
          ((TX).passage (routeTD_laws X (routeTyping X)))
          (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K))
          (routeTwist X (routeTyping X))
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          (routeReaders X) 1 (𝐞𝐟 x) ℓ →
        Agrees (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) (𝐞𝐟 x) ℓ (𝐩𝐬𝐟 x) Y →
        RECOF (𝐞𝐟 x) ℓ ≠ 0 → zstarProgram.run (x, Y) = true) :
    ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ},
      CExpr.expandVars (XX) (EvenDatumCore.routeWordsC (routeCutsOf X)
          (respellState ((routeDesignAt X d Cp finite).replay.run x).1))
        ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
          (routeTableSide X).NT (routeCutsOf X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)) =
        some (⟨[], [], E⟩, ps) →
      ∀ z : Fin ps.length → Fin dX, (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true →
        zstarProgram.run (x, List.ofFn z) = false →
        ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then
          RECOF E ℓ else 0) = 0 := by
  intro x E ps hE z hd hz
  have hY := routeDomPAt_dom X d Cp finite x (List.ofFn z) hd
  have hEf := (routeEnv_closed X d Cp finite x).choose_spec.choose_spec
  have h2 := hEf.symm.trans ((routeEnv_hexp X d Cp finite x).symm.trans hE)
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h2
  obtain ⟨hE₀, hps⟩ := h2
  subst hE₀ hps
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  by_cases hag : Agrees (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) (𝐞𝐟 x) ℓ (𝐩𝐬𝐟 x)
    (List.ofFn z)
  · rw [ite_eq_left hag]
    by_contra h0
    have hcons := ((TX).cons_of_twRecord_ne_zero (routeTwist_laws X (routeTyping X))
      (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
        (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))) (𝐞𝐟 x) ℓ h0).1
    have h1 := hgate x (List.ofFn z) hY ℓ hcons hag h0
    rw [hz] at h1
    exact Bool.false_ne_true h1
  · rw [ite_eq_right hag]

end Route

end SymPlGH.Record.Direct
