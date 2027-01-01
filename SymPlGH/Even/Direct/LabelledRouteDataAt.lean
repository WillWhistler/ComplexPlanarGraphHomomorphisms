module

public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Typed.TypedSelections
public import SymPlGH.Evaluation.Odd.Record.TypedSorts

/-!
# The data of the labelled record route at every even datum

Theorem 14.1, read in the labelled frame of Lemmas 14.34 and 14.37.

The data of the labelled record route exist at every design of the replay with move identities at the table of the
route whose final states are route-typed and have the shapes of the owners of the route, given a cyclic presentation
at the tag period of finite raw type, a program of the input computing the cuts of the circles of the respelled final
states and the three statements of the route at those states (`LabelledRouteData.nonempty_of_moves`): every other input
is read off the theorem that establishes it at the route. At the design of the route (`routeDesignAt`, `routeMovesAt`,
`routeFinal_typed`, `route_shapes_at`, `routeCutsP`) this gives the data at the entrance of an even datum from the
statements of the route there (`LabelledRouteData.nonempty_ofRoute`, `LabelledRouteData.ofRoute`), so at every even
datum (`labelledRouteData_of_evenDatum`): the input `labelled` of the statements (`labelled_of_routeOpenInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

/-! ## The rails of the typed datum of the route -/

section Rails

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)

/-- **A summed letter of the typed datum of the route is a rail** (Lemma 14.37): the typed copy of the datum letter
of a letter off the rails is not summed, a letter off the names being read as the first name, an old letter. -/
theorem routeSummed_rail (m : Equiv.Perm (ClassVariant D DL DR C)) (x : Letter)
    (h : railTyped (ClassVariant D DL DR C) (routeKeyData X R).names (routeRail X)
      ((routeLifted (routeTD X R) f conj (routePerm X)).lo m ((routeDatumAt X R).lo x)) = true) :
    routeRail X x = true := by
  by_contra hx
  have hx' : routeRail X x = false := by simpa using hx
  have h1 := routeSm_lo_of_rail X R x hx'
  have h2 := typedSm_routeLifted (κ := routeKeyData X R) (routeTD X R) f conj (s := routePerm X)
    ((routeDatumAt X R).lo x) m
  have h3 : railTyped (ClassVariant D DL DR C) (routeKeyData X R).names (routeRail X)
      ((routeLifted (routeTD X R) f conj (routePerm X)).lo m ((routeDatumAt X R).lo x)) =
      typedSm (routeKeyData X R) (ClassVariant D DL DR C)
        ((routeLifted (routeTD X R) f conj (routePerm X)).lo m ((routeDatumAt X R).lo x)) := by
    unfold railTyped typedSm untypedOfTyped
    rw [routeRail_eq X R]
    exact decide_eq_decide.mpr (mem_routeRailLetters X R).symm
  rw [h3, h2, h1] at h
  exact Bool.false_ne_true h

/-- **The sorts of a rail of the route are fixed by the lifts and the dual** (Lemmas 14.34 and 14.32: the strand of a
shore is read by the pointed code of the shore, which the lifts fix). -/
theorem routeLift_sorts (x : Letter) (hx : routeRail X x = true) (v w : Equiv.Perm (ClassVariant D DL DR C)) :
    ((routeTD X R).datum f conj).letterSort
        ((routeLifted (routeTD X R) f conj (routePerm X)).lo v ((routeDatumAt X R).lo x)) =
      ((routeTD X R).datum f conj).letterSort
        ((routeLifted (routeTD X R) f conj (routePerm X)).lo w ((routeDatumAt X R).lo x)) ∧
    ((routeTD X R).datum f conj).letterSort
        ((routeLifted (routeTD X R) f conj (routePerm X)).lo v ((routeDatumAt X R).lo (dualLetter x))) =
      ((routeTD X R).datum f conj).letterSort
        ((routeLifted (routeTD X R) f conj (routePerm X)).lo w ((routeDatumAt X R).lo x)) := by
  rw [routeRail_eq X R, decide_eq_true_iff, routeStrandL_eq, routeStrandR_eq] at hx
  have hold : x.1 ∉ (routeLetters X).oldLetters := by
    intro ho
    have : x.1 < (routeLetters X).letterCount := List.mem_range.mp ho
    omega
  obtain ⟨b, hb⟩ : ∃ b, routeNameSort X x.1 = .inr b := by
    rcases hx with hx | hx
    · exact ⟨false, routeNameSort_strandL X hold (by omega)⟩
    · exact ⟨true, routeNameSort_strandR X hold hx⟩
  have hmem : x.1 ∈ (routeKeyData X R).names := by
    obtain ⟨hL, hR, -⟩ := routeNames_phys X R
    rw [routeStrandL_eq] at hL
    rw [routeStrandR_eq] at hR
    rcases hx with hx | hx <;> rw [hx] <;> assumption
  have key : ∀ y : Letter, y.1 = x.1 → ∀ l : Equiv.Perm (ClassVariant D DL DR C),
      ((routeTD X R).datum f conj).letterSort
        ((routeLifted (routeTD X R) f conj (routePerm X)).lo l ((routeDatumAt X R).lo y)) = .inr b := by
    intro y hy l
    have hname : (routeKeyData X R).names[nameOf ((routeDatumAt X R).lo y)] = x.1 := by
      have := congrArg Prod.fst (untypedLetter_lo (routeDatumAt X R) (hy ▸ hmem : y.1 ∈ (routeKeyData X R).names))
      rw [← hy]
      exact this
    have hs := routeLifted_letterSort (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
      (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (fun c => typedCouponTable (routeDatumAt X R).couponTable
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (routeDatumAt X R).table_algebraic (routeActualsAt X) f conj (routePerm X) l ((routeDatumAt X R).lo y)
    refine hs.trans ?_
    rw [hname, hb, LocalCode.relabel_inr]
  exact ⟨(key x rfl v).trans (key x rfl w).symm, (key (dualLetter x) rfl v).trans (key x rfl w).symm⟩

end Rails

/-! ## The data of the labelled record route at the entrance -/

section Entrance

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

set_option maxHeartbeats 15000000 in
/-- **The data of the labelled record route from a design with move identities** (Lemma 14.38): at
the entrance of an even
datum, for a design of the replay with move identities at the table of the route, whose final states are route-typed
and have the shapes of the owners of the route, with a cyclic presentation at the tag period of finite raw type, a
program of the input computing the cuts of the circles of the respelled final states, and the three statements of the
route at those states, every input of the route is read off the theorem that establishes it. -/
theorem LabelledRouteData.nonempty_of_moves [Nonempty (Fin q)] (E : EvenRouteEntrance D Cy) (d : ℕ)
    [NumberField (Fld D d)]
    (design : DirectDesign D (G := (routeReplayLedger E.X d).G) (k := (routeReplayLedger E.X d).k) d MacroState
      macroStateBits)
    (moves : PrefixMoves (routeReplayLedger E.X d).S (routeReplayLedger E.X d).embedding
      (routeLettersι E.X).toRingHom (routeTable E.X (routeTyping E.X)) (fun x => dartShore x) design)
    (typed : ∀ x, (design.replay.run x).1.RouteTyped (routeTable E.X (routeTyping E.X)) (routeTyping E.X))
    (shapes : ∀ x, routeShapes E.X (design.replay.run x).1)
    (Ct : FramedCyclicPresentation D Cy.tagPeriod) (rawt : Ct.HasFiniteRawType)
    (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D)
      (listBitEncoding (prodBitEncoding CompileProg.NB CompileProg.NB)))
    (cutsP_eq : ∀ x, cutsP.run x = routeCutsOf E.X (respellState (design.replay.run x).1))
    (untwisted : RouteWordNodesUntwisted E.X)
    (witness : RouteWitnessAt E.X fun x => respellState (design.replay.run x).1)
    (entry : RouteEntryAt E.X fun x => respellState (design.replay.run x).1) :
    Nonempty (LabelledRouteData D Cy) := by
  have den := fun x => (moves.result x).2.1
  have hML := routeTD_exists_multLines E.X (routeTyping E.X)
  obtain ⟨ML, hMLl, -, -, MLs, W, hW⟩ := hML
  have hparts := routeTD_parts E.X (routeTyping E.X) Ct rawt (routeTD_couponsMem E.X (routeTyping E.X))
  obtain ⟨hpos, PF, closure, top, rays, twist⟩ := hparts
  obtain ⟨w, hw⟩ := witness
  beta_reduce at hw
  obtain ⟨F, hF, h0, hentry⟩ := entry
  have hled := exists_routeLedger_covering (routeIota E.X d) (routeReplayLedger E.X d).S
    (routeReplayLedger E.X d).finiteS (routeReplayLedger E.X d).embedding F hF h0
  obtain ⟨units, hunits, G', hG', ht, k', emb, φ, hemb, hφ, hcov⟩ := hled
  have hentry' := hentry G' k' units emb hemb hcov
  obtain ⟨ent, hent⟩ := hentry'
  beta_reduce at hent
  refine ⟨{
    d := d
    numberField := inferInstance
    G := (routeReplayLedger E.X d).G
    group := inferInstance
    torsion := inferInstance
    k := (routeReplayLedger E.X d).k
    S := (routeReplayLedger E.X d).S
    embedding := (routeReplayLedger E.X d).embedding
    finiteS := (routeReplayLedger E.X d).finiteS
    faithful := (routeReplayLedger E.X d).faithful
    L := (routeLetters E.X).K
    ι := routeLettersι E.X
    starRing := (routeLetters E.X).starRing
    T := routeTable E.X (routeTyping E.X)
    shoreBit := fun x => dartShore x
    design := design
    moves := moves
    K' := (routeLetters E.X).K.K
    fieldK' := inferInstance
    e := (routeLetters E.X).K.complexEmbedding
    names := (routeKeyData E.X (routeTyping E.X)).names
    C := routeDatumAt E.X (routeTyping E.X)
    old := ?old
    f := rangeSection (routeLetters E.X).K
    conj := starRingEnd (routeLetters E.X).K.K
    hf := ?hf
    hc := ?hc
    rail := routeRail E.X
    table := (routeTableSide E.X).table
    NT := (routeTableSide E.X).NT
    islandScale := fun _ _ => 1
    cutsOf := routeCutsOf E.X
    cutsP := cutsP
    cutsP_eq := cutsP_eq
    hcuts := ?hcuts
    reps := ?reps
    V := ClassVariant D E.DL E.DR E.C
    fintypeV := inferInstance
    decEqV := inferInstance
    TD := routeTD E.X (routeTyping E.X)
    hfT := ?hfT
    s := routePerm E.X
    mate := ?mate
    strand_rail := ?strand_rail
    rail_dual := fun _ => rfl
    summed_rail := routeSummed_rail E.X (routeTyping E.X) _ _
    lift_sorts := routeLift_sorts E.X (routeTyping E.X) _ _
    untwisted := untwisted
    datumMap := RingHom.id _
    datumMap_embedding := fun _ => rfl
    typedCoupons := ?typedCoupons
    A := routeTwist E.X (routeTyping E.X)
    act := copySlotConj (routeSort E.X)
      (slotCount_relabel_of_full (routeSort E.X) (routeCodes E.X) (routeSort_full E.X))
    hA := ?hA
    lines := ML
    multLines := MLs
    wordLines := W
    wordLines_mline := ?wordLines_mline
    island := ?island
    probeRowBank := ?probeRowBank
    readers := routeReaders E.X
    hreaders := ?hreaders
    frameQ := (routeTDatum E.X).slotWidth
    CL := routeCodeLegs E.X
    frameQ_pos := ?frameQ_pos
    parts := ?parts
    kindProgram := labelledKindProgramCI (routeTD E.X (routeTyping E.X)) (routePerm E.X)
      (routeDatumAt E.X (routeTyping E.X)) (routeRail E.X) (routeTableSide E.X).table (routeTableSide E.X).NT
      (replayFinalProgram design) cutsP (routeNTPrograms E.X)
    kindProgram_eq := ?kindProgram_eq
    witness := w
    witness_sound := ?witness_sound
    recordNumberField := inferInstance
    ledgerGroup := G'
    ledgerCommGroup := hG'
    ledgerTorsion := ht
    ledgerRank := k'
    units := units
    units_finite := hunits
    ledgerEmbedding := emb
    ledger_faithful := hemb
    entry := ent
    entry_eq := ?entry_eq
    φ := φ
    φ_val := ?φ_val
    scale := routeScaleProgram G' k'
    scale_val := ?scale_val }⟩
  case old => exact routeNames_old E.X (routeTyping E.X)
  case hf => exact routeDatum_rangeSection E.X (routeTyping E.X)
  case hc => exact (routeLetters E.X).conj_emb
  case hcuts => exact fun _ _ hc => lt_of_mem_circleCuts _ _ _ hc
  case hfT => exact routeTD_rangeSection E.X (routeTyping E.X)
  case mate => exact tablePerm_dual D E.DL E.DR E.C E.X.fixed E.X.finite
  case strand_rail => exact fun sh => tablePerm_strand D E.DL E.DR E.C E.X.fixed E.X.finite sh true
  case typedCoupons => exact routeTypedCouponsOf E.X (routeTyping E.X)
  case hA => exact routeTwist_laws E.X (routeTyping E.X)
  case wordLines_mline => exact hW
  case hreaders => exact routeTD_readerCount_lifted E.X (routeTyping E.X) _ _ _
  case frameQ_pos => exact hpos
  case parts => exact ⟨PF, closure, top, rays, twist⟩
  case probeRowBank =>
    exact fun N => routeTD_probeRowBank E.X (routeTyping E.X) Ct rawt (routeTD_couponsMem E.X (routeTyping E.X)) MLs N
  case φ_val => exact hφ
  case scale_val => exact fun x => routeScaleProgram_val (routeTable E.X (routeTyping E.X)) units emb _ x
  case reps => exact fun x _ => routeReplay_reps E.X _ den typed x
  case kindProgram_eq =>
    exact fun x => routeKindProgramCI_eq E.X _ cutsP cutsP_eq den typed
      (fun _ _ hc => lt_of_mem_circleCuts _ _ _ hc) _ x
  case island =>
    exact routeIslandCReplay E.X (routeTwist_laws E.X (routeTyping E.X)).one ML
      (fun l a ha => routeTD_lineTest_old ML hMLl _ l a ha) (fun x => (design.replay.run x).1)
      (fun x => by
        obtain ⟨_, _, _, _, shape, -⟩ := den x
        exact shape.wellFormed.recipes) typed shapes
  case witness_sound => exact hw
  case entry_eq => exact hent

/-- **The inputs of the labelled record route at the entrance of an even datum that are statements of the route**
(Lemma 14.38): those of `RouteOpenInputs` at the route of the entrance, the cyclic presentation read
at its tag period. -/
def EvenRouteEntrance.OpenInputs (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Prop :=
  haveI : Nonempty (Fin q) := E.nonempty
  haveI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteOpenInputs E.X Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw)

set_option maxHeartbeats 2000000 in
/-- **The data of the labelled record route at the entrance of an even datum** (Lemma 14.38): `nonempty_of_moves` at the
design of the route with its move identities (`routeMovesAt`), the final states route-typed with the shapes of the
route (`routeFinal_typed`, `route_shapes_at`), the cyclic presentation at its tag period, the program of the cuts of the
input (`routeCutsP`, `routeCutsP_run`) and the three statements of the route. -/
theorem LabelledRouteData.nonempty_ofRoute (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (h : E.OpenInputs raw) : Nonempty (LabelledRouteData D Cy) := by
  have : Nonempty (Fin q) := E.nonempty
  let _inst : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  exact LabelledRouteData.nonempty_of_moves E 0
    (routeDesignAt E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw))
    (routeMovesAt E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw))
    (routeFinal_typed E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw))
    (route_shapes_at E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw))
    Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw)
    (routeCutsP E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw))
    (routeCutsP_run E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw))
    h.untwisted h.witness h.entry

/-- **The data of the labelled record route at the entrance of an even datum**, chosen (Lemma 14.38). -/
def LabelledRouteData.ofRoute (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) (h : E.OpenInputs raw) :
    LabelledRouteData D Cy :=
  Classical.choice (LabelledRouteData.nonempty_ofRoute E raw h)

/-- **The data of the labelled record route at every even datum** (Section 14): at an even datum with a framed
cyclic presentation of finite raw type and a conjugation with the roots of the copy scales, `q` is positive and the
route has its entrance (`exists_evenRouteEntrance`); the data exist when the statements of the route hold at every
entrance. -/
theorem labelledRouteData_of_evenDatum {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (inputs : ∀ E : EvenRouteEntrance D C, E.OpenInputs raw) : 0 < q ∧ Nonempty (LabelledRouteData D C) := by
  obtain ⟨hq, ⟨E⟩⟩ := exists_evenRouteEntrance C even raw roots
  exact ⟨hq, ⟨LabelledRouteData.ofRoute E raw (inputs E)⟩⟩

end Entrance

/-- **The input `labelled` of the statements from the statements of the route** (Lemma 14.38): the data of the labelled
record route at every even datum with finite raw type and a conjugation with roots, when the statements of the route
hold at every entrance of every such datum. -/
theorem labelled_of_routeOpenInputs
    (h : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.OpenInputs raw) :
    ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        C.HasFiniteRawType → D.ConjugationRoots → 0 < q ∧ Nonempty (LabelledRouteData D C) :=
  fun C even raw roots => labelledRouteData_of_evenDatum C even raw roots (h C even raw roots)

end SymPlGH.Record.Direct
