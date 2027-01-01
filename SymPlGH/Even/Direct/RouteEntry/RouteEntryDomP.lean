module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields
public import SymPlGH.Even.Direct.Route.RouteDomAgrees
public import SymPlGH.Even.Direct.Route.RouteLeafCoupons
public import SymPlGH.Even.Direct.Route.RouteDomainProgram
public import SymPlGH.Even.Direct.LabelledKindsCut
public import SymPlGH.Even.Direct.Route.RouteCutsAt
public import SymPlGH.Even.Direct.TermTablesP

/-!
# The domain of an entry of the route, and the top labels of its leaves

Lemmas 14.34, 14.36 and 14.37 (membership in `Z_*` is checked, and the entry is zero outside it), read in the
labelled frame of Section 14.

* `routeEntryDomP`: the program of the domain of an entry at a context and a tuple: the test of the domain of the
  entry (`domainProgram`) at the tokens and the words of the compressed expression of the state of the context with the
  readers at its cuts, both read from the context;
* `routeEntryDomProgram_run`: it tests the domain of the entry (`RouteDom`) at that expression;
* `routeEntryDomP_off`: off the domain the lifted record of the route sums to zero over the labellings agreeing with
  the tuple (`LiftedLetters.sum_agrees_twRecord_eq_zero`);
* `routeTD_htop`: the leaves of a text of the route other than its occurrences carry the label `1` at every consistent
  labelling at the lifts, their coupons being natural at every lift (`routeLeaf_hnat`, `top_eq_one_of_naturalAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram nameLetterProgram_run)
open scoped BigOperators

/-! ## The domain program -/

section Domain

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (C : EvenDatumCore K' e names dimOf) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature) (cutsOf : MacroState → List (ℕ × ℕ)) {d : ℕ} {G : Type} [One G]
  (readers : Fin (C.datum f conj).letters → ℕ) (code : G ↪ Fin d)
  (natural : Fin (C.datum f conj).signature.coupons → Equiv.Perm V → Prop)
  {I : Type} (eI : BitEncoding I) (stP : Program I MacroState eI macroStateBits)
  (cutsP : Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB)))

/-- **The program of the domain of an entry of the route** at a context and a tuple (Lemmas 14.36 and 14.37): the
test of the domain of the entry at the tokens and the words of the compressed expression of the state of the context
with the readers at its cuts, both read from the context, and the tuple of labels as numbers. -/
def routeEntryDomP {b : ℕ} (P : CompileProg.NodeTablePrograms NT b) :
    Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB :=
  (domainProgram (R := C.datum f conj) (routeLifted TD f conj s) (C.routeExpansion f conj rail table)
      (C.routeReplayPrograms f conj rail table).letter (C.routeReplayPrograms f conj rail table).letter_run readers code
      natural).comp
    (((CompileProg.compressTokensProgramC P (nameLetterProgram names)).comp
        ((cutsP.comp (projectFirst _ _)).fanout (stP.comp (projectFirst _ _)))).fanout
      ((CompileProg.compressWordsProgramC.comp
          ((cutsP.comp (projectFirst _ _)).fanout (stP.comp (projectFirst _ _)))).fanout
        ((mapFramedList (finValP d)).comp (projectSecond _ _))))

variable {st : I → MacroState}

/-- **It tests the domain of the entry** at the compressed expression of the state of every context with the readers
at its cuts, when the programs of the context compute the state and its cuts. -/
theorem routeEntryDomProgram_run (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = cutsOf (st x)) {b : ℕ}
    (P : CompileProg.NodeTablePrograms NT b) (hb : 1 ≤ b) (x : I) (y : List (Fin d)) :
    (routeEntryDomP TD s C rail table NT readers code natural eI stP cutsP P).run (x, y) = true ↔
      RouteDom readers code natural
        (fun g => wordPerm (routeLifted TD f conj s).σ
          (outLettersC (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf (st x)) g))
        (C.routeCC f conj T rail table NT cutsOf (st x)) y := by
  have hy : (mapFramedList (finValP d)).run y = y.map Fin.val := by
    rw [mapFramedList_run]
    rfl
  have key : (routeEntryDomP TD s C rail table NT readers code natural eI stP cutsP P).run (x, y) =
      (domainProgram (R := C.datum f conj) (routeLifted TD f conj s) (C.routeExpansion f conj rail table)
        (C.routeReplayPrograms f conj rail table).letter (C.routeReplayPrograms f conj rail table).letter_run readers
        code natural).run
        ((C.routeCC f conj T rail table NT cutsOf (st x)).tokens, EvenDatumCore.routeWordsC cutsOf (st x),
          y.map Fin.val) := by
    simp only [routeEntryDomP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hst,
      hcutsP, hy, CompileProg.compressTokensProgramC_run P T hb (X := C.routeExpansion f conj rail table)
        (nameLetterProgram names) (fun y => by rw [nameLetterProgram_run]; exact (C.lo_val y).symm),
      CompileProg.compressWordsProgramC_run]
  rw [key]
  exact domainProgram_run (R := C.datum f conj) (routeLifted TD f conj s) (C.routeExpansion f conj rail table)
    (C.routeReplayPrograms f conj rail table).letter (C.routeReplayPrograms f conj rail table).letter_run readers code
    natural _ _ y

open Classical in
/-- **Off the domain of an entry the lifted record of the route sums to zero over the labellings agreeing with the
tuple** (Lemmas 14.34 and 14.37: inconsistent returns contribute zero): the program of the domain at the naturality
of the coupons at the lifts tests the domain of the entry (`routeEntryDomProgram_run`), off which a labelling with a
nonzero record does not agree with the tuple (`LiftedLetters.sum_agrees_twRecord_eq_zero`). -/
theorem routeEntryDomP_off (laws : (TD.datum f conj).Laws)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hA : TwistLaws (TD.datum f conj) A act) (hT : TwistsLetters A (routeLifted TD f conj s) laws)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    (code : (TD.datum f conj).Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = cutsOf (st x)) {b : ℕ} (P : CompileProg.NodeTablePrograms NT b) (hb : 1 ≤ b)
    (x : I) {E : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf (st x))
      (C.routeCC f conj T rail table NT cutsOf (st x)) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin d)
    (hd : (routeEntryDomP TD s C rail table NT readers code
      (fun k ρ => (TD.datum f conj).LiftNatural laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C f conj) A ρ k) eI stP cutsP P).run
          (x, List.ofFn z) = false) :
    ∑ ℓ, (if Agrees code hrL E ℓ ps (List.ofFn z) then
      routeLiftRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders 1 E ℓ else 0) = 0 := by
  have hy : ¬ RouteDom readers code
      (fun k ρ => (TD.datum f conj).LiftNatural laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C f conj) A ρ k)
      (fun g => wordPerm (routeLifted TD f conj s).σ
        (outLettersC (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf (st x)) g))
      (C.routeCC f conj T rail table NT cutsOf (st x)) (List.ofFn z) := fun h => by
    have h2 := (routeEntryDomProgram_run TD s C T rail table NT cutsOf readers code _ eI stP cutsP hst hcutsP P hb x
      (List.ofFn z)).mpr h
    exact Bool.false_ne_true (hd.symm.trans h2)
  exact (routeLifted TD f conj s).sum_agrees_twRecord_eq_zero (hreaders := hreaders) hA hT code hrL
    (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf (st x)) _
    (fun g {_E _qs} hg => by rw [← outLettersC_spec _ _ g hg]) hE hy

end Domain

/-! ## The top labels of the leaves -/

section Tops

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (TD.datum f conj).Laws)
  (C : EvenDatumCore K' e names dimOf) {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms} (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **The leaves of a text of the route other than its occurrences carry the label `1` at every consistent labelling
at the lifts** (Lemma 14.37): their coupons are natural at every lift
(`routeLeaf_hnat`), so the top label is `1` (`top_eq_one_of_naturalAll`). -/
theorem routeLeaf_htop (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA : TwistLaws (TD.datum f conj) A act)
    (hact1 : ∀ t, act t 1 = 1)
    (hf₀ : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (hforced : ∀ l us vs e', table l us vs = some e' → ForcedRBy (RouteLiftNat C TD f conj s laws A) e')
    (readers : Fin (C.datum f conj).letters → ℕ) (ws : WordProgram) :
    ∀ c : CExpr (C.datum f conj).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
        CExpr.expandVars (C.routeExpansion f conj rail table) ws c = some (E, ps) →
          ∀ (ρ : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2),
            (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
              ((routeLifted TD f conj s).passage laws) (routeMat C f conj) A act readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1 :=
  fun c hc hocc _ _ hE ρ ℓ hcons =>
    top_eq_one_of_naturalAll (T := routeLiftedU TD f conj s C) (readers := readers) (act := act) hact1 ρ _
      (routeLeaf_hnat TD f conj s laws C A rail table mate hA.one hf₀ hf hforced ws c hc hocc hE) ℓ hcons

end Tops

/-! ## At the route -/

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option quotPrecheck false in
/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option quotPrecheck false in
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

set_option quotPrecheck false in
/-- The action of the lifts on the slot permutations of the typed datum of the route. -/
local notation "RAct" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)

/-- **The naturality of the coupons of the route at the lifts**, read by the domain of an entry. -/
abbrev RouteNatural (k : Fin (R₀X).signature.coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)) : Prop :=
  (routeTDatum X).LiftNatural (routeTD_laws X (routeTyping X)) (TX).dim (TX).σ
    ((TX).passage (routeTD_laws X (routeTyping X)))
    (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeTwist X (routeTyping X)) ρ k

/-- **The program of the domain of an entry of the route** at an input and a tuple of labels
(Lemmas 14.36 and 14.37), from programs of the state of the input and of its cuts. -/
abbrev routeDomP (readers : Fin (R₀X).letters → ℕ) (stP : Program (Input D) MacroState (InputBits D) macroStateBits)
    (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB))) :
    Program (Input D × List (Fin dX)) Bool (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dX))) BB :=
  routeEntryDomP (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT readers (textLabelCode (routeTDatum X))
    (RouteNatural X) (InputBits D) stP cutsP (routeNTPrograms X)

open Classical in
/-- **Off the domain of an entry of the route the lifted record of its text sums to zero over the labellings agreeing
with the tuple** (Lemmas 14.34 and 14.37), in the form of the field `off` of the facts of an entry on every input, at
states and cuts computed by the programs. -/
theorem routeDomP_off (st : Input D → MacroState) (stP : Program (Input D) MacroState (InputBits D) macroStateBits)
    (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
    (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (readers : Fin (R₀X).letters → ℕ) (hreaders : ∀ l a, (routeTDatum X).readerCount ((TX).lo l a) = readers a)
    (hrL : ∀ a, readers a ≤ dX) (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (XX) (EvenDatumCore.routeWordsC (routeCutsOf X) (st x))
      ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
        (st x)) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin dX)
    (hd : (routeDomP X readers stP cutsP).run (x, List.ofFn z) = false) :
    ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X)) hrL E ℓ ps (List.ofFn z) then
      routeLiftRecord (routeTD X (routeTyping X)) (routePerm X) (routeTD_laws X (routeTyping X))
        (routeDatumAt X (routeTyping X)) (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X)))
        readers hreaders 1 E ℓ else 0) = 0 :=
  routeEntryDomP_off (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
    (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
    readers (InputBits D) stP cutsP (routeTD_laws X (routeTyping X)) (routeTwist_laws X (routeTyping X))
    (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTD_laws X (routeTyping X)))
    hreaders (textLabelCode (routeTDatum X)) hrL hst hcutsP
    (routeNTPrograms X) (le_max_left _ _) x hE z hd

/-- **The leaves of a text of the route other than its occurrences carry the label `1`** at every consistent
labelling at the lifts (the field `htop` of the facts of the evaluator), the entries of the table of the route being
forced at the typed datum up to their read layers (`RouteIslandC.forced`). -/
theorem routeTD_htop
    (hforced : ∀ l us vs e', (routeTableSide X).table l us vs = some e' →
      ForcedRBy (RouteLiftNat (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X))
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
        (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X))) e')
    (readers : Fin (R₀X).letters → ℕ) (ws : WordProgram) :
    ∀ c : CExpr (R₀X).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (R₀X).signature u v} {ps : List ℕ}, CExpr.expandVars (XX) ws c = some (E, ps) →
        ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C))
          (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms readers E.2.2),
          (routeTDatum X).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TX).dim (TX).σ
              ((TX).passage (routeTD_laws X (routeTyping X)))
              (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
                (starRingEnd (routeLetters X).K.K)) (routeTwist X (routeTyping X)) RAct readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1 :=
  routeLeaf_htop (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X))
    (copySlotConj_apply_one _ _) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
    hforced readers ws

end Route

end SymPlGH.Record.Direct
