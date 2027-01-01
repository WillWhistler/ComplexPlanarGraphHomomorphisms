module

public import SymPlGH.Even.Direct.Route.RouteTag1
public import SymPlGH.Even.Direct.PrefixMoves

/-!
# The move identities of the replay at the route

Section 14 and Lemmas 14.34 and 14.37.

A ledger of the replay is read in a field over the field of the datum through its S-unit and the map `ι` of the field
of the datum (`routeLedgerVal`); the reading is faithful when the embedding of the ledgers is
(`routeLedgerVal_injective`).

At the route a move of tag `t` is the core of tag `t` followed by the retirement. The core is a core half
(`RouteCoreHalf`) when, from a state good at a clock that writes the live map, at a row whose cut has tag `t`, it gives
a state good after the core that writes the live map after the cut with its detached trees, with the value up to the
ledger. The retirement then gives a state good at the next clock that writes the live map after the cut, with the
value and the ledger of the core (`routeGood_retire`), so the move keeps the invariant, the state
predicate of Section 14
and the value up to the ledger (`routeMove_good`). The core of tag 1 is a core half (`routeCoreHalf_tag1`, from
`routeGood_tag1Core`). From the core halves of the other four tags, the invariant at the seed, the state predicate and
the source identity at the seed, and the polynomial bound on `replaySizeBound`, the replay at the route has the move
identities at its prefixes (`routePrefixMoves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

/-! ## The value of a ledger -/

section Ledger

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] {k : ℕ} [NumberField (Fld D d)]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
  (embedding : ScalarLedger G k →* S.unit (Fld D d)) {K : Type} [Field K] (ι : Fld D d →+* K)

/-- **The value of a ledger in a field over the field of the datum** (Lemma 14.37): the S-unit of the ledger,
read in the field of the datum and mapped by `ι`. -/
def routeLedgerVal : ScalarLedger G k →* K :=
  ι.toMonoidHom.comp ((Units.coeHom (Fld D d)).comp ((S.unit (Fld D d)).subtype.comp embedding))

/-- The ledger value of the route is the embedded ledger value. -/
theorem routeLedgerVal_apply (e : ScalarLedger G k) :
    routeLedgerVal S embedding ι e = ι (ledgerValue S embedding e) :=
  rfl

/-- **The value of a faithful ledger is faithful**: the embedding of the ledgers, the S-units in the field of the
datum and the map `ι` are injective. -/
theorem routeLedgerVal_injective (faithful : Function.Injective embedding) :
    Function.Injective (routeLedgerVal S embedding ι) := by
  intro a b h
  rw [routeLedgerVal_apply, routeLedgerVal_apply] at h
  exact faithful (Subtype.ext (Units.ext (ι.injective h)))

end Ledger

/-! ## The moves at the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The core half of the move of tag `t` at the route** (for Lemma 14.13): from a state good
at a clock that writes the live map, at a row whose cut has tag `t`, the core of tag `t` of the design gives a state
good after the core that writes the live map after the cut with its detached trees, and the value of the state times
the value of its ledger is that of the state after the core. -/
def RouteCoreHalf (Λ c : ℕ) (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits)
    (val : ScalarLedger G kG →* (routeLetters X).K.K) (t : Fin 5) : Prop :=
  ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = t →
    ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
    StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock) s.1 →
    ReplayGoodDetached (routeTable X (routeTyping X)) (routeTyping X) (RouteAnchor X) Λ c (fun x => dartShore x) design
        x clock ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)) ∧
      StateWithDetached (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1)) ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1 ∧
      val s.2 * stateDenote (routeTable X (routeTyping X)).alphabet s.1 =
        val ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).2 *
          stateDenote (routeTable X (routeTyping X)).alphabet
            ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1

open scoped Classical in
/-- **The core of tag 1 is a core half at the route** (for Lemma 14.13): by `routeGood_tag1Core`,
the value of the state is `q⁻¹` times the value after the core and the ledger after the core is the ledger times
`q⁻¹`, when the core of tag 1 of the design runs as `CoreProg.tag1Core`, the ledger of `q` has the value `q`, the
constant of the invariant is at least the growth constant of the move, and the labels of the invariant are above the
labels of COPY, the strips and the corners and the decoders of the table. -/
theorem routeCoreHalf_tag1 (lt : ScaleLedgers G kG) (val : ScalarLedger G kG →* (routeLetters X).K.K)
    (inj : Function.Injective val) (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = val lt.q)
    {Cq : ℕ} (hqr : LedgerRep val Cq ((routeTable X (routeTyping X)).q : (routeLetters X).K.K)) {Λ c : ℕ}
    (hc : tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step)
    (hΛ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ) :
    RouteCoreHalf X Λ c design val 1 := by
  intro x clock active cut tag s good den
  rw [hcore]
  obtain ⟨g, w, v, l⟩ := routeGood_tag1Core X lt val inj hq hqr hc active cut tag good den hΛ
  refine ⟨g, w, ?_⟩
  unfold stateDenote
  rw [v, l]
  ring

/-- **A move keeps the invariant at the route** (for Lemma 14.13): when the cores of the five
tags are core halves and the retirement of the design runs as `ReplayTable.retireAll` at every state that writes a
coloured live map with its detached trees and has at most one nesting entry per port, the move of the tag of the cut
of a row, from a state good at its clock that writes the live map, gives a state good at the next clock that writes
the live map after the cut, and the value of the state times the value of its ledger is that after the move. The
retirement reads the tables of the route (`routeGood_retire`). -/
theorem routeMove_good [DecidableEq (routeLetters X).K.K] {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (ιC : (routeLetters X).K.K →+* ℂ) (hιC : ∀ a, ιC (star a) = star (ιC a))
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    {Λ c : ℕ} (hc : 100 ≤ c)
    (hvac : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, (routeTyping X).listOne ω = false →
      (([] : Word), [(Xf.vacLetter ω, true)]) ∈ (routeTyping X).types ω)
    (hcl : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ([(Xf.vacLetter ω, true)],
      [((routeTable X (routeTyping X)).L.strand b, true), ((routeTable X (routeTyping X)).L.strand b, false)]) ∈
        (routeTyping X).types ((routeTable X (routeTyping X)).islandLabel
          (.cl ((routeTable X (routeTyping X)).L.strand b) 0 ((I b).chartRaw ω))))
    (hΛ : ∀ b, (∀ l ∈ (routeTable X (routeTyping X)).islandLabels b, l ≤ Λ) ∧
      (∀ l ∈ (routeTable X (routeTyping X)).decoders b, l ≤ Λ) ∧
        ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ω ≤ Λ ∧ Xf.vacLetter ω ≤ Λ)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hretire : ∀ M : LiveMap, M.Coloured → ∀ (entrance : MacroState) (s : DirectState MacroState G kG) step,
      StateWithDetached (routeTable X (routeTyping X)) entrance M s.1 →
      s.1.nesting.length ≤ (portList s.1.1.2.2).length →
      design.retire.run (s, step) = ((routeTable X (routeTyping X)).retireAll Xf I s.1, s.2))
    {val : ScalarLedger G kG →* (routeLetters X).K.K} (hcores : ∀ t, RouteCoreHalf X Λ c design val t)
    (x : Input D) (clock : ℕ) (active : clock < (trace D x).length) (cut : CutAt D x clock active)
    (s : DirectState MacroState G kG) (good : routeGood X Λ c (fun x => dartShore x) design x clock s)
    (den : StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x clock) s.1) :
    routeGood X Λ c (fun x => dartShore x) design x (clock + 1)
        ((design.move cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩)) ∧
      StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
        (liveMapAt (fun x => dartShore x) x (clock + 1))
        ((design.move cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩)).1 ∧
      val s.2 * stateDenote (routeTable X (routeTyping X)).alphabet s.1 =
        val ((design.move cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩)).2 *
          stateDenote (routeTable X (routeTyping X)).alphabet
            ((design.move cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩)).1 := by
  obtain ⟨g₁, w₁, v₁⟩ := hcores cut.physicalTag x clock active cut rfl s good den
  have col : (liveMapAt (fun x => dartShore x) x (clock + 1)).Coloured :=
    liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  obtain ⟨den', val', good', -⟩ := routeGood_retire X ιC hιC I cand cubes apart g₁ w₁ col (by omega) hc hvac hcl hΛ
  rw [DirectDesign.move_run, hretire _ col _ _ _ w₁ g₁.nested]
  exact ⟨good', den', by rw [v₁, val']⟩

open scoped Classical in
/-- **The move identities of the replay at the route** (for Lemma 14.13): the invariant of the route
(`routeGood`) holds at the seed, every move of the schedule, the core half of its tag followed by the retirement, keeps
it with the state predicate of Section 14 and the value up to the ledger read through `ι`
(`routeMove_good`), and a state
with the invariant fits the polynomial allowance of the design (`ReplayGood.fits`). The core of tag 1 runs as
`CoreProg.tag1Core` (`routeCoreHalf_tag1`); the cores of the tags 0, 2, 3 and 4 are core halves; the retirement runs as
`ReplayTable.retireAll` on the tables of the route at every state that writes a coloured live map with its detached
trees and has at most one nesting entry per port; the seed is route-typed and carries the anchor, its numbers are
below the bound at the start, its nesting record lies within its ports, no ribbon of it is named by the leg of a white
dart of the live map, it writes the live map at the clock `0`, and the value of the input is the outside factor times
the value of its ledger and its value; and `replaySizeBound` is at most the allowance of the design. -/
def routePrefixMoves [NumberField (Fld D d)] (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    (embedding : ScalarLedger G kG →* S.unit (Fld D d)) (faithful : Function.Injective embedding)
    (ι : Fld D d →+* (routeLetters X).K.K) [DecidableEq (routeLetters X).K.K]
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (ιC : (routeLetters X).K.K →+* ℂ) (hιC : ∀ a, ιC (star a) = star (ιC a))
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    (hvac : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, (routeTyping X).listOne ω = false →
      (([] : Word), [(Xf.vacLetter ω, true)]) ∈ (routeTyping X).types ω)
    (hcl : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ([(Xf.vacLetter ω, true)],
      [((routeTable X (routeTyping X)).L.strand b, true), ((routeTable X (routeTyping X)).L.strand b, false)]) ∈
        (routeTyping X).types ((routeTable X (routeTyping X)).islandLabel
          (.cl ((routeTable X (routeTyping X)).L.strand b) 0 ((I b).chartRaw ω))))
    {Λ c : ℕ} (hc : 100 ≤ c)
    (hΛ : ∀ b, (∀ l ∈ (routeTable X (routeTyping X)).islandLabels b, l ≤ Λ) ∧
      (∀ l ∈ (routeTable X (routeTyping X)).decoders b, l ≤ Λ) ∧
        ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ω ≤ Λ ∧ Xf.vacLetter ω ≤ Λ)
    (lt : ScaleLedgers G kG)
    (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = routeLedgerVal S embedding ι lt.q)
    {Cq : ℕ} (hqr : LedgerRep (routeLedgerVal S embedding ι) Cq
      ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (hc₁ : tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hΛ₁ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ)
    (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits)
    (hcore₁ : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step)
    (hretire : ∀ M : LiveMap, M.Coloured → ∀ (entrance : MacroState) (s : DirectState MacroState G kG) step,
      StateWithDetached (routeTable X (routeTyping X)) entrance M s.1 →
      s.1.nesting.length ≤ (portList s.1.1.2.2).length →
      design.retire.run (s, step) = ((routeTable X (routeTyping X)).retireAll Xf I s.1, s.2))
    (h₀ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 0)
    (h₂ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 2)
    (h₃ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 3)
    (h₄ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 4)
    (seedTyped : ∀ x, (design.seed.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (seedAnchor : ∀ x, RouteAnchor X (design.seed.run x).1)
    (seedNumbers : ∀ x, (design.seed.run x).1.NumbersBelow ((routeTable X (routeTyping X)).numberMax Λ c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x) 0))
    (seedNested : ∀ x, (design.seed.run x).1.nesting.length ≤ (portList (design.seed.run x).1.1.2.2).length)
    (seedWhiteLegs : ∀ x, ∀ i < (liveMapAt (fun x => dartShore x) x 0).count,
      (liveMapAt (fun x => dartShore x) x 0).black i = false →
        legName ((liveMapAt (fun x => dartShore x) x 0).name i) ∉ (design.seed.run x).1.1.ribbonNames)
    (seedDenotes : ∀ x, StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x 0) (design.seed.run x).1)
    (seedValue : ∀ x, ι (fieldedValue D.presentation x.val.val.val.val) =
      ι (design.factor.run x) * (ι (ledgerValue S embedding (design.seed.run x).2) *
        stateDenote (routeTable X (routeTyping X)).alphabet (design.seed.run x).1))
    (hfits : ∀ x, (routeTable X (routeTyping X)).replaySizeBound Λ c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x) ≤ design.coefficient * ((InputBits D).size x + 1) ^ design.degree) :
    PrefixMoves S embedding ι (routeTable X (routeTyping X)) (fun x => dartShore x) design where
  good := routeGood X Λ c (fun x => dartShore x) design
  seedGood x := ReplayGood.seed (seedTyped x) (seedAnchor x) (seedNumbers x) (seedNested x) (seedWhiteLegs x)
  seedDenotes := seedDenotes
  seedValue := seedValue
  step x clock active cut s good den := by
    have h₁ := routeCoreHalf_tag1 X lt (routeLedgerVal S embedding ι) (routeLedgerVal_injective S embedding ι faithful)
      hq hqr hc₁ hcore₁ hΛ₁
    have hcores : ∀ t, RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) t := by
      intro t
      match t with
      | 0 => exact h₀
      | 1 => exact h₁
      | 2 => exact h₂
      | 3 => exact h₃
      | 4 => exact h₄
    exact routeMove_good X ιC hιC I cand cubes apart hc hvac hcl hΛ hretire hcores x clock active cut s good den
  fits x clock s hclock good := (ReplayGood.fits good hclock).trans (hfits x)

end Route

end SymPlGH.Record.Direct
