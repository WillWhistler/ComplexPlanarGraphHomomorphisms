module

public import SymPlGH.Even.Direct.Route.RoutePrefixMoves
public import SymPlGH.Even.Direct.Route.RouteTag0
public import SymPlGH.Even.Direct.Route.RouteTag2
public import SymPlGH.Even.Direct.Route.RouteTag3
public import SymPlGH.Even.Direct.Route.RouteTag4

/-!
# The move identities of the replay at the route, from the core halves of the tags

Lemmas 14.8, 14.9, 14.11, 14.23 and 14.34 and Theorem 14.10. The move identities of the
replay at the route (`routePrefixMoves`) read a core half for each of the tags 0, 2, 3 and 4: the contraction of a
vertex of degree two (`routeCoreHalf_tag0`), the black leaf petal (`routeCoreHalf_tag2`), the white bigon
(`routeCoreHalf_tag3`) and the white petal (`routeCoreHalf_tag4`). With them the identities hold when the cores of the
design run as the moves on tables and ledgers of the folded extraction of the route
(`routePrefixMovesOfCores`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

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

/-- The currents of the vacua are below the labels of the invariant when the labels of the route bound them. -/
theorem vacLetters_le {Xf : (routeTable X (routeTyping X)).FoldedExtraction} {Λ : ℕ}
    (hΛ : ∀ b, (∀ l ∈ (routeTable X (routeTyping X)).islandLabels b, l ≤ Λ) ∧
      (∀ l ∈ (routeTable X (routeTyping X)).decoders b, l ≤ Λ) ∧
        ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ω ≤ Λ ∧ Xf.vacLetter ω ≤ Λ) :
    ∀ M ∈ Xf.vacLetters, M ≤ Λ := by
  intro M hM
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hM
  rcases List.mem_append.mp hω with h | h
  · exact ((hΛ true).2.2 ω h).2
  · exact ((hΛ false).2.2 ω h).2

/-- **The transport label is no further label of the route** (Lemma 14.37): the further labels are the decoders of
the two shores, apart from the transport, and the closures of the charts, which are island labels. -/
theorem routeTransport_not_extra :
    (routeTable X (routeTyping X)).transportLabel ∉ (routeKeyData X (routeTyping₀ X)).extraLabels := by
  intro h
  simp only [routeKeyData, RouteKeyData.withClosures, RouteKeyData.withDecoders, routeKeyData₀, List.nil_append,
    List.mem_append] at h
  rcases h with h | h
  · unfold decoderLabels at h
    rcases List.mem_append.mp h with h | h
    · exact ((routeTable X (routeTyping₀ X)).transportApart.2.2.2.2 false).2 h
    · exact ((routeTable X (routeTyping₀ X)).transportApart.2.2.2.2 true).2 h
  · unfold closureLabels at h
    obtain ⟨s, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨ch, -, e⟩ := List.mem_map.mp h
    exact (routeTable X (routeTyping₀ X)).islandLabel_ne_transportLabel _ e

open scoped Classical in
/-- **The move identities of the replay at the route from the core halves**
(Lemmas 14.8, 14.9, 14.11, 14.23 and 14.34 and Theorem 14.10): the identities of `routePrefixMoves`, with the cores
of the tags 0, 2, 3 and 4 running as `tag0Core`, `CoreProg.tag2Core`, `CoreProg.tag3Core` and `CoreProg.tag4Core` on
tables and ledgers of the folded extraction of the route, whose fusion is route-typed, whose vacua are not of list
`1` and are typed at their currents only, and whose vacuum decoders and letters are those of the table, and the
constant of the invariant bounds the growth constants of the moves. -/
def routePrefixMovesOfCores [NumberField (Fld D d)] (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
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
    (tab : FuseTables) (lt : ScaleLedgers G kG)
    (htab : tab.Correct (routeTable X (routeTyping X)) Xf) (hlt : lt.Correct Xf (routeLedgerVal S embedding ι))
    (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = routeLedgerVal S embedding ι lt.q)
    {Cq Cx : ℕ} (hqr : LedgerRep (routeLedgerVal S embedding ι) Cq
      ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (hX : Xf.FactorsRep (routeLedgerVal S embedding ι) Cx)
    (FR : Xf.FuseRouteTyped (routeTyping X))
    (vacOne : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
      t = (([] : Word), [(Xf.vacLetter ω, true)]))
    (hXd : Xf.vacDecoder = (routeTableInputs X).foldVacDecoder)
    (hXf : Xf.vacLetter = (routeTableInputs X).foldVacLetter)
    (hc₀ : 25000 ≤ c)
    (hc₁ : tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hc₂ : tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hc₃ : tag3GrowthConst Xf.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cx Cq ≤ c)
    (hc₄ : tag4GrowthConst Xf.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cx lt.vacBound ≤ c)
    (hΛ₁ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ)
    (hrec : ∀ l ∈ (routeTable X (routeTyping X)).recordLabels, l ≤ Λ)
    (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits)
    (hcore₀ : ∀ s step, (design.core 0).run (s, step) = tag0Core (routeTable X (routeTyping X)) s step)
    (hcore₁ : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step)
    (hcore₂ : ∀ s step, (design.core 2).run (s, step) = CoreProg.tag2Core (routeTable X (routeTyping X)) lt s step)
    (hcore₃ : ∀ s step, (design.core 3).run (s, step) = tag3Core (routeTable X (routeTyping X)) tab lt s step)
    (hcore₄ : ∀ s step, (design.core 4).run (s, step) = tag4Core (routeTable X (routeTyping X)) tab lt s step)
    (hretire : ∀ M : LiveMap, M.Coloured → ∀ (entrance : MacroState) (s : DirectState MacroState G kG) step,
      StateWithDetached (routeTable X (routeTyping X)) entrance M s.1 →
      s.1.nesting.length ≤ (portList s.1.1.2.2).length →
      design.retire.run (s, step) = ((routeTable X (routeTyping X)).retireAll Xf I s.1, s.2))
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
    PrefixMoves S embedding ι (routeTable X (routeTyping X)) (fun x => dartShore x) design :=
  routePrefixMoves X S embedding faithful ι ιC hιC I cand cubes apart hvac hcl hc hΛ lt hq hqr hc₁ hΛ₁ design hcore₁
    hretire (routeCoreHalf_tag0 X hc₀ hcore₀ _ hΛ₁)
    (routeCoreHalf_tag2 X lt _ (routeLedgerVal_injective S embedding ι faithful) hq hqr hc₂ hrec hcore₂)
    (routeCoreHalf_tag3 X tab lt _ (routeLedgerVal_injective S embedding ι faithful) htab hlt hX hqr FR vacOne vacTypes
      hc₃ hrec (vacLetters_le X hΛ) hcore₃)
    (routeCoreHalf_tag4 X tab lt _ (routeLedgerVal_injective S embedding ι faithful) htab hlt hX hqr FR vacOne vacTypes
      hXd hXf hc₄ hc₂ hrec (vacLetters_le X hΛ) hcore₄)
    seedTyped seedAnchor seedNumbers seedNested seedWhiteLegs seedDenotes seedValue hfits

end Route

end SymPlGH.Record.Direct
