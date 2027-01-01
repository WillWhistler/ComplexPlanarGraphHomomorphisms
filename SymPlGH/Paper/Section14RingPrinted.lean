module

public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14DiscP2Live

/-!
# Lemma 14.55 at the discs of the run (Section 14.10, Step 14, the ring of four discs)

At the closed record of an outcome of the run of Lemma 14.23 at the matrix of the datum, read with the legs of its
discs, the disc `Δ` of the root has the properties of Lemma 14.43 (`p2_run_facts`). Every disc `δ` of its family
expands to the subexpression of the root at its position, with the labelling of the root restricted to it: the labels
at the starts of the runs, and at the hidden readers the turns of the chains of letters from the readers of the
variables of the text (`plusDiscTurns`), which are the live turns at every turn off the colour wires
(`plusDiscTurns_live_run`). This labelling is decorated (`plusFamily_decorated`); so the ring of four copies of `δ`
at a station `ω` has the trace of Lemma 14.55 (`lemma_14_55_printed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
open SymPlGH.Statement SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14Composite
open scoped BigOperators ComplexOrder

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X 𝐑 𝐞𝐱) (le_refl _) (plusTD_laws X 𝐑 𝐞𝐱)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐞𝐱) (plusLo X 𝐑 𝐞𝐱)
  ((plusCore X 𝐑 𝐞𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐞𝐱)
/-- The program of the expansion of the record. -/
local notation "𝐰𝐬" => 𝐂.plusProgram r.program
/-- The expansion along the disc of the root. -/
local notation "𝐜𝐜" => (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ) :)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X 𝐑 𝐞𝐱) (le_refl _) E
  (CExpr.selectOf (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE) j) → Fin (plusTDatum X 𝐑 𝐞𝐱).slotWidth
local notation "𝐰𝐜" => wordCoords 𝐰𝐬 (plusX X 𝐑 𝐞𝐱) (plusWp X 𝐑 𝐞𝐱 𝐰𝐬) 𝐜𝐜
/-- The labelling of the root: the labels at the starts, the turns of the chains at the hidden readers. -/
local notation "𝐋𝐚𝐛" => plusRootLab 𝐰𝐬 hE (plusHiddenName 𝐰𝐬 hE (plusDiscTurns 𝐰𝐬 hE))
/-- The predicate `Inv` of the tuples of the text. -/
local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE words

/-- **Lemma 14.55 (Step 14, the ring of four discs)** at the matrix of the datum of finite type: at the closed record
`r` of an outcome of the run, read with the legs of its discs, with the disc `Δ` of the root, whose expansion closes,
every disc `δ` of the family of `Δ` at its position `p` expands to an expression `e'` at a right lift
`leftLift σ W 1`, with the labelling `lab'` of the root restricted to it (the labels at the starts of the runs and,
at the hidden readers, the turns of the chains, which are the live turns at every turn off the colour wires); and for
every station `ω` reached at that lift there are a table `Υ`, zero or a nonzero multiple of a member of the family of
Lemma 14.35, with nonnegative entries, and a map `ρ` on `Inv × Inv` commuting with `φ`, such that
`tr(𝔓_{δ,ω}(z) 𝔓_{δ,ω}(z')) = Υ(ρ(z, z'))` for all `z, z' ∈ Inv`. -/
theorem lemma_14_55_printed (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ}
    (hΔ : Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ)
    {E : Expr (plusRD X 𝐑 𝐞𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 𝐜𝐜 = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE words).starts) →
      Fin (((plusTDatum X 𝐑 𝐞𝐱).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE words).code s)))
    {δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))} {p : List Step}
    (hδ : (δ, p) ∈ Δ.family) :
    (∀ (carries : Fin (plusRD X 𝐑 𝐞𝐱).signature.coupons → Bool) (z : 𝒵), 𝐈𝐧𝐯 z →
      ∀ (t : List (Fin 𝐝)), t.length = (𝐰𝐜).length →
      (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐞𝐱) (inPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬)
        (outPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐞𝐱) carries
        (plusTabC X 𝐑 𝐞𝐱 𝐰𝐬) (plusTabF X 𝐑 𝐞𝐱 𝐰𝐬) 1 𝐜𝐜 (List.ofFn (plusCodes 𝐰𝐬 hE z)) t [] →
      ∀ (x₁ : ℕ × ℕ) (m : ℕ), (x₁, m) ∈ turnLetters (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 (𝐜𝐮) plusTabTurns 𝐜𝐜 0 0 →
        ¬ ColourTurnC 𝐂 r.program 𝐜𝐜 x₁ → t[m]? = (plusDiscTurns 𝐰𝐬 hE z)[m]?) ∧
    ∃ (u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)) (e' : OExpr (plusRD X 𝐑 𝐞𝐱).signature u v) (ps' : List ℕ)
      (Wd : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)) (o : ℕ)
      (lab' : 𝒵 → Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) e'),
      CExpr.expandVars (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 (flatten 𝐂 r.program (δ.term (plusKinds 𝐂 r.program)) :) =
          some (⟨u, v, e'⟩, ps') ∧
        DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E 𝐋𝐚𝐛 p Wd o (leftLift (𝐓𝐋𝐔).σ Wd 1) ∧
        ∀ {ω : Fin (plusML X 𝐑 𝐞𝐱).blocks}, (𝐓𝐋𝐔).Reached (plusML X 𝐑 𝐞𝐱) (leftLift (𝐓𝐋𝐔).σ Wd 1) ω →
          ∃ (m : ℕ) (Υ : (Fin m → Fin (plusTDatum X 𝐑 𝐞𝐱).slotWidth) → (routeLetters X).K.K) (ρ : 𝒵 → 𝒵 → Fin m →
              Fin (plusTDatum X 𝐑 𝐞𝐱).slotWidth),
            (Υ = 0 ∨ Υ ∈ (twPlanarFamily (𝐂𝐋) (plusTwist X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)).scaled.functions m) ∧
            (∀ t, 0 ≤ (routeLetters X).K.complexEmbedding (Υ t)) ∧
            (∀ z₁ z₂ z₃ z₁' z₂' z₃', 𝐈𝐧𝐯 z₁ → 𝐈𝐧𝐯 z₂ → 𝐈𝐧𝐯 z₃ → 𝐈𝐧𝐯 z₁' → 𝐈𝐧𝐯 z₂' → 𝐈𝐧𝐯 z₃' →
              ρ (combineTuple (plusOpRun X Cp finite) z₁ z₂ z₃) (combineTuple (plusOpRun X Cp finite) z₁' z₂' z₃') =
                combineTuple (plusOpRun X Cp finite) (ρ z₁ z₁') (ρ z₂ z₂') (ρ z₃ z₃')) ∧
            ∀ z z', 𝐈𝐧𝐯 z → 𝐈𝐧𝐯 z' →
              (discP (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (routeMatM (plusCore X 𝐑 𝐞𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
                  (plusML X 𝐑 𝐞𝐱) (leftLift (𝐓𝐋𝐔).σ Wd 1) ω ((plusRD X 𝐑 𝐞𝐱).toMirrors e')
                  ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e' (lab' z)) *
                discP (𝐓𝐋𝐔) (plusTD_laws X 𝐑 𝐞𝐱) (routeMatM (plusCore X 𝐑 𝐞𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
                  (plusML X 𝐑 𝐞𝐱) (leftLift (𝐓𝐋𝐔).σ Wd 1) ω ((plusRD X 𝐑 𝐞𝐱).toMirrors e')
                  ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e' (lab' z'))).trace =
                (routeLetters X).K.complexEmbedding (Υ (ρ z z')) := by
  obtain ⟨-, -, -, hCL, -⟩ := p2_run_facts H h hΔ
  obtain ⟨u, v, e', ps', Wd, o, lab', he', hd, hdec⟩ := plusFamily_decorated 𝐂 hCL hE words dflt hδ
  refine ⟨fun carries z hz t ht hc x₁ m hx hnc =>
    plusDiscTurns_live_run H h hΔ hE carries hz t ht hc hx hnc, u, v, e', ps', Wd, o, lab', he', hd,
    fun {ω} hreach => ?_⟩
  exact lemma_14_55_expansion_route X Cp finite 𝐰𝐬 hE words dflt (leftLift (𝐓𝐋𝐔).σ Wd 1) hreach
    ((plusRD X 𝐑 𝐞𝐱).toMirrors e') (fun z => (plusRD X 𝐑 𝐞𝐱).labelsToMirrors e' (lab' z)) hdec

/-- **The disc of the root of the closed record of an outcome of the run exists and its expansion closes**, read with
the legs of its discs: the data of `lemma_14_55_printed`. -/
theorem root_disc_closes (Cp : FramedCyclicPresentation D period) {W : RouteWireSystem X}
    (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∃ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ ∧
      ∃ (E : Expr (plusRD X 𝐑 𝐞𝐱).signature [] []) (ps : List ℕ),
        CExpr.expandVars (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 𝐜𝐜 = some (⟨[], [], E⟩, ps) := by
  obtain ⟨hcl, -, -, -, hinv, -, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have hf : (([] : List ℕ), ([] : List (List RItem)), root) ∈ r.faces := by rw [hcl.2.2.2]; simp
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  obtain ⟨Δ, hΔ, hCL⟩ := Section14ConcreteParts.compositeLemma_discLeg_bound H _ x r hmem _ hf ht'
    (scalarsOnce_of hinv.exprBackward hcl hroot' hsc)
  obtain ⟨E, ps, hE, -⟩ := hCL.value
  exact ⟨Δ, hΔ, E, ps, hE⟩

end SymPlGH.Paper.Section14Record
