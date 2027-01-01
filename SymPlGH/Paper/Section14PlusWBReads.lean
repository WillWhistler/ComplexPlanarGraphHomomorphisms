module

public import SymPlGH.Paper.Section14PlusWBGate
public import SymPlGH.Paper.Section14PlusWLine
public import SymPlGH.Paper.Section14PlusWCol
public import SymPlGH.Paper.Section14PlusCrossCupKind
public import SymPlGH.Paper.Section14PlusFacReadsChi
public import SymPlGH.Paper.Section14PlusWrapCrossBandLeftNums

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit


attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)

variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))


set_option maxHeartbeats 6000000 in
/-- The reads and gate law at a corresponding entry in the disc. -/
theorem wb_readFacts {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hone : PlusOneStart X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hs : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hq : GateChiBound (concreteCat X) r₀.program chi)
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z')
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z) :
    CrossBandReadFacts X frZ (r₀ := r₀) t k p chi da x Xs z := by
  intro wP Cw up vd eP cupE chiE ed pd h₁ lab W o hchi hed hχ heP hC hD μP hμ
  obtain ⟨pχ, hχ⟩ := hχ
  have hold : ∀ a ∈ x :: Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    rw [hk] at hfold
    exact hfold a (List.mem_append_left _ ha)
  have hXs : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters :=
    fun a ha => ⟨mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha)),
      mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))⟩
  have hRC := plusCrossCupReads_of_disc_rd X hws h hv hfront hd hpair hc hmem hone hlink hk hXs hold
    frZ (hfr k) hdom hed hχ heP hC hD
  have hRχ := plusCrossChiReads_of_disc_rd X hws h hv hfront hd hpair hc hmem hone hlink hk hXs hold
    hs hq frZ (hfr k) hdom hed hχ heP hC hD
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
  have hKC := plusCross_cup_kindDrops X t hws hc (k := k) hsub hk eP cupE chiE ed h₁ hC hD
  have hKχ := plusCross_chi_kindDrops X t hws hc (k := k) hsub hk hs eP cupE chiE ed h₁ hχ hD
  rw [hws] at hC heP hχ
  obtain ⟨hCups, hCross⟩ := plusCross_gate_layer_reads_of_kind X r₀.program (fun i => (𝐜𝐪 r₀) (i + o))
    k.2.2.1 hold eP cupE chiE ed h₁ hC (lab z) hKC (crossRightNums X frZ r₀ t k z x Xs vd.length)
    ⟨hRC, hRχ⟩ μP hμ
  obtain ⟨hx, hx', hPZ⟩ := wb_hlines X x Xs hold
  exact ⟨hCups, plusGateChi_of_bound X (routeTyping X) (concExtra X) (concreteCat X) r₀.program
    k.2.2.1 p chi x Xs hs hq (colF (concreteCat X)) (wb_hcol X x Xs hold) hold hx hx' hPZ
    _ ⟨eP, [], heP⟩ _ chiE ⟨pχ, hχ⟩ _ hKχ h₁ (cbBand_hQ X x Xs up)
    (untwisted_dropReads _ _ chiE hchi) _ μP hCross⟩


end SymPlGH.Paper.Section14Record
