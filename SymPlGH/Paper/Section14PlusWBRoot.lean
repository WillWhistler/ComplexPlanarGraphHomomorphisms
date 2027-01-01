module

public import SymPlGH.Paper.Section14PlusWBReads
public import SymPlGH.Paper.Section14PlusWrapCrossHcross
public import SymPlGH.Paper.Section14PlusWrapCrossNilSlotsAt

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x
variable (words : List GroupWordNode) (s₁ : Fin (𝐓𝐃).slotWidth)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
local notation "𝐊𝐤" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐝" => (𝐓𝐃).slotWidth

variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin ((𝐔).readerCount a))

set_option maxHeartbeats 12000000 in
theorem wb_readFacts_at_rd {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {tT : PlusClosedText X Cp r} (ρ : PlusRootRead X r tT)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (hρ : ρ = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊𝐤 r)))))
    (hfold : ∀ a ∈ k.1.front (𝐊𝐤 r), a.1 ∈ (concreteCat X).oldNames)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝔻} {x₀ : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x₀ :: Xs) chi da)
    (hs : PlusCrossChiShape (concreteCat X) r.program p chi (x₀ :: Xs))
    (hfrA : ∀ (k' : PlusDiscKey X) z, frZ r tD.toOn k' z =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z)
    {zD : ρ.tD.Tuple} (hdom : PlusRouteDomAt (runWs X Cp r) ρ.tD.hE zD) :
    CrossBandReadFacts X frZ (r₀ := r) ρ.tD k p chi da x₀ Xs zD := by
  subst hρ
  obtain ⟨dimE, hP, hv, hfront, hd, hpair, hone, hlink⟩ := plusDiscText_root_facts X H h tD hroot
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ₀, hd₀, hf⟩ := discAt'_starts_shapes (concreteCat X) (recordKit X Cp.tagPeriod) r (plusSeamCands X) hS hroot
  have hTF : TermFacts (concreteCat X) r.program (Disc.term (𝐊𝐤 r) tD.Δ) := hf (p2_run_shapes H h hd₀)
  have hk' := termFacts_family (concreteCat X) r.program _ hTF _ (mem_family_of_mem_plusDiscList hkl)
  rw [hk] at hk'
  have hq := crossChiPortsBelow_of_startBlocks X r.program (termFacts_wrap_inv hk').2.2.1.1
  exact wb_readFacts X frZ tD.toOn rfl hP hv hfront hd hpair rfl hkl hfold hone hlink hk hs hq hfrA hdom

set_option maxHeartbeats 12000000 in
/-- The root-data hypothesis for crossing slots, independent of the side and key. -/
theorem wb_hrf {x : Input D} {r₀ : Record} {root₀ : ℕ}
    (h₀ : (H.concrete.pieces.run x).outcome = some (r₀, root₀)) {t : ℕ} (ht : t < (𝐋' x).length) {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝔻}
    {x₀ : Letter} {Xs : List Letter} (hk : ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi da)
    (hs : PlusCrossChiShape (concreteCat X) r₀.program p chi (x₀ :: Xs))
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
      plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
      plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
      CrossBandReadFacts X (plusSeamFrZ X (Cp := Cp)) (r₀ := r) (rd x r tT).tD ((𝐋' x)[t]) p chi da x₀ Xs zD)
      (plusFoldText X H.concrete x) z := by
  refine plusTextNamedOf_of_outcome X H _ h₀ (fun r tT hx₀ zT => ?_) z
  intro ℓT hlab zD hzD hdD
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hx₀
  have hr : r₀ = r := (Prod.mk.inj (Option.some.inj (h₀.symm.trans h))).1
  subst hr
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (tD.Δ.term (𝐊𝐤 r₀)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  have hfold := (plusSeamListKey_facts X H h (List.getElem_mem ht)).2.2.2
  have hfrA : ∀ (k' : PlusDiscKey X) z', plusSeamFrZ X (Cp := Cp) r₀ tD.toOn k' z' =
      plusFrontVarNumsOn X r₀ tD.toOn (plusHidOn X r₀ tD.toOn) (plusKeyFrontVars X r₀ tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z' :=
    fun k' z' => plusSeamFrZ_at_root X H h hroot tD.toOn k' z'
  exact wb_readFacts_at_rd X H s₁ (plusSeamFrZ X (Cp := Cp)) h (rd x r₀ tT) tD hroot hrd
    (hmem _ (List.getElem_mem ht)) hfold hk hs hfrA hdD


end SymPlGH.Paper.Section14Record
