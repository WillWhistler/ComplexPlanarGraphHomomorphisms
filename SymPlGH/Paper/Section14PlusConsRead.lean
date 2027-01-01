module

public import SymPlGH.Paper.Section14PlusFacFinal
public import SymPlGH.Paper.Section14PlusWrapRotNilKind
public import SymPlGH.Paper.Section14PlusWrapCrossPortsBelow
public import SymPlGH.Paper.Section14PlusC1EntryFacts

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


open SymPlGH.Complexity.TM2ThreadedListFold
variable (words : List GroupWordNode)
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (s₁ : Fin 𝐝)


local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x


local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐒𝐞" => plusSeamFrZ X (Cp := Cp)
local notation "𝐤" => ((𝐋' x)[t])
local notation "𝐳" => (rd x r tT).tD
local notation "𝐭𝐑" => frontOfNums ((x₀ :: Xs).map fun y => 𝐥𝐨 (dualLetter y))
  (fun m => (𝐒𝐞) r (𝐳) (𝐤) zD ((x₀ :: Xs).length + (da.front (𝐊 r)).length + ((x₀ :: Xs).length - 1 - m)))

set_option maxHeartbeats 14000000 in
/-- The crossing slots at the root key of a nonempty wrap with nonempty port. -/
theorem plusRootRead_cons_inSlots {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐱} {x₀ : Letter} {Xs : List Letter} (hk : (𝐤).1 = .wrap p (x₀ :: Xs) chi da)
    (hne : p ≠ []) {tT : PlusClosedText X Cp r} :
    ∀ (zD : (𝐳).Tuple) {ℓ : PlusTextLabOn (𝐳)}, plusLab (runWs X Cp r) (𝐳).hE zD = some ℓ →
      PlusRouteDomAt (runWs X Cp r) (𝐳).hE zD →
      ∀ {ς' : Equiv.Perm (ClassVariant D DL DR C)} {c' : Fin (𝐌).blocks},
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐑) (𝐤).2.2.1 = ς' ∧
       bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐑) (𝐤).2.2.1 (𝐤).2.2.2 = c') →
      ∀ {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP),
      tops g = (plusKeyDiscSumOn X (plusHidOn X) (𝐒𝐞) dfl (plusColourCoordsOn X)
        r (𝐳) (𝐤) (words := words)).top ℓ →
      CrossFacInSlotsOn X (plusHidOn X) (𝐒𝐞) r (𝐳) (𝐤) p chi da x₀ Xs zD tops g ς' c' := by
  have hs := ((plusRunList'_getElem_wrapKind_port X H.concrete (plusSeamCands X) h t ht hk).resolve_left
    (fun hnil => hne hnil.1)).2
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  have hkl := hmem _ (List.getElem_mem ht)
  obtain ⟨_, hpc, hv, hfront, hd, hpair, hone, hlink⟩ := plusDiscText_root_facts X H h tD hroot
  have hfk := (plusSeamListKey_facts X H h (List.getElem_mem ht)).2.2.2
  have hq : GateChiBound (concreteCat X) r.program chi := by
    obtain ⟨_, hd₀, hf⟩ := discAt'_starts_shapes (concreteCat X) (recordKit X Cp.tagPeriod) r (plusSeamCands X)
      (plusSeamWiresExist X r.program) hroot
    have hTF : TermFacts (concreteCat X) r.program (Disc.term (𝐊 r) tD.Δ) := hf (p2_run_shapes H h hd₀)
    have hk' := termFacts_family (concreteCat X) r.program _ hTF _ (mem_family_of_mem_plusDiscList hkl)
    change TermFacts (concreteCat X) r.program (Disc.term (𝐊 r) (𝐤).1) at hk'
    rw [hk] at hk'
    exact crossChiPortsBelow_of_startBlocks X r.program (termFacts_wrap_inv hk').2.2.1.1
  have hfr : ∀ (k' : PlusDiscKey X) (z' : tD.toOn.Tuple), (𝐒𝐞) r tD.toOn k' z' =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z' :=
    fun k' z' => plusSeamFrZ_at_root X H h hroot tD.toOn k' z'
  rw [hrd]
  intro zD ℓ hz hdom ς' c' hls nP tops g hg
  exact crossFacInSlotsOn_rd X (𝐒𝐞) dfl (words := words) tD.toOn rfl hpc hv hfront hd hpair rfl hkl hfk
    hone hlink hk hs hne hq hfr hdom hls tops g hz hg


end SymPlGH.Paper.Section14Record
