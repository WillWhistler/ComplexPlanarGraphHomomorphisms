module

public import SymPlGH.Paper.Section14PlusRotFacContract
public import SymPlGH.Paper.Section14PlusRotFacAll
public import SymPlGH.Paper.Section14PlusRotSlotsRaw
public import SymPlGH.Paper.Section14PlusWrapCrossPortsBelow
public import SymPlGH.Paper.Section14PlusWrapKeyWiring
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

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

open SymPlGH.Complexity.TM2ThreadedListFold
variable (words : List GroupWordNode)
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (s₁ : Fin 𝐝)


local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
local notation "𝐒𝐞" => plusSeamFrZ X (Cp := Cp)

set_option maxHeartbeats 20000000 in
/-- The root factorization and direction bounds for wraps with both rotation sides identities. -/
theorem plusRootRead_rotNil_fac : PlusRotNilRootFac X H words dfl s₁ := by
  intro x r root h tT ρ tD hroot hρ k hkl da Xs q' hk hYp zD ℓ hz hdom nP tops Cf finite N bs hraw
  subst hρ
  obtain ⟨hpc, hv, hfront, hd, hpair, hsafe, -, -⟩ := plusRootDisc'_facts X H h hroot
  have hone := plusOneStart_disc' H h tD hroot
    (rotDiscKeysS_ok' (concreteCat X) (recordKit X Cp.tagPeriod) r (plusSeamCands X))
  have hlink := plusRootDisc'_linked X H h hroot tD.hE
  have hex := plusRootDisc'_keyData X H h hroot (words := words) (fun k' => (𝐒𝐞) r tD.toOn k' zD) dfl tD.toOn hkl
  have hfk : ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  have hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    apply hfk
    rw [hk]
    exact List.mem_append_left _ ha
  have hq : GateChiBound (concreteCat X) r.program (rotChi (concreteCat X) r.program none none q') := by
    obtain ⟨_, hd₀, hf⟩ := discAt'_starts_shapes (concreteCat X) (recordKit X Cp.tagPeriod) r (plusSeamCands X)
      (plusSeamWiresExist X r.program) hroot
    have hTF : TermFacts (concreteCat X) r.program (Disc.term (𝐊 r) tD.Δ) := hf (p2_run_shapes H h hd₀)
    have hk' := termFacts_family (concreteCat X) r.program _ hTF _ (mem_family_of_mem_plusDiscList hkl)
    rw [hk] at hk'
    exact crossChiPortsBelow_of_startBlocks X r.program (termFacts_wrap_inv hk').2.2.1.1
  have hfr : ∀ (k' : PlusDiscKey X) (z' : tD.toOn.Tuple), (𝐒𝐞) r tD.toOn k' z' =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z' :=
    fun k' z' => plusSeamFrZ_at_root X H h hroot tD.toOn k' z'
  obtain ⟨hW, hmatch⟩ := plusRotNil_slotsRaw X (𝐒𝐞) tD.toOn rfl hpc hv hfront hd hpair rfl hkl hfk
    hone hlink hk hYp hq hfr hdom bs hraw
  obtain ⟨hfac, hclose⟩ := plusKeyDiscSumOn_rotNil_fac_rd_all X (plusHidOn X) (𝐒𝐞) dfl (words := words)
    (t := tD.toOn) rfl hpc hv hd rfl hkl hfk hex hk hYp (fun a ha => plus_old_letter_mem X (hold a ha))
    hold hdom hz _ _ hW (plusDir X Cf finite N) tops Cf finite N (Set.Subset.refl _) bs hmatch
  refine ⟨hfac, fun g hg j hj => ?_⟩
  obtain ⟨i, hi⟩ := plusDirCanonP_of_plusDir X Cf finite N (hclose g hg j hj)
  exact ⟨i.castSucc, (plusDirsSucc_castSucc _ _).trans hi⟩


end SymPlGH.Paper.Section14Record
