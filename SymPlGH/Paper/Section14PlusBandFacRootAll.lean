module

public import SymPlGH.Paper.Section14PlusBandFacAll
public import SymPlGH.Paper.Section14PlusWrapFamilyHwAll
public import SymPlGH.Paper.Section14PlusDirCanon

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
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


open SymPlGH.Complexity.TM2ThreadedListFold
variable (words : List GroupWordNode)
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ →
      ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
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
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := plusTD_laws X (routeTyping X) (concExtra X))
  (mat := routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)) (A := plusTwist X (routeTyping X) (concExtra X))
  (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)
local notation "𝐐" => plusBandQ X r (ws := runWs X Cp r) (c := ρ.c) Xs o
local notation "𝐄" => dropReads (𝐐) ed
local notation "𝐋" => (𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed (𝐐) (lab zD))
local notation "𝐭𝐋" => frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r ρ.tD k zD)
local notation "𝐭𝐑" => frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
  (fun m => frZ r ρ.tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))
local notation "𝐛𝐢" => (da, k.2.1 ++ wrapSteps, ς', c')
local notation "𝐤𝐢" => plusRootTopOn X frZ dfl r ρ.tD (𝐛𝐢) ℓ (words := words)
local notation "𝐯𝐢" => plusRootValOn X frZ dfl r ρ.tD (𝐛𝐢) ℓ (words := words)
local notation "𝐯𝐰" => plusRootValOn X frZ dfl r ρ.tD k ℓ (words := words)

set_option maxHeartbeats 20000000 in
/-- The factorization and the closure of the directions for any band at the data of the root with seams. -/
theorem plusRootRead_band_fac_all {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {tT : PlusClosedText X Cp r} (ρ : PlusRootRead X r tT)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (hρ : ρ = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))))
    {da : 𝐃𝐱} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    {zD : ρ.tD.Tuple} {ℓ : PlusTextLabOn ρ.tD} (hz : plusLab (runWs X Cp r) ρ.tD.hE zD = some ℓ)
    (hdom : PlusRouteDomAt (runWs X Cp r) ρ.tD.hE zD) (ς' : Equiv.Perm (ClassVariant D DL DR C))
    (c' : Fin (𝐌).blocks)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : ρ.tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 ρ.tD.E
          (plusRootLab (runWs X Cp r) ρ.tD.hE (plusHidOn X r ρ.tD)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X)
          ((𝐔).toMirrors (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := ρ.c) Xs o) ed))
          Xs k.2.2.1 (frZ r ρ.tD k zD) (fun m => frZ r ρ.tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))
          k.2.2.2
          (plusBandLab Xs (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := ρ.c) Xs o) ed)
            ((𝐔).labelsToMirrors _ (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed
              (plusBandQ X r (ws := runWs X Cp r) (c := ρ.c) Xs o) (lab zD)))) ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r ρ.tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r ρ.tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r ρ.tD (da, k.2.1 ++ wrapSteps, ς', c') zD) =
          frontOfNums vd (fun m => frZ r ρ.tD k zD (m + Xs.length)))
    {nR nP : ℕ} (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)
    (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hdir : Set.range (plusDirCanonP X Cf finite N) ⊆ Set.range dirs) (bs : List (PlusWrapRawR X))
    (hraw : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : ρ.tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 ρ.tD.E
          (plusRootLab (runWs X Cp r) ρ.tD.hE (plusHidOn X r ρ.tD)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      List.Forall₂ (PlusWrapRawR.Matches X) bs
        (bandLetterData vd Xs (𝐭𝐋) (𝐭𝐑) ((𝐒𝐃) Xs (𝐄) k.2.2.1 (𝐭𝐑) (𝐋)))) :
    (∀ g, tops g = (𝐤𝐢) → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      (𝐯𝐰) = a • linComp (threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) bs k.2.2) (𝐯𝐢)) ∧
    ∀ g, tops g = (𝐤𝐢) → ∀ j < bs.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) bs k.2.2).drop j) (𝐯𝐢)) ∈ Set.range dirs := by
  subst hρ
  obtain ⟨hpc, hv, hfront, hdΔ, -, hsafe, -, -⟩ := plusRootDisc'_facts X H h hroot
  have hex := plusRootDisc'_keyData X H h hroot (words := words) (fun k' => frZ r tD.toOn k' zD) dfl tD.toOn hkl
  have hfk : ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  have hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    refine hfk a ?_
    rw [hk]
    exact List.mem_append_left _ ha
  obtain ⟨hfac, hclose⟩ := plusKeyDiscSumOn_band_fac_rd_all X (plusHidOn X) frZ dfl (words := words)
    (t := tD.toOn) rfl hpc hv hdΔ rfl hkl hfk hex hk (fun a ha => plus_old_letter_mem X (hold a ha))
    hold hdom hz ς' c' hW (plusDir X Cf finite N) tops Cf finite N (Set.Subset.refl _) bs hraw
  exact ⟨hfac, fun g hg j hj => plusDirCanonP_range_of_plusDir X Cf finite N hdir (hclose g hg j hj)⟩


end SymPlGH.Paper.Section14Record
