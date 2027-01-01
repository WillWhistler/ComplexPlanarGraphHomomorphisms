module

public import SymPlGH.Paper.Section14PlusWrapFamilyHw
public import SymPlGH.Paper.Section14PlusWrapHwRouteDomAll

/-!
# (14.wrap) at the entries of wraps by bands of the fold, the empty band included (proof of Lemma 14.36)

As `plusRootDisc'_band_iff`, `plusRootRead_band_iff` and `plusWrapBand_hw_fold`, at every band, the empty one included
(`plusRootDisc'_band_iff_all`, `plusRootRead_band_iff_all`, `plusWrapBand_hw_fold_all`).
-/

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
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (isA isB : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) SymPlGH.Record.Direct.CompileProg.BB)
  (c1KeyP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) (PlusPairKey X)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) (pairKeyB X))

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ (plusRestP X ep)
  (Option (PlusDiscKey X)) (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) r'
  (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)

local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x)

local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X H.concrete words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X H.concrete) plusPosNameP (plusPosBP X H.concrete)
  (plusOffRP X H.concrete) (plusOffDP X H.concrete) (plusLeafNamesDP X H.concrete Cp₀ finite hcoupon)
  (plusDtH X H.concrete Cp₀ finite hcoupon words x₀ (plusRestP X ep) hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length) hKp hM h12 (hidR X (plusHidR X x₀)) (fun x => (plusNkP X ep isA c1KeyP).run x))

local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


variable [NeZero r']
  (Sh : DiscShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count)
  (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')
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

local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k

local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))

local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 chooseP out

local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

local notation "𝐃𝐒" => plusDiscSet X H.concrete words (plusGateDiscVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎)

local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X H.concrete words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝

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


set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by a band of the disc of the root with seams** (Lemma 14.51 along a band, the
identity (14.wrap) of the proof of Lemma 14.36): at an outcome `(r, root)` of the run and the disc `Δ'` of the node
`root` with the seams, at a closed text of the flattened term of `Δ'`, at a key of its list whose disc is a wrap by a
band `Xs ≠ []` of letters, at a tuple naming the labels `ℓ` whose codes lie in the route domain, when at the data of
the key the slots at the two ends of every letter match (`PlusBandSlots`), the lift and the station past the right
letters are `ς'` and `c'`, and the numbers of the front of the key of the wrapped disc at the position followed by
`wrapSteps`, `ς'` and `c'` are those of the key between the left and the right letters, the value of the key does not
vanish exactly when the value of that key of the wrapped disc does not. -/
theorem plusRootDisc'_band_iff_all {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ' : 𝐃𝐱} (hΔ' : 𝐝𝐀 r root = some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {da : 𝐃𝐱} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r) t.hE z = some ℓ)
    (hdom : PlusRouteDomAt (𝐰𝐬 r) t.hE z) (ς' : Equiv.Perm (ClassVariant D DL DR C)) (c' : Fin (𝐌).blocks)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
          (plusRootLab (𝐰𝐬 r) t.hE (plusHidOn X r t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X)
          ((𝐔).toMirrors (dropReads (plusBandQ X r (ws := 𝐰𝐬 r)
            (c := flatten (concreteCat X) r.program (Δ'.term (𝐊 r))) Xs o) ed))
          Xs k.2.2.1 (frZ r t k z) (fun m => frZ r t k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
          (plusBandLab Xs (dropReads (plusBandQ X r (ws := 𝐰𝐬 r)
            (c := flatten (concreteCat X) r.program (Δ'.term (𝐊 r))) Xs o) ed) ((𝐔).labelsToMirrors _
            (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed (plusBandQ X r (ws := 𝐰𝐬 r)
              (c := flatten (concreteCat X) r.program (Δ'.term (𝐊 r))) Xs o) (lab z)))) ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r t (da, k.2.1 ++ wrapSteps, ς', c') z) =
          frontOfNums vd (fun m => frZ r t k z (m + Xs.length))) :
    (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t
        (da, k.2.1 ++ wrapSteps, ς', c') (words := words)).val ℓ ≠ 0 := by
  obtain ⟨hpc, hv, hfront, hdΔ, -, hsafe, -, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hex := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' z) dfl t hkl
  have hfk : ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  have hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    refine hfk a ?_
    rw [hk]
    exact List.mem_append_left _ ha
  exact plusKeyDiscSumOn_band_inner_ne_zero_iff_rd_all X (plusHidOn X) frZ dfl (words := words) rfl hpc hv hdΔ t.hE hkl
    hfk hex hk (fun a ha => plus_old_letter_mem X (hold a ha)) hold hdom hz ς' c' hW



set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by a band, at data of the root read through the keys of the disc of the root with
seams** (the form of `plusRootRunOf_eq`): `plusRootDisc'_band_iff` at the closed text of the data. -/
theorem plusRootRead_band_iff_all {x : Input D} {r : Record} {root : ℕ}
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
          frontOfNums vd (fun m => frZ r ρ.tD k zD (m + Xs.length))) :
    plusRootValOn X frZ dfl r ρ.tD k ℓ (words := words) ≠ 0 ↔
      plusRootValOn X frZ dfl r ρ.tD (da, k.2.1 ++ wrapSteps, ς', c') ℓ (words := words) ≠ 0 := by
  subst hρ
  exact plusRootDisc'_band_iff_all X H words frZ dfl h hroot tD.toOn hkl hk hz hdom ς' c' hW


set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at an entry of a wrap by a band** (the hypothesis `hw` of `plusWrapGivenPremises_of_keys`, Lemma 14.51
along a band, Rule 2 of the fold of Lemma 14.36): at an entry `t` of the list of the disc of the root with seams whose
disc is `.wrap [] Xs (.ident Xs) da` the empty band included, with the station `cl z` of the wrapped disc at the position
followed by `wrapSteps`, and at the tuples of the disc of the root naming the labels of a tuple of the domain with their
codes in the route domain the slots of `PlusWrapBandSlotsAt` at `cl z`, the value of the entry does not vanish exactly
when the value of the entry of the wrapped disc at `cl z` does not. -/
theorem plusWrapBand_hw_fold_all (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {Xs : List Letter} {da : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (cl : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐎)
    (hcl : ∀ z, plusFoldDom X H.concrete words x z →
      cl z ∈ plusRunStations' X H.concrete (plusSeamCands X) x da (((𝐋' x)[t]).2.1 ++ wrapSteps))
    (hW : ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapBandSlotsAt X H frZ s₁ x ((𝐋' x)[t]) Xs da (cl z) z) :
    PlusWrapHwAt X H words frZ dfl s₁ x t ((𝐋' x)[t]).2.1 cl := by
  intro z hz
  obtain ⟨hlt, hi⟩ := plusWrap_inner_get' X H x ht hk (hcl z hz)
  rcases hn : plusFoldNames X H.concrete x z with _ | ℓ
  · have h0 : ∀ t', 𝐕 x t' z = 0 := fun t' => by
      unfold plusGateVal
      rw [hn]
    rw [h0, h0]
  rw [plusWrap_gateVal_entry X H words frZ dfl s₁ ht hn, plusWrap_gateVal_entry X H words frZ dfl s₁ hlt hn, hi]
  have hWz := hW z hz
  unfold PlusWrapBandSlotsAt at hWz
  obtain ⟨r, tT, hx₀, zT, ℓT, hinvT, hlab, hG, heq⟩ :=
    plusWrapText_of_names X H words _ (plusRootReadVal X frZ dfl rd x (words := words)) x hz hn hWz
  rw [heq, heq]
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r tT hx₀ zT ℓT hinvT hlab
  have hGz := hG ℓT hlab zD hzD hdD
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hx₀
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
  show plusRootValOn X frZ dfl r (rd x r tT).tD ((𝐋' x)[t]) ((rd x r tT).relabel ℓT) (words := words) ≠ 0 ↔
    plusRootValOn X frZ dfl r (rd x r tT).tD (da, ((𝐋' x)[t]).2.1 ++ wrapSteps, (cl z).1, (cl z).2)
      ((rd x r tT).relabel ℓT) (words := words) ≠ 0
  exact plusRootRead_band_iff_all X H words frZ dfl s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk
    hzD hdD (cl z).1 (cl z).2 hGz


end SymPlGH.Paper.Section14Record
