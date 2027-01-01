module

public import SymPlGH.Paper.Section14PlusWrapFamilyHw
public import SymPlGH.Paper.Section14PlusBandSlotsInputRouteDom
public import SymPlGH.Paper.Section14PlusWrapBandInnerFrontOn
public import SymPlGH.Paper.Section14PlusWrapBandHwFill
public import SymPlGH.Paper.Section14PlusC1EntryFacts
public import SymPlGH.Paper.Section14PlusC1SeamSide
public import SymPlGH.Paper.Section14PlusWrapLettersDec

/-!
# Lemma 14.36 at the table of `D⁺`: the slots of the wraps by a band with the front numbers at the root with seams

With the front numbers `plusSeamFrZ` (the numbers at the front variables of the keys in the disc with seams of the root
of the record), the fronts of the keys of the list are of old letters at the outcome (`plusSeamListKey_facts`) and the
front numbers are those at the front variables of the keys in the disc of every root text (`plusSeamFrZ_at_root`). So
the facts `PlusWrapBandSlotsAt` of an entry of a wrap by a band at a station `ω'` of the wrapped disc hold where, at the
tuples of the disc of the root naming the labels, the right lift and the station of the wrapped disc are `ω'`
(`plusWrapBandSlotsAt_of_lift_seam`).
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

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The (plusRunStations' X H.concrete (plusSeamCands X)) of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ (plusRestP X ep)
  (Option (PlusDiscKey X)) (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) r'
  (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x)

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X H.concrete words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X H.concrete) plusPosNameP (plusPosBP X H.concrete)
  (plusOffRP X H.concrete) (plusOffDP X H.concrete) (plusLeafNamesDP X H.concrete Cp₀ finite hcoupon)
  (plusDtH X H.concrete Cp₀ finite hcoupon words x₀ (plusRestP X ep) hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length) hKp hM h12 (hidR X (plusHidR X x₀)) (fun x => (plusNkP X ep isA c1KeyP).run x))

/-- The station of the root. -/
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


/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 chooseP out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X H.concrete words (plusGateDiscVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X H.concrete words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The disc of the node `root` of a record with the seams. -/
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i
/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x


/-- The kinds of the terms over the program of a record. -/
local notation "𝐊𝐤" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 16000000 in
/-- **The facts `PlusWrapBandSlotsAt` of an entry of a wrap by a band at the front numbers of the root with seams** (the
fact `hW` of `plusWrap_hw_fold` at a wrap by a band): at an entry `t` of the list of the disc of the root with seams
whose disc is a wrap by a band of old letters, with the front numbers `plusSeamFrZ`, where at the tuples of the disc of
the root naming the labels, with their codes in the route domain, the right lift and the station of the wrapped disc
(`bandInLift`, `bandInStation` at the numbers of the right letters of the band) are `ω'`. -/
theorem plusWrapBandSlotsAt_of_lift_seam {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter}
    {da : 𝔻} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (ω' : 𝐎) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hlift : plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
      plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
      plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD → ∀ (vd : List (Fin (𝐔).letters)),
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
            (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 = ω'.1 ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
            (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2 = ω'.2)
      (plusFoldText X H.concrete x) z) :
    PlusWrapBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) Xs da ω' z := by
  unfold PlusWrapBandSlotsAt
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r tT hx₀ zT hl => ?_) z hlift
  intro ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hx₀
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊𝐤 r)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  have hfold := (plusSeamListKey_facts X H h (List.getElem_mem ht)).2.2.2
  have hfrA : ∀ (k' : PlusDiscKey X) z', plusSeamFrZ X (Cp := Cp) r tD.toOn k' z' =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z' :=
    fun k' z' => plusSeamFrZ_at_root X H h hroot tD.toOn k' z'
  obtain ⟨h1, h2⟩ := hl ℓT hlab zD hzD hdD vd
  exact ⟨plusBandSlots_at_rd X H (plusSeamFrZ X (Cp := Cp)) s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht))
    hfold hk hold (hfrA _) hdD vd ed pd lab W o he hD, h1, h2,
    plusBandFront_at_rd X H (plusSeamFrZ X (Cp := Cp)) s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk
      hfrA ω' zD vd ed pd he⟩

/-- The labels of the letters of a band at the data of a disc of the wrap: the labels of its gates read off the
labels of the expansion with the reads dropped (`bandStageData`). -/
local notation "𝐒𝐃" => fun (Xs : List Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
  (tRr : SymPlGH.Evaluation.Odd.Record.TSel (𝐫𝐝)) (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed))) =>
  bandStageData (laws := plusTD_laws X (routeTyping X) (concExtra X))
    (mat := routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (A := plusTwist X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔)
    (plusAct X (routeTyping X) (concExtra X)) (𝐫𝐝) (fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x))
    ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)

set_option maxHeartbeats 16000000 in
/-- **The facts `PlusWrapBandSlotsAt` of an entry of a wrap by a band at the front numbers of the root with seams, the
lift and the station read at the data of the discs of the wrap** (as `plusWrapBandSlotsAt_of_lift_seam`, the right
lift and the station of the wrapped disc being `ω'` at every expansion of the wrapped disc and every disc of the wrap
at the position of the key). -/
theorem plusWrapBandSlotsAt_of_lift_seam_at {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter}
    {da : 𝔻} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (ω' : 𝐎) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hlift : plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
      plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
      plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
      ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
        (lab : (rd x r tT).tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
        (W : List (Fin (𝐔).letters)) (o : ℕ),
        CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
            (flatten (concreteCat X) r.program (da.term (𝐊𝐤 r))) = some (⟨[], vd, ed⟩, pd) →
        DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 (rd x r tT).tD.E
            (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD)) ((𝐋' x)[t]).2.1 W o
            (leftLift (𝐓𝐋𝐔).σ W 1) →
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
            (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 = ω'.1 ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
            (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2 = ω'.2)
      (plusFoldText X H.concrete x) z) :
    PlusWrapBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) Xs da ω' z := by
  unfold PlusWrapBandSlotsAt
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r tT hx₀ zT hl => ?_) z hlift
  intro ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hx₀
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊𝐤 r)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  have hfold := (plusSeamListKey_facts X H h (List.getElem_mem ht)).2.2.2
  have hfrA : ∀ (k' : PlusDiscKey X) z', plusSeamFrZ X (Cp := Cp) r tD.toOn k' z' =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z' :=
    fun k' z' => plusSeamFrZ_at_root X H h hroot tD.toOn k' z'
  obtain ⟨h1, h2⟩ := hl ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  exact ⟨plusBandSlots_at_rd X H (plusSeamFrZ X (Cp := Cp)) s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht))
    hfold hk hold (hfrA _) hdD vd ed pd lab W o he hD, h1, h2,
    plusBandFront_at_rd X H (plusSeamFrZ X (Cp := Cp)) s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk
      hfrA ω' zD vd ed pd he⟩

/-- The numbers of a front read off numbers are one for each letter. -/
theorem frontOfNums_length_eq {n : ℕ} {readers : Fin n → ℕ} (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) :
    (frontOfNums ls f).length = ls.length := by
  have h := congrArg List.length (frontOfNums_letters ls f)
  simpa [SymPlGH.Evaluation.Odd.Record.TSel.letters] using h

set_option maxHeartbeats 16000000 in
/-- **The facts `PlusWrapBandSlotsAt` of an entry of a wrap by a band at the state of the fold over the data read off
the tuple** (the fact `hW` of `plusWrap_hw_fold` at a wrap by a band, with the front numbers `plusSeamFrZ`): where the
data printed by `lettersP` at the query of the entry match, at every disc of the wrap at the position of the key named
by the tuple, the data of the letters of its band (`PlusWrapRaw.Matches`: the letters, the labels of the gates read off
the labels of the expansion with the reads dropped, the front numbers of the ends and the lifts of the front words),
the facts hold at the state at the inside of the fold from the station of the key. -/
theorem plusWrapBandSlotsAt_of_raw
    (lettersP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List (PlusWrapRaw X))
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (finTypeBits (PlusWrapRaw X))))
    {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter} (hne : Xs ≠ [])
    {da : 𝔻} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hspec : plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
      plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
      plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
      ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
        (lab : (rd x r tT).tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
        (W : List (Fin (𝐔).letters)) (o : ℕ),
        CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
            (flatten (concreteCat X) r.program (da.term (𝐊𝐤 r))) = some (⟨[], vd, ed⟩, pd) →
        DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 (rd x r tT).tD.E
            (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD)) ((𝐋' x)[t]).2.1 W o
            (leftLift (𝐓𝐋𝐔).σ W 1) →
        List.Forall₂ (PlusWrapRaw.Matches X) (lettersP.run ((x, t), List.ofFn z))
          (bandLetterData vd Xs
            (frontOfNums (bandLeftW (𝐥𝐨) Xs) (plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD))
            (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
                (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐒𝐃) Xs (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) ed)
              ((𝐋' x)[t]).2.2.1
              (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
                (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD
                  (Xs.length + vd.length + (Xs.length - 1 - m))))
              ((𝐔).labelsToMirrors _ (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed
                (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) (lab zD))))))
      (plusFoldText X H.concrete x) z) :
    PlusWrapBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) Xs da
      (threadNext (plusWrapLetterNext X (plusWrapDec X)) (lettersP.run ((x, t), List.ofFn z)) ((𝐋' x)[t]).2.2) z := by
  refine plusWrapBandSlotsAt_of_lift_seam_at X H s₁ ht hk hold _ z ?_
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r tT _ zT hs => ?_) z hspec
  intro ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  have hR := hs ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  have hRl := frontOfNums_length_eq (Xs.map fun x => 𝐥𝐨 (dualLetter x))
    (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m)))
  rw [List.length_map] at hRl
  have hLl := frontOfNums_length_eq (bandLeftW (𝐥𝐨) Xs) (plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD)
  rw [bandLeftW, List.length_map] at hLl
  have hn := plusWrapWB_next_raw X (lettersP := lettersP) ((x, t), List.ofFn z) vd Xs _ _ _ hR hne hLl hRl
    (bandStageData_length _ _ Xs _ _ _ hRl) ((𝐋' x)[t]).2.2
  rw [hn]
  exact ⟨rfl, rfl⟩

end SymPlGH.Paper.Section14Record
