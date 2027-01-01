module

public import SymPlGH.Paper.Section14PlusWrapCrossFamilyHw
public import SymPlGH.Paper.Section14PlusWrapCrossKeyFac

/-!
# Lemma 14.36 at the table of `D⁺`: the value of an entry of a crossing wrap by a string, letter by letter

At an entry of the list of the disc of the root with seams whose disc is a crossing wrap `.wrap p (x₀ :: Xs) χ da`
(`PlusCrossChiShape`), at a tuple of the domain, when the facts of the gate hold at the tuples of the disc of the root
naming its labels (`PlusWrapCrossFacSlotsAt`) and the data of the letters read off these tuples are `l`, the value of the
entry is, with the scalar `1`, the composite of the maps `plusCrossLetterMapTR` of `l` along the moves
`plusWrapLetterNextR` from the station of the entry, at the value of the entry of the wrapped disc (Lemma 14.51 along the
string, Lemma 14.s.crossing; the hypothesis `hfac` of the choice at the crossing wraps).

At the disc of the root with seams: `plusRootDisc'_crossBand_fac`. At the data of the root: `plusRootRead_crossBand_fac`.
At the entries of the fold: `plusWrapCrossBand_fac_fold`.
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


/-! ## The value of a crossing wrap letter by letter -/

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a crossing wrap by a string of the disc of the root with seams, letter by letter**
(Lemma 14.51 along the string, Lemma 14.s.crossing): at an outcome `(r, root)` of the run and the disc `Δ'` of the
root with seams, when the facts of the gate hold (`CrossFacInSlotsOn`), the value of the key is, with the scalar `1`, the
composite of the maps of its letters at the value of the key of the wrapped disc at the position followed by
`wrapSteps`, `ς'` and `c'`. -/
theorem plusRootDisc'_crossBand_fac {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ' : 𝐃𝐱} (hΔ' : 𝐝𝐀 r root = some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐱} {x₀ : Letter} {Xs : List Letter}
    (hk : k.1 = .wrap p (x₀ :: Xs) chi da) (hshape : PlusCrossChiShape (concreteCat X) r.program p chi (x₀ :: Xs))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r) t.hE z = some ℓ)
    (hdom : PlusRouteDomAt (𝐰𝐬 r) t.hE z) (ς' : Equiv.Perm (ClassVariant D DL DR C)) (c' : Fin (𝐌).blocks)
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hW : CrossFacInSlotsOn X (plusHidOn X) frZ r t k p chi da x₀ Xs z tops g ς' c') :
    ∃ vd : List (Fin (𝐔).letters),
      (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨up, vd, ed⟩, pd)) ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t k (words := words)).val ℓ =
        linComp (threadMaps (plusWrapLetterNextR X)
            (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g)
            (plusCrossLabels X vd (x₀ :: Xs) (crossTR X frZ r t k (x₀ :: Xs) vd z)) (k.2.2.1, k.2.2.2))
          ((plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t
            (da, k.2.1 ++ wrapSteps, ς', c') (words := words)).val ℓ) := by
  obtain ⟨hpc, hv, hfront, hdΔ, -, hsafe, -, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hex := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' z) dfl t hkl
  have hfk : ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  have hY : ∀ a ∈ x₀ :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters := by
    intro a ha
    refine plus_old_letter_mem X (hfk a ?_)
    rw [hk]
    exact List.mem_append_left _ ha
  exact plusKeyDiscSumOn_crossBand_inner_fac_rd X (plusHidOn X) frZ dfl (words := words) rfl hpc hv hdΔ t.hE
    hkl hfk hex hk hshape hY hdom hz ς' c' tops g hW

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a crossing wrap by a string, letter by letter, at data of the root read through the keys
of the disc of the root with seams** (the form of `plusRootRunOf_eq`): `plusRootDisc'_crossBand_fac` at the closed text
of the data. -/
theorem plusRootRead_crossBand_fac {x : Input D} {r : Record} {root : ℕ}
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
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐱} {x₀ : Letter} {Xs : List Letter}
    (hk : k.1 = .wrap p (x₀ :: Xs) chi da) (hshape : PlusCrossChiShape (concreteCat X) r.program p chi (x₀ :: Xs))
    {zD : ρ.tD.Tuple} {ℓ : PlusTextLabOn ρ.tD} (hz : plusLab (runWs X Cp r) ρ.tD.hE zD = some ℓ)
    (hdom : PlusRouteDomAt (runWs X Cp r) ρ.tD.hE zD) (ς' : Equiv.Perm (ClassVariant D DL DR C))
    (c' : Fin (𝐌).blocks) {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hW : CrossFacInSlotsOn X (plusHidOn X) frZ r ρ.tD k p chi da x₀ Xs zD tops g ς' c') :
    ∃ vd : List (Fin (𝐔).letters),
      (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨up, vd, ed⟩, pd)) ∧
      plusRootValOn X frZ dfl r ρ.tD k ℓ (words := words) =
        linComp (threadMaps (plusWrapLetterNextR X)
            (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g)
            (plusCrossLabels X vd (x₀ :: Xs) (crossTR X frZ r ρ.tD k (x₀ :: Xs) vd zD)) (k.2.2.1, k.2.2.2))
          (plusRootValOn X frZ dfl r ρ.tD (da, k.2.1 ++ wrapSteps, ς', c') ℓ (words := words)) := by
  subst hρ
  exact plusRootDisc'_crossBand_fac X H words frZ dfl h hroot tD.toOn hkl hk hshape hz hdom ς' c' tops g hW

set_option maxHeartbeats 16000000 in
/-- **The facts of the gate of a crossing wrap by a string at the tuples of the disc of the root** naming the labels of a
tuple of `Inv` of the domain read through the keys with their codes in the route domain: the facts `CrossFacInSlotsOn`, and the
data of the letters read off the numbers of the right letters and the front of the wrapped disc are `l`. -/
def PlusWrapCrossFacSlotsAt (x : Input D) (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (da : 𝐃𝐱)
    (x₀ : Letter) (Xs : List Letter) {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP) (l : List (PlusWrapRawR X))
    (ω' : 𝐎) : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop :=
  plusTextNamedOf X (fun r tT zT => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
    tT.hE words zT → ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
    plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
    plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
    PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
    CrossFacInSlotsOn X (plusHidOn X) frZ r (rd x r tT).tD k p chi da x₀ Xs zD tops g ω'.1 ω'.2 ∧
    ∀ vd : List (Fin (𝐔).letters),
      (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨up, vd, ed⟩, pd)) →
      plusCrossLabels X vd (x₀ :: Xs) (crossTR X frZ r (rd x r tT).tD k (x₀ :: Xs) vd zD) = l)
    (plusFoldText X H.concrete x)

set_option maxHeartbeats 16000000 in
/-- **The value of an entry of a crossing wrap by a string is the composite of the maps of its letters at the value of
the entry of the wrapped disc** (Lemma 14.51 along the string, Lemma 14.s.crossing; the hypothesis `hfac` of the choice
at the crossing wraps of Lemma 14.36): at an entry `t` of the list of the disc of the root with seams whose disc is a
crossing wrap `.wrap p (x₀ :: Xs) χ da` (`PlusCrossChiShape`), with the station `cl z` of the wrapped disc at the position
followed by `wrapSteps`, at a tuple `z` of the domain, for every top code `g` at which the facts of the gate and the
data `l z` of the letters hold at the tuples of the disc of the root (`PlusWrapCrossFacSlotsAt`), the value of the entry
is, with the scalar `1`, the composite of the maps `plusCrossLetterMapTR` of `l z` along the moves `plusWrapLetterNextR`
from the station of the entry, at the value of the entry of the wrapped disc at `cl z`. -/
theorem plusWrapCrossBand_fac_fold (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐱}
    {x₀ : Letter} {Xs : List Letter} (hk : ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi da)
    (hshape : ∀ z, plusFoldDom X H.concrete words x z → ∀ r tT, plusFoldText X H.concrete x = some ⟨r, tT⟩ →
      PlusCrossChiShape (concreteCat X) r.program p chi (x₀ :: Xs))
    (cl : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐎)
    (hcl : ∀ z, plusFoldDom X H.concrete words x z →
      cl z ∈ plusRunStations' X H.concrete (plusSeamCands X) x da (((𝐋' x)[t]).2.1 ++ wrapSteps))
    {nP : ℕ} (tops : Fin nP → 𝐏) (l : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → List (PlusWrapRawR X))
    {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} (hz : plusFoldDom X H.concrete words x z) (g : Fin nP)
    (hW : PlusWrapCrossFacSlotsAt X H words frZ s₁ x ((𝐋' x)[t]) p chi da x₀ Xs tops g (l z) (cl z) z) :
    ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
          (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g) (l z) ((𝐋' x)[t]).2.2)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps) (cl z)) z) := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  obtain ⟨hlt, hi⟩ := plusWrap_inner_get' X H x ht hk (hcl z hz)
  rcases hn : plusFoldNames X H.concrete x z with _ | ℓ
  · have h0 : ∀ t', 𝐕 x t' z = 0 := fun t' => by
      unfold plusGateVal
      rw [hn]
    rw [h0, h0, map_zero]
  rw [plusWrap_gateVal_entry X H words frZ dfl s₁ ht hn, plusWrap_gateVal_entry X H words frZ dfl s₁ hlt hn, hi]
  unfold PlusWrapCrossFacSlotsAt at hW
  obtain ⟨r, tT, hx₀, zT, ℓT, hinvT, hlab, hG, heq⟩ :=
    plusWrapText_of_names X H words _ (plusRootReadVal X frZ dfl rd x (words := words)) x hz hn hW
  rw [heq, heq]
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r tT hx₀ zT ℓT hinvT hlab
  obtain ⟨hGz, hL⟩ := hG hinvT ℓT hlab zD hzD hdD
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
  obtain ⟨vd, hvd, hval⟩ := plusRootRead_crossBand_fac X H words frZ dfl s₁ h (rd x r tT) tD hroot hrd
    (hmem _ (List.getElem_mem ht)) hk (hshape z hz r tT hx₀) hzD hdD (cl z).1 (cl z).2 tops g hGz
  rw [hL vd hvd] at hval
  exact hval

set_option maxHeartbeats 16000000 in
/-- **The hypothesis `hfac` of the branch of the crossing wraps by a nonempty string** (Lemma 14.51 along the string,
Lemma 14.s.crossing, Rule 2 of the proof of Lemma 14.36): at an entry `t` of a crossing wrap `.wrap p (x₀ :: Xs) χ da`,
a tuple `z` of the domain, data `l` of the letters, the station `st` of the entry and a station `ω` of the wrapped disc at
the position followed by `wrapSteps`, for every top code `g` of the value `kt` at which the facts of the gate and the data
`l` of the letters hold at the tuples of the disc of the root (`PlusWrapCrossFacSlotsAt` at `ω`), the value of the entry
is a nonzero multiple (namely `1`) of the composite of the maps `plusCrossLetterMapTR` of `l` along the moves
`plusWrapLetterNextR` from `st`, at the value of the entry of the wrapped disc at `ω`. -/
theorem plusWrapCrossBand_hfac_stage (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐱}
    {x₀ : Letter} {Xs : List Letter} (hk : ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi da)
    (hshape : ∀ z, plusFoldDom X H.concrete words x z → ∀ r tT, plusFoldText X H.concrete x = some ⟨r, tT⟩ →
      PlusCrossChiShape (concreteCat X) r.program p chi (x₀ :: Xs))
    {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} (hz : plusFoldDom X H.concrete words x z)
    (l : List (PlusWrapRawR X)) (st ω : 𝐎) (hst : st = ((𝐋' x)[t]).2.2)
    (hω : ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x da (((𝐋' x)[t]).2.1 ++ wrapSteps))
    {nP : ℕ} (tops : Fin nP → 𝐏) (kt : 𝐏)
    (hW : ∀ g, tops g = kt → PlusWrapCrossFacSlotsAt X H words frZ s₁ x ((𝐋' x)[t]) p chi da x₀ Xs tops g l ω z) :
    ∀ g, tops g = kt → ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
          (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g) l st)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps) ω) z) := by
  intro g hg
  subst hst
  exact plusWrapCrossBand_fac_fold X H words frZ dfl s₁ hdomR ht hk hshape (fun _ => ω) (fun _ _ => hω) tops
    (fun _ => l) hz g (hW g hg)

end SymPlGH.Paper.Section14Record
