module

public import SymPlGH.Paper.Section14PlusWrapFamilyInnerRel
public import SymPlGH.Paper.Section14PlusC3RootLink
public import SymPlGH.Paper.Section14PlusWrapHwRouteDom
public import SymPlGH.Paper.Section14PlusRotKeys

/-!
# Lemma 14.36 at the table of `D⁺`: (14.wrap) at the entries of wraps by one letter and by bands

At an entry of the list of the disc of the root with seams whose disc is a wrap by one old letter or by a band of old
letters (`.wrap [] Xs (.ident Xs) d`), the value of the entry at a tuple of the domain does not vanish exactly when the
value of the entry of the wrapped disc `d` at the position followed by `wrapSteps` and the station `cl z` does not: the
hypothesis `hw` of `plusWrapGivenPremises_of_keys`. The values are read at the data of the root (the closed text of the
disc of the root and the labels read through the keys); the comparison (14.wrap) at the closed text of the disc of the
root holds at a tuple naming those labels whose codes lie in the route domain (`plusKeyDiscSumOn_wrap1_inner_ne_zero_iff_rd`,
`plusKeyDiscSumOn_band_inner_ne_zero_iff_rd`), and such a tuple exists at every tuple of `Inv` of the closed text of
the input (`hdomR`, the form of `plusRootRunOf_dom_run`).

At the disc of the root with seams: `plusRootDisc'_wrap1_iff`, `plusRootDisc'_band_iff`. At the entries of the fold:
`plusWrap1_hw_fold`, `plusWrapBand_hw_fold`. The wraps with crossings (`.wrap p Y chi d` not of the form
`.wrap [] Y (.ident Y) d` with `Y ≠ []`) form the separate case `PlusWrapHwAt` of `plusWrap_hw_fold`.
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

/-! ## (14.wrap) at the disc of the root with seams -/

/-- **An old letter and its dual are letters of the catalogue** of `D⁺`: the letters of the catalogue are the two letters
of every name of the keys, among them the old letters. -/
theorem plus_old_letter_mem {a : Letter} (h : a.1 ∈ (concreteCat X).oldNames) :
    a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters :=
  ⟨mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ h),
    mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ h)⟩

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by one letter of the disc of the root with seams** (Lemma 14.51, the identity
(14.wrap) of the proof of Lemma 14.36): at an outcome `(r, root)` of the run and the disc `Δ'` of the node `root` with
the seams, at a closed text of the flattened term of `Δ'`, at a key of its list whose disc is a wrap by one letter, at a
tuple naming the labels `ℓ` whose codes lie in the route domain, when at the data of the key the slots at the two ends
of the letter are related as in `PlusWrap1SlotsOn` and the numbers of the front of the key of the wrapped disc at the
position followed by `wrapSteps`, the lift moved back by the dual letter and the station `c₂` are those of the key
between the two ends, the value of the key does not vanish exactly when the value of that key of the wrapped disc does
not. -/
theorem plusRootDisc'_wrap1_iff {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ' : 𝐃𝐱} (hΔ' : 𝐝𝐀 r root = some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {da : 𝐃𝐱} {xl : Letter} (hk : k.1 = .wrap [] [xl] (.ident [xl]) da)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r) t.hE z = some ℓ)
    (hdom : PlusRouteDomAt (𝐰𝐬 r) t.hE z) (c₂ : Fin (𝐌).blocks)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) xl ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) xl ed) lab 1 t.E
          (plusRootLab (𝐰𝐬 r) t.hE (plusHidOn X r t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X (plusHidOn X) frZ r t k xl z c₂ ed lab ∧
        frontOfNums vd (frZ r t (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] k.2.2.1, c₂) z) =
          frontOfNums vd (fun m => frZ r t k z (m + 1))) :
    (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t
        (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] k.2.2.1, c₂) (words := words)).val ℓ ≠ 0 := by
  obtain ⟨hpc, hv, hfront, hdΔ, -, hsafe, -, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hex := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' z) dfl t hkl
  have hfk : ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  have hold : xl.1 ∈ (concreteCat X).oldNames := by
    refine hfk xl ?_
    rw [hk]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  exact plusKeyDiscSumOn_wrap1_inner_ne_zero_iff_rd X (plusHidOn X) frZ dfl (words := words) rfl hpc hv hdΔ t.hE hkl
    hfk hex hk hold (plus_old_letter_mem X hold).1 (plus_old_letter_mem X hold).2 hdom hz c₂ hW

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by a band of the disc of the root with seams** (Lemma 14.51 along a band, the
identity (14.wrap) of the proof of Lemma 14.36): at an outcome `(r, root)` of the run and the disc `Δ'` of the node
`root` with the seams, at a closed text of the flattened term of `Δ'`, at a key of its list whose disc is a wrap by a
band `Xs ≠ []` of letters, at a tuple naming the labels `ℓ` whose codes lie in the route domain, when at the data of
the key the slots at the two ends of every letter match (`PlusBandSlots`), the lift and the station past the right
letters are `ς'` and `c'`, and the numbers of the front of the key of the wrapped disc at the position followed by
`wrapSteps`, `ς'` and `c'` are those of the key between the left and the right letters, the value of the key does not
vanish exactly when the value of that key of the wrapped disc does not. -/
theorem plusRootDisc'_band_iff {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ' : 𝐃𝐱} (hΔ' : 𝐝𝐀 r root = some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {da : 𝐃𝐱} {Xs : List Letter} (hne : Xs ≠ []) (hk : k.1 = .wrap [] Xs (.ident Xs) da)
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
  exact plusKeyDiscSumOn_band_inner_ne_zero_iff_rd X (plusHidOn X) frZ dfl (words := words) rfl hpc hv hdΔ t.hE hkl
    hfk hex hne hk (fun a ha => plus_old_letter_mem X (hold a ha)) hold hdom hz ς' c' hW


/-! ## (14.wrap) at the data of the root -/

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by one letter, at data of the root read through the keys of the disc of the root
with seams** (the form of `plusRootRunOf_eq`): `plusRootDisc'_wrap1_iff` at the closed text of the data. -/
theorem plusRootRead_wrap1_iff {x : Input D} {r : Record} {root : ℕ}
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
    {da : 𝐃𝐱} {xl : Letter} (hk : k.1 = .wrap [] [xl] (.ident [xl]) da)
    {zD : ρ.tD.Tuple} {ℓ : PlusTextLabOn ρ.tD} (hz : plusLab (runWs X Cp r) ρ.tD.hE zD = some ℓ)
    (hdom : PlusRouteDomAt (runWs X Cp r) ρ.tD.hE zD) (c₂ : Fin (𝐌).blocks)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : ρ.tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) xl ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) xl ed) lab 1 ρ.tD.E
          (plusRootLab (runWs X Cp r) ρ.tD.hE (plusHidOn X r ρ.tD)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X (plusHidOn X) frZ r ρ.tD k xl zD c₂ ed lab ∧
        frontOfNums vd (frZ r ρ.tD (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] k.2.2.1, c₂) zD) =
          frontOfNums vd (fun m => frZ r ρ.tD k zD (m + 1))) :
    plusRootValOn X frZ dfl r ρ.tD k ℓ (words := words) ≠ 0 ↔
      plusRootValOn X frZ dfl r ρ.tD (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] k.2.2.1, c₂) ℓ
        (words := words) ≠ 0 := by
  subst hρ
  exact plusRootDisc'_wrap1_iff X H words frZ dfl h hroot tD.toOn hkl hk hz hdom c₂ hW

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by a band, at data of the root read through the keys of the disc of the root with
seams** (the form of `plusRootRunOf_eq`): `plusRootDisc'_band_iff` at the closed text of the data. -/
theorem plusRootRead_band_iff {x : Input D} {r : Record} {root : ℕ}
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
    {da : 𝐃𝐱} {Xs : List Letter} (hne : Xs ≠ []) (hk : k.1 = .wrap [] Xs (.ident Xs) da)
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
  exact plusRootDisc'_band_iff X H words frZ dfl h hroot tD.toOn hkl hne hk hz hdom ς' c' hW

/-! ## (14.wrap) at the entries of the fold -/

/-- **The values at the labels named by a tuple of the domain with a fact on its tuple**: the input has a closed text,
the tuple is a tuple of `Inv` of it naming labels and satisfying the fact, and a value is the value at those labels. -/
theorem plusWrapText_of_names {κ Vf : Type} [Zero Vf]
    (G : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop)
    (Gv : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Vf)
    (x : Input D) {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} {ℓ : PlusTextLabels X (plusFoldText X H.concrete x)}
    (hz : plusFoldDom X H.concrete words x z) (hn : plusFoldNames X H.concrete x z = some ℓ)
    (hG : plusTextNamedOf X G (plusFoldText X H.concrete x) z) :
    ∃ (r : Record) (t : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, t⟩ ∧
      ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
        plusLab (runWs X Cp r) t.hE zT = some ℓT ∧ G r t zT ∧
        ∀ k, plusTextValOf X Gv (plusFoldText X H.concrete x) k ℓ = Gv r t k ℓT := by
  have key : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝)
      (ℓ : PlusTextLabels X o), plusTextDom X words o z → plusTextNames X o z = some ℓ →
      plusTextNamedOf X G o z →
      ∃ (r : Record) (t : PlusClosedText X Cp r), o = some ⟨r, t⟩ ∧
        ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
          plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
          plusLab (runWs X Cp r) t.hE zT = some ℓT ∧ G r t zT ∧ ∀ k, plusTextValOf X Gv o k ℓ = Gv r t k ℓT := by
    rintro (_ | ⟨r, t⟩) z ℓ hz hn hG
    · simp [plusTextNames] at hn
    · exact ⟨r, t, rfl, z, ℓ, hz, hn, hG, fun _ => rfl⟩
  exact key _ z ℓ hz hn hG

set_option maxHeartbeats 16000000 in
/-- **The slots of a wrap by one letter at the tuples of the disc of the root** naming the labels of a tuple of the
domain read through the keys with their codes in the route domain, at the key `k` of the wrap of `da` by `xl`, with the
station `ω'` of the wrapped disc: the facts `hW` of `plusRootDisc'_wrap1_iff` with `c₂ := ω'.2`. -/
def PlusWrap1SlotsAt (x : Input D) (k : PlusDiscKey X) (xl : Letter) (da : 𝐃𝐱) (ω' : 𝐎) :
    (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop :=
  plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
    plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
    plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
    PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
    ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : (rd x r tT).tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusWrap1E X (routeTyping X) (concExtra X) xl ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusWrap1E X (routeTyping X) (concExtra X) xl ed) lab 1 (rd x r tT).tD.E
          (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD)) k.2.1 W o
          (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusWrap1SlotsOn X (plusHidOn X) frZ r (rd x r tT).tD k xl zD ω'.2 ed lab ∧
        frontOfNums vd (frZ r (rd x r tT).tD
          (da, k.2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] k.2.2.1, ω'.2) zD) =
          frontOfNums vd (fun m => frZ r (rd x r tT).tD k zD (m + 1))) (plusFoldText X H.concrete x)

set_option maxHeartbeats 16000000 in
/-- **The slots of a wrap by a band at the tuples of the disc of the root** naming the labels of a tuple of the domain
read through the keys with their codes in the route domain, at the key `k` of the wrap of `da` by `Xs`, with the
station `ω'` of the wrapped disc: the facts `hW` of `plusRootDisc'_band_iff` with `ς' := ω'.1` and `c' := ω'.2`. -/
def PlusWrapBandSlotsAt (x : Input D) (k : PlusDiscKey X) (Xs : List Letter) (da : 𝐃𝐱) (ω' : 𝐎) :
    (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop :=
  plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
    plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
    plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
    PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
    ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : (rd x r tT).tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 (rd x r tT).tD.E
          (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD)) k.2.1 W o
          (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X)
          ((𝐔).toMirrors (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) ed))
          Xs k.2.2.1 (frZ r (rd x r tT).tD k zD)
          (fun m => frZ r (rd x r tT).tD k zD (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
          (plusBandLab Xs (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) ed)
            ((𝐔).labelsToMirrors _ (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed
              (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) (lab zD)))) ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r (rd x r tT).tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 = ω'.1 ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r (rd x r tT).tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2 =
          ω'.2 ∧
        frontOfNums vd (frZ r (rd x r tT).tD (da, k.2.1 ++ wrapSteps, ω'.1, ω'.2) zD) =
          frontOfNums vd (fun m => frZ r (rd x r tT).tD k zD (m + Xs.length))) (plusFoldText X H.concrete x)

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at an entry of a wrap** (the hypothesis `hw` of `plusWrapGivenPremises_of_keys`): at every tuple of the
domain the value of the entry `t` does not vanish exactly when the value of the entry of the wrapped disc at the
position `pos` followed by `wrapSteps` and the station `cl z` does not. -/
def PlusWrapHwAt (x : Input D) (t : ℕ) (pos : List Step) (cl : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐎) :
    Prop :=
  ∀ z, plusFoldDom X H.concrete words x z → (𝐕 x t z ≠ 0 ↔
    𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (pos ++ wrapSteps) (cl z)) z ≠ 0)

set_option maxHeartbeats 4000000 in
/-- The links of the domain of an input to the tuples of the disc of the root with their codes in the route domain
naming the labels read through the keys (the form of `plusRootRunOf_dom_run`). -/
abbrev PlusWrapDomLink : Prop :=
  ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
    (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
    plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
    plusLab (runWs X Cp r) t.hE zT = some ℓ →
      ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
        PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD

set_option maxHeartbeats 4000000 in
/-- The value of an entry at a tuple naming labels is the value of its key at the data of the root. -/
theorem plusWrap_gateVal_entry {x : Input D} {t' : ℕ} (ht' : t' < (𝐋' x).length)
    {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} {ℓ : PlusTextLabels X (plusFoldText X H.concrete x)}
    (hz : plusFoldNames X H.concrete x z = some ℓ) :
    𝐕 x t' z = plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x)
      ((𝐋' x)[t']) ℓ := by
  unfold plusGateVal
  rw [hz]
  have hg := plusGateKeys_lt X (K := 0) (r' := 0) (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X)
    (plusRunStations' X H.concrete (plusSeamCands X)) x ht'
  rw [List.getD_eq_getElem _ _ (by rw [length_plusGateKeys]; exact Nat.lt_succ_of_lt ht'), hg]
  rfl


set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at an entry of a wrap by one letter** (the hypothesis `hw` of `plusWrapGivenPremises_of_keys`, Lemma
14.51, Rule 2 of the fold of Lemma 14.36): at an entry `t` of the list of the disc of the root with seams whose disc is
`.wrap [] [xl] (.ident [xl]) da`, with the station `cl z` of the wrapped disc at the position followed by `wrapSteps`
at the lift moved back by the dual letter, and at the tuples of the disc of the root naming the labels of a tuple of the
domain with their codes in the route domain the slots of `PlusWrap1SlotsAt` at `cl z`, the value of the entry does not
vanish exactly when the value of the entry of the wrapped disc at `cl z` does not. -/
theorem plusWrap1_hw_fold (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length)
    {xl : Letter} {da : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap [] [xl] (.ident [xl]) da)
    (cl : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐎)
    (hcl : ∀ z, plusFoldDom X H.concrete words x z →
      cl z ∈ plusRunStations' X H.concrete (plusSeamCands X) x da (((𝐋' x)[t]).2.1 ++ wrapSteps))
    (hcl1 : ∀ z, plusFoldDom X H.concrete words x z →
      (cl z).1 = leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] ((𝐋' x)[t]).2.2.1)
    (hW : ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrap1SlotsAt X H frZ s₁ x ((𝐋' x)[t]) xl da (cl z) z) :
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
  unfold PlusWrap1SlotsAt at hWz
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
  have hcz : cl z = (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] ((𝐋' x)[t]).2.2.1, (cl z).2) :=
    Prod.ext (hcl1 z hz) rfl
  rw [hcz]
  show plusRootValOn X frZ dfl r (rd x r tT).tD ((𝐋' x)[t]) ((rd x r tT).relabel ℓT) (words := words) ≠ 0 ↔
    plusRootValOn X frZ dfl r (rd x r tT).tD
      (da, ((𝐋' x)[t]).2.1 ++ wrapSteps, leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter xl)] ((𝐋' x)[t]).2.2.1, (cl z).2)
      ((rd x r tT).relabel ℓT) (words := words) ≠ 0
  exact plusRootRead_wrap1_iff X H words frZ dfl s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk
    hzD hdD (cl z).2 hGz

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at an entry of a wrap by a band** (the hypothesis `hw` of `plusWrapGivenPremises_of_keys`, Lemma 14.51
along a band, Rule 2 of the fold of Lemma 14.36): at an entry `t` of the list of the disc of the root with seams whose
disc is `.wrap [] Xs (.ident Xs) da` with `Xs ≠ []`, with the station `cl z` of the wrapped disc at the position
followed by `wrapSteps`, and at the tuples of the disc of the root naming the labels of a tuple of the domain with their
codes in the route domain the slots of `PlusWrapBandSlotsAt` at `cl z`, the value of the entry does not vanish exactly
when the value of the entry of the wrapped disc at `cl z` does not. -/
theorem plusWrapBand_hw_fold (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {Xs : List Letter} {da : 𝐃𝐱} (hne : Xs ≠ [])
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
  exact plusRootRead_band_iff X H words frZ dfl s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hne hk
    hzD hdD (cl z).1 (cl z).2 hGz

/-- **(14.wrap) at every entry of a wrap** (the hypothesis `hw` of `plusWrapGivenPremises_of_keys`): at an entry `t`
whose disc is `.wrap p Y chi d`, from the slots of the band at the wraps `.wrap [] Y (.ident Y) d` with `Y ≠ []`
(`plusWrapBand_hw_fold`) and from (14.wrap) itself at the other wraps (the wraps with crossings). -/
theorem plusWrap_hw_fold (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap p Y chi d)
    (cl : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐎)
    (hband : p = [] → chi = .ident Y → Y ≠ [] →
      (∀ z, plusFoldDom X H.concrete words x z →
        cl z ∈ plusRunStations' X H.concrete (plusSeamCands X) x d (((𝐋' x)[t]).2.1 ++ wrapSteps)) ∧
      ∀ z, plusFoldDom X H.concrete words x z → PlusWrapBandSlotsAt X H frZ s₁ x ((𝐋' x)[t]) Y d (cl z) z)
    (hcross : ¬ (p = [] ∧ chi = .ident Y ∧ Y ≠ []) → PlusWrapHwAt X H words frZ dfl s₁ x t ((𝐋' x)[t]).2.1 cl) :
    PlusWrapHwAt X H words frZ dfl s₁ x t ((𝐋' x)[t]).2.1 cl := by
  by_cases hc : p = [] ∧ chi = .ident Y ∧ Y ≠ []
  · obtain ⟨hp, hchi, hY⟩ := hc
    obtain ⟨hcl, hW⟩ := hband hp hchi hY
    subst hp hchi
    exact plusWrapBand_hw_fold X H words frZ dfl s₁ hdomR ht hY hk cl hcl hW
  · exact hcross hc

end SymPlGH.Paper.Section14Record
