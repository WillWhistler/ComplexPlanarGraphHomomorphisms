module

public import SymPlGH.Paper.Section14PlusWrapFamilyKeys
public import SymPlGH.Paper.Section14PlusWrapFamilyHw
public import SymPlGH.Paper.Section14PlusWrapVisibleLabels
public import SymPlGH.Paper.Section14PlusColourKeyDiscFrontVarsOn

/-!
# Lemma 14.36 at the table of `D⁺`: the entries of one disc vanish on all of a visible class or on none

The values of the entries of the list of the disc of the root with seams at one disc and one position, at the stations
of one lift, vanish on all of a visible class of stations or on none of it, at every tuple of the domain
(`plusWrap_vis_fold`; Section 14.10, 'Visible classes', the proof of Lemma 14.36, Rule 2), from the same fact for the
values of the discs of the keys at every label of the closed text of the data of the root
(`plusKeyDiscSum_val_ne_zero_congr_labels`). So (14.wrap) at the station of the wrapped disc reached from the station
of a wrap moves to the representative of its visible class (`plusWrap_hw_rep`).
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


variable (convP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D))
    (foldDiscEntryBits Sh.count))
  (s₀z : Fin Sh.count) (Q : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

/-- The conversion of the entry at `t` of the list of the discs of the root with seams. -/
local notation "𝐄𝐧" x:max t:max ht:max => convP.run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x)

/-- The encoding of the input of a conversion. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

variable (convA convB convC : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count) 𝐈𝐁 (foldDiscEntryBits Sh.count))

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    𝐎)) × Input D)

variable {N Dn : ℕ} (arrP : Program (Input D × ℕ) (ArrBItems (plusDataAt X (routeTyping X) (concExtra X)).R.letters N Dn)
    (prodBitEncoding (InputBits D) NB) (arrItemsBits (plusDataAt X (routeTyping X) (concExtra X)).R.letters N Dn))
  {nb : ℕ} (bankP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (Fin r' → Fin nb) 𝐈𝐁 (finTypeBits (Fin r' → Fin nb)))
  {Ex : Type} [Fintype Ex] [DecidableEq Ex]
  (exP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) Ex 𝐈𝐁
    (finTypeBits Ex))
  (topP : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
  (brep : Fin nb → (plusML X (routeTyping X) (concExtra X)).LMat)
  (itemsF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → List (C1RItem (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
      (plusTDatum X (routeTyping X) (concExtra X)).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X (routeTyping X) (concExtra X)).blocks))
  (tailF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → C1RTail (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
      (plusTDatum X (routeTyping X) (concExtra X)).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (baseP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) ℕ 𝐈𝐁 NB)
  (lP : Program (ℕ × ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)) ℕ
    (prodBitEncoding NB 𝐈𝐁) NB)
  (shA : PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex) → Fin Sh.count)



/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The visible classes of `D⁺`. -/
local notation "𝐯𝐜" => plusVisibleClasses X (routeTyping X) (concExtra X)

/-- A value of the closed text of an input does not vanish at two keys alike when it does not at every closed text. -/
theorem plusTextValOf_ne_zero_congr {κ Vf : Type} [Zero Vf]
    (Gv : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Vf)
    (k₁ k₂ : κ) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (ℓ : PlusTextLabels X o),
      (∀ r t ℓ', o = some ⟨r, t⟩ → (Gv r t k₁ ℓ' ≠ 0 ↔ Gv r t k₂ ℓ' ≠ 0)) →
      (plusTextValOf X Gv o k₁ ℓ ≠ 0 ↔ plusTextValOf X Gv o k₂ ℓ ≠ 0)
  | none, _, _ => Iff.rfl
  | some ⟨r, t⟩, ℓ, h => h r t ℓ rfl

set_option maxHeartbeats 4000000 in
/-- **The representative of the visible class of a station is a station at the same position** (Lemma 14.36): it
stands at the same lift (the pairs of a visible class are at one lift) and is reached (reached is constant on the
visible classes). -/
theorem plusWrap_rep_mem {x : Input D} {δ : 𝐃𝐱} {p : List Step} {ω : 𝐎}
    (h : ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x δ p) :
    plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X ω) ∈
      plusRunStations' X H.concrete (plusSeamCands X) x δ p := by
  unfold plusRunStations' plusStations at h ⊢
  rw [mem_reachedAt] at h ⊢
  have hcls : (𝐯𝐜).classOf ω.1 ω.2 = (𝐯𝐜).classOf
      (plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X ω)).1
      (plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X ω)).2 := by
    rw [plusClassOf_rep X (routeTyping X) (concExtra X)]
    exact (Option.some_get _).symm
  have hl := ((plusClassOf_eq_iff X (routeTyping X) (concExtra X) _ _ _ _).mp hcls).2.1
  exact ⟨hl ▸ h.1, LoopCaps.visibleClasses_reached_const _ _ _ _ _ _ _ _ _ _ _ hcls rfl h.2⟩

/-! ## The discs of the keys of the disc of the root with seams -/

/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The disc of the node `root` of a record with the seams. -/
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i

set_option maxHeartbeats 16000000 in
/-- **The values of the keys of one disc and one position of the disc of the root with seams vanish on all of a
visible class of stations or on none of it**, at every label of a closed text of its flattened term (Section 14.10,
'Visible classes'; the proof of Lemma 14.36, Rule 2): the key has data at its position (`plusRootDisc'_keyData`) and
its front letters are old, hence lines. -/
theorem plusRootDisc'_vis
    (hfr : ∀ (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
      (t : ClosedTextOn X ws c) (δ : 𝐃𝐱) (p : List Step) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      (c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks),
      frZ r₀ t (δ, p, (ρ, c₁)) = frZ r₀ t (δ, p, (ρ, c₂)))
    {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ' : 𝐃𝐱} (hΔ' : 𝐝𝐀 r root = some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) {δ : 𝐃𝐱} {p : List Step}
    {ρ : Equiv.Perm (ClassVariant D DL DR C)} {c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks}
    (hkl : (δ, p, (ρ, c₁)) ∈ plusDiscList Δ' (𝐋𝐟)
      (plusStations (𝐓𝐋𝐔) (plusML X (routeTyping X) (concExtra X)) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    (hcl : (𝐯𝐜).classOf ρ c₁ = (𝐯𝐜).classOf ρ c₂) (ℓ : PlusTextLabOn t) :
    (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t (δ, p, (ρ, c₁)) (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t (δ, p, (ρ, c₂)) (words := words)).val ℓ
        ≠ 0 := by
  obtain ⟨hpc, hv, hfront, hdΔ, -, hsafe, -, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hex := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' (plusZeroTupleOn X r t)) dfl t hkl
  have hfk : ∀ a ∈ δ.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  have hfam := mem_family_of_mem_plusDiscList hkl
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (𝐊 r) Δ' hv _ hfam
  have hdδ := partsDen_at_sub hdΔ hsub
  have hlinesd : ∀ d : PlusDiscAtDataOn X r t, d.Valid (plusHidOn X r t) (δ, p, (ρ, c₁)) →
      ∀ tw : TSel (𝐫𝐝), tw.letters = d.v →
        ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ d.v ρ), (plusML X (routeTyping X) (concExtra X)).isLine y.1 := by
    intro d hd tw htw y hy
    obtain ⟨l', a, ha, hya⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [htw, (plusKey_port_front_on X rfl (plusHidOn X r t) hpc hdδ hvδ d hd).2] at ha
    rw [hya]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l' a
      (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) hfk a ha)
  have hK : ∀ tw : TSel (𝐫𝐝), tw.letters = (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t
      (δ, p, (ρ, c₁)) (words := words)).v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ
        (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t (δ, p, (ρ, c₁)) (words := words)).v
        (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t (δ, p, (ρ, c₁)) (words := words)).lift),
        (plusML X (routeTyping X) (concExtra X)).isLine y.1 := by
    rw [plusKeyDiscSumOn_eq X (plusHidOn X) frZ dfl (plusColourCoordsOn X) hex]
    exact hlinesd hex.choose hex.choose_spec
  exact plusKeyDiscSum_val_ne_zero_congr_labels X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t δ p ρ c₁
    (fun c => hfr r t δ p ρ c c₁) hex hK ℓ hcl


set_option maxHeartbeats 16000000 in
/-- **The values of the keys of one disc and one position vanish on all of a visible class or on none, at the data of
the root** read through the keys of the disc of the root with seams (the form of `plusRootRunOf_eq`):
`plusRootDisc'_vis` at the closed text of the data. -/
theorem plusRootRead_vis
    (hfr : ∀ (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
      (t : ClosedTextOn X ws c) (δ : 𝐃𝐱) (p : List Step) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      (c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks),
      frZ r₀ t (δ, p, (ρ, c₁)) = frZ r₀ t (δ, p, (ρ, c₂)))
    {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {tT : PlusClosedText X Cp r} (ρr : PlusRootRead X r tT)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (hρ : ρr = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1))
    {δ : 𝐃𝐱} {p : List Step} {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    {c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks}
    (hkl : (δ, p, (ρ, c₁)) ∈ plusDiscList tD.Δ (𝐋𝐟)
      (plusStations (𝐓𝐋𝐔) (plusML X (routeTyping X) (concExtra X)) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))))
    (hcl : (𝐯𝐜).classOf ρ c₁ = (𝐯𝐜).classOf ρ c₂) (ℓ : PlusTextLabOn ρr.tD) :
    plusRootValOn X frZ dfl r ρr.tD (δ, p, (ρ, c₁)) ℓ (words := words) ≠ 0 ↔
      plusRootValOn X frZ dfl r ρr.tD (δ, p, (ρ, c₂)) ℓ (words := words) ≠ 0 := by
  subst hρ
  exact plusRootDisc'_vis X H words frZ dfl hfr h hroot tD.toOn hkl hcl ℓ

set_option maxHeartbeats 16000000 in
/-- **The entries of one disc and one position vanish on all of a visible class of stations or on none of it**, at
every tuple (Section 14.10, 'Visible classes'; the proof of Lemma 14.36, Rule 2): at two entries of the list of the
disc of the root with seams with the same disc and position at two stations `(ρ, c₁)`, `(ρ, c₂)` of one lift and one
visible class, when the numbers of the fronts do not depend on the station. -/
theorem plusWrap_vis_root
    (hfr : ∀ (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
      (t : ClosedTextOn X ws c) (δ : 𝐃𝐱) (p : List Step) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      (c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks),
      frZ r₀ t (δ, p, (ρ, c₁)) = frZ r₀ t (δ, p, (ρ, c₂)))
    {x : Input D} {i₁ i₂ : ℕ} (h₁ : i₁ < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (h₂ : i₂ < (plusRunList' X H.concrete (plusSeamCands X) x).length) {δ : 𝐃𝐱} {p : List Step}
    {ρ : Equiv.Perm (ClassVariant D DL DR C)} {c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks}
    (hk₁ : (plusRunList' X H.concrete (plusSeamCands X) x)[i₁] = (δ, p, (ρ, c₁)))
    (hk₂ : (plusRunList' X H.concrete (plusSeamCands X) x)[i₂] = (δ, p, (ρ, c₂)))
    (hcl : (𝐯𝐜).classOf ρ c₁ = (𝐯𝐜).classOf ρ c₂) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    𝐕 x i₁ z ≠ 0 ↔ 𝐕 x i₂ z ≠ 0 := by
  rcases hn : plusFoldNames X H.concrete x z with _ | ℓ
  · have h0 : ∀ t', 𝐕 x t' z = 0 := fun t' => by
      unfold plusGateVal
      rw [hn]
    rw [h0, h0]
  have hm₁ : (δ, p, (ρ, c₁)) ∈ plusRunList' X H.concrete (plusSeamCands X) x := hk₁ ▸ List.getElem_mem h₁
  rw [plusWrap_gateVal_entry X H words frZ dfl s₁ h₁ hn, plusWrap_gateVal_entry X H words frZ dfl s₁ h₂ hn, hk₁, hk₂]
  refine plusTextValOf_ne_zero_congr X _ _ _ _ ℓ fun r tT ℓ' ho => ?_
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete ho
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hkl : (δ, p, (ρ, c₁)) ∈ plusDiscList tD.Δ (𝐋𝐟)
      (plusStations (𝐓𝐋𝐔) (plusML X (routeTyping X) (concExtra X)) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    have hm := hm₁
    unfold plusRunList' at hm
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hm
  show plusRootValOn X frZ dfl r (rd x r tT).tD (δ, p, (ρ, c₁)) ((rd x r tT).relabel ℓ') (words := words) ≠ 0 ↔
    plusRootValOn X frZ dfl r (rd x r tT).tD (δ, p, (ρ, c₂)) ((rd x r tT).relabel ℓ') (words := words) ≠ 0
  exact plusRootRead_vis X H words frZ dfl s₁ hfr h (rd x r tT) tD hroot hrd hkl hcl _

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the representative of the visible class of the station of the wrapped disc** (the premise `hw` of
`plusWrap_givenPremises_at`): at an entry `t` that is a wrap of `d`, when (14.wrap) holds at a station `cl₀ z` of `d`
at the position of the wrap followed by `wrapSteps` (`PlusWrapHwAt`, e.g. `plusWrap_hw_fold`), and the numbers of
the fronts do not depend on the station, it holds at the representative of the visible class of `cl₀ z`, a station of
`d` there too (`plusWrap_rep_mem`, `plusWrap_vis_root`). -/
theorem plusWrap_hw_rep
    (hfr : ∀ (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
      (t : ClosedTextOn X ws c) (δ : 𝐃𝐱) (p : List Step) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      (c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks),
      frZ r₀ t (δ, p, (ρ, c₁)) = frZ r₀ t (δ, p, (ρ, c₂)))
    {x : Input D} {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d)
    (cl₀ : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐎)
    (hcl₀ : ∀ z, plusFoldDom X H.concrete words x z → cl₀ z ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps))
    (hwa : PlusWrapHwAt X H words frZ dfl s₁ x t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 cl₀) :
    ∀ z, plusFoldDom X H.concrete words x z → (𝐕 x t z ≠ 0 ↔
      𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x
        (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps)
        (plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X (cl₀ z)))) z ≠ 0) := by
  intro z hz
  rw [hwa z hz]
  obtain ⟨hl₁, hi₁⟩ := plusWrap_inner_get' X H x ht hk (hcl₀ z hz)
  obtain ⟨hl₂, hi₂⟩ := plusWrap_inner_get' X H x ht hk (plusWrap_rep_mem X H (hcl₀ z hz))
  have hcls : (𝐯𝐜).classOf (cl₀ z).1 (cl₀ z).2 = (𝐯𝐜).classOf
      (plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X (cl₀ z))).1
      (plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X (cl₀ z))).2 := by
    rw [plusClassOf_rep X (routeTyping X) (concExtra X)]
    exact (Option.some_get _).symm
  have hlift := ((plusClassOf_eq_iff X (routeTyping X) (concExtra X) _ _ _ _).mp hcls).2.1
  have hR : plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X (cl₀ z)) =
      ((cl₀ z).1, (plusClassRep X (routeTyping X) (concExtra X) (plusWrapCls X (cl₀ z))).2) :=
    Prod.ext hlift.symm rfl
  exact plusWrap_vis_root X H words frZ dfl s₁ hfr hl₁ hl₂ hi₁ (hi₂.trans (congrArg (fun ω => (d,
    ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps, ω)) hR)) (hR ▸ hcls) z

end SymPlGH.Paper.Section14Record
