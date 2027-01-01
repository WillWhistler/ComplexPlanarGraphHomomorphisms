module

public import SymPlGH.Paper.Section14PlusWrapFamilyHw
public import SymPlGH.Paper.Section14PlusBandSlotsInputRouteDom
public import SymPlGH.Paper.Section14PlusWrapBandInnerFrontOn

/-!
# Lemma 14.36 at the table of `D⁺`: the slots of the wraps by a band at the disc of the root

At the closed disc of an outcome of the run, at a key of the list of the fold whose disc is a wrap by a band of old
letters, the slots at the two ends of every letter hold at every disc standing at the position of the key, at tuples
with their codes in the route domain (`plusBandSlots_at_input_rd`, from `plusBandSlots_of_disc_rd` and the facts of the
disc of the root). So the facts `PlusWrapBandSlotsAt` of an entry of a wrap by a band at a station `ω'` of the wrapped
disc reduce to the right lift and the station of the wrapped disc and the front of its key
(`plusWrapBandSlotsAt_of_rest`); the fact `hW` of `plusWrap_hw_fold` at the wraps by a band.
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
/-- **The slots at the two ends of every letter of a band at the closed disc of an outcome** (Lemma 14.51 at each
letter, in the proof of Lemma 14.36), at tuples with their codes in the route domain: at a key of the list of the fold
of the disc of the root with a front of old letters whose disc is `.wrap [] Xs (.ident Xs) da` by a band of old
letters, with the front numbers `frZ` of the key at its front variables, at every disc standing at the position of the
key, at any `Q`. -/
theorem plusBandSlots_at_input_rd {inp : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run inp).outcome = some (r, root))
    (t : PlusDiscText X Cp r) (ht : t.IsRoot' (plusSeamCands X) root)
    {leaf : 𝔻 → Bool} {k : PlusDiscKey X}
    (hmem : k ∈ plusDiscList t.Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (t.Δ.term (𝐊𝐤 r)))))
    (hfold : ∀ a ∈ k.1.front (𝐊𝐤 r), a.1 ∈ (concreteCat X).oldNames)
    {da : 𝔻} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (hfr : ∀ z, frZ r t.toOn k z =
      plusFrontVarNumsOn X r t.toOn (plusHidOn X r t.toOn) (plusKeyFrontVars X r t.toOn.E leaf t.Δ k.2.1) z)
    {z : t.toOn.Tuple} (hinv : PlusRouteDomAt (runWs X Cp r) t.toOn.hE z) (Q : ℕ → Bool) :
    ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.toOn.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊𝐤 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.toOn.E
          (plusRootLab (runWs X Cp r) t.toOn.hE (plusHidOn X r t.toOn)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X) ((𝐔).toMirrors (dropReads Q ed)) Xs k.2.2.1 (frZ r t.toOn k z)
        (fun m => frZ r t.toOn k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
        (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _
          (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed Q (lab z)))) := by
  obtain ⟨dimE, hP, hv, hfront, hd, hpair, hone, hlink⟩ := plusDiscText_root_facts X H h t ht
  exact plusBandSlots_of_disc_rd X (t := t.toOn) rfl hP hv hfront hd hpair rfl hmem hfold hone hlink hk
    (fun a ha => plus_old_letter_mem X (hold a ha)) hold frZ hfr hinv Q

set_option maxHeartbeats 16000000 in
/-- The slots of a band at the data of the root read at a disc text of the outcome. -/
theorem plusBandSlots_at_rd {x : Input D} {r : Record} {root : ℕ}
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
    {da : 𝔻} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (hfr : ∀ z, frZ r tD.toOn k z =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k.2.1) z)
    {zD : ρ.tD.Tuple} (hdom : PlusRouteDomAt (runWs X Cp r) ρ.tD.hE zD) :
    ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : ρ.tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊𝐤 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 ρ.tD.E
          (plusRootLab (runWs X Cp r) ρ.tD.hE (plusHidOn X r ρ.tD)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X)
          ((𝐔).toMirrors (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := ρ.c) Xs o) ed))
          Xs k.2.2.1 (frZ r ρ.tD k zD) (fun m => frZ r ρ.tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))
          k.2.2.2
          (plusBandLab Xs (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := ρ.c) Xs o) ed)
            ((𝐔).labelsToMirrors _ (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed
              (plusBandQ X r (ws := runWs X Cp r) (c := ρ.c) Xs o) (lab zD)))) := by
  subst hρ
  intro vd ed pd lab W o he hD
  exact plusBandSlots_at_input_rd X H frZ h tD hroot hkl hfold hk hold hfr hdom _ vd ed pd lab W o he hD

/-- A fact on the tuples of the closed text of an input follows from another where the input has that closed text. -/
theorem plusTextNamedOf_mono_of (P Q : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)),
      (∀ r t, o = some ⟨r, t⟩ → ∀ zT, P r t zT → Q r t zT) →
      ∀ z, plusTextNamedOf X P o z → plusTextNamedOf X Q o z
  | none, _, _, h => h
  | some ⟨r, t⟩, hPQ, z, h => hPQ r t rfl z h

set_option maxHeartbeats 16000000 in
/-- **The facts `PlusWrapBandSlotsAt` of an entry of a wrap by a band from the lift, the station and the front of the
wrapped disc**: at an entry `t` of the list of the disc of the root with seams whose disc is a wrap by a band of old
letters with a front of old letters, with the front numbers `frZ` at the front variables of the keys, the slots of the
band hold at the tuples of the disc of the root, so `PlusWrapBandSlotsAt` at the station `ω'` holds where at these
tuples the right lift and the station of the wrapped disc are `ω'` and the front of its key is the middle of the front
of the key of the wrap (`hrest`). -/
theorem plusWrapBandSlotsAt_of_rest {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter} {da : 𝔻}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (hfold : ∀ r, ∀ a ∈ ((𝐋' x)[t]).1.front (𝐊𝐤 r), a.1 ∈ (concreteCat X).oldNames)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (hfr : ∀ r (tD : PlusDiscText X Cp r) z, frZ r tD.toOn ((𝐋' x)[t]) z =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn)
        (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ ((𝐋' x)[t]).2.1) z)
    (ω' : 𝐎) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hrest : plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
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
          (fun m => frZ r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 = ω'.1 ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2 = ω'.2 ∧
        frontOfNums vd (frZ r (rd x r tT).tD (da, ((𝐋' x)[t]).2.1 ++ wrapSteps, ω'.1, ω'.2) zD) =
          frontOfNums vd (fun m => frZ r (rd x r tT).tD ((𝐋' x)[t]) zD (m + Xs.length)))
      (plusFoldText X H.concrete x) z) :
    PlusWrapBandSlotsAt X H frZ s₁ x ((𝐋' x)[t]) Xs da ω' z := by
  unfold PlusWrapBandSlotsAt
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r tT hx₀ zT hrest => ?_) z hrest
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
  refine ⟨plusBandSlots_at_rd X H frZ s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) (hfold r) hk hold
    (hfr r tD) hdD vd ed pd lab W o he hD, hrest ℓT hlab zD hzD hdD vd ed pd lab W o he hD⟩

set_option maxHeartbeats 16000000 in
/-- **The front of the key of the wrapped disc of a band at the data of the root** is the middle of the front of the
key of the wrap (`plusBand_inner_front_on`), when the front numbers are those at the front variables of the keys. -/
theorem plusBandFront_at_rd {x : Input D} {r : Record} {root : ℕ}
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
    {da : 𝔻} {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hfrA : ∀ (k' : PlusDiscKey X) z, frZ r tD.toOn k' z =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z)
    (ω' : 𝐎) (zD : ρ.tD.Tuple) (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
      (flatten (concreteCat X) r.program (da.term (𝐊𝐤 r))) = some (⟨[], vd, ed⟩, pd)) :
    frontOfNums vd (frZ r ρ.tD (da, k.2.1 ++ wrapSteps, ω'.1, ω'.2) zD) =
      frontOfNums vd (fun m => frZ r ρ.tD k zD (m + Xs.length)) := by
  subst hρ
  obtain ⟨dimE, hP, hv, -, hd, -, -, -⟩ := plusDiscText_root_facts X H h tD hroot
  obtain ⟨δ, p, ω⟩ := k
  dsimp only at hk hkl ⊢
  subst hk
  have hm := (mem_plusDiscList.mp hkl).1
  have hl := plusBand_inner_length_on X r rfl hP hv hd hm he
  have e1 := hfrA (da, p ++ wrapSteps, ω'.1, ω'.2) zD
  have e2 : (fun m => frZ r tD.toOn (Disc.wrap [] Xs (.ident Xs) da, p, ω) zD (m + Xs.length)) =
      fun m => plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn)
        (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ p) zD (m + Xs.length) :=
    funext fun m => congrFun (hfrA _ zD) (m + Xs.length)
  exact (congrArg (frontOfNums vd) e1).trans
    ((plusBand_inner_front_on X r tD.toOn (plusHidOn X r tD.toOn) hm vd (le_of_eq hl) zD).trans
      (congrArg (frontOfNums vd) e2.symm))

set_option maxHeartbeats 16000000 in
/-- **The facts `PlusWrapBandSlotsAt` of an entry of a wrap by a band from the lift and the station of the wrapped
disc** (the fact `hW` of `plusWrap_hw_fold` at a wrap by a band): as `plusWrapBandSlotsAt_of_rest`, the front of the
key of the wrapped disc being read off the front variables (`plusBandFront_at_rd`), where at the tuples of the disc of
the root naming the labels the right lift and the station of the wrapped disc (`bandInLift`, `bandInStation` at the
numbers of the right letters of the band) are `ω'`. -/
theorem plusWrapBandSlotsAt_of_lift {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter} {da : 𝔻}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (hfold : ∀ r, ∀ a ∈ ((𝐋' x)[t]).1.front (𝐊𝐤 r), a.1 ∈ (concreteCat X).oldNames)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (hfrA : ∀ r (tD : PlusDiscText X Cp r) (k' : PlusDiscKey X) z, frZ r tD.toOn k' z =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z)
    (ω' : 𝐎) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hlift : plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
      plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
      plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD → ∀ (vd : List (Fin (𝐔).letters)),
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 = ω'.1 ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m))))
            ((𝐋' x)[t]).2.2.1 ((𝐋' x)[t]).2.2.2 = ω'.2)
      (plusFoldText X H.concrete x) z) :
    PlusWrapBandSlotsAt X H frZ s₁ x ((𝐋' x)[t]) Xs da ω' z := by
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
  obtain ⟨h1, h2⟩ := hl ℓT hlab zD hzD hdD vd
  exact ⟨plusBandSlots_at_rd X H frZ s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) (hfold r) hk hold
    (hfrA r tD _) hdD vd ed pd lab W o he hD, h1, h2,
    plusBandFront_at_rd X H frZ s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk (hfrA r tD) ω' zD
      vd ed pd he⟩

end SymPlGH.Paper.Section14Record
