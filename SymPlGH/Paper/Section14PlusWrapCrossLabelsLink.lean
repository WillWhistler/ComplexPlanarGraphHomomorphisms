module

public import SymPlGH.Paper.Section14PlusWrapCrossFamilyFac
public import SymPlGH.Paper.Section14PlusWrapFamilyCrossHst

/-!
# Lemma 14.36 at the table of `D⁺`: the data of the letters of a crossing wrap read off the table

At an entry of a crossing wrap `.wrap p Yw χ d`, the table of the branch of the crossing wraps selects the letters of the
string with the numbers of their right letters read at the front variables `fv` of the key, and the inside of the fold is
the lift `wordPerm σ V` of the front `V` of `d`. Where the numbers of the right letters at the data of the root are those
of the closed text (`PlusWrapCrossRightTrans`), the data of the letters read off the numbers of the right letters at the
data of the root and the front of the wrapped disc are those read off the table (`plusCrossLabels_of_table`), so the
facts of the gate at the data of the root give the premise of the factorisation at the entries of the fold
(`plusWrapCrossFacSlotsAt_of`).

* `plusCrossLabels_of_table`: **the data of the letters at the data of the root are those of the table**;
* `plusTextNamedOf_mono`: a condition on the named tuple weakened;
* `plusWrapCrossFacSlotsAt_of`: the premise `PlusWrapCrossFacSlotsAt` from the facts of the gate.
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


/-! ## The data of the letters read off the table -/

set_option maxHeartbeats 16000000 in
/-- **The data of the letters of a crossing wrap at the data of the root are those of the table** (Lemma 14.36): at an
entry of a crossing wrap `.wrap p Yw χ d` with a key `(Yn, o)`, front variables `fv` carrying at the right letters the
turns of the letters of the occurrence, a tuple `zT` of `Inv` naming `ℓT` and a tuple `zD` of the data of the root naming
`relabel ℓT`, where the numbers of the right letters at the data of the root are those of the closed text, the data of
the letters read off the numbers of the right letters at `zD` and the front `vd` of `d` are those of the selected word
of the string at the numbers `plusFrontVarNums` of the right letters, at the inside `κ = wordPerm σ vd`. -/
theorem plusCrossLabels_of_table (htr : PlusWrapCrossRightTrans X H words s₁) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length) {p Yw : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap p Yw chi d) (hs : PlusCrossChiShape (concreteCat X) r.program p chi Yw)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩) (zT : plusTextTupleOf tT.hE)
    (hzT : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT)
    {fv : List ℕ} (hcar : PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv)
    (ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)) (hl : plusLab (runWs X Cp r) tT.hE zT = some ℓT)
    (zD : (rd x r tT).tD.Tuple) (hzD : plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT))
    (vd : List (Fin (𝐔).letters)) (hvd : vd = (d.front (plusKinds (concreteCat X) r.program)).map (𝐥𝐨))
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (hκ : κ = wordPerm (𝐓𝐋𝐔).σ vd) :
    plusCrossLabels X vd Yw (crossTR X (plusSeamFrZ X (Cp := Cp)) r (rd x r tT).tD ((𝐋' x)[t]) Yw vd zD) =
      WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X)
        (plusWrapSel X Yw (frontOfNums (Yw.map fun y => 𝐥𝐨 (dualLetter y))
          (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
            (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))) κ := by
  have he := htr h ht hk hs hkey hT zT hzT hcar ℓT hl zD hzD
  have hlen : vd.length = (d.front (plusKinds (concreteCat X) r.program)).length := by
    rw [hvd, List.length_map]
  unfold plusCrossLabels crossTR
  rw [hlen, he, hκ]

theorem plusTextNamedOf_mono {G G' : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop}
    {o : Option (Σ r : Record, PlusClosedText X Cp r)} {z : Fin (plusTextArity X o) → Fin 𝐝}
    (hG : ∀ r tT zT, o = some ⟨r, tT⟩ → G' r tT zT → G r tT zT) (h : plusTextNamedOf X G' o z) :
    plusTextNamedOf X G o z := by
  rcases o with _ | ⟨r, tT⟩
  · exact h.elim
  · exact hG r tT z rfl h

set_option maxHeartbeats 16000000 in
/-- **The premise of the factorisation at an entry of a crossing wrap from the facts of the gate** (Lemma 14.36): when
at the closed text of the fold the front variables `fv` of the key carry the turns of the letters of the occurrence at
the right letters, the inside `κ` is the lift of the front of `d`, the front of the expansion of `d` is the front of
`d`, and at every tuple of `Inv` naming `ℓT` and every tuple `zD` of the data of the root naming `relabel ℓT` with its
codes in the route domain the facts of the gate hold (`CrossFacInSlotsOn` at the front numbers of the root with seams)
and the data `l` are those of the selected word of the string at the numbers `plusFrontVarNums` of the right letters at
the inside `κ`, the premise `PlusWrapCrossFacSlotsAt` holds, the numbers of the right letters being transported
(`PlusWrapCrossRightTrans`). -/
theorem plusWrapCrossFacSlotsAt_of (htr : PlusWrapCrossRightTrans X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {p : List Letter} {x₀ : Letter} {Xs : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {fv : List ℕ} (κ : Equiv.Perm (ClassVariant D DL DR C))
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP) (l : List (PlusWrapRawR X)) (ω : 𝐎)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hG : plusTextNamedOf X (fun r tT zT =>
      PlusCrossChiShape (concreteCat X) r.program p chi (x₀ :: Xs) ∧
      PlusWrapRightCarriers X (Cp := Cp) r (x₀ :: Xs) d Yn o fv ∧
      κ = wordPerm (𝐓𝐋𝐔).σ ((d.front (plusKinds (concreteCat X) r.program)).map (𝐥𝐨)) ∧
      (∀ vd : List (Fin (𝐔).letters),
        (∃ up ed pd, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
            (flatten (concreteCat X) r.program (d.term (𝐊 r))) = some (⟨up, vd, ed⟩, pd)) →
        vd = (d.front (plusKinds (concreteCat X) r.program)).map (𝐥𝐨)) ∧
      (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
        ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃), plusLab (runWs X Cp r) tT.hE zT = some ℓT →
        ∀ zD : (rd x r tT).tD.Tuple, plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        CrossFacInSlotsOn X (plusHidOn X) (plusSeamFrZ X (Cp := Cp)) r (rd x r tT).tD ((𝐋' x)[t]) p chi d x₀ Xs zD
          tops g ω.1 ω.2 ∧
        l = WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X)
          (plusWrapSel X (x₀ :: Xs) (frontOfNums ((x₀ :: Xs).map fun y => 𝐥𝐨 (dualLetter y))
            (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
              ((x₀ :: Xs).length + (d.front (plusKinds (concreteCat X) r.program)).length +
                ((x₀ :: Xs).length - 1 - m))))) κ))
      (plusFoldText X H.concrete x) z) :
    PlusWrapCrossFacSlotsAt X H words (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) p chi d x₀ Xs tops g l ω z := by
  unfold PlusWrapCrossFacSlotsAt
  refine plusTextNamedOf_mono X (fun r tT zT hT hG' => ?_) hG
  obtain ⟨hs, hcar, hκ, hvd, hI⟩ := hG'
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hT
  intro hinv ℓT hlab zD hzD hdom
  obtain ⟨hC, hL⟩ := hI hinv ℓT hlab zD hzD hdom
  refine ⟨hC, fun vd hv => ?_⟩
  rw [plusCrossLabels_of_table X H words s₁ htr h ht hk hs hkey hT zT hinv hcar ℓT hlab zD hzD vd (hvd vd hv) κ
    (by rw [hκ, hvd vd hv]), hL]

end SymPlGH.Paper.Section14Record
