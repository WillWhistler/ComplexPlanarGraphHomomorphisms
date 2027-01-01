module

public import SymPlGH.Paper.Section14PlusWrapFamilyCodes

/-!
# Lemma 14.36 at the table of `D⁺`: the index programs of the wraps

The conversion of the entries of the wraps with rows (`plusWrapConvRP`) reads four programs on the entry: the rows at
the choices, and the indices of the members `{a_o = a}`, `R` of the wrapped disc at a class, and of the sets of the
classes in the pieces of Rule 2. Here they are programs on the entry and the input, in the form of the other
families:

* `plusWrapRowsP`: at the choice `v` the one entry of the wrapped disc at the station `wst v` coded in `v`, when it is
  earlier than the entry (no entry otherwise), so that every row names earlier entries (`plusWrapRowsP_lt`);
* `plusWrapRIdxP`: the member `plusWrapRIdx` of the wrapped disc at the station `rep 𝓗` of a class;
* `plusWrapAoIdxP`: the index of the label `code a` of the key of `a_o` of the entry, placed in the catalogue after
  the keys of the names and the slots;
* `plusWrapSIdxP`: the index of the set of a key of the second part, at the node of the key of the entry.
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



open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run)

/-! ## The entry read by the programs -/

/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D

/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)

/-- **The index of the entry.** -/
def plusWrapTP : Program 𝐈𝐧 ℕ 𝐈𝐁 NB := (projectFirst _ _).comp (projectFirst _ _)

theorem plusWrapTP_run (i : 𝐈𝐧) : (plusWrapTP X).run i = i.1.1 := rfl

/-- **The key of the occurrence of the string of the entry.** -/
def plusWrapKeyP : Program 𝐈𝐧 (Option WrapKey) 𝐈𝐁 (optionBitEncoding wrapKeyBits) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))))

theorem plusWrapKeyP_run (i : 𝐈𝐧) : (plusWrapKeyP X).run i = i.1.2.1.2.2.2.2 := rfl

/-- **The node of the key of the occurrence of the string of the entry** (`0` without a key). -/
def plusWrapNodeP : Program 𝐈𝐧 ℕ 𝐈𝐁 NB :=
  (projectFirst _ _).comp ((optionGetD wrapKeyBits (0, [], 0)).comp (plusWrapKeyP X))

theorem plusWrapNodeP_run (i : 𝐈𝐧) : (plusWrapNodeP X).run i = (i.1.2.1.2.2.2.2.getD (0, [], 0)).1 := by
  simp only [plusWrapNodeP, Program.comp_run, optionGetD_run, projectFirst_run, plusWrapKeyP_run]

/-- **The strict comparison of two numbers read off the input.** -/
def plusWrapLtP {J : Type} {eJ : BitEncoding J} (a b : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  lessThan.comp (a.fanout b)

@[simp] theorem plusWrapLtP_run {J : Type} {eJ : BitEncoding J} (a b : Program J ℕ eJ NB) (y : J) :
    (plusWrapLtP a b).run y = decide (a.run y < b.run y) := by
  simp only [plusWrapLtP, Program.comp_run, Program.fanout_run, lessThan_run]

/-- **The index of the entry of the wrapped disc** at the position of the entry followed by `wrapSteps`, at the
station printed by `op`. -/
def plusWrapInP {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐈𝐁)
    (op : Program J 𝐎 eJ (finTypeBits _)) : Program J ℕ eJ NB :=
  plusC3RowP X ep inP wrapSteps op

theorem plusWrapInP_run {J : Type} {eJ : BitEncoding J} (inP : Program J 𝐈𝐧 eJ 𝐈𝐁)
    (op : Program J 𝐎 eJ (finTypeBits _)) (y : J)
    (he : ep.run (inP.run y).2 = (plusRunList' X H.concrete (plusSeamCands X) (inP.run y).2).map
      (plusRunEntry' X H.concrete (plusSeamCands X) (inP.run y).2)) :
    (plusWrapInP X ep inP op).run y = plusRunIndex' X H.concrete (plusSeamCands X) (inP.run y).2
      ((inP.run y).1.2.1.2.2.1 ++ wrapSteps) (op.run y) := by
  unfold plusWrapInP plusC3RowP
  rw [plusRunIndex'_run X H.concrete (plusSeamCands X) _ _ _ y (inP.run y).2 (by simpa using he)]
  simp only [appP_run, Program.comp_run, constant_run]
  rfl

/-! ## The rows -/

/-- **The row at a station** `ω'`: the entry of the wrapped disc at `ω'` when it is earlier than the entry, no entry
otherwise. -/
def plusWrapRowOfP : Program (𝐎 × 𝐈𝐧) (List ℕ) (prodBitEncoding (finTypeBits 𝐎) 𝐈𝐁) (listBitEncoding NB) :=
  ifProgram (plusWrapLtP (plusWrapInP X ep (projectSecond _ _) (projectFirst _ _))
      ((plusWrapTP X).comp (projectSecond _ _)))
    (singleProgram (plusWrapInP X ep (projectSecond _ _) (projectFirst _ _))) (constant _ _ [])

theorem plusWrapRowOfP_run (ω' : 𝐎) (i : 𝐈𝐧) :
    (plusWrapRowOfP X ep).run (ω', i) =
      if (plusWrapInP X ep (projectSecond _ _) (projectFirst _ _)).run (ω', i) < i.1.1 then
        [(plusWrapInP X ep (projectSecond _ _) (projectFirst _ _)).run (ω', i)] else [] := by
  simp only [plusWrapRowOfP, ifProgram_run, plusWrapLtP_run, Program.comp_run, projectSecond_run, plusWrapTP_run,
    singleProgram_run, constant_run]
  generalize (plusWrapInP X ep (projectSecond _ _) (projectFirst _ _)).run (ω', i) = n
  by_cases h : n < i.1.1 <;> simp [h]

/-- **The rows of a wrap**: at the choice `v < r'` the row at the station `wst v` coded in `v`. -/
def plusWrapRowsP (wst : Fin r' → 𝐎) : Program 𝐈𝐧 (List (List ℕ)) 𝐈𝐁 (listBitEncoding (listBitEncoding NB)) :=
  mapWithProgram (constant 𝐈𝐁 (listBitEncoding (finTypeBits 𝐎)) (List.ofFn wst)) (plusWrapRowOfP X ep)

theorem plusWrapRowsP_getD (wst : Fin r' → 𝐎) (i : 𝐈𝐧) (v : ℕ) :
    ((plusWrapRowsP X ep wst).run i).getD v [] =
      if h : v < r' then (plusWrapRowOfP X ep).run (wst ⟨v, h⟩, i) else [] := by
  simp only [plusWrapRowsP, mapWithProgram_run, constant_run]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

/-- **Every row of a wrap names earlier entries** (the hypothesis `hrows` of `plusWrapR_hrowB`). -/
theorem plusWrapRowsP_lt (wst : Fin r' → 𝐎) (i : 𝐈𝐧) (v : ℕ) :
    ∀ p ∈ ((plusWrapRowsP X ep wst).run i).getD v [], p < i.1.1 := by
  intro p hp
  rw [plusWrapRowsP_getD] at hp
  split_ifs at hp with h
  · rw [plusWrapRowOfP_run] at hp
    split_ifs at hp with hlt
    · rw [List.mem_singleton] at hp
      rw [hp]
      exact hlt
    · simp at hp
  · simp at hp

/-- **The rows of the wraps name earlier entries** (the hypothesis `hrows` of `plusWrapR_hrowB`). -/
theorem plusWrapRowsP_hrows (wst : Fin r' → 𝐎) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
        isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
          ∀ (v : ℕ), ∀ p ∈ ((plusWrapRowsP X ep wst).run (𝐈 x t ht)).getD v [], p < t :=
  fun _ _ _ _ _ _ _ _ v => plusWrapRowsP_lt X ep wst _ v

/-- **The row of a wrap at a choice**: the entry of the wrapped disc at the position of the wrap followed by
`wrapSteps` and the station coded in the choice, when it is earlier than the wrap. -/
theorem plusWrapRowsP_at (wst : Fin r' → 𝐎) (x : Input D) (t : ℕ)
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (v : Fin r') :
    ((plusWrapRowsP X ep wst).run (𝐈 x t ht)).getD v [] =
      if plusRunIndex' X H.concrete (plusSeamCands X) x
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) (wst v) < t then
        [plusRunIndex' X H.concrete (plusSeamCands X) x
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) (wst v)] else [] := by
  have hin : (plusWrapInP X ep (projectSecond _ _) (projectFirst _ _)).run (wst v, 𝐈 x t ht) =
      plusRunIndex' X H.concrete (plusSeamCands X) x
        (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) (wst v) :=
    plusWrapInP_run X H ep (projectSecond _ _) (projectFirst _ _) _ he
  rw [plusWrapRowsP_getD, dite_eq_left_of_eq_true (eq_true v.isLt), plusWrapRowOfP_run, Fin.eta, hin]

/-! ## The member of the wrapped disc at a class -/

variable {Bij Cls : Type} [Fintype Bij] [Fintype Cls]

/-- **The member of the wrapped disc at the station `rep 𝓗` of a class**, as a program: `plusWrapRIdx` at the base
printed by `baseP`. -/
def plusWrapRIdxP (rep : Cls → 𝐎) (baseP : Program (Input D) ℕ (InputBits D) NB) :
    Program (𝐈𝐧 × Cls) ℕ (prodBitEncoding 𝐈𝐁 (finTypeBits Cls)) NB :=
  ifProgram (plusWrapLtP (plusWrapInP X ep (projectFirst _ _)
        ((ofFiniteDomain (finTypeBits Cls) (finTypeBits 𝐎) rep).comp (projectSecond _ _)))
      ((plusWrapTP X).comp (projectFirst _ _)))
    (natAddP (baseP.comp ((projectSecond _ _).comp (projectFirst _ _)))
      (natMulP (plusWrapInP X ep (projectFirst _ _)
        ((ofFiniteDomain (finTypeBits Cls) (finTypeBits 𝐎) rep).comp (projectSecond _ _))) (constant _ NB (r' + 1))))
    (constant _ NB 0)

theorem plusWrapRIdxP_run (rep : Cls → 𝐎) (baseP : Program (Input D) ℕ (InputBits D) NB) (t : ℕ)
    (e : DiscEntry (plusDataAt X (routeTyping X) (concExtra X))) (ω : 𝐎) (x : Input D) (c : Cls)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x)) :
    (plusWrapRIdxP X ep (r' := r') rep baseP).run (((t, (e, ω)), x), c) =
      plusWrapRIdx X H (r' := r') x (baseP.run x) t e.2.2.1 (rep c) := by
  have hin := plusWrapInP_run X H ep (projectFirst _ _)
    ((ofFiniteDomain (finTypeBits Cls) (finTypeBits 𝐎) rep).comp (projectSecond _ _)) (((t, (e, ω)), x), c) he
  simp only [projectFirst_run, Program.comp_run, projectSecond_run, ofFiniteDomain_run] at hin
  simp only [plusWrapRIdxP, ifProgram_run, plusWrapLtP_run, natAddP_run, natMulP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, plusWrapTP_run, constant_run, hin, plusWrapRIdx, plusDiscIdx,
    decide_eq_true_eq]

/-- **The member of the wrapped disc at the entry `t` of a wrap** is `plusWrapRIdx` at the position of the wrap. -/
theorem plusWrapRIdxP_at (rep : Cls → 𝐎) (baseP : Program (Input D) ℕ (InputBits D) NB) (x : Input D) (t : ℕ)
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (c : Cls) :
    (plusWrapRIdxP X ep (r' := r') rep baseP).run (𝐈 x t ht, c) =
      plusWrapRIdx X H (r' := r') x (baseP.run x) t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 (rep c) :=
  plusWrapRIdxP_run X H ep rep baseP _ _ _ x c he

/-! ## The member of the key of `a_o` -/

/-- **The index of the label `code a` of the key of `a_o` of the entry** `t`: the key at the place `t` after the keys
of the names and the slots of the catalogue (`1 + (|catNS| + t) r' + code a`). -/
def plusWrapAoIdxP (code : Bij → Fin r') : Program (𝐈𝐧 × Bij) ℕ (prodBitEncoding 𝐈𝐁 (finTypeBits Bij)) NB :=
  natAddP (natAddP (constant _ NB 1)
      (natMulP (natAddP ((lengthProgram (plusCatNSP X H.concrete x₀)).comp ((projectSecond _ _).comp (projectFirst _ _)))
        ((plusWrapTP X).comp (projectFirst _ _))) (constant _ NB r')))
    ((ofFiniteDomain (finTypeBits Bij) NB fun a => (code a : ℕ)).comp (projectSecond _ _))

theorem plusWrapAoIdxP_run (code : Bij → Fin r') (i : 𝐈𝐧) (a : Bij) :
    (plusWrapAoIdxP X H x₀ code).run (i, a) =
      1 + (((plusCatNSP X H.concrete x₀).run i.2).length + i.1.1) * r' + (code a : ℕ) := by
  simp only [plusWrapAoIdxP, natAddP_run, natMulP_run, constant_run, Program.comp_run, lengthProgram_run,
    projectFirst_run, projectSecond_run, plusWrapTP_run, ofFiniteDomain_run]

/-! ## The sets of the classes -/

/-- **The index of the set of a key of the second part** at the node of the key of the entry: after the `nLab` label
keys of the first part (`1 + nLab · r'`), the key of the node `Y` of the entry at the place `kf (a, 𝓗) (ς, ω)`
among the `cnt` keys of a node, `ς` the offset printed by `offP` and `ω` the station of the entry. -/
def plusWrapSIdxP (nLabP : Program (Input D) ℕ (InputBits D) NB) (cnt : ℕ)
    (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) (kf : (Bij × Cls) × (𝐎𝐟 × 𝐎) → ℕ) :
    Program (𝐈𝐧 × (Bij × Cls)) ℕ (prodBitEncoding 𝐈𝐁 (finTypeBits (Bij × Cls))) NB :=
  natAddP (natAddP (constant _ NB 1) (natMulP (nLabP.comp ((projectSecond _ _).comp (projectFirst _ _)))
      (constant _ NB r')))
    (natAddP (natMulP ((plusWrapNodeP X).comp (projectFirst _ _)) (constant _ NB cnt))
      ((ofFiniteDomain (prodBitEncoding (finTypeBits (Bij × Cls)) (prodBitEncoding (finTypeBits 𝐎𝐟) (finTypeBits 𝐎)))
        NB kf).comp ((projectSecond _ _).fanout ((offP.comp (projectFirst _ _)).fanout
          ((plusC3StP X).comp (projectFirst _ _))))))

theorem plusWrapSIdxP_run (nLabP : Program (Input D) ℕ (InputBits D) NB) (cnt : ℕ)
    (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) (kf : (Bij × Cls) × (𝐎𝐟 × 𝐎) → ℕ) (i : 𝐈𝐧) (a : Bij) (c : Cls) :
    (plusWrapSIdxP X (r' := r') nLabP cnt offP kf).run (i, (a, c)) =
      1 + nLabP.run i.2 * r' + ((i.1.2.1.2.2.2.2.getD (0, [], 0)).1 * cnt + kf ((a, c), (offP.run i, i.1.2.2))) := by
  simp only [plusWrapSIdxP, natAddP_run, natMulP_run, constant_run, Program.comp_run, projectFirst_run,
    projectSecond_run, plusWrapNodeP_run, Program.fanout_run, ofFiniteDomain_run]
  rfl

end SymPlGH.Paper.Section14Record
