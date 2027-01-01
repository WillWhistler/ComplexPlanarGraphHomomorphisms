module

public import SymPlGH.Paper.Section14PlusTableInstanceH
public import SymPlGH.Paper.Section14PlusNkP
public import SymPlGH.Paper.Section14PlusTableRootGate
public import SymPlGH.Paper.Section14PlusDiscSeamRows
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamCands

/-!
# The indices of the layout of the fold, as programs (proof of Lemma 14.36)

At the layout of the fold with the root gate and the keys with names (the label keys `0, …, |cat x| + |nk x| - 1`
followed by the keys of the second part and the discs of the root with seams), the indices that the entries of the
list of the discs read are printed by programs:

* a list of the length of the label keys (`plusLabUnitP`, `plusLabUnitP_length`);
* the start of the third part, at the input (`plusDiscBaseD`, `plusDiscBaseD_run`) and at the input of the programs
  of an entry (`plusDiscBaseP`, `plusDiscBaseP_run`);
* the index of the member of the value `l` of the label key of the entry at position `t`, the key at the place
  `|cat x| + t` (`plusLabKeyIdxP`, `plusLabKeyIdxP_run`).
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
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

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
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The stations of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (isA : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) BB)
  (c1KeyP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) (PlusPairKey X)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) (pairKeyB X))
  (x₀ : 𝐒𝐥) (r' : ℕ)

/-- The encoding of the input of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ (plusRestP X ep)
  (Option (PlusDiscKey X)) (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) r'
  (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)

/-- **A list of the length of the label keys**: one entry per key of the catalogue and per key with names. -/
def plusLabUnitP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding) :=
  appP ((mapFramedList (constant (lKeyB X) unitBitEncoding ())).comp (plusCatP X H.concrete x₀ (plusRestP X ep)))
    ((mapFramedList (constant (pairKeyB X) unitBitEncoding ())).comp (plusNkP X ep isA c1KeyP))

theorem plusLabUnitP_length :
    ∀ x, ((plusLabUnitP X H ep isA c1KeyP x₀).run x).length = ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length := by
  intro x
  simp only [plusLabUnitP, appP_run, Program.comp_run, mapFramedList_run, List.length_append, List.length_map]

/-- **The start of the third part of the layout**, at the input. -/
def plusDiscBaseD : Program (Input D) ℕ (InputBits D) NB :=
  plusDiscBaseHP X H.concrete Cp₀ finite hcoupon (r' := r') (plusLabUnitP X H ep isA c1KeyP x₀)

theorem plusDiscBaseD_run (x : Input D) :
    (plusDiscBaseD X H Cp₀ finite hcoupon ep isA c1KeyP x₀ r').run x = (𝐋𝐲).discBase r' x :=
  plusDiscBaseHP_run X H.concrete Cp₀ finite hcoupon x₀ (plusRestP X ep) (Option (PlusDiscKey X))
    (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)))
    (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length)
    (fun x => (plusNkP X ep isA c1KeyP).run x) (plusLabUnitP X H ep isA c1KeyP x₀)
    (plusLabUnitP_length X H ep isA c1KeyP x₀) x

/-- **The start of the third part of the layout**, at the input of the programs of an entry. -/
def plusDiscBaseP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) ℕ 𝐈𝐁 NB :=
  (plusDiscBaseD X H Cp₀ finite hcoupon ep isA c1KeyP x₀ r').comp (projectSecond _ _)

theorem plusDiscBaseP_run (y : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) :
    (plusDiscBaseP X H Cp₀ finite hcoupon ep isA c1KeyP x₀ r').run y = (𝐋𝐲).discBase r' y.2 := by
  simp only [plusDiscBaseP, Program.comp_run, projectSecond_run]
  exact plusDiscBaseD_run X H Cp₀ finite hcoupon ep isA c1KeyP x₀ r' y.2

/-- **The index of the member of the value `l` of the label key of the entry at position `t`**: the key at the place
`|cat x| + t`, at the index `1 + (|cat x| + t) r′ + l`. -/
def plusLabKeyIdxP : Program (ℕ × ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)) ℕ
    (prodBitEncoding NB 𝐈𝐁) NB :=
  (plusLabIdxP (D := D) (r' := r')).comp
    (((projectSecond _ _).comp (projectSecond NB 𝐈𝐁)).fanout
      ((natAddP ((lengthFramedList _).comp ((plusCatP X H.concrete x₀ (plusRestP X ep)).comp
          ((projectSecond _ _).comp (projectSecond NB 𝐈𝐁))))
        ((projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond NB 𝐈𝐁)))).fanout
        (projectFirst NB 𝐈𝐁)))

theorem plusLabKeyIdxP_run (l : ℕ) (y : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) :
    (plusLabKeyIdxP X H ep x₀ r').run (l, y) =
      (𝐋𝐲).labIdx r' y.2 (((plusCatP X H.concrete x₀ (plusRestP X ep)).run y.2).length + y.1.1) l := by
  simp only [plusLabKeyIdxP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, natAddP_run,
    lengthFramedList_run, plusLabIdxP, natMulP_run, constant_run]
  dsimp only [PlusFoldLayout.labIdx]
  omega

end SymPlGH.Paper.Section14Record
