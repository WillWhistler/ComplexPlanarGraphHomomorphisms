module

public import SymPlGH.Paper.Section14PlusWrapChooseWB
public import SymPlGH.Paper.Section14PlusWrapStageNil
public import SymPlGH.Paper.Section14PlusWrapFamilyAt
public import SymPlGH.Paper.Section14PlusWrapBandCrossRun

/-!
# Lemma 14.36 at the table of `D⁺`: the branch of the wraps by the kind of the wrap

The entries of the wraps (tag `2`) are of three kinds (Lemma 14.43, Step 5; Rule 2 of the proof of Lemma 14.36): a band,
with the empty port; a crossing wrap by a string with at least one letter, with a port of colour wires and the key of the
occurrence of the string; and a crossing wrap by the empty string, with a port of colour wires and no key. The branch of
the wraps of the choice of the fold reads the kind off the entry (`plusWrapKindDispatchP`): the port is empty for a band,
and the key is present for a crossing wrap by a nonempty string.

* `plusWrapKindDispatchP_run`: the branch at a query is that of the kind of its entry;
* `plusWrapEntry_port`, `plusWrapEntry_key_nil`, `plusWrapEntry_key_some`: the port and the key of the entry of a wrap;
* `plusWrapKindDispatchP_band`, `plusWrapKindDispatchP_cross_nil`, `plusWrapKindDispatchP_cross_cons`: at the entries of
  a band, of a crossing wrap by the empty string and of a crossing wrap by a nonempty string.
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
open SymPlGH.Record.Direct.CoreProg (isNilProgram isNilProgram_run)
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding)
  (listBitEncoding (finBitEncoding (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
local notation "𝐈𝐧" => (ℕ × 𝐄𝐭) × Input D
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

/-! ## The program of the kind -/

section Program

/-- **The port of the entry** of an input of a conversion. -/
def plusWrapPortP : Program 𝐈𝐧 Word 𝐈𝐁 WB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))))

theorem plusWrapPortP_run (t : ℕ) (e : DiscEntry (plusDataAt X (routeTyping X) (concExtra X))) (ω : 𝐎)
    (x : Input D) : (plusWrapPortP X).run ((t, (e, ω)), x) = e.2.1 := rfl

/-- **Whether the entry is a band**: its port is empty. -/
def plusWrapIsBandP : Program 𝐈𝐧 Bool 𝐈𝐁 BB := isNilProgram (plusWrapPortP X)

theorem plusWrapIsBandP_run (y : 𝐈𝐧) : (plusWrapIsBandP X).run y = decide ((plusWrapPortP X).run y = []) := by
  simp only [plusWrapIsBandP, isNilProgram_run]

/-- **Whether the entry carries a key**: the string of a crossing wrap is not empty. -/
def plusWrapHasKeyP : Program 𝐈𝐧 Bool 𝐈𝐁 BB := (optionIsSome wrapKeyBits).comp (plusWrapKeyP X)

theorem plusWrapHasKeyP_run (y : 𝐈𝐧) : (plusWrapHasKeyP X).run y = ((plusWrapKeyP X).run y).isSome := rfl

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) {r' : ℕ}
  (bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r'))

/-- **The branch of the wraps by the kind of the entry**: the branch `bandB` of the bands where the port is empty,
else `consB` where the entry carries a key (a crossing wrap by a nonempty string) and `nilB` where it does not (a
crossing wrap by the empty string). -/
def plusWrapKindDispatchP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r') :=
  ifProgram ((plusWrapIsBandP X).comp (plusEntryQP X ep e₀)) bandB
    (ifProgram ((plusWrapHasKeyP X).comp (plusEntryQP X ep e₀)) consB nilB)

/-- **The branch at a query is that of the kind of its entry.** -/
theorem plusWrapKindDispatchP_run (x : Input D) (t : ℕ) (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchP X ep e₀ bandB consB nilB).run ((x, t), zs) =
      if ((ep.run x).getD t e₀).1.2.1 = [] then bandB.run ((x, t), zs)
      else if (((ep.run x).getD t e₀).1.2.2.2.2).isSome then consB.run ((x, t), zs) else nilB.run ((x, t), zs) := by
  simp only [plusWrapKindDispatchP, ifProgram_run, Program.comp_run, plusEntryQP_run, plusWrapIsBandP_run,
    plusWrapHasKeyP_run, decide_eq_true_eq]
  rfl

/-- At an entry with the empty port the branch is that of the bands. -/
theorem plusWrapKindDispatchP_of_port_nil (x : Input D) (t : ℕ) (zs : List (Fin 𝐝))
    (hp : ((ep.run x).getD t e₀).1.2.1 = []) :
    (plusWrapKindDispatchP X ep e₀ bandB consB nilB).run ((x, t), zs) = bandB.run ((x, t), zs) := by
  rw [plusWrapKindDispatchP_run, ite_eq_left_of_eq_true _ _ (eq_true hp)]

/-- At an entry with a port and a key the branch is that of the crossing wraps by a nonempty string. -/
theorem plusWrapKindDispatchP_of_key_some (x : Input D) (t : ℕ) (zs : List (Fin 𝐝))
    (hp : ((ep.run x).getD t e₀).1.2.1 ≠ []) (k : WrapKey) (hk : ((ep.run x).getD t e₀).1.2.2.2.2 = some k) :
    (plusWrapKindDispatchP X ep e₀ bandB consB nilB).run ((x, t), zs) = consB.run ((x, t), zs) := by
  rw [plusWrapKindDispatchP_run, ite_eq_right_of_eq_false _ _ (eq_false hp), hk]
  rfl

/-- At an entry with a port and no key the branch is that of the crossing wraps by the empty string. -/
theorem plusWrapKindDispatchP_of_key_none (x : Input D) (t : ℕ) (zs : List (Fin 𝐝))
    (hp : ((ep.run x).getD t e₀).1.2.1 ≠ []) (hk : ((ep.run x).getD t e₀).1.2.2.2.2 = none) :
    (plusWrapKindDispatchP X ep e₀ bandB consB nilB).run ((x, t), zs) = nilB.run ((x, t), zs) := by
  rw [plusWrapKindDispatchP_run, ite_eq_right_of_eq_false _ _ (eq_false hp), hk]
  rfl

end Program

/-! ## The kind at the entries of the list -/

section Entries

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}
  (H : Section14ConcreteParts X Cp W) [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

/-- **The port of the entry of a wrap is the port of the wrap.** -/
theorem plusWrapEntry_port {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) :
    (plusRunEntry' X H.concrete (plusSeamCands X) x ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.1 = p := by
  show (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1).port = p
  rw [hk]
  rfl

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) {r' : ℕ}
  (bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r'))

/-- The entry printed by `ep` at an index of the list is the entry of the disc there. -/
theorem plusWrapEntry_getD {x : Input D}
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) :
    (ep.run x).getD t e₀ =
      plusRunEntry' X H.concrete (plusSeamCands X) x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) := by
  rw [hep, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map]

/-- **At the entry of a band the branch is that of the bands.** -/
theorem plusWrapKindDispatchP_at_band {x : Input D}
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Y chi d) (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchP X ep e₀ bandB consB nilB).run ((x, t), zs) = bandB.run ((x, t), zs) := by
  refine plusWrapKindDispatchP_of_port_nil X ep e₀ bandB consB nilB x t zs ?_
  rw [plusWrapEntry_getD X H ep e₀ hep ht]
  exact plusWrapEntry_port X H ht hk

/-- **At the entry of a crossing wrap by the empty string with a nonempty port the branch is that of the crossing
wraps by the empty string.** -/
theorem plusWrapKindDispatchP_at_cross_nil {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d) (hp : p ≠ [])
    (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchP X ep e₀ bandB consB nilB).run ((x, t), zs) = nilB.run ((x, t), zs) := by
  refine plusWrapKindDispatchP_of_key_none X ep e₀ bandB consB nilB x t zs ?_ ?_
  · rw [plusWrapEntry_getD X H ep e₀ hep ht, plusWrapEntry_port X H ht hk]
    exact hp
  · rw [plusWrapEntry_getD X H ep e₀ hep ht]
    exact plusWrap_entryKey_nil X H h ht hk

/-- **At the entry of a crossing wrap by a nonempty string with a nonempty port the branch is that of the crossing
wraps by a nonempty string.** -/
theorem plusWrapKindDispatchP_at_cross_cons {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) (hp : p ≠ []) (hY : Y ≠ [])
    (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchP X ep e₀ bandB consB nilB).run ((x, t), zs) = consB.run ((x, t), zs) := by
  obtain ⟨Yn, o, hkey, -, -⟩ := plusWrap_entryKey X H h ht hk hY
  refine plusWrapKindDispatchP_of_key_some X ep e₀ bandB consB nilB x t zs ?_ (Yn, o) ?_
  · rw [plusWrapEntry_getD X H ep e₀ hep ht, plusWrapEntry_port X H ht hk]
    exact hp
  · rw [plusWrapEntry_getD X H ep e₀ hep ht]
    exact hkey

end Entries

end SymPlGH.Paper.Section14Record
