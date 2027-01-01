module

public import SymPlGH.Paper.Section14PlusFoldEntries
public import SymPlGH.Paper.Section14PlusTableReadH
public import SymPlGH.Paper.Section14PlusDiscTextGeometryWrapP

/-!
# The keys with names of the entries and the keys of the wraps, as programs (proof of Lemma 14.36)

The list of the keys with names of the fold has one key per entry of the list of the keys: at an entry of Rule 1 its
key with names, at every other entry the empty key (`plusNkP`, `plusNkP_run`). The keys of the wraps appended to the
catalogue are the keys of the bijections `a_o` of the entries, in the same order (`plusRestP`, `plusRestP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)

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
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The input of the conversion of an entry: its index, the entry with its station, and the input. -/
local notation "𝐈𝐧" => (ℕ × (DiscEntry 𝐏 × (𝐎))) × Input D
local notation "𝐈𝐧𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits 𝐏) (finTypeBits (𝐎))))
  (InputBits D)

variable (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
  (listBitEncoding (prodBitEncoding (discEntryBits 𝐏) (finTypeBits (𝐎)))))

/-! ## A program on every entry with its index -/

section Each

variable {α : Type} {eα : BitEncoding α} (perP : Program 𝐈𝐧 α 𝐈𝐧𝐁 eα)

/-- **A program run at every entry of the list of the keys**, with its index and the input. -/
def plusEachP : Program (Input D) (List α) (InputBits D) (listBitEncoding eα) :=
  (mapFramedList perP).comp ((attachRetainedToFramedList _ _).comp
    (((enumerateFramedList _).comp ep).fanout (Program.identity _)))

theorem plusEachP_run (x : Input D) :
    (plusEachP X ep perP).run x = (ep.run x).mapIdx fun t e => perP.run ((t, e), x) := by
  simp only [plusEachP, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    enumerateFramedList_run, Program.identity_run, List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

end Each

/-! ## The keys with names -/

section Keys

variable (isC1P : Program 𝐈𝐧 Bool 𝐈𝐧𝐁 BB) (c1KeyP : Program 𝐈𝐧 (PlusPairKey X) 𝐈𝐧𝐁 (pairKeyB X))

/-- **The key with names of an entry**: its key of Rule 1 at an entry of Rule 1, the empty key elsewhere. -/
def plusKeyOfP : Program 𝐈𝐧 (PlusPairKey X) 𝐈𝐧𝐁 (pairKeyB X) :=
  ifProgram isC1P c1KeyP (constant _ (pairKeyB X) ([], []))

theorem plusKeyOfP_run (y : 𝐈𝐧) :
    (plusKeyOfP X isC1P c1KeyP).run y = if isC1P.run y then c1KeyP.run y else ([], []) := by
  simp [plusKeyOfP, ifProgram_run]

/-- **The keys with names of the fold**, one per entry of the list of the keys, as a program. -/
def plusNkP : Program (Input D) (List (PlusPairKey X)) (InputBits D) (listBitEncoding (pairKeyB X)) :=
  plusEachP X ep (plusKeyOfP X isC1P c1KeyP)

/-- **The program prints the keys with names**: at the entry `t` its key of Rule 1 where it is of Rule 1, the empty
key elsewhere (the hypothesis `hnk` of `plusQueryH_read_of_names` at `nk x := (plusNkP …).run x`). -/
theorem plusNkP_run (x : Input D) :
    (plusNkP X ep isC1P c1KeyP).run x =
      (ep.run x).mapIdx fun t e => if isC1P.run ((t, e), x) then c1KeyP.run ((t, e), x) else ([], []) := by
  rw [plusNkP, plusEachP_run]
  simp only [plusKeyOfP_run]

end Keys

/-! ## The keys of the wraps -/

/-- **The keys of the bijections `a_o` of the entries**, in the order of the entries, as a program. -/
def plusRestP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)) :=
  mapWithProgram ep ((plusWrapP 𝐒𝐥 (eI := InputBits D)).comp
    (((projectFirst _ _).comp (entProgram _)).fanout (projectSecond _ _)))

/-- **The program prints the keys of the bijections `a_o` of the entries** (`rest₀`). -/
theorem plusRestP_run (x : Input D) :
    (plusRestP X ep).run x = (ep.run x).map fun e => ((e.1.2.2.2.2).map aoKey).getD [] := by
  simp only [plusRestP, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, entProgram_run,
    projectSecond_run, plusWrapP_run]

end SymPlGH.Paper.Section14Record
