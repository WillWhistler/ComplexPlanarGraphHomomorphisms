module

public import SymPlGH.Evaluation.Summation.BlockPrograms
public import SymPlGH.Evaluation.Summation.Ledger
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# Block entries with a length guard, and the conversion of a scaled ledger

See Theorem 12.10, Lemma 14.37 and Section 13: for a compressed program one can compute ratios and defer the
conversion of the combined factor to the case `S ≠ 0`, and from any complete assignment one computes zero or the exact
ledger of `F(z)` (the variables read through the slot images of their codes).

An entry program on codes with values in any type with a zero value is read on blocks of labels
(`blockGuardedProgram`): the tuple is split into the blocks of the kinds of the variables, every
block is looked up as a code, and the coded entry is read when every block is a code and the blocks
make up the whole tuple; otherwise the zero value. On tuples of the wrong length the value is zero
(`blockGuardedProgram_of_length_ne`); on complete tuples it is the block record
(`blockGuardedProgram_ofFn`). For entries written as optional ledgers this is the entry of the
compressed ledger form of Theorem 12.10 on blocks (`exists_ledgerProgram_of_blockWitness`,
BlockLedgerWitness). A scaled ledger of an answer of polynomial output size is converted to field
coordinates in polynomial time (`exists_program_of_scaledLedgerTarget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Statement PlanarCounting.Statement SymPlGH.TwoSorted
open scoped NumberField BigOperators

variable {Context : Type} (contextBits : BitEncoding Context)
variable {D q kinds : ℕ} (width : Fin kinds → ℕ)
  (decode : (κ : Fin kinds) → Fin D → Option (Fin (width κ) → Fin q))

local notation "KB" => listBitEncoding (finBitEncoding kinds)
local notation "RowD" => listBitEncoding (finBitEncoding D)
local notation "RowQ" => listBitEncoding (finBitEncoding q)

section Guarded

variable {α : Type} {O : BitEncoding α}

/-- **The guarded block entry program**: the coded entry when every block of the tuple is a code
and the blocks make up the whole tuple, the value `zero` otherwise. -/
def blockGuardedProgram (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (entry : Program (RecordEntryQuery Context D) α (recordEntryQueryBits contextBits) O)
    (zero : α) (default : Fin D) :
    Program (RecordEntryQuery Context q) α (recordEntryQueryBits contextBits) O :=
  let I := recordEntryQueryBits (d := q) contextBits
  let OD := optionBitEncoding (finBitEncoding D)
  let ks : Program (RecordEntryQuery Context q) (List (Fin kinds)) I KB :=
    kindProgram.comp (projectFirst contextBits RowQ)
  let lengths : Program (RecordEntryQuery Context q) (List ℕ) I (listBitEncoding natBitEncoding) :=
    (mapFramedList (ofFiniteDomain (finBitEncoding kinds) natBitEncoding width)).comp ks
  let blocks : Program (RecordEntryQuery Context q) (List (List (Fin q))) I (listBitEncoding RowQ) :=
    (splitLengthsFramedList (finBitEncoding q)).comp (lengths.fanout (projectSecond contextBits RowQ))
  let pairs : Program (RecordEntryQuery Context q) (List (Fin kinds × List (Fin q))) I
      (listBitEncoding (prodBitEncoding (finBitEncoding kinds) RowQ)) :=
    (zipFramedListsWithDefault (finBitEncoding kinds) RowQ []).comp (ks.fanout blocks)
  let found : Program (RecordEntryQuery Context q) (List (Option (Fin D))) I (listBitEncoding OD) :=
    (mapFramedList (blockLookupProgram width decode)).comp pairs
  let allFound : Program (RecordEntryQuery Context q) Bool I boolBitEncoding :=
    allBoolFramedListProgram.comp
      ((mapFramedList (ofFiniteDomain OD boolBitEncoding Option.isSome)).comp found)
  let whole : Program (RecordEntryQuery Context q) Bool I boolBitEncoding :=
    (equalFramedLists (finBitEncoding q)).comp
      (((flattenFramedList (finBitEncoding q)).comp blocks).fanout (projectSecond contextBits RowQ))
  let codes : Program (RecordEntryQuery Context q) (List (Fin D)) I RowD :=
    (mapFramedList (ofFiniteDomain OD (finBitEncoding D) fun o => o.getD default)).comp found
  let value : Program (RecordEntryQuery Context q) α I O :=
    entry.comp ((projectFirst contextBits RowQ).fanout codes)
  let inner : Program (RecordEntryQuery Context q) α I O :=
    (selectByBool O).comp (whole.fanout (value.fanout (constant I O zero)))
  (selectByBool O).comp (allFound.fanout (inner.fanout (constant I O zero)))

/-- The guarded block program computes the block entry when the lengths match, and zero otherwise. -/
theorem blockGuardedProgram_run (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (entry : Program (RecordEntryQuery Context D) α (recordEntryQueryBits contextBits) O)
    (zero : α) (default : Fin D) (x : Context) (tuple : List (Fin q)) :
    (blockGuardedProgram contextBits width decode kindProgram entry zero default).run (x, tuple) =
      if ((foundCodes width decode (kindProgram.run x) tuple).map Option.isSome).foldl
          (fun accumulator value => accumulator && value) true then
        (if ((((kindProgram.run x).map width).splitLengths tuple).flatten == tuple) then
          entry.run (x, (foundCodes width decode (kindProgram.run x) tuple).map fun o => o.getD default)
        else zero)
      else zero := by
  simp only [blockGuardedProgram, Program.comp_run, Program.fanout_run, selectByBool_run,
    equalFramedLists_run, flattenFramedList_run]
  rfl

/-- A found block has the width of its kind. -/
theorem length_of_found {κ : Fin kinds} {block : List (Fin q)}
    (found : ((blockLookupProgram width decode).run (κ, block)).isSome) : block.length = width κ := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨b,_,eb⟩ := decode_of_blockLookup width decode ha
  rw [← eb, List.length_ofFn]

/-- When every block is found and the blocks make up the tuple, the tuple has the total width. -/
theorem length_of_guard (ks : List (Fin kinds)) (tuple : List (Fin q))
    (all : ∀ o ∈ foundCodes width decode ks tuple, o.isSome)
    (whole : ((ks.map width).splitLengths tuple).flatten = tuple) :
    tuple.length = (ks.map width).sum := by
  set blocks := (ks.map width).splitLengths tuple
  have hlen : blocks.length = ks.length := by simp [blocks, List.length_splitLengths]
  have each : blocks.map List.length = ks.map width := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h₁ h₂
      have hi : i < ks.length := by simpa using h₂
      have mem : (blockLookupProgram width decode).run (ks[i], blocks[i]'(by rw [hlen]; exact hi)) ∈
          foundCodes width decode ks tuple := by
        unfold foundCodes
        refine List.mem_map.mpr ⟨(ks[i], blocks[i]'(by rw [hlen]; exact hi)),
          List.mem_iff_getElem.mpr ⟨i,by simpa using hi,?_⟩,rfl⟩
        simp only [List.getElem_mapIdx]
        congr 1
        rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
        rfl
      simp only [List.getElem_map]
      exact length_of_found width decode (all _ mem)
  rw [← whole, List.length_flatten, each]

variable {m : ℕ} (k : Fin m → Fin kinds)

/-- **The guarded program is zero off the total width.** -/
theorem blockGuardedProgram_of_length_ne (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (entry : Program (RecordEntryQuery Context D) α (recordEntryQueryBits contextBits) O)
    (zero : α) (default : Fin D) (x : Context) (hk : kindProgram.run x = List.ofFn k)
    (tuple : List (Fin q)) (ne : tuple.length ≠ ∑ j, width (k j)) :
    (blockGuardedProgram contextBits width decode kindProgram entry zero default).run (x, tuple) = zero := by
  rw [blockGuardedProgram_run]
  split_ifs with h₁ h₂
  · exfalso
    apply ne
    have all : ∀ o ∈ foundCodes width decode (kindProgram.run x) tuple, o.isSome := fun o ho =>
      (foldl_and_eq_true_iff _).mp h₁ _ (List.mem_map.mpr ⟨o,ho,rfl⟩)
    have len := length_of_guard width decode _ tuple all (by simpa using h₂)
    rw [len, hk, List.map_ofFn, List.sum_ofFn]
    rfl
  · rfl
  · rfl

/-- **The guarded program reads the block record** on complete tuples. -/
theorem blockGuardedProgram_ofFn {β : Type} [Zero β] (zero : α) (read : α → β) (readZero : read zero = 0)
    (inj : ∀ κ a a' x, decode κ a = some x → decode κ a' = some x → a = a')
    (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (x : Context) (hk : kindProgram.run x = List.ofFn k)
    (entry : Program (RecordEntryQuery Context D) α (recordEntryQueryBits contextBits) O)
    (r : (Fin m → Fin D) → β) (entry_eq : ∀ z, read (entry.run (x, List.ofFn z)) = r z) (default : Fin D)
    (t : Fin (∑ j, width (k j)) → Fin q) :
    read ((blockGuardedProgram contextBits width decode kindProgram entry zero default).run (x, List.ofFn t)) =
      blockRecord (fun j => width (k j)) (fun j => decode (k j)) r t := by
  have whole : (((kindProgram.run x).map width).splitLengths (List.ofFn t)).flatten = List.ofFn t := by
    apply List.flatten_splitLengths
    rw [hk, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
    exact le_refl _
  rw [blockGuardedProgram_run, hk, foundCodes_ofFn]
  rw [hk] at whole
  have wholeB : ((((List.ofFn k).map width).splitLengths (List.ofFn t)).flatten == List.ofFn t) = true := by
    rw [whole]
    exact beq_self_eq_true _
  simp only [wholeB, ↓reduceIte]
  by_cases ex : ∃ z, Decodes (fun j => width (k j)) (fun j => decode (k j)) z t
  · obtain ⟨z,dz⟩ := ex
    have hlook : ∀ j, (blockLookupProgram width decode).run
        (k j, List.ofFn (blocksOf (fun j => width (k j)) t j)) = some (z j) := by
      intro j
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (blockLookup_isSome width decode (dz j))
      obtain ⟨b,hb,eb⟩ := decode_of_blockLookup width decode ha
      have hb' : b = blocksOf (fun j => width (k j)) t j := List.ofFn_injective eb
      subst hb'
      rw [ha, inj _ _ _ _ hb (dz j)]
    have all : ((List.ofFn fun j => (blockLookupProgram width decode).run
        (k j, List.ofFn (blocksOf (fun j => width (k j)) t j))).map Option.isSome).foldl
          (fun accumulator value => accumulator && value) true = true := by
      rw [foldl_and_eq_true_iff]
      intro v hv
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ho
      rw [hlook]
      rfl
    simp only [all, ↓reduceIte]
    have codes : ((List.ofFn fun j => (blockLookupProgram width decode).run
        (k j, List.ofFn (blocksOf (fun j => width (k j)) t j))).map fun o => o.getD default) =
          List.ofFn z := by
      rw [List.map_ofFn]
      congr 1
      funext j
      simp [hlook]
    rw [codes, entry_eq]
    have ex' : ∃ z, Decodes (fun j => width (k j)) (fun j => decode (k j)) z t := ⟨z,dz⟩
    unfold blockRecord
    simp only [ex', ↓reduceDIte]
    rw [Decodes.unique (fun j => inj (k j)) (Classical.choose_spec ex') dz]
  · have nall : ¬ (((List.ofFn fun j => (blockLookupProgram width decode).run
        (k j, List.ofFn (blocksOf (fun j => width (k j)) t j))).map Option.isSome).foldl
          (fun accumulator value => accumulator && value) true = true) := by
      rw [foldl_and_eq_true_iff]
      intro all
      apply ex
      have found : ∀ j, ((blockLookupProgram width decode).run
          (k j, List.ofFn (blocksOf (fun j => width (k j)) t j))).isSome := fun j =>
        all _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩)
      choose a ha using fun j => Option.isSome_iff_exists.mp (found j)
      refine ⟨a,fun j => ?_⟩
      obtain ⟨b,hb,eb⟩ := decode_of_blockLookup width decode (ha j)
      show decode (k j) (a j) = _
      rw [hb, List.ofFn_injective eb]
    simp only [nall, Bool.false_eq_true, ↓reduceIte, readZero]
    unfold blockRecord
    simp only [ex, ↓reduceDIte]

end Guarded

section Output

/-- **The conversion of a scaled ledger to field coordinates** (for Lemma 14.38): when a
field factor times the value of a ledger is an answer of polynomial output size, the answer is
computed in polynomial time; the factor multiplies the ledger's coefficient before any power is
materialized. -/
theorem exists_program_of_scaledLedgerTarget {d k : ℕ} {P : SymPlGH.Statement.Presentation d}
    [NumberField P.K] {Input : Type} (bits : BitEncoding Input) (target : Input → P.K)
    (paid : PolynomialOutputSize bits P.bitEncoding target)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 P.K))) (finite : S.Finite)
    (g : Fin k → S.unit P.K)
    (independent : ∀ b : Fin k → ℤ, IsOfFinOrder (((∏ i, g i ^ b i : S.unit P.K).val) : P.K) → b = 0)
    (ledger : Program Input (FieldLedgerValue P k) bits (P.fieldLedgerValueBits k))
    (factor : Program Input P.K bits P.bitEncoding)
    (exact : ∀ x, factor.run x * FieldLedgerValue.denote P (fun j => (g j).val) (ledger.run x) = target x) :
    ∃ read : Program Input P.K bits P.bitEncoding, ∀ x, read.run x = target x := by
  obtain ⟨write,verified⟩ := P.exists_ledgerOutputProgram_of_outputSize bits target paid S finite g independent
  let exponents := (projectFirst (integerVectorEncoding k) P.bitEncoding).comp ledger
  let coefficient := (projectSecond (integerVectorEncoding k) P.bitEncoding).comp ledger
  let scaled := P.multiplicationProgram.comp (factor.fanout coefficient)
  let written := exponents.fanout scaled
  refine ⟨write.comp ((Program.identity bits).fanout written),fun x => ?_⟩
  exact verified x (written.run x) (by
    simpa only [written,exponents,coefficient,scaled,Program.comp_run,Program.fanout_run,projectFirst_run,
      projectSecond_run,SymPlGH.Statement.Presentation.multiplicationProgram_run,
      FieldLedgerValue.denote,mul_assoc] using exact x)

end Output

end SymPlGH.Evaluation.Summation
