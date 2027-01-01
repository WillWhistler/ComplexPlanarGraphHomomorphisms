module

public import SymPlGH.Evaluation.Summation.TupleRecoding
public import SymPlGH.Evaluation.Summation.Direct
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.Conditional
public import Mathlib.Data.List.SplitLengths

/-!
# Programs for records read on blocks of labels

Theorem 12.10 for a block record (`Summation.blockRecord`). The variables of a
coded record have finitely many kinds, a kind fixes the size of the block of a variable and the
decoder of its codes, and a program lists the kinds of the variables of a context. Then:

* the support witness of the coded record expands row by row to a support witness of the block
  record (`blockWitnessProgram`, `blockWitnessProgram_sound`);
* a complete entry of the block record is read by splitting the tuple into blocks, looking up the
  code of every block, and calling the entry program of the coded record when every block is a
  code, zero otherwise (`blockEntryProgram`, `blockEntryProgram_run`);
* with these, the direct-entry form of Theorem 12.10 for the coded record and one closed family
  on the block labels gives the value in polynomial time (`exists_program_of_blockEntries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.Problem.CaiChen
open scoped BigOperators

section Lists

variable {α : Type}

/-- The entries of a flattened list in a block. -/
theorem getElem?_flatten_take : ∀ (L : List (List α)) (j : ℕ) (hj : j < L.length) (i : ℕ),
    i < L[j].length → L.flatten[((L.take j).map List.length).sum + i]? = L[j][i]?
  | [], _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | l :: L, 0, _, i, hi => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.getElem_cons_zero]
    exact List.getElem?_append_left (by simpa using hi)
  | l :: L, j + 1, hj, i, hi => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.getElem_cons_succ]
    rw [List.getElem?_append_right (by omega), show l.length + ((L.take j).map List.length).sum + i -
      l.length = ((L.take j).map List.length).sum + i by omega]
    exact getElem?_flatten_take L j (by simpa using hj) i hi

/-- Splitting a flattened list at the original lengths recovers it. -/
theorem splitLengths_flatten : ∀ L : List (List α), (L.map List.length).splitLengths L.flatten = L
  | [] => rfl
  | l :: L => by
    rw [List.map_cons, List.splitLengths_cons, List.flatten_cons, List.take_left' rfl, List.drop_left' rfl,
      splitLengths_flatten L]

variable {m : ℕ} (s : Fin m → ℕ)

/-- The sum of a prefix of `List.ofFn s`. -/
theorem sum_take_ofFn : ∀ j : ℕ, j ≤ m →
    ((List.ofFn s).take j).sum = ∑ x ∈ Finset.range j, if h : x < m then s ⟨x,h⟩ else 0
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.take_add_one, List.sum_append, sum_take_ofFn j (by omega), Finset.sum_range_succ,
      List.getElem?_ofFn]
    simp [show j < m by omega]

/-- The start of a block is the sum of the earlier widths. -/
theorem blockStart_eq_sum_take (j : Fin m) :
    blockStart s j = ((List.ofFn s).take j).sum :=
  (sum_take_ofFn s j j.isLt.le).symm

/-- A tuple on the blocks is the concatenation of its blocks. -/
theorem ofFn_eq_flatten (f : Fin (∑ j, s j) → α) :
    List.ofFn f = (List.ofFn fun j => List.ofFn fun i : Fin (s j) => f (finSigmaFinEquiv ⟨j,i⟩)).flatten := by
  set L := List.ofFn fun j => List.ofFn fun i : Fin (s j) => f (finSigmaFinEquiv ⟨j,i⟩) with hL
  have lengths : L.map List.length = List.ofFn s := by
    rw [hL, List.map_ofFn]
    congr 1
    funext j
    simp
  apply List.ext_getElem?
  intro n
  by_cases hn : n < ∑ j, s j
  · obtain ⟨⟨j,i⟩,e⟩ : ∃ p, finSigmaFinEquiv p = (⟨n,hn⟩ : Fin (∑ j, s j)) :=
      ⟨_,Equiv.apply_symm_apply _ _⟩
    have h1 : blockStart s j + i = n := by
      have := congrArg Fin.val e
      rwa [finSigmaFinEquiv_val] at this
    have hval : n = ((L.take j).map List.length).sum + i := by
      rw [List.map_take, lengths, ← blockStart_eq_sum_take]
      omega
    have hj : (j : ℕ) < L.length := by simp [hL]
    have hi : (i : ℕ) < L[(j : ℕ)].length := by simp [hL]
    have lhs : (List.ofFn f)[n]? = some (f ⟨n,hn⟩) := by simp [hn]
    have rhs : L[(j : ℕ)][(i : ℕ)]? = some (f ⟨n,hn⟩) := by
      rw [List.getElem?_eq_getElem hi]
      simp [hL, e]
    calc (List.ofFn f)[n]? = some (f ⟨n,hn⟩) := lhs
      _ = L[(j : ℕ)][(i : ℕ)]? := rhs.symm
      _ = L.flatten[((L.take j).map List.length).sum + i]? := (getElem?_flatten_take L j hj i hi).symm
      _ = L.flatten[n]? := by rw [← hval]
  · have h1 : (List.ofFn f)[n]? = none := by simp [hn]
    have hlen : L.flatten.length = ∑ j, s j := by
      rw [List.length_flatten, lengths, List.sum_ofFn]
    have h2 : L.flatten[n]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2]

end Lists

variable (F : ExactFieldPresentation) {Input Context : Type}
variable {inputBits : BitEncoding Input} (contextBits : BitEncoding Context)
variable {D q kinds : ℕ} (width : Fin kinds → ℕ)
  (decode : (κ : Fin kinds) → Fin D → Option (Fin (width κ) → Fin q))

local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "KB" => listBitEncoding (finBitEncoding kinds)
local notation "RowD" => listBitEncoding (finBitEncoding D)
local notation "RowQ" => listBitEncoding (finBitEncoding q)

section Programs

/-- The block of a code of a kind, empty when the code is no block. -/
def blockTable (p : Fin kinds × Fin D) : List (Fin q) :=
  match decode p.1 p.2 with
  | some b => List.ofFn b
  | none => []

/-- The block of a code of a kind, as an optional key. -/
def blockKey (κ : Fin kinds) (a : Fin D) : Option (List (Fin q)) :=
  (decode κ a).map List.ofFn

/-- The arity markers of the blocks of a list of kinds. -/
def blockMarkersProgram :
    Program (List (Fin kinds)) (List Unit) KB (listBitEncoding unitBitEncoding) :=
  (flattenFramedList unitBitEncoding).comp
    (mapFramedList (ofFiniteDomain (finBitEncoding kinds) (listBitEncoding unitBitEncoding)
      fun κ => List.replicate (width κ) ()))

/-- The block markers program computes the block markers. -/
theorem blockMarkersProgram_run {m : ℕ} (k : Fin m → Fin kinds) :
    (blockMarkersProgram width).run (List.ofFn k) = List.replicate (∑ j, width (k j)) () := by
  change ((List.ofFn k).map fun κ => List.replicate (width κ) ()).flatten = _
  apply List.eq_replicate_iff.mpr
  refine ⟨?_,fun u _ => rfl⟩
  rw [List.length_flatten, List.map_map, List.map_ofFn]
  simp [Function.comp_def, List.sum_ofFn]

/-- The lookup of the code of one block of a kind. -/
def blockLookupProgram :
    Program (Fin kinds × List (Fin q)) (Option (Fin D))
      (prodBitEncoding (finBitEncoding kinds) RowQ) (optionBitEncoding (finBitEncoding D)) :=
  let I := prodBitEncoding (finBitEncoding kinds) RowQ
  let keys : Program (Fin kinds × List (Fin q)) (List (Option (List (Fin q)))) I
      (listBitEncoding (optionBitEncoding RowQ)) :=
    (ofFiniteDomain (finBitEncoding kinds) (listBitEncoding (optionBitEncoding RowQ))
      fun κ => (List.finRange D).map (blockKey width decode κ)).comp
      (projectFirst (finBitEncoding kinds) RowQ)
  let codes : Program (Fin kinds × List (Fin q)) (List (Fin D)) I RowD :=
    constant I RowD (List.finRange D)
  let key : Program (Fin kinds × List (Fin q)) (Option (List (Fin q))) I (optionBitEncoding RowQ) :=
    (optionSome RowQ).comp (projectSecond (finBitEncoding kinds) RowQ)
  (firstOptionalValueForKey (optionBitEncoding RowQ) (finBitEncoding D)).comp (key.fanout (keys.fanout codes))

/-- The block lookup program decodes a block. -/
theorem blockLookupProgram_run (κ : Fin kinds) (block : List (Fin q)) :
    (blockLookupProgram width decode).run (κ, block) =
      (List.finRange D)[((List.finRange D).map (blockKey width decode κ)).idxOf (some block)]? := rfl

/-- A found code decodes to the block. -/
theorem decode_of_blockLookup {κ : Fin kinds} {block : List (Fin q)} {a : Fin D}
    (found : (blockLookupProgram width decode).run (κ, block) = some a) :
    ∃ b, decode κ a = some b ∧ List.ofFn b = block := by
  rw [blockLookupProgram_run] at found
  set keys := (List.finRange D).map (blockKey width decode κ)
  have hlt : keys.idxOf (some block) < D := by
    by_contra hge
    rw [List.getElem?_eq_none (by simpa using hge)] at found
    simp at found
  have ha : a = ⟨keys.idxOf (some block), hlt⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_finRange] at found
    exact (Option.some.inj found).symm.trans (Fin.ext (by simp))
  have hkey : keys[keys.idxOf (some block)]'(by simpa [keys] using hlt) = some block :=
    List.getElem_idxOf (by simpa [keys] using hlt)
  simp only [keys, List.getElem_map, List.getElem_finRange, blockKey] at hkey
  obtain ⟨b,hb,eb⟩ := Option.map_eq_some_iff.mp hkey
  refine ⟨b,?_,eb⟩
  rw [ha]
  convert hb using 2
  exact Fin.ext (by simp [keys])

/-- A block which is the image of a code is found. -/
theorem blockLookup_isSome {κ : Fin kinds} {a : Fin D} {b : Fin (width κ) → Fin q}
    (h : decode κ a = some b) : ((blockLookupProgram width decode).run (κ, List.ofFn b)).isSome := by
  rw [blockLookupProgram_run]
  have mem : some (List.ofFn b) ∈ (List.finRange D).map (blockKey width decode κ) :=
    List.mem_map.mpr ⟨a,List.mem_finRange a,by simp [blockKey, h]⟩
  have hlt := List.idxOf_lt_length_of_mem mem
  rw [List.getElem?_eq_getElem (by simpa using hlt)]
  rfl

/-- **The entry program of the block record**: split the tuple into the blocks of the kinds, look
up the code of every block, and read the coded entry when every block is a code. -/
def blockEntryProgram (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (entry : Program (RecordEntryQuery Context D) F.K (recordEntryQueryBits contextBits) E)
    (default : Fin D) :
    Program (RecordEntryQuery Context q) F.K (recordEntryQueryBits contextBits) E :=
  let I := recordEntryQueryBits (d := q) contextBits
  let O := optionBitEncoding (finBitEncoding D)
  let ks : Program (RecordEntryQuery Context q) (List (Fin kinds)) I KB :=
    kindProgram.comp (projectFirst contextBits RowQ)
  let lengths : Program (RecordEntryQuery Context q) (List ℕ) I (listBitEncoding natBitEncoding) :=
    (mapFramedList (ofFiniteDomain (finBitEncoding kinds) natBitEncoding width)).comp ks
  let blocks : Program (RecordEntryQuery Context q) (List (List (Fin q))) I (listBitEncoding RowQ) :=
    (splitLengthsFramedList (finBitEncoding q)).comp (lengths.fanout (projectSecond contextBits RowQ))
  let pairs : Program (RecordEntryQuery Context q) (List (Fin kinds × List (Fin q))) I
      (listBitEncoding (prodBitEncoding (finBitEncoding kinds) RowQ)) :=
    (zipFramedListsWithDefault (finBitEncoding kinds) RowQ []).comp (ks.fanout blocks)
  let found : Program (RecordEntryQuery Context q) (List (Option (Fin D))) I (listBitEncoding O) :=
    (mapFramedList (blockLookupProgram width decode)).comp pairs
  let allFound : Program (RecordEntryQuery Context q) Bool I boolBitEncoding :=
    allBoolFramedListProgram.comp
      ((mapFramedList (ofFiniteDomain O boolBitEncoding Option.isSome)).comp found)
  let codes : Program (RecordEntryQuery Context q) (List (Fin D)) I RowD :=
    (mapFramedList (ofFiniteDomain O (finBitEncoding D) fun o => o.getD default)).comp found
  let value : Program (RecordEntryQuery Context q) F.K I E :=
    entry.comp ((projectFirst contextBits RowQ).fanout codes)
  (selectByBool E).comp (allFound.fanout (value.fanout (constant I E 0)))

/-- The codes looked up for a query. -/
def foundCodes (ks : List (Fin kinds)) (tuple : List (Fin q)) : List (Option (Fin D)) :=
  (ks.mapIdx fun index κ => (κ, ((ks.map width).splitLengths tuple)[index]?.getD [])).map
    (blockLookupProgram width decode).run

/-- The block entry program computes the record entry of the blocks. -/
theorem blockEntryProgram_run (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (entry : Program (RecordEntryQuery Context D) F.K (recordEntryQueryBits contextBits) E)
    (default : Fin D) (x : Context) (tuple : List (Fin q)) :
    (blockEntryProgram F contextBits width decode kindProgram entry default).run (x, tuple) =
      if ((foundCodes width decode (kindProgram.run x) tuple).map Option.isSome).foldl
          (fun accumulator value => accumulator && value) true then
        entry.run (x, (foundCodes width decode (kindProgram.run x) tuple).map fun o => o.getD default)
      else 0 := by
  rfl

/-- Folding `&&` over a list gives `true` iff every value is `true`. -/
theorem foldl_and_eq_true_iff (values : List Bool) :
    values.foldl (fun accumulator value => accumulator && value) true = true ↔ ∀ v ∈ values, v = true :=
  allBoolFramedListProgram_eq_true_iff values

/-- The found codes of a block tuple are the block lookups of its blocks, one for each kind `k j`. -/
theorem foundCodes_ofFn {m : ℕ} (k : Fin m → Fin kinds) (t : Fin (∑ j, width (k j)) → Fin q) :
    foundCodes width decode (List.ofFn k) (List.ofFn t) = List.ofFn fun j =>
      (blockLookupProgram width decode).run (k j, List.ofFn (blocksOf (fun j => width (k j)) t j)) := by
  unfold foundCodes
  have hsplit : ((List.ofFn k).map width).splitLengths (List.ofFn t) =
      List.ofFn fun j => List.ofFn (blocksOf (fun j => width (k j)) t j) := by
    have lengths : (List.ofFn k).map width =
        (List.ofFn fun j => List.ofFn (blocksOf (fun j => width (k j)) t j)).map List.length := by
      simp [List.map_ofFn, Function.comp_def]
    rw [lengths, ofFn_eq_flatten (fun j => width (k j)) t]
    exact splitLengths_flatten _
  rw [hsplit]
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    have hn : n < m := by simpa using h₂
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn]
    rw [List.getElem?_ofFn]
    simp [hn]

/-- **The entry program reads the block record** on complete tuples. -/
theorem blockEntryProgram_eq (inj : ∀ κ a a' x, decode κ a = some x → decode κ a' = some x → a = a')
    {m : ℕ} (k : Fin m → Fin kinds) (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (x : Context) (hk : kindProgram.run x = List.ofFn k)
    (entry : Program (RecordEntryQuery Context D) F.K (recordEntryQueryBits contextBits) E)
    (r : (Fin m → Fin D) → F.K) (entry_eq : ∀ z, entry.run (x, List.ofFn z) = r z) (default : Fin D)
    (t : Fin (∑ j, width (k j)) → Fin q) :
    (blockEntryProgram F contextBits width decode kindProgram entry default).run (x, List.ofFn t) =
      blockRecord (fun j => width (k j)) (fun j => decode (k j)) r t := by
  rw [blockEntryProgram_run, hk, foundCodes_ofFn]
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
    simp only [nall, Bool.false_eq_true, ↓reduceIte]
    unfold blockRecord
    simp only [ex, ↓reduceDIte]

end Programs

end SymPlGH.Evaluation.Summation
