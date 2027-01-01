module

public import SymPlGH.Evaluation.Odd.Phase.CheckEntries
public import SymPlGH.Evaluation.Odd.Record.DensityBridge2

/-!
# The checking entries as a computation on lists of naturals

Lemma 15.24.

The checking entry of a member of the canonical family (`checkEntry`) is computed from the word of pieces,
the class codes and the two basis tuples, all as lists of naturals, and fixed tables of the generators
(`CheckTables`): the class counts are compared, the source position of each target position is the
occurrence of its class of the (swapped) rank, the tuples are pulled back, the Koszul signs are parities of
counts of pairs, and the entry is the product of the table entries at the blocks of the generators
(`CheckTables.checkNat`). `checkEntry_eq_checkNat` identifies the two for the tables of a realization
(`checkTablesOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

/-- The ordered pairs `i < j` of positions below `n`, row by row. -/
def pairsBelow (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun i => (List.range n).map fun j => (i, j)).filter fun q => decide (q.1 < q.2)

/-- The number of naturals below `n` satisfying `q` as a sum of indicators. -/
theorem countProgram_range (n : ℕ) (q : ℕ → Bool) :
    (List.range n).countP q = ∑ i ∈ Finset.range n, if q i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

/-- A list sum over the range is a finset sum. -/
theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The number of ordered pairs `i < j < n` satisfying `P` as a double sum of indicators. -/
theorem length_filter_pairsBelow (n : ℕ) (P : ℕ × ℕ → Bool) :
    ((pairsBelow n).filter P).length =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j ∧ P (i, j) = true then 1 else 0 := by
  unfold pairsBelow
  rw [List.filter_filter, ← List.countP_eq_length_filter, List.countP_flatMap, sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, List.countP_map, countProgram_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [and_comm]

/-- The parity of the number of pairs below `n` satisfying `P`. -/
theorem cast_length_filter_pairsBelow (n : ℕ) (P : ℕ × ℕ → Bool) :
    (((pairsBelow n).filter P).length : ZMod 2) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j ∧ P (i, j) = true then 1 else 0 := by
  rw [length_filter_pairsBelow]
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The sign of a natural number is `-1` for odd and `1` for even. -/
theorem sgn_natCast {K : Type} [Ring K] (m : ℕ) :
    Overlap.sgn K (m : ZMod 2) = if m % 2 = 1 then -1 else 1 := by
  unfold Overlap.sgn
  have h : ((m : ZMod 2) = 0) ↔ ¬ (m % 2 = 1) := by
    rw [ZMod.natCast_eq_zero_iff m 2]
    omega
  by_cases hm : m % 2 = 1
  · have h1 : ¬ ((m : ZMod 2) = 0) := by rw [h]; exact not_not.mpr hm
    simp only [h1, hm, ↓reduceIte]
  · have h1 : (m : ZMod 2) = 0 := h.mpr hm
    simp only [h1, hm, ↓reduceIte]

/-- **The fixed tables of the checking entries**: for each generator its word and its class codes, the
pairs (piece, index) of odd parity, the generator entries at listed pairs of index lists, and the class
codes. -/
structure CheckTables (K : Type) where
  gWord : List (List ℕ)
  gCol : List (List ℕ)
  oddKeys : List (ℕ × ℕ)
  entryKeys : List (ℕ × (List ℕ × List ℕ))
  entryVal : ℕ × (List ℕ × List ℕ) → K
  codes : List ℕ

namespace CheckTables

variable {K : Type} [Field K] (T : CheckTables K)

/-- The parity of an index of a piece. -/
def par (a k : ℕ) : Bool := decide ((a, k) ∈ T.oddKeys)

/-- A generator entry (`0` off the listed keys). -/
def entry (key : ℕ × (List ℕ × List ℕ)) : K := if key ∈ T.entryKeys then T.entryVal key else 0

/-- The generator of each factor of the exponent product. -/
def seq (ks : List ℕ) : List ℕ := repSeq (List.range T.gWord.length) ks

/-- The class codes of the word of the exponent product. -/
def colW (ks : List ℕ) : List ℕ := (T.seq ks).flatMap fun i => T.gCol.getD i []

/-- The word of the exponent product. -/
def wordW (ks : List ℕ) : List ℕ := (T.seq ks).flatMap fun i => T.gWord.getD i []

/-- The class counts agree. -/
def countsOk (cl ks : List ℕ) : Bool := T.codes.all fun c => (T.colW ks).count c == cl.count c

/-- The rank of a position among the positions of its class. -/
def rankNat (cl : List ℕ) (p : ℕ) : ℕ :=
  ((List.range cl.length).filter fun j => decide (j < p) && cl.getD j 0 == cl.getD p 0).length

/-- The number of positions of the class of a position. -/
def countNat (cl : List ℕ) (p : ℕ) : ℕ :=
  ((List.range cl.length).filter fun j => cl.getD j 0 == cl.getD p 0).length

/-- The rank after the transposition variant of the classes `sw`. -/
def srankNat (sw cl : List ℕ) (p : ℕ) : ℕ :=
  if decide (cl.getD p 0 ∈ sw) && decide (2 ≤ countNat cl p) then
    (if rankNat cl p = 0 then 1 else if rankNat cl p = 1 then 0 else rankNat cl p)
  else rankNat cl p

/-- The positions of a class in a list of class codes. -/
def positions (col : List ℕ) (c : ℕ) : List ℕ :=
  (List.range col.length).filter fun i => col.getD i 0 == c

/-- The source positions of the canonical placement. -/
def ordNat (sw cl ks : List ℕ) : List ℕ :=
  (List.range cl.length).map fun p => (positions (T.colW ks) (cl.getD p 0)).getD (srankNat sw cl p) 0

/-- The pulled-back index list: `x_q = y_p` for `q = ord p`. -/
def pullNat (ord y : List ℕ) : List ℕ := (List.range ord.length).map fun q => y.getD (ord.idxOf q) 0

/-- The Koszul count of a routing: the pairs `p < p'` with `ord p' < ord p` and both indices odd. -/
def routeCount (u ord y : List ℕ) : ℕ :=
  ((pairsBelow ord.length).filter fun q => decide (ord.getD q.2 0 < ord.getD q.1 0) &&
    T.par (u.getD q.1 0) (y.getD q.1 0) && T.par (u.getD q.2 0) (y.getD q.2 0)).length

/-- The count of the sign of the operator coordinates: `∑_{i < j} p(x'_i) (p(x_j) + p(x'_j))`. -/
def densityCount (w x x' : List ℕ) : ℕ :=
  ((pairsBelow w.length).filter fun q => T.par (w.getD q.1 0) (x'.getD q.1 0) &&
      T.par (w.getD q.2 0) (x.getD q.2 0)).length +
    ((pairsBelow w.length).filter fun q => T.par (w.getD q.1 0) (x'.getD q.1 0) &&
      T.par (w.getD q.2 0) (x'.getD q.2 0)).length

/-- The lengths of the generator blocks. -/
def lens (ks : List ℕ) : List ℕ := (T.seq ks).map fun i => (T.gWord.getD i []).length

/-- The product of the generator entries at the blocks. -/
def blockProdNat (ks x x' : List ℕ) : K :=
  (((T.seq ks).zip (((T.lens ks).splitLengths x).zip ((T.lens ks).splitLengths x'))).map T.entry).prod

/-- **The checking entry from lists of naturals.** -/
def checkNat (sw u cl s s' ks : List ℕ) : K :=
  if T.countsOk cl ks then
    (if (T.routeCount u (T.ordNat sw cl ks) s + T.routeCount u (T.ordNat sw cl ks) s' +
        T.densityCount (T.wordW ks) (pullNat (T.ordNat sw cl ks) s) (pullNat (T.ordNat sw cl ks) s')) % 2 = 1
      then -1 else 1) *
      T.blockProdNat ks (pullNat (T.ordNat sw cl ks) s) (pullNat (T.ordNat sw cl ks) s')
  else 0

end CheckTables

/-- The repeated sequence commutes with mapping. -/
theorem repSeq_map {α β : Type} (f : α → β) : ∀ (l : List α) (ks : List ℕ),
    repSeq (l.map f) ks = (repSeq l ks).map f
  | [], _ => by simp [repSeq]
  | _ :: _, [] => by simp [repSeq]
  | a :: l, k :: ks => by simp [repSeq, repSeq_map f l ks, List.map_replicate]

section Shared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerShared R laws}

/-- Reading an index at `p` is reading its natural indices. -/
theorem idxAt_eq_getD : ∀ {U : List (Fin V.pieces)} (x : WordIdx V.spin U) (p : ℕ),
    VerShared.idxAt x p = (wordIdxNats x).getD p 0
  | [], _, _ => by simp [VerShared.idxAt, wordIdxNats]
  | _ :: _, _, 0 => rfl
  | _ :: _, x, p + 1 => by
    simp only [VerShared.idxAt, wordIdxNats, List.getD_cons_succ]
    exact idxAt_eq_getD x.2 p

/-- The list of naturals of a word index is the list of its entries. -/
theorem wordIdxNats_eq_map {U : List (Fin V.pieces)} (x : WordIdx V.spin U) :
    wordIdxNats x = (List.range U.length).map fun p => VerShared.idxAt x p := by
  apply List.ext_getElem
  · simp [length_wordIdxNats]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, idxAt_eq_getD, List.getD_eq_getElem _ _ h1]

/-- Pulling natural indices along a route is pulling the index. -/
theorem pullNat_eq {W U : List (Fin V.pieces)} {ord : List ℕ} (h : OrdRoute W U ord) (s : WordIdx V.spin U) :
    CheckTables.pullNat ord (wordIdxNats s) = wordIdxNats (h.pull s) := by
  unfold CheckTables.pullNat
  rw [wordIdxNats_eq_map (h.pull s), h.len, ← h.valid.len]
  refine List.map_congr_left fun q hq => ?_
  rw [h.idxAt_pull s q (List.mem_range.mp hq), idxAt_eq_getD]

end Shared

section Data

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerificationData R laws}

open VerificationData (expColours expWord repColours)
open VerShared (repWord)

/-- The expanded colours are the flattened colours of the repeated sequence. -/
theorem expColours_eq {C : Type} {letterOf : C → Fin V.pieces} :
    ∀ (gs : List (V.ColouredGen C letterOf)) (ks : List ℕ),
      expColours gs ks = (repSeq gs ks).flatMap fun g => List.ofFn g.colour
  | [], _ => by simp [expColours, repSeq]
  | _ :: _, [] => by simp [expColours, repSeq]
  | g :: gs, k :: ks => by
    simp only [expColours, repSeq, List.flatMap_append, expColours_eq gs ks]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih => simp [repColours, ih, List.replicate_succ]

/-- The expanded word is the flattened words of the repeated sequence. -/
theorem expWord_eq {C : Type} {letterOf : C → Fin V.pieces} :
    ∀ (gs : List (V.ColouredGen C letterOf)) (ks : List ℕ),
      expWord gs ks = (repSeq gs ks).flatMap fun g => g.word
  | [], _ => by simp [expWord, repSeq]
  | _ :: _, [] => by simp [expWord, repSeq]
  | g :: gs, k :: ks => by
    simp only [expWord, repSeq, List.flatMap_append, expWord_eq gs ks]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih => simp [repWord, ih, List.replicate_succ]

/-- Natural indices reading back to an index are its natural indices. -/
theorem idxOfNats_eq_some {p : ℕ} {spin : Fin p → ℕ} : ∀ {U : List (Fin p)} {a : List ℕ} {y : WordIdx spin U},
    idxOfNats U a = some y → a = wordIdxNats y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [idxOfNats] at h
  | _ :: _, [], _, h => by simp [idxOfNats] at h
  | a :: U, k :: ks, y, h => by
    simp only [idxOfNats] at h
    split_ifs at h with hk
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [wordIdxNats, idxOfNats_eq_some hr]

/-- A table over the generator indices, read along the generator sequence of an exponent list. -/
theorem flatMap_repSeq_range {α : Type} {C : Type} {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (f : V.ColouredGen C letterOf → List α) (ks : List ℕ) :
    (repSeq (List.range gens.length) ks).flatMap (fun i => (gens.map f).getD i []) =
      (repSeq gens ks).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, repSeq_map, List.flatMap_map]
  have hg : gens = (List.finRange gens.length).map gens.get := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_rhs => rw [hg, repSeq_map, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

variable {P : PhaseRecipe R laws}

/-- **The tables of a realization**: generator words and class codes, the odd pairs, the realized
generator entries at all pairs of basis tuples, and the class codes. -/
def checkTablesOf (Rz : PhaseRealization V P) {C : Type} [Fintype C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (code : C → ℕ) : CheckTables P.L'.K where
  gWord := gens.map fun g => g.word.map Fin.val
  gCol := gens.map fun g => (List.ofFn g.colour).map code
  oddKeys := (List.finRange V.pieces).flatMap fun a =>
    ((List.range (V.spin a)).filter fun k => decide (V.parity a k = 1)).map fun k => (a.val, k)
  entryKeys := (List.finRange gens.length).flatMap fun i =>
    (Finset.univ : Finset (WordIdx V.spin (gens.get i).word × WordIdx V.spin (gens.get i).word)).toList.map
      fun y => (i.val, (wordIdxNats y.1, wordIdxNats y.2))
  entryVal key := if h : key.1 < gens.length then
    natRead (Rz.omega' [] (gens[key.1]'h).word (gens[key.1]'h).state.1) key.2.1 key.2.2 else 0
  codes := (Finset.univ : Finset C).toList.map code

/-- The class codes of the transposition variant `b`. -/
def swCodes {C : Type} [Fintype C] (code : C → ℕ) (b : C → Bool) : List ℕ :=
  ((Finset.univ : Finset C).toList.filter b).map code

section Tables

variable (Rz : PhaseRealization V P) {C : Type} [Fintype C] {letterOf : C → Fin V.pieces}
  (gens : List (V.ColouredGen C letterOf)) (code : C → ℕ)

/-- The entry table of the checking tables is the natural-index reading of the generator states. -/
theorem checkTablesOf_entry (j : Fin gens.length) (a a' : List ℕ) :
    (checkTablesOf Rz gens code).entry (j.val, (a, a')) =
      natRead (Rz.omega' [] (gens.get j).word (gens.get j).state.1) a a' := by
  unfold CheckTables.entry
  split_ifs with hk
  · simp only [checkTablesOf, j.isLt, ↓reduceDIte]
    rfl
  · unfold natRead
    split
    · rename_i y y' hy hy'
      exfalso
      apply hk
      rw [idxOfNats_eq_some hy, idxOfNats_eq_some hy']
      simp only [checkTablesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        Finset.mem_toList, Finset.mem_univ]
      exact ⟨j, (y, y'), rfl⟩
    · rfl

/-- The parity table of the checking tables is the piece parity. -/
theorem checkTablesOf_par (a : Fin V.pieces) (k : ℕ) (hk : k < V.spin a) :
    (checkTablesOf Rz gens code).par a.val k = decide (V.parity a k = 1) := by
  unfold CheckTables.par
  rw [decide_eq_decide]
  simp only [checkTablesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ⟨k', ⟨-, hp⟩, ha, rfl⟩⟩
    rw [Fin.ext ha] at hp
    simpa using hp
  · intro hp
    exact ⟨a, k, ⟨hk, by simpa using hp⟩, rfl, rfl⟩

/-- The sequence table of the checking tables is the repeated sequence. -/
theorem checkTablesOf_seq (ks : List ℕ) :
    (checkTablesOf Rz gens code).seq ks = (repSeq (List.finRange gens.length) ks).map Fin.val := by
  simp only [CheckTables.seq, checkTablesOf, List.length_map]
  rw [← List.map_coe_finRange_eq_range, repSeq_map]

/-- The colour table of the checking tables is the coded expanded colours. -/
theorem checkTablesOf_colW (ks : List ℕ) :
    (checkTablesOf Rz gens code).colW ks = (expColours gens ks).map code := by
  simp only [CheckTables.colW, CheckTables.seq]
  have : (checkTablesOf Rz gens code).gWord.length = gens.length := by simp [checkTablesOf]
  rw [this]
  change (repSeq (List.range gens.length) ks).flatMap
    (fun i => (gens.map fun g => (List.ofFn g.colour).map code).getD i []) = _
  rw [flatMap_repSeq_range, expColours_eq, List.map_flatMap]

/-- The word table of the checking tables is the expanded word. -/
theorem checkTablesOf_wordW (ks : List ℕ) :
    (checkTablesOf Rz gens code).wordW ks = (expWord gens ks).map Fin.val := by
  simp only [CheckTables.wordW, CheckTables.seq]
  have : (checkTablesOf Rz gens code).gWord.length = gens.length := by simp [checkTablesOf]
  rw [this]
  change (repSeq (List.range gens.length) ks).flatMap
    (fun i => (gens.map fun g => g.word.map Fin.val).getD i []) = _
  rw [flatMap_repSeq_range, expWord_eq, List.map_flatMap]

/-- For an injective code, the counts check holds exactly when the expanded colour counts match the
    class counts. -/
theorem checkTablesOf_countsOk [DecidableEq C] (hcode : Function.Injective code) {n : ℕ} (cls : Fin n → C)
    (ks : List ℕ) :
    (checkTablesOf Rz gens code).countsOk ((List.ofFn cls).map code) ks = true ↔
      ∀ c, (expColours gens ks).count c = VerificationData.classCount cls c := by
  simp only [CheckTables.countsOk, checkTablesOf_colW, List.all_eq_true, beq_iff_eq]
  simp only [checkTablesOf, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, List.count_map_of_injective _ _ hcode, classCount_eq_count]

end Tables

section Order

variable {C : Type} [DecidableEq C] (code : C → ℕ) (hcode : Function.Injective code)

/-- The positions of a value `c` in `x :: xs` are `0` when `x = c`, followed by the positions of
    `c` in `xs` shifted by one. -/
theorem positions_cons (x : ℕ) (xs : List ℕ) (c : ℕ) :
    CheckTables.positions (x :: xs) c =
      (if x = c then [0] else []) ++ (CheckTables.positions xs c).map (· + 1) := by
  unfold CheckTables.positions
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.getD_cons_zero, beq_iff_eq, Function.comp_def, List.getD_cons_succ]
  split_ifs <;> simp

include hcode in
/-- The number of positions of the code of `c` in a coded column is the number of occurrences of
    `c`. -/
theorem length_positions_map : ∀ (col : List C) (c : C),
    (CheckTables.positions (col.map code) (code c)).length = col.count c
  | [], _ => rfl
  | x :: xs, c => by
    rw [List.map_cons, positions_cons, List.count_cons, List.length_append, List.length_map,
      length_positions_map xs c]
    by_cases h : x = c
    · subst h; simp; omega
    · have : code x ≠ code c := fun e => h (hcode e)
      simp [this, h]

include hcode in
/-- The `r`-th position of a colour in the coded list is its `r`-th index. -/
theorem getD_positions_map : ∀ (col : List C) (c : C) (r : ℕ), r < col.count c →
    (CheckTables.positions (col.map code) (code c)).getD r 0 = VerificationData.nthIndexOf col c r
  | [], _, _, h => by simp at h
  | x :: xs, c, r, h => by
    have hl := length_positions_map code hcode xs c
    rw [List.map_cons, positions_cons]
    by_cases hx : x = c
    · subst hx
      simp only [↓reduceIte, List.singleton_append]
      rw [List.count_cons_self] at h
      rcases r with _ | r
      · simp [VerificationData.nthIndexOf]
      · have hr : r < xs.count x := by omega
        simp only [List.getD_cons_succ, VerificationData.nthIndexOf, ↓reduceIte, Nat.add_one_ne_zero,
          Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ (by simp [hl, hr]), List.getElem_map,
          ← getD_positions_map xs x r hr, List.getD_eq_getElem _ _ (by simp [hl, hr])]
    · have hne : code x ≠ code c := fun e => hx (hcode e)
      rw [List.count_cons_of_ne hx] at h
      simp only [hne, ↓reduceIte, List.nil_append, VerificationData.nthIndexOf, hx]
      rw [List.getD_eq_getElem _ _ (by simp [hl, h]), List.getElem_map,
        ← getD_positions_map xs c r h, List.getD_eq_getElem _ _ (by simp [hl, h])]

omit [DecidableEq C] in
/-- Reading the coded classes at `i` gives the code of class `i`. -/
theorem getD_map_ofFn {n : ℕ} (cls : Fin n → C) (i : Fin n) :
    ((List.ofFn cls).map code).getD i.val 0 = code (cls i) := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

include hcode in
/-- Codes are equal exactly when the coded elements are. -/
theorem code_beq (a b : C) : (code a == code b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, hcode.eq_iff]

include hcode in
/-- The natural-number rank of position `i` in the coded column is its class rank. -/
theorem rankNat_eq {n : ℕ} (cls : Fin n → C) (i : Fin n) :
    CheckTables.rankNat ((List.ofFn cls).map code) i.val = VerificationData.classRank cls i := by
  unfold CheckTables.rankNat VerificationData.classRank
  simp only [List.length_map, List.length_ofFn]
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro j _
  simp only [Function.comp_apply, getD_map_ofFn, code_beq code hcode]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

include hcode in
/-- The natural-number count of the class of `i` in the coded column is its class count. -/
theorem countNat_eq {n : ℕ} (cls : Fin n → C) (i : Fin n) :
    CheckTables.countNat ((List.ofFn cls).map code) i.val = VerificationData.classCount cls (cls i) := by
  unfold CheckTables.countNat VerificationData.classCount
  simp only [List.length_map, List.length_ofFn]
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro j _
  simp only [Function.comp_apply, getD_map_ofFn, code_beq code hcode]

omit [DecidableEq C] in
include hcode in
/-- A code lies in the switch codes exactly when its element is switched. -/
theorem mem_swCodes [Fintype C] (b : C → Bool) (c : C) : code c ∈ swCodes code b ↔ b c = true := by
  simp [swCodes, hcode.eq_iff]

include hcode in
/-- The natural swapped rank is the swapped rank. -/
theorem srankNat_eq [Fintype C] {n : ℕ} (cls : Fin n → C) (b : C → Bool) (i : Fin n) :
    CheckTables.srankNat (swCodes code b) ((List.ofFn cls).map code) i.val =
      VerificationData.swappedRank cls b i := by
  unfold CheckTables.srankNat VerificationData.swappedRank
  simp only [getD_map_ofFn, rankNat_eq code hcode, countNat_eq code hcode, mem_swCodes code hcode,
    Bool.and_eq_true, decide_eq_true_eq]

end Order

section Bridge

variable (Rz : PhaseRealization V P) {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
  (gens : List (V.ColouredGen C letterOf)) (code : C → ℕ) (hcode : Function.Injective code)

include hcode in
/-- The natural order of the checking tables is the canonical order. -/
theorem checkTablesOf_ordNat {n : ℕ} (cls : Fin n → C) (nb : (Fin gens.length → ℕ) × (C → Bool))
    (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = VerificationData.classCount cls c) :
    (checkTablesOf Rz gens code).ordNat (swCodes code nb.2) ((List.ofFn cls).map code) (List.ofFn nb.1) =
      canonicalOrd gens cls nb := by
  unfold CheckTables.ordNat canonicalOrd
  rw [checkTablesOf_colW, List.length_map, List.length_ofFn, ← List.map_coe_finRange_eq_range, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, getD_map_ofFn, srankNat_eq code hcode]
  apply getD_positions_map code hcode
  rw [hc]
  exact VerificationData.swappedRank_lt cls nb.2 i

/-- Decoding the decision of `z = 1` returns `z`. -/
theorem zmod_two_ite (z : ZMod 2) : (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by
  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases this z with rfl | rfl <;> decide

omit [DecidableEq C] in
/-- The degree of an index at `p` is the parity table entry. -/
theorem degAt_eq_par {U : List (Fin V.pieces)} (y : WordIdx V.spin U) (p : ℕ) (hp : p < U.length) :
    VerShared.degAt y p =
      if (checkTablesOf Rz gens code).par ((U.map Fin.val).getD p 0) ((wordIdxNats y).getD p 0) then 1 else 0 := by
  rw [VerShared.degAt_eq y p hp, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    ← idxAt_eq_getD, checkTablesOf_par Rz gens code _ _ (VerShared.idxAt_lt y p hp), zmod_two_ite]

omit [DecidableEq C] in
/-- The route exponent is the parity of the route count. -/
theorem routeExp_eq_routeCount {U : List (Fin V.pieces)} (ord : List ℕ) (hl : ord.length = U.length)
    (y : WordIdx V.spin U) :
    VerShared.routeExp U (fun p => ord.getD p 0) y =
      ((checkTablesOf Rz gens code).routeCount (U.map Fin.val) ord (wordIdxNats y) : ZMod 2) := by
  unfold VerShared.routeExp CheckTables.routeCount
  rw [cast_length_filter_pairsBelow, hl]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [degAt_eq_par Rz gens code y i hi, degAt_eq_par Rz gens code y j hj]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all
  omega

end Bridge

/-- The sum of a zipped list of values in `ZMod 2` as a sum over positions. -/
theorem sum_zipWith_eq {α β : Type} [Zero α] [Zero β] (f : α → β → ZMod 2) : ∀ (ps : List α) (ps' : List β),
    ps.length = ps'.length →
      (List.zipWith f ps ps').sum = ∑ j ∈ Finset.range ps.length, f (ps.getD j 0) (ps'.getD j 0)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, p' :: ps', h => by
    simp only [List.length_cons, add_left_inj] at h
    rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_eq f ps ps' h, List.length_cons,
      Finset.sum_range_succ']
    simp [add_comm]

/-- The density exponent as a double sum. -/
theorem densityExponent_eq_sum : ∀ (ps ps' : List (ZMod 2)), ps.length = ps'.length →
    Overlap.densityExponent ps ps' = ∑ i ∈ Finset.range ps.length, ∑ j ∈ Finset.range ps.length,
      if i < j then ps'.getD i 0 * (ps.getD j 0 + ps'.getD j 0) else 0
  | [], [], _ => by simp [Overlap.densityExponent]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, p' :: ps', h => by
    simp only [List.length_cons, add_left_inj] at h
    rw [Overlap.densityExponent, densityExponent_eq_sum ps ps' h,
      sum_zipWith_eq (fun r r' => p' * (r + r')) ps ps' h, List.length_cons, Finset.sum_range_succ']
    simp only [Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, add_lt_add_iff_right,
      Nat.not_lt_zero, ↓reduceIte, add_zero, Nat.zero_lt_succ]
    rw [add_comm]

section Final

variable (Rz : PhaseRealization V P) {C : Type} [Fintype C] {letterOf : C → Fin V.pieces}
  (gens : List (V.ColouredGen C letterOf)) (code : C → ℕ)

/-- The letter parity at `i` is `1` when the parity table marks the letter and index at `i` as odd,
    and `0` otherwise. -/
theorem getD_letterParities {W : List (Fin V.pieces)} (x : WordIdx V.spin W) (i : ℕ) (hi : i < W.length) :
    (Overlap.letterParities (pieceSites V.spin V.parity) W (wordIdxNats x)).getD i 0 =
      if (checkTablesOf Rz gens code).par ((W.map Fin.val).getD i 0) ((wordIdxNats x).getD i 0) then 1 else 0 := by
  unfold Overlap.letterParities
  rw [List.getD_eq_getElem _ _ (by simp [length_wordIdxNats, hi]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have hx : (wordIdxNats x)[i]'(by simp [length_wordIdxNats, hi]) = VerShared.idxAt x i := by
    rw [idxAt_eq_getD, List.getD_eq_getElem]
  rw [hx, ← idxAt_eq_getD, checkTablesOf_par Rz gens code _ _ (VerShared.idxAt_lt x i hi), zmod_two_ite]

/-- The sign exponent of the spinor density is the density count. -/
theorem signExp_eq_densityCount {W : List (Fin V.pieces)} (x x' : WordIdx V.spin W) :
    spinorDensity.signExp (siteIdx (parity := V.parity) x x') =
      ((checkTablesOf Rz gens code).densityCount (W.map Fin.val) (wordIdxNats x) (wordIdxNats x') : ZMod 2) := by
  rw [← densityExponent_eq_signExp, densityVector_left_eq, densityVector_right_eq, rowOf_siteIdx, colOf_siteIdx,
    densityExponent_eq_sum _ _ (by simp [Overlap.letterParities, length_wordIdxNats])]
  unfold CheckTables.densityCount
  rw [Nat.cast_add, cast_length_filter_pairsBelow, cast_length_filter_pairsBelow, ← Finset.sum_add_distrib]
  have hl : (Overlap.letterParities (pieceSites V.spin V.parity) W (wordIdxNats x)).length = W.length := by
    simp [Overlap.letterParities, length_wordIdxNats]
  rw [hl, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [getD_letterParities Rz gens code x j hj, getD_letterParities Rz gens code x' i hi,
    getD_letterParities Rz gens code x' j hj]
  simp only [Bool.and_eq_true]
  split_ifs <;> simp_all

/-- The natural block product is the block product of the repeated generators. -/
theorem blockProdNat_eq (ks x x' : List ℕ) :
    (checkTablesOf Rz gens code).blockProdNat ks x x' = Rz.blockProd (repSeq gens ks) x x' := by
  have hg : gens = (List.finRange gens.length).map gens.get := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hlen : (checkTablesOf Rz gens code).lens ks = (repSeq gens ks).map fun g => g.word.length := by
    unfold CheckTables.lens
    rw [checkTablesOf_seq, List.map_map]
    conv_rhs => rw [hg, repSeq_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, checkTablesOf]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.length_map]
    rfl
  unfold CheckTables.blockProdNat PhaseRealization.blockProd
  rw [hlen, checkTablesOf_seq]
  generalize (List.map (fun g => g.word.length) (repSeq gens ks)).splitLengths x = A
  generalize (List.map (fun g => g.word.length) (repSeq gens ks)).splitLengths x' = A'
  conv_rhs => rw [hg, repSeq_map]
  rw [List.zip_map_left, List.zip_map_left, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  exact checkTablesOf_entry Rz gens code t.1 t.2.1 t.2.2

end Final

/-- **The checking entry is computed from lists of naturals** (Lemma 15.24): for
the tables of the realization, the checking entry of a member at `(s, s')` is `checkNat` of the swapped
class codes, the word of pieces, the class codes, the two index lists and the exponent list. -/
theorem checkEntry_eq_checkNat (D : RealizationData V P) {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (code : C → ℕ) (hcode : Function.Injective code)
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (hcls : ∀ i, letterOf (cls i) = U.get i)
    (nb : (Fin gens.length → ℕ) × (C → Bool)) (s s' : WordIdx V.spin U) :
    checkEntry D.toPhaseRealization gens U cls nb s s' =
      (checkTablesOf D.toPhaseRealization gens code).checkNat (swCodes code nb.2) (U.map Fin.val)
        ((List.ofFn cls).map code) (wordIdxNats s) (wordIdxNats s') (List.ofFn nb.1) := by
  unfold CheckTables.checkNat
  by_cases hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = VerificationData.classCount cls c
  · have hok := (checkTablesOf_countsOk D.toPhaseRealization gens code hcode cls _).mpr hc
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (canonicalPlacement_isSome gens U cls hcls nb hc)
    have h := ordRoute_of_placement gens U cls nb hm
    rw [D.checkEntry_eq gens hgens U cls nb m hm h s s']
    simp only [hok, ↓reduceIte]
    rw [checkTablesOf_ordNat D.toPhaseRealization gens code hcode cls nb hc, pullNat_eq h s, pullNat_eq h s',
      blockProdNat_eq, routeExp_eq_routeCount D.toPhaseRealization gens code _ h.len s,
      routeExp_eq_routeCount D.toPhaseRealization gens code _ h.len s',
      signExp_eq_densityCount D.toPhaseRealization gens code, checkTablesOf_wordW, ← Nat.cast_add,
      ← Nat.cast_add, sgn_natCast]
  · have hnone : V.canonicalPlacement U cls gens nb = none := by
      obtain ⟨n, b⟩ := nb
      unfold VerificationData.canonicalPlacement
      simp only [hc, ↓reduceIte]
    have hok : (checkTablesOf D.toPhaseRealization gens code).countsOk ((List.ofFn cls).map code)
        (List.ofFn nb.1) = false := by
      cases h : (checkTablesOf D.toPhaseRealization gens code).countsOk ((List.ofFn cls).map code)
        (List.ofFn nb.1)
      · rfl
      · exact absurd ((checkTablesOf_countsOk D.toPhaseRealization gens code hcode cls _).mp h) hc
    unfold checkEntry
    rw [hnone, hok]
    rfl

end Data

end SymPlGH.Evaluation.Odd.Record
