module

public import SymPlGH.Paper.RealHadamard.PrefixSumsCode
public import SymPlGH.Complexity.Structured.IntegerListSum
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListNatMember
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Prefix sums in polynomial time

The prefix sums of the free `H` sum, read in reverse elimination order, as a structured
program on the codes of `PrefixSumsCode`: the edge list, the shores, the coded steps of a run,
the number of steps of the initial segment, the colours read and the unread present vertices.
The program replays the representatives and deleted edge occurrences of the segment, forms
the at most `q²` completions at the unread vertices, multiplies the signs of the remaining
edge factors for each, adds them, and multiplies by `q^(r+c)`.

`prefixSumProgram_run_eq` identifies its output with the prefix sum for every legal run, and
`prefixSum_polytime` is the polynomial-time statement (Section 49: every prefix
sum is efficient).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement SymPlGH.Paper.Example

noncomputable section

abbrev PrefixSumsProgram.N := natBitEncoding
open PrefixSumsProgram
abbrev B_prefixSumsProgram := boolBitEncoding
abbrev PrefixSumsProgram.Z := intBitEncoding
abbrev PrefixSumsProgram.L {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev PrefixSumsProgram.P {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b

/-- The encoding of a coded step. -/
abbrev stepCodeEncoding : BitEncoding StepCode := P N (P N (P N (P N (P N N))))

abbrev PrefixSumsProgram.S := stepCodeEncoding

/-- First component of a pair-valued program. -/
abbrev PrefixSumsProgram.fstP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I α IE A := (projectFirst A Bt).comp p

/-- Second component of a pair-valued program. -/
abbrev PrefixSumsProgram.sndP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I β IE Bt := (projectSecond A Bt).comp p

/-! ### Representatives -/

/-- One coded relabelling step. -/
def relabelStepProgram : Program (ℕ × StepCode) ℕ (P N S) N := by
  let x : Program _ ℕ (P N S) N := projectFirst N S
  let s : Program _ StepCode (P N S) S := projectSecond N S
  let tag := fstP s
  let u := fstP (sndP (sndP s))
  let v := fstP (sndP (sndP (sndP s)))
  let isTwo := equal.comp (tag.fanout (constant (P N S) N 2))
  let isV := equal.comp (x.fanout v)
  let both := (ofFiniteDomain (P B_prefixSumsProgram B_prefixSumsProgram) B_prefixSumsProgram fun p : Bool × Bool => p.1 && p.2).comp
    (isTwo.fanout isV)
  exact ((selectByBool N).comp (both.fanout (u.fanout x))).transport
    (fun p => relabelStep p.1 p.2) (by
      rintro ⟨x, t, z, u, v, e, f⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, equal_run, constant_run, ofFiniteDomain_run, selectByBool_run,
        relabelStep]
      by_cases h1 : t = 2 <;> by_cases h2 : x = v <;> simp [h1, h2])

theorem relabel_foldl (l : List StepCode) :
    ∀ y : ℕ, l.foldl relabelStep y = y ∨ ∃ s ∈ l, l.foldl relabelStep y = s.2.2.1 := by
  induction l with
  | nil => intro y; exact Or.inl rfl
  | cons s l ih =>
    intro y
    rw [List.foldl_cons]
    have hs : relabelStep y s = s.2.2.1 ∨ relabelStep y s = y := by
      unfold relabelStep
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ih (relabelStep y s) with h | ⟨t, ht, h⟩
    · rcases hs with h' | h'
      · exact Or.inr ⟨s, List.mem_cons_self, h.trans h'⟩
      · exact Or.inl (h.trans h')
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩

theorem relabel_prefixBound :
    IntermediateStateSizeBound N S (fun p : ℕ × StepCode => relabelStep p.1 p.2)
      (monomialMajorant 1 1) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval, pow_one, one_mul]
  change N.size (consumed.foldl relabelStep initial) ≤ _
  rcases relabel_foldl consumed initial with h | ⟨s, hs, h⟩
  · rw [h]
    simp only [inputEncoding, prodBitEncoding_size]
    omega
  · rw [h]
    have hmem : s ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hs
    have hle := entrySize_le_inputSize N S initial hmem
    simp only [S, stepCodeEncoding, P, prodBitEncoding_size, inputEncoding] at hle ⊢
    omega

/-- The representative of a vertex after the coded steps. -/
def codeRepProgram : Program (ℕ × List StepCode) ℕ (P N (L S)) N :=
  (threadedListFold N S relabelStepProgram 1 1 relabel_prefixBound).transport
    (fun p => codeRep p.2 p.1) (fun _ => rfl)

@[simp] theorem codeRepProgram_run (x : ℕ) (codes : List StepCode) :
    codeRepProgram.run (x, codes) = codeRep codes x := rfl

/-! ### Deleted edge occurrences -/

/-- The edge occurrences deleted by one coded step. -/
def stepGoneProgram : Program StepCode (List ℕ) S (L N) := by
  let s := Program.identity S
  let tag := fstP s
  let e₁ := fstP (sndP (sndP (sndP (sndP s))))
  let e₂ := sndP (sndP (sndP (sndP (sndP s))))
  let isOne := equal.comp (tag.fanout (constant S N 1))
  let pair := (consFramedList N).comp (e₁.fanout ((singletonFramedList N).comp e₂))
  exact ((selectByBool (L N)).comp (isOne.fanout ((constant S (L N) []).fanout pair))).transport
    stepGone (by
      rintro ⟨t, z, u, v, e, f⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, Program.identity_run, equal_run, constant_run, selectByBool_run,
        consFramedList_run, singletonFramedList_run, stepGone]
      by_cases h : t = 1 <;> simp [h])

/-- The edge occurrences deleted by the coded steps. -/
def goneProgram : Program (List StepCode) (List ℕ) (L S) (L N) :=
  ((flattenFramedList N).comp (mapFramedList stepGoneProgram)).transport codeGone (by
    intro codes
    simp only [Program.comp_run, flattenFramedList_run, mapFramedList_run, codeGone]
    rw [List.flatMap_def]
    rfl)

@[simp] theorem goneProgram_run (codes : List StepCode) :
    goneProgram.run codes = codeGone codes := rfl

/-! ### The power `q^(r+c)` -/

variable {q : ℕ}

/-- One step of the power: multiply by `q` at a menu. -/
def powStep (q : ℕ) (p : ℕ × StepCode) : ℕ := if p.2.1 = 0 then p.1 else q * p.1

/-- One step of the power as a program. -/
def powStepProgram (q : ℕ) : Program (ℕ × StepCode) ℕ (P N S) N := by
  let acc : Program _ ℕ (P N S) N := projectFirst N S
  let tag := fstP (projectSecond N S)
  let isZero := equal.comp (tag.fanout (constant (P N S) N 0))
  let times := multiplication.comp ((constant (P N S) N q).fanout acc)
  exact ((selectByBool N).comp (isZero.fanout (acc.fanout times))).transport (powStep q) (by
    rintro ⟨a, t, rest⟩
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, equal_run, constant_run, multiplication_run, selectByBool_run, powStep]
    by_cases h : t = 0 <;> simp [h])

theorem powStep_foldl (l : List StepCode) :
    ∀ a : ℕ, l.foldl (fun x s => powStep q (x, s)) a = a * q ^ codeCount l := by
  induction l with
  | nil => intro a; simp [codeCount]
  | cons s l ih =>
    intro a
    rw [List.foldl_cons, ih]
    simp only [powStep, codeCount, List.map_cons, List.sum_cons, stepCount]
    by_cases h : s.1 = 0
    · simp [h]
    · simp only [h, ite_false]
      ring

theorem codeCount_le_length (l : List StepCode) : codeCount l ≤ l.length := by
  unfold codeCount
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, stepCount]
    split_ifs <;> omega

theorem powStep_prefixBound (q : ℕ) :
    IntermediateStateSizeBound N S (powStep q) (monomialMajorant (Nat.size q + 3) 1) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval, pow_one]
  change N.size (consumed.foldl (fun x s => powStep q (x, s)) initial) ≤ _
  rw [powStep_foldl]
  have hmul := natBitEncoding_size_mul_le initial (q ^ codeCount consumed)
  have hpow := natBitEncoding_size_pow_le q (codeCount consumed)
  have hcount : codeCount consumed ≤ entries.length := by
    have h1 : codeCount consumed ≤ consumed.length := codeCount_le_length consumed
    have h2 : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hentries := entriesLength_le_inputSize N S initial entries
  have hsize : N.size initial ≤ (inputEncoding N S).size (initial, entries) := by
    simp only [inputEncoding, prodBitEncoding_size]; omega
  have hcq : codeCount consumed * Nat.size q ≤
      Nat.size q * ((inputEncoding N S).size (initial, entries) + 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- `q^(r+c)` for the coded steps. -/
def powerProgram (q : ℕ) : Program (List StepCode) ℕ (L S) N :=
  ((threadedListFold N S (powStepProgram q) (Nat.size q + 3) 1 (powStep_prefixBound q)).comp
    ((constant (L S) N 1).fanout (Program.identity (L S)))).transport
    (fun codes => q ^ codeCount codes) (by
      intro codes
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, constant_run,
        Program.identity_run]
      change codes.foldl (fun x s => (powStepProgram q).run (x, s)) 1 = _
      exact (powStep_foldl codes 1).trans (one_mul _))

@[simp] theorem powerProgram_run (codes : List StepCode) :
    (powerProgram q).run codes = q ^ codeCount codes := rfl

/-! ### Edge factors as signed units -/

/-- A value in `{-1, 0, 1}` as the pair (is zero, is negative). -/
def unitCode (z : ℤ) : Bool × Bool := (decide (z = 0), decide (z < 0))

/-- The value of a signed unit. -/
def unitValue (c : Bool × Bool) : ℤ := if c.1 then 0 else if c.2 then -1 else 1

/-- The product of two signed units. -/
def unitMul (c : (Bool × Bool) × (Bool × Bool)) : Bool × Bool :=
  (c.1.1 || c.2.1, (c.1.2 != c.2.2) && !(c.1.1 || c.2.1))

/-- The values `-1`, `0`, `1`. -/
def IsUnitValue (z : ℤ) : Prop := z = -1 ∨ z = 0 ∨ z = 1

theorem unitMul_unitCode {a b : ℤ} (ha : IsUnitValue a) (hb : IsUnitValue b) :
    unitMul (unitCode a, unitCode b) = unitCode (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

theorem IsUnitValue.mul {a b : ℤ} (ha : IsUnitValue a) (hb : IsUnitValue b) :
    IsUnitValue (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [IsUnitValue]

theorem unitValue_unitCode {a : ℤ} (ha : IsUnitValue a) : unitValue (unitCode a) = a := by
  rcases ha with rfl | rfl | rfl <;> decide

theorem unit_foldl (l : List ℤ) (hl : ∀ z ∈ l, IsUnitValue z) :
    ∀ a : ℤ, IsUnitValue a →
      (l.map unitCode).foldl (fun c d => unitMul (c, d)) (unitCode a) = unitCode (a * l.prod) := by
  induction l with
  | nil => intro a _; simp
  | cons z l ih =>
    intro a ha
    have hz := hl z List.mem_cons_self
    rw [List.map_cons, List.foldl_cons, unitMul_unitCode ha hz,
      ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) _ (ha.mul hz), List.prod_cons, mul_assoc]

theorem unit_prefixBound :
    IntermediateStateSizeBound (P B_prefixSumsProgram B_prefixSumsProgram) (P B_prefixSumsProgram B_prefixSumsProgram) unitMul (monomialMajorant 8 0) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant_eval, pow_zero, mul_one, prodBitEncoding_size,
    boolBitEncoding_size]
  omega

/-- The product of a list of signed units. -/
def unitProductProgram : Program (List (Bool × Bool)) (Bool × Bool) (L (P B_prefixSumsProgram B_prefixSumsProgram)) (P B_prefixSumsProgram B_prefixSumsProgram) :=
  (threadedListFold (P B_prefixSumsProgram B_prefixSumsProgram) (P B_prefixSumsProgram B_prefixSumsProgram) (ofFiniteDomain (P (P B_prefixSumsProgram B_prefixSumsProgram) (P B_prefixSumsProgram B_prefixSumsProgram)) (P B_prefixSumsProgram B_prefixSumsProgram) unitMul) 8 0
    unit_prefixBound).comp
    ((constant (L (P B_prefixSumsProgram B_prefixSumsProgram)) (P B_prefixSumsProgram B_prefixSumsProgram) (false, false)).fanout (Program.identity (L (P B_prefixSumsProgram B_prefixSumsProgram))))

@[simp] theorem unitProductProgram_run (l : List (Bool × Bool)) :
    unitProductProgram.run l = l.foldl (fun c d => unitMul (c, d)) (false, false) := rfl

variable {H : Matrix (Fin q) (Fin q) ℤ}

/-- The index pairs of `H`. -/
def indexPairs (q : ℕ) : List (ℕ × ℕ) :=
  (List.range q).flatMap fun i => (List.range q).map fun j => (i, j)

/-- The signed unit of `H(i, j)`, by table lookup. -/
def entryUnitProgram (H : Matrix (Fin q) (Fin q) ℤ) : Program (ℕ × ℕ) (Bool × Bool) (P N N)
    (P B_prefixSumsProgram B_prefixSumsProgram) :=
  fixedFiniteValueTableProgram (P N N) (P B_prefixSumsProgram B_prefixSumsProgram) (indexPairs q)
    (fun p => unitCode (hEntry H p.1 p.2)) (true, false)

theorem entryUnitProgram_run (i j : ℕ) :
    (entryUnitProgram H).run (i, j) = unitCode (hEntry H i j) := by
  by_cases h : (i, j) ∈ indexPairs q
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ h
  · have hij : ¬ (i < q ∧ j < q) := by
      intro hij
      exact h (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hij.1,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hij.2, rfl⟩⟩)
    rw [entryUnitProgram, fixedFiniteValueTableProgram_run]
    have hidx : (indexPairs q).idxOf (i, j) = (indexPairs q).length :=
      List.idxOf_eq_length h
    rw [hidx]
    simp [hEntry, hij, unitCode]

/-- The context of an edge factor: the coded steps, the deleted edge occurrences, the shores
and the colours. -/
abbrev EdgeContext := (List StepCode × List ℕ) × (List Bool × List ℕ)

abbrev PrefixSumsProgram.CE : BitEncoding EdgeContext := P (P (L S) (L N)) (P (L B_prefixSumsProgram) (L N))

abbrev PrefixSumsProgram.EE : BitEncoding (ℕ × (ℕ × ℕ)) := P N (P N N)

/-- The signed unit of an indexed edge occurrence in a context, with the deleted edge
occurrences given. -/
def edgeUnit (H : Matrix (Fin q) (Fin q) ℤ) (p : (ℕ × (ℕ × ℕ)) × EdgeContext) : Bool × Bool :=
  unitCode (if p.1.1 ∈ p.2.1.2 then 1
    else codeFactor H p.2.2.1 p.2.2.2 (codeRep p.2.1.1 p.1.2.1) (codeRep p.2.1.1 p.1.2.2))

/-- The signed unit of an indexed edge occurrence as a program. -/
def edgeUnitProgram (H : Matrix (Fin q) (Fin q) ℤ) :
    Program ((ℕ × (ℕ × ℕ)) × EdgeContext) (Bool × Bool) (P EE CE) (P B_prefixSumsProgram B_prefixSumsProgram) := by
  let e : Program _ (ℕ × (ℕ × ℕ)) (P EE CE) EE := projectFirst EE CE
  let c : Program _ EdgeContext (P EE CE) CE := projectSecond EE CE
  let i := fstP e
  let s := fstP (sndP e)
  let t := sndP (sndP e)
  let codes := fstP (fstP c)
  let gone := sndP (fstP c)
  let sides := fstP (sndP c)
  let col := sndP (sndP c)
  let isGone := natMemberProgram.comp (i.fanout gone)
  let x := codeRepProgram.comp (s.fanout codes)
  let y := codeRepProgram.comp (t.fanout codes)
  let sd := (selectFramedListGetD B_prefixSumsProgram false).comp (x.fanout sides)
  let cx := (selectFramedListGetD N 0).comp (x.fanout col)
  let cy := (selectFramedListGetD N 0).comp (y.fanout col)
  let pair := (selectByBool (P N N)).comp (sd.fanout ((cy.fanout cx).fanout (cx.fanout cy)))
  let unit := (entryUnitProgram H).comp pair
  exact ((selectByBool (P B_prefixSumsProgram B_prefixSumsProgram)).comp
    (isGone.fanout ((constant (P EE CE) (P B_prefixSumsProgram B_prefixSumsProgram) (false, false)).fanout unit))).transport
    (edgeUnit H) (by
      rintro ⟨⟨i, s, t⟩, ⟨codes, gone⟩, sides, col⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, selectByBool_run, natMemberProgram_run,
        codeRepProgram_run, selectFramedListGetD_run, edgeUnit, codeFactor,
        List.getD_eq_getElem?_getD]
      by_cases hg : i ∈ gone <;>
        cases hsd : (sides[codeRep codes s]?.getD false) <;>
          simp [hg, unitCode, entryUnitProgram_run])

/-- The product over the indexed edge occurrences, for one colour list. -/
def productProgram (H : Matrix (Fin q) (Fin q) ℤ) :
    Program (List ℕ × ((List (ℕ × ℕ) × List StepCode) × (List ℕ × List Bool))) ℤ
      (P (L N) (P (P (L (P N N)) (L S)) (P (L N) (L B_prefixSumsProgram)))) Z := by
  let IE := P (L N) (P (P (L (P N N)) (L S)) (P (L N) (L B_prefixSumsProgram)))
  let col : Program _ (List ℕ) IE (L N) := projectFirst _ _
  let rest := projectSecond (L N) (P (P (L (P N N)) (L S)) (P (L N) (L B_prefixSumsProgram)))
  let edges := fstP (fstP rest)
  let codes := sndP (fstP rest)
  let gone := fstP (sndP rest)
  let sides := sndP (sndP rest)
  let ctx : Program _ EdgeContext IE CE := (codes.fanout gone).fanout (sides.fanout col)
  let indexed := (enumerateFramedList (P N N)).comp edges
  let attached := (attachRetainedToFramedList EE CE).comp (indexed.fanout ctx)
  let units := (mapFramedList (edgeUnitProgram H)).comp attached
  let prod := unitProductProgram.comp units
  exact ((ofFiniteDomain (P B_prefixSumsProgram B_prefixSumsProgram) Z unitValue).comp prod).transport
    (fun p => unitValue ((((p.2.1.1.mapIdx fun i e => (i, e)).map fun e =>
        edgeUnit H (e, ((p.2.1.2, p.2.2.1), (p.2.2.2, p.1))))).foldl
          (fun c d => unitMul (c, d)) (false, false))) (by
      rintro ⟨col, ⟨edges, codes⟩, gone, sides⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, ofFiniteDomain_run, unitProductProgram_run, mapFramedList_run,
        attachRetainedToFramedList_run, enumerateFramedList_run, List.map_map]
      rfl)

theorem codeFactor_isUnit (hH : IsRealHadamard H) (sides : List Bool) (col : List ℕ) (x y : ℕ) :
    IsUnitValue (codeFactor H sides col x y) := by
  have h : ∀ i j : ℕ, IsUnitValue (hEntry H i j) := by
    intro i j
    unfold hEntry
    split_ifs with hij
    · rcases hH.entry ⟨i, hij.1⟩ ⟨j, hij.2⟩ with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
  unfold codeFactor
  split_ifs
  · exact h _ _
  · exact h _ _

theorem productProgram_run (hH : IsRealHadamard H) (edges : List (ℕ × ℕ)) (sides : List Bool)
    (codes : List StepCode) (col : List ℕ) :
    (productProgram H).run (col, ((edges, codes), (codeGone codes, sides))) =
      codeProduct H edges sides codes col := by
  rw [productProgram, Program.transport_run]
  simp only
  have hl : ∀ z ∈ (edges.mapIdx fun i e => (i, e)).map (codeEdgeFactor H sides codes col),
      IsUnitValue z := by
    intro z hz
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
    unfold codeEdgeFactor
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact codeFactor_isUnit hH _ _ _ _
  have hmap : ((edges.mapIdx fun i e => (i, e)).map fun e =>
      edgeUnit H (e, ((codes, codeGone codes), (sides, col)))) =
      ((edges.mapIdx fun i e => (i, e)).map (codeEdgeFactor H sides codes col)).map unitCode := by
    rw [List.map_map]
    rfl
  rw [hmap, show ((false, false) : Bool × Bool) = unitCode 1 from rfl,
    unit_foldl _ hl 1 (Or.inr (Or.inr rfl)), one_mul, unitValue_unitCode]
  · rfl
  · exact List.prod_induction IsUnitValue (fun a b ha hb => IsUnitValue.mul ha hb)
      (Or.inr (Or.inr rfl)) hl

/-! ### Completions -/

/-- The completions, by the number of unread vertices. -/
theorem completions_eq_select (col unread : List ℕ) :
    completions q col unread =
      if unread.length = 0 then [col]
      else if unread.length = 1 then (List.range q).map fun d => col.set (unread.getD 0 0) d
      else if unread.length = 2 then
        ((indexPairs q).map fun p => (col.set (unread.getD 0 0) p.1).set (unread.getD 1 0) p.2)
      else [] := by
  match unread with
  | [] => rfl
  | [u] => rfl
  | [u, w] =>
    simp only [completions, List.length_cons, List.length_nil, indexPairs, List.map_flatMap,
      List.map_map]
    rfl
  | _ :: _ :: _ :: _ => simp [completions]

/-- The completions as a program. -/
def completionsProgram (q : ℕ) :
    Program (List ℕ × List ℕ) (List (List ℕ)) (P (L N) (L N)) (L (L N)) := by
  let IE := P (L N) (L N)
  let col : Program _ (List ℕ) IE (L N) := projectFirst _ _
  let unread : Program _ (List ℕ) IE (L N) := projectSecond _ _
  let len := (lengthFramedList N).comp unread
  let u₀ := (selectFramedListGetD N 0).comp ((constant IE N 0).fanout unread)
  let u₁ := (selectFramedListGetD N 0).comp ((constant IE N 1).fanout unread)
  let c₀ := (singletonFramedList (L N)).comp col
  let set₁ : Program (ℕ × (List ℕ × ℕ)) (List ℕ) (P N (P (L N) N)) (L N) :=
    (setFramedList N).comp
      (((sndP (projectSecond N (P (L N) N))).fanout (projectFirst N (P (L N) N))).fanout
        (fstP (projectSecond N (P (L N) N))))
  let c₁ := (mapFramedList set₁).comp ((attachRetainedToFramedList N (P (L N) N)).comp
    ((constant IE (L N) (List.range q)).fanout (col.fanout u₀)))
  let RE := P (L N) (P N N)
  let set₂ : Program ((ℕ × ℕ) × (List ℕ × (ℕ × ℕ))) (List ℕ) (P (P N N) RE) (L N) := by
    let d := fstP (projectFirst (P N N) RE)
    let c := sndP (projectFirst (P N N) RE)
    let cl := fstP (projectSecond (P N N) RE)
    let a := fstP (sndP (projectSecond (P N N) RE))
    let b := sndP (sndP (projectSecond (P N N) RE))
    let first := (setFramedList N).comp ((a.fanout d).fanout cl)
    exact (setFramedList N).comp ((b.fanout c).fanout first)
  let c₂ := (mapFramedList set₂).comp ((attachRetainedToFramedList (P N N) RE).comp
    ((constant IE (L (P N N)) (indexPairs q)).fanout (col.fanout (u₀.fanout u₁))))
  let is₀ := equal.comp (len.fanout (constant IE N 0))
  let is₁ := equal.comp (len.fanout (constant IE N 1))
  let is₂ := equal.comp (len.fanout (constant IE N 2))
  let sel₂ := (selectByBool (L (L N))).comp (is₂.fanout (c₂.fanout (constant IE (L (L N)) [])))
  let sel₁ := (selectByBool (L (L N))).comp (is₁.fanout (c₁.fanout sel₂))
  let sel₀ := (selectByBool (L (L N))).comp (is₀.fanout (c₀.fanout sel₁))
  exact sel₀.transport (fun p => completions q p.1 p.2) (by
    rintro ⟨col, unread⟩
    rw [completions_eq_select]
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, constant_run, selectByBool_run, equal_run, lengthFramedList_run,
      selectFramedListGetD_run, singletonFramedList_run, mapFramedList_run,
      attachRetainedToFramedList_run, List.map_map,
      List.getD_eq_getElem?_getD, decide_eq_true_eq]
    rfl)

@[simp] theorem completionsProgram_run (col unread : List ℕ) :
    (completionsProgram q).run (col, unread) = completions q col unread := rfl

/-! ### The prefix sum -/

/-- The input of a prefix sum: the edge list and shores, and the coded steps, the length of
the initial segment, the colours read and the unread present vertices. -/
abbrev PrefixInput := (List (ℕ × ℕ) × List Bool) × (List StepCode × (ℕ × (List ℕ × List ℕ)))

/-- The encoding of a prefix-sum input. -/
abbrev prefixInputEncoding : BitEncoding PrefixInput :=
  P (P (L (P N N)) (L B_prefixSumsProgram)) (P (L S) (P N (P (L N) (L N))))

/-- **The prefix sum as a structured program.** -/
def prefixSumProgram (hH : IsRealHadamard H) : Program PrefixInput ℤ prefixInputEncoding Z := by
  let IE := prefixInputEncoding
  let edges := fstP (projectFirst (P (L (P N N)) (L B_prefixSumsProgram)) (P (L S) (P N (P (L N) (L N)))))
  let sides := sndP (projectFirst (P (L (P N N)) (L B_prefixSumsProgram)) (P (L S) (P N (P (L N) (L N)))))
  let rest := projectSecond (P (L (P N N)) (L B_prefixSumsProgram)) (P (L S) (P N (P (L N) (L N))))
  let codes := fstP rest
  let k := fstP (sndP rest)
  let col := fstP (sndP (sndP rest))
  let unread := sndP (sndP (sndP rest))
  let codesK := (takeFramedList S).comp (k.fanout codes)
  let gone := goneProgram.comp codesK
  let comps := (completionsProgram q).comp (col.fanout unread)
  let ctx := (edges.fanout codesK).fanout (gone.fanout sides)
  let prods := (mapFramedList (productProgram H)).comp
    ((attachRetainedToFramedList (L N) (P (P (L (P N N)) (L S)) (P (L N) (L B_prefixSumsProgram)))).comp
      (comps.fanout ctx))
  let total := integerListSum.comp prods
  let pow := naturalToInteger.comp ((powerProgram q).comp codesK)
  exact (integerMultiplication.comp (pow.fanout total)).transport
    (fun x => codePrefixValue H x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (by
      rintro ⟨⟨edges, sides⟩, codes, k, col, unread⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run,
        integerMultiplication_run, naturalToInteger_run, powerProgram_run, takeFramedList_run,
        integerListSum_run, mapFramedList_run, attachRetainedToFramedList_run,
        completionsProgram_run, goneProgram_run, List.map_map, codePrefixValue]
      push_cast
      congr 2
      refine List.map_congr_left fun c _ => ?_
      exact productProgram_run hH edges sides (codes.take k) c)

@[simp] theorem prefixSumProgram_run (hH : IsRealHadamard H) (x : PrefixInput) :
    (prefixSumProgram hH).run x =
      codePrefixValue H x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := rfl

/-- **Every prefix sum is computable in polynomial time** (Section 49): for a
real Hadamard matrix `H`, the prefix sums computed from codes are polynomial-time functions of
the coded input. -/
theorem prefixSum_polytime (hH : IsRealHadamard H) :
    PolytimeComputable prefixInputEncoding intBitEncoding
      (fun x : PrefixInput =>
        codePrefixValue H x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  (prefixSumProgram hH).polytime

/-- **The program computes the prefix sums.** For a legal run on a graph code with a proper
shore assignment, after its first `k` steps, with at most two distinct unread present vertices
`U` and the colours `β` read elsewhere, the program applied to the codes returns the sum, over
the colourings agreeing with `β` at the read present vertices, of the product of the edge
factors. -/
theorem prefixSumProgram_run_eq (hH : IsRealHadamard H) (g : GraphCode) (hg : g.Valid)
    {side : Fin g.vertices → Bool} (hside : (g.toGraph hg).ProperSide side)
    {ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length))}
    (hss : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss) (k : ℕ)
    (β : Fin g.vertices → Fin q) (U : List (Fin g.vertices)) (hU : U.Nodup)
    (hUA : ∀ u ∈ U, u ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive)
    (hlen : U.length ≤ 2) :
    (prefixSumProgram hH).run ((g.edges, List.ofFn side),
        (ss.map EulerStep.code, (k, (List.ofFn fun y => (β y).val, U.map Fin.val)))) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin g.vertices → Fin q =>
          ∀ y ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset,
            a y = β y),
        ∏ e, sidedFactor H side a ((g.toGraph hg).src e) ((g.toGraph hg).dst e) :=
  codePrefixValue_eq hH g hg hside hss k β U hU hUA hlen

end

end SymPlGH.Paper.RealHadamard
