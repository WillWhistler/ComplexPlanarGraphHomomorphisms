module

public import SymPlGH.Paper.Witnesses.PathPrefix
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The masked product of the tables in polynomial time

The prefix sums of the path convention after the colours (Section 48:
the remaining signed count after a complete transition is the indicated
coordinate of the remaining matrix product applied to `u`) are the masked sums
`maskedSum`. They are computed from the last table to the first: a vector of
`d` integers, starting at the unit vector, and at each edge the masked table
of its two colours applied to it.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-! ### Lists and sums of programs -/

/-- The sum of a list of integer programs. -/
noncomputable def sumPrograms {Input : Type} {I : BitEncoding Input} :
    List (Program Input ℤ I intBitEncoding) → Program Input ℤ I intBitEncoding
  | [] => constant I intBitEncoding 0
  | f :: fs => integerAddition.comp (f.fanout (sumPrograms fs))

theorem sumPrograms_run {Input : Type} {I : BitEncoding Input} :
    ∀ (fs : List (Program Input ℤ I intBitEncoding)) (x : Input),
      (sumPrograms fs).run x = (fs.map fun f => f.run x).sum
  | [], x => rfl
  | f :: fs, x => by
      simp only [sumPrograms, Program.comp_run, Program.fanout_run, integerAddition_run,
          List.map_cons,
        List.sum_cons, sumPrograms_run fs x]

/-- The list of the results of a list of programs. -/
noncomputable def listPrograms {Input α : Type} {I : BitEncoding Input} {E : BitEncoding α} :
    List (Program Input α I E) → Program Input (List α) I (listBitEncoding E)
  | [] => constant I (listBitEncoding E) []
  | f :: fs => (consFramedList E).comp (f.fanout (listPrograms fs))

theorem listPrograms_run {Input α : Type} {I : BitEncoding Input} {E : BitEncoding α} :
    ∀ (fs : List (Program Input α I E)) (x : Input), (listPrograms fs).run x =
        fs.map fun f => f.run x
  | [], x => rfl
  | f :: fs, x => by
      simp only [listPrograms, Program.comp_run, Program.fanout_run, consFramedList_run,
          List.map_cons,
        listPrograms_run fs x]

/-! ### Tables at natural colours -/

variable {q : ℕ} (P : Presentation q)

/-- The transition table of two colours given as naturals, zero out of range. -/
def tableN (a b i k : ℕ) : ℤ :=
  if h : a < q ∧ b < q then natTableOf P ⟨a, h.1⟩ ⟨b, h.2⟩ i k else 0

theorem tableN_fin (a b : Fin q) : tableN P a b = natTableOf P a b := by
  funext i k; simp [tableN]

/-- The pairs of colours. -/
def colourPairs (q : ℕ) : List (ℕ × ℕ) := (List.range q).flatMap fun a =>
    (List.range q).map fun b => (a, b)

theorem mem_colourPairs {a b : ℕ} : (a, b) ∈ colourPairs q ↔ a < q ∧ b < q := by
  simp [colourPairs]

theorem lookup_eq {K V : Type} [BEq K] [LawfulBEq K] (keys : List K) (f : K → V) (dflt : V) (k : K)
    (hk : k ∉ keys → f k = dflt) : (keys.map f)[keys.idxOf k]?.getD dflt = f k := by
  by_cases h : k ∈ keys
  · have hi := List.idxOf_lt_length_of_mem h
    rw [List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [List.getElem_idxOf hi]
  · rw [List.getElem?_eq_none (by simp [List.idxOf_eq_length h])]
    exact (hk h).symm

/-- The entry `(i, k)` of the table of two colours, in polynomial time. -/
noncomputable def tableEntryProgram (i k : ℕ) :
    Program (ℕ × ℕ) ℤ (prodBitEncoding natBitEncoding natBitEncoding) intBitEncoding :=
  fixedFiniteValueTableProgram _ intBitEncoding (colourPairs q) (fun ab => tableN P ab.1 ab.2 i k) 0

theorem tableEntryProgram_run (i k a b : ℕ) : (tableEntryProgram P i k).run (a, b) =
    tableN P a b i k := by
  rw [tableEntryProgram, fixedFiniteValueTableProgram_run]
  apply lookup_eq
  intro h
  rw [mem_colourPairs] at h
  simp [tableN, h]

theorem tableEntryProgram_run' (i k : ℕ) (ab : ℕ × ℕ) :
    (tableEntryProgram P i k).run ab = tableN P ab.1 ab.2 i k := by
  obtain ⟨a, b⟩ := ab
  exact tableEntryProgram_run P i k a b

/-! ### One step of the vector -/

/-- The masked table of two colours applied to a vector of `d` integers. -/
def maskedStep (d : ℕ) (vec : List ℤ) (ab : ℕ × ℕ) (mask : List Bool) : List ℤ :=
  (List.range d).map fun i => ∑ c ∈ Finset.range d,
    if mask.getD c false then tableN P ab.1 ab.2 i c * vec.getD c 0 else 0

/-- The bits of one step of the vector: the vector, the colour pair and the mask. -/
abbrev stepBits : BitEncoding (List ℤ × ((ℕ × ℕ) × List Bool)) :=
  prodBitEncoding (listBitEncoding intBitEncoding)
    (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
        (listBitEncoding boolBitEncoding))

/-- **One step of the vector** in polynomial time. -/
noncomputable def maskedStepProgram (d : ℕ) :
    Program (List ℤ × ((ℕ × ℕ) × List Bool)) (List ℤ) stepBits
        (listBitEncoding intBitEncoding) := by
  let vec := projectFirst (listBitEncoding intBitEncoding)
    (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
        (listBitEncoding boolBitEncoding))
  let rest := projectSecond (listBitEncoding intBitEncoding)
    (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
        (listBitEncoding boolBitEncoding))
  let ab := (projectFirst (prodBitEncoding natBitEncoding natBitEncoding)
      (listBitEncoding boolBitEncoding)).comp rest
  let mask := (projectSecond (prodBitEncoding natBitEncoding natBitEncoding)
    (listBitEncoding boolBitEncoding)).comp rest
  let term (i c : ℕ) : Program _ ℤ stepBits intBitEncoding :=
    (selectByBool intBitEncoding).comp
      (((selectFramedListGetD boolBitEncoding false).comp
          ((constant stepBits natBitEncoding c).fanout mask)).fanout
        ((integerMultiplication.comp (((tableEntryProgram P i c).comp ab).fanout
          ((selectFramedListGetD intBitEncoding 0).comp
              ((constant stepBits natBitEncoding c).fanout vec)))).fanout
          (constant stepBits intBitEncoding 0)))
  exact listPrograms ((List.range d).map fun i => sumPrograms
      ((List.range d).map fun c => term i c))

theorem maskedStepProgram_run (d : ℕ) (vec : List ℤ) (ab : ℕ × ℕ) (mask : List Bool) :
    (maskedStepProgram P d).run (vec, (ab, mask)) = maskedStep P d vec ab mask := by
  simp only [maskedStepProgram, listPrograms_run, List.map_map, maskedStep]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, sumPrograms_run, List.map_map]
  rw [Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply,
    Program.comp_run, Program.fanout_run, selectByBool_run, selectFramedListGetD_run, constant_run,
    projectFirst_run, projectSecond_run, integerMultiplication_run, tableEntryProgram_run',
    List.getD_eq_getElem?_getD]

/-! ### The vector along the edges -/

/-- The vector of the masked sums from the last table to the first, starting at
the unit vector `U`. -/
def maskedVector (d : ℕ) (U : ℕ → ℤ) (entries : List ((ℕ × ℕ) × List Bool)) : List ℤ :=
  entries.foldr (fun e vec => maskedStep P d vec e.1 e.2) ((List.range d).map U)

theorem maskedVector_getD (d : ℕ) (U : ℕ → ℤ) :
    ∀ (entries : List ((ℕ × ℕ) × List Bool)) (i : ℕ), i < d →
      (maskedVector P d U entries).getD i 0 =
        maskedSum d U (entries.map fun e => tableN P e.1.1 e.1.2)
          (entries.map fun e c => e.2.getD c false) i
  | [], i, hi => by
      simp [maskedVector, maskedSum, List.getD_eq_getElem?_getD, hi]
  | e :: es, i, hi => by
      simp only [maskedVector, List.foldr_cons, List.map_cons, maskedSum]
      rw [← maskedVector]
      simp only [maskedStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := maskedVector_getD d U es c (Finset.mem_range.mp hc)
      rw [List.getD_eq_getElem?_getD] at this
      rw [this]
      simp only [List.getD_eq_getElem?_getD]

theorem intSize_le (z : ℤ) : intBitEncoding.size z ≤ natBitEncoding.size z.natAbs + 1 := by
  cases z with
  | ofNat n => rw [intBitEncoding_size_ofNat]; simp [natBitEncoding_size]
  | negSucc n =>
      rw [intBitEncoding_size_negSucc, Int.natAbs_negSucc]
      have e : (Computability.encodeNat n).length = natBitEncoding.size n := rfl
      rw [e]
      have : natBitEncoding.size n ≤ natBitEncoding.size (n + 1) := by
        simp only [natBitEncoding_size_eq_natSize]; exact Nat.size_le_size (by omega)
      exact Nat.add_le_add_right this 1

/-- A bound on the absolute entries of the tables. -/
def tableBound (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ i ∈ Finset.range d, ∑ c ∈ Finset.range d,
    (tableN P a b i c).natAbs

theorem tableN_le (d : ℕ) (a b i c : ℕ) (hi : i < d) (hc : c < d) :
    (tableN P a b i c).natAbs ≤ tableBound P d := by
  by_cases h : a < q ∧ b < q
  · unfold tableBound
    refine le_trans ?_ (Finset.single_le_sum
        (f := fun a => ∑ b ∈ Finset.range q, ∑ i ∈ Finset.range d,
      ∑ c ∈ Finset.range d, (tableN P a b i c).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr h.1))
    refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ i ∈ Finset.range d,
      ∑ c ∈ Finset.range d, (tableN P a b i c).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr h.2))
    refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => ∑ c ∈ Finset.range d, (tableN P a b i c).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi))
    exact Finset.single_le_sum (f := fun c => (tableN P a b i c).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hc)
  · simp [tableN, h]

theorem natAbs_sum_le {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem maskedStep_le (d : ℕ) (vec : List ℤ) (ab : ℕ × ℕ) (mask : List Bool) (M : ℕ)
    (hM : ∀ x ∈ vec, x.natAbs ≤ M) :
    ∀ x ∈ maskedStep P d vec ab mask, x.natAbs ≤ (d * tableBound P d + 1) * M := by
  intro x hx
  simp only [maskedStep, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  refine (natAbs_sum_le _ _).trans ?_
  have : ∀ c ∈ Finset.range d, (if mask.getD c false then tableN P ab.1 ab.2 i c * vec.getD c 0 else
      0).natAbs ≤
      tableBound P d * M := by
    intro c hc
    split_ifs
    · rw [Int.natAbs_mul]
      refine Nat.mul_le_mul (tableN_le P d _ _ i c hi (Finset.mem_range.mp hc)) ?_
      rw [List.getD_eq_getElem?_getD]
      cases h : vec[c]? with
      | none => simp
      | some y => simpa using hM y (List.mem_of_getElem? h)
    · simp
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  nlinarith

/-- The entries of the vector fold. -/
abbrev entryBits : BitEncoding ((ℕ × ℕ) × List Bool) :=
  prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding) (listBitEncoding boolBitEncoding)

/-- A bound on the unit vector. -/
def unitBound (d : ℕ) (U : ℕ → ℤ) : ℕ := ∑ i ∈ Finset.range d, (U i).natAbs + 1

/-- The constant of the size bound of the vector fold. -/
def vectorConst (d : ℕ) (U : ℕ → ℤ) : ℕ :=
  2 * (d * (Nat.size (d * tableBound P d + 1) + Nat.size (unitBound d U) + 2) + 1)

theorem foldl_maskedStep_le (d : ℕ) (U : ℕ → ℤ) :
    ∀ (es : List ((ℕ × ℕ) × List Bool)),
      (∀ x ∈ es.foldl (fun vec e => maskedStep P d vec e.1 e.2) ((List.range d).map U),
        x.natAbs ≤ (d * tableBound P d + 1) ^ es.length * unitBound d U) ∧
      (es.foldl (fun vec e => maskedStep P d vec e.1 e.2) ((List.range d).map U)).length = d := by
  intro es
  induction es using List.reverseRecOn with
  | nil =>
      refine ⟨fun x hx => ?_, by simp⟩
      simp only [List.foldl_nil, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [List.length_nil, pow_zero, one_mul, unitBound]
      have := Finset.single_le_sum (f := fun i => (U i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hi)
      omega
  | append_singleton es e ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨fun x hx => ?_, by simp [maskedStep]⟩
      have := maskedStep_le P d _ e.1 e.2 _ h1 x hx
      rw [List.length_append, List.length_singleton, pow_succ]
      calc x.natAbs ≤ (d * tableBound P d + 1) *
          ((d * tableBound P d + 1) ^ es.length * unitBound d U) := this
        _ = _ := by ring

theorem natSize_le_of_le_pow_mul {x B t Um : ℕ} (hB : 1 ≤ B) (h : x ≤ B ^ t * Um) :
    Nat.size x ≤ t * Nat.size B + Nat.size Um := by
  apply Nat.size_le.mpr
  have h1 : B ^ t ≤ 2 ^ (t * Nat.size B) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self B).le t
  have h2 : Um < 2 ^ Nat.size Um := Nat.lt_size_self Um
  have h3 : 0 < B ^ t := pow_pos (by omega) t
  calc x ≤ B ^ t * Um := h
    _ < B ^ t * 2 ^ Nat.size Um := Nat.mul_lt_mul_of_pos_left h2 h3
    _ ≤ 2 ^ (t * Nat.size B) * 2 ^ Nat.size Um := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (t * Nat.size B + Nat.size Um) := (pow_add _ _ _).symm

theorem vector_state_size (d : ℕ) (U : ℕ → ℤ) (es : List ((ℕ × ℕ) × List Bool)) (T : ℕ)
    (ht : es.length ≤ T) :
    (listBitEncoding intBitEncoding).size
        (es.foldl (fun vec e => maskedStep P d vec e.1 e.2) ((List.range d).map U)) ≤
      vectorConst P d U * (T + 1) ^ 1 := by
  obtain ⟨h1, h2⟩ := foldl_maskedStep_le P d U es
  set B := d * tableBound P d + 1
  have hsz : ∀ x ∈ es.foldl (fun vec e => maskedStep P d vec e.1 e.2) ((List.range d).map U),
      intBitEncoding.size x ≤ T * Nat.size B + Nat.size (unitBound d U) + 1 := by
    intro x hx
    refine (intSize_le x).trans ?_
    rw [natBitEncoding_size_eq_natSize]
    have := natSize_le_of_le_pow_mul (by omega) (h1 x hx)
    have : es.length * Nat.size B ≤ T * Nat.size B := Nat.mul_le_mul_right _ ht
    omega
  refine (listBitEncoding_size_le _ _ _ hsz).trans ?_
  rw [h2, vectorConst, pow_one]
  set sB := Nat.size B
  set sU := Nat.size (unitBound d U)
  have k1 : T * sB + sU + 1 + 1 ≤ (sB + sU + 2) *
      (T + 1) := by nlinarith [Nat.zero_le (sU * T), Nat.zero_le sB]
  have k2 : d * (T * sB + sU + 1 + 1) ≤ d * ((sB + sU + 2) * (T + 1)) := Nat.mul_le_mul_left d k1
  nlinarith

/-- **The vector of the masked sums in polynomial time**, from the entries of the
edges in edge order. -/
noncomputable def vectorProgram (d : ℕ) (U : ℕ → ℤ) :
    Program (List ((ℕ × ℕ) × List Bool)) (List ℤ) (listBitEncoding entryBits)
        (listBitEncoding intBitEncoding) := by
  let I := listBitEncoding entryBits
  let U0 := (List.range d).map U
  let cap := physicalMonomialBudget I (vectorConst P d U) 1
  let folded := (cappedThreadFold (listBitEncoding intBitEncoding) entryBits
      (maskedStepProgram P d) U0).comp
    ((cap.fanout (constant I (listBitEncoding intBitEncoding) U0)).fanout
        (reverseFramedList entryBits))
  exact (projectSecond unaryNatBitEncoding (listBitEncoding intBitEncoding)).comp folded

set_option backward.isDefEq.respectTransparency false in
theorem vectorProgram_run (d : ℕ) (U : ℕ → ℤ) (es : List ((ℕ × ℕ) × List Bool)) :
    (vectorProgram P d U).run es = maskedVector P d U es := by
  have fit (consumed remaining : List ((ℕ × ℕ) × List Bool))
      (hs : es.reverse = consumed ++ remaining) :
      (listBitEncoding intBitEncoding).size (stateAfter (maskedStepProgram P d).run
          ((List.range d).map U) consumed) ≤
        vectorConst P d U * ((listBitEncoding entryBits).size es + 1) ^ 1 := by
    have hlen : consumed.length ≤ (listBitEncoding entryBits).size es := by
      have := congrArg List.length hs
      simp at this
      have := SymPlGH.length_le_listBitEncodingSize entryBits es
      omega
    have e : stateAfter (maskedStepProgram P d).run ((List.range d).map U) consumed =
        consumed.foldl (fun vec e => maskedStep P d vec e.1 e.2) ((List.range d).map U) := by
      unfold stateAfter
      congr 1
      funext vec e
      exact maskedStepProgram_run P d vec e.1 e.2
    rw [e]
    exact vector_state_size P d U consumed _ hlen
  simp only [vectorProgram, Program.comp_run, Program.fanout_run, projectSecond_run,
    physicalMonomialBudget_run, constant_run, reverseFramedList_run]
  refine (congrArg (fun p => p.2)
    (cappedThreadFold_run_of_prefixBound (listBitEncoding intBitEncoding) entryBits
        (maskedStepProgram P d)
      _ _ _ _ fit)).trans ?_
  change foldWords (maskedStepProgram P d).run ((List.range d).map U, es.reverse) = _
  rw [foldWords_eq_stateAfter]
  unfold stateAfter maskedVector
  rw [List.foldl_reverse]
  congr 1
  funext e vec
  exact maskedStepProgram_run P d vec e.1 e.2

end SymPlGH.Paper.Witnesses
