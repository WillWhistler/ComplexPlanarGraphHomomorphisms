module

public import SymPlGH.Statement.FieldUniqueSolveProgram
public import SymPlGH.Statement.FieldKernelBasis
public import SymPlGH.Complexity.Structured.RationalIdentityAugmentedRowsProgram
public import SymPlGH.Evaluation.Summation.Labelling
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# A basis of the kernel of a matrix over a presented field

See Section 15.

For a matrix `A` with columns `a_k`, every column `a_k` that is not flagged (it lies in the span of the
earlier columns) has a unique expression through the earlier flagged columns. The vectors
`e_k − ∑_{j<k flagged} z_j e_j` form a basis of the kernel. The program finds the expression of column `k`
by solving the system with a zero column, the first `k` columns, and the equations `z_0 = 0` and
`z_{j+1} = 0` for the unflagged `j < k`. These equations make the solution unique, so
`fieldSolveProgram` applies.

* `rationalToFieldProgram P`: the embedding `ℚ → K` as a program.
* `kerSys`, `kerRhs`, `kerSol`: the system of one column, with its unique solution (`kerSol_spec`,
  `kerSys_injective`).
* `kerSystemProgram`, `kerVectorProgram`: the system and the kernel vector of one column as programs
  (`kerSystemProgram_eq`, `kerVectorProgram_eq`).
* `kernelBasisProgram`: the kernel vectors of all unflagged columns (`kernelBasisProgram_eq`); with
  `kerVec_linearIndependent` and `mem_span_kerVec` they are a basis of the kernel.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Statement.FieldSolve

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

section KernelSystem

open scoped Classical

variable {K : Type} [Field K] {m c : ℕ} (B : Matrix (Fin m) (Fin c) K)

/-- The kept unknowns of the system of column `k`: the zero column and the flagged columns. -/
def KerKeep (k : Fin c) (i : Fin (k.val + 1)) : Prop :=
  i.val = 0 ∨ ∃ h : i.val - 1 < c, ¬ Flagged B ⟨i.val - 1, h⟩

/-- **The system of column `k`**: the zero column and the first `k` columns against column `k`, with
the equations `z_i = 0` for the zero column and the unflagged columns. -/
def kerSys (k : Fin c) : Matrix (Fin (m + (k.val + 1))) (Fin (k.val + 1)) K :=
  fun r col => Fin.addCases (fun i => prefixMat' k i col)
    (fun i => if col = i ∧ KerKeep B k i then 1 else 0) r
where
  /-- The rows of the zero column and the first `k` columns. -/
  prefixMat' (k : Fin c) (i : Fin m) (j : Fin (k.val + 1)) : K :=
    Fin.cases 0 (fun j' : Fin k.val => B i (Fin.castLE k.isLt.le j')) j

/-- Its right-hand side. -/
def kerRhs (k : Fin c) : Fin (m + (k.val + 1)) → K :=
  fun r => Fin.addCases (fun i => B i k) (fun _ => 0) r

/-- The unique solution: zero, then the coefficients of the flagged columns before `k`. -/
def kerSol (k : Fin c) : Fin (k.val + 1) → K :=
  Fin.cases 0 fun j => kerCoeffs B k (Fin.castLE k.isLt.le j)

/-- The kernel system expresses the column as a combination of earlier kept columns. -/
theorem kerSys_mulVec (k : Fin c) (z : Fin (k.val + 1) → K) :
    (kerSys B k).mulVec z = kerRhs B k ↔
      (∑ j : Fin k.val, z j.succ • colVec B (Fin.castLE k.isLt.le j) = colVec B k) ∧
        ∀ i, KerKeep B k i → z i = 0 := by
  have top : ∀ i : Fin m, (kerSys B k).mulVec z (Fin.castAdd _ i) =
      ∑ j : Fin k.val, B i (Fin.castLE k.isLt.le j) * z j.succ := by
    intro i
    simp [Matrix.mulVec, dotProduct, kerSys, kerSys.prefixMat', Fin.sum_univ_succ]
  have bot : ∀ i : Fin (k.val + 1), (kerSys B k).mulVec z (Fin.natAdd m i) =
      if KerKeep B k i then z i else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, kerSys, Fin.addCases_right]
    by_cases hk : KerKeep B k i
    · simp [hk]
    · simp [hk]
  have hcol : (∑ j : Fin k.val, z j.succ • colVec B (Fin.castLE k.isLt.le j) = colVec B k) ↔
      ∀ i : Fin m, ∑ j : Fin k.val, B i (Fin.castLE k.isLt.le j) * z j.succ = B i k := by
    constructor
    · intro h i
      have := congrFun h i
      simpa [Finset.sum_apply, colVec, mul_comm] using this
    · intro h
      funext i
      simpa [Finset.sum_apply, colVec, mul_comm] using h i
  rw [hcol]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have := congrFun h (Fin.castAdd _ i)
      rwa [top, kerRhs, Fin.addCases_left] at this
    · have := congrFun h (Fin.natAdd m i)
      rw [bot, kerRhs, Fin.addCases_right] at this
      simpa [hi] using this
  · rintro ⟨h1, h2⟩
    funext r
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · rw [top, kerRhs, Fin.addCases_left, h1 i]
    · rw [bot, kerRhs, Fin.addCases_right]
      split_ifs with hi
      · exact h2 i hi
      · rfl

/-- The sum over the first `k` columns as a sum over all columns. -/
theorem sum_castLE_eq (k : Fin c) (x : Fin c → K) (hx : ∀ j : Fin c, k ≤ j → x j = 0) :
    ∑ j : Fin k.val, x (Fin.castLE k.isLt.le j) • colVec B (Fin.castLE k.isLt.le j) =
      ∑ j, x j • colVec B j := by
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin c => j < k))]
  · refine Finset.sum_bij' (fun j hj => ⟨j.val, Fin.lt_def.mp (Finset.mem_filter.mp hj).2⟩)
      (fun j _ => Fin.castLE k.isLt.le j) ?_ ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_def.mpr j.isLt
    · intro j _; ext; simp
    · intro j _; ext; simp
    · intro j _; rfl
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    rw [hx j hj, zero_smul]

/-- For an unflagged column `k`, the kernel solution solves the kernel system at `k`. -/
theorem kerSol_spec (k : Fin c) (hk : ¬ Flagged B k) :
    (kerSys B k).mulVec (kerSol B k) = kerRhs B k := by
  rw [kerSys_mulVec]
  obtain ⟨hsupp, hsum⟩ := kerCoeffs_spec B k hk
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [kerSol, Fin.cases_succ]
    rw [sum_castLE_eq B k (kerCoeffs B k) (fun j hj => hsupp j (Or.inr hj)), hsum]
  · revert hi
    refine Fin.cases (fun _ => rfl) (fun j hi => ?_) i
    rcases hi with h0 | ⟨h, hnf⟩
    · simp at h0
    · simp only [kerSol, Fin.cases_succ]
      apply hsupp
      left
      have : (Fin.castLE k.isLt.le j : Fin c) = ⟨j.succ.val - 1, h⟩ := by ext; simp
      rw [this]
      exact hnf

/-- The kernel system is injective. -/
theorem kerSys_injective (k : Fin c) : Function.Injective (kerSys B k).mulVec := by
  intro z z' hzz
  have hd : (kerSys B k).mulVec (z - z') = 0 := by rw [Matrix.mulVec_sub, hzz, sub_self]
  set d := z - z' with hd_def
  have top : ∀ i : Fin m, ∑ j : Fin k.val, B i (Fin.castLE k.isLt.le j) * d j.succ = 0 := by
    intro i
    have := congrFun hd (Fin.castAdd _ i)
    simpa [Matrix.mulVec, dotProduct, kerSys, kerSys.prefixMat', Fin.sum_univ_succ] using this
  have bot : ∀ i, KerKeep B k i → d i = 0 := by
    intro i hi
    have := congrFun hd (Fin.natAdd m i)
    simpa [Matrix.mulVec, dotProduct, kerSys, hi] using this
  let x : Fin c → K := fun j =>
    if h : j < k then d (⟨j.val, Fin.lt_def.mp h⟩ : Fin k.val).succ else 0
  have hxj : ∀ j : Fin k.val, x (Fin.castLE k.isLt.le j) = d j.succ := by
    intro j
    simp only [x]
    split_ifs with h
    · rfl
    · exact absurd (Fin.lt_def.mpr j.isLt) h
  have hx0 : x = 0 := by
    apply eq_zero_of_flagged_support B
    · intro j hj
      simp only [x]
      split_ifs with h
      · apply bot
        right
        refine ⟨by simp, ?_⟩
        simpa using hj
      · rfl
    · rw [← sum_castLE_eq B k x (fun j hj => by simp [x, not_lt.mpr hj])]
      simp_rw [hxj]
      funext i
      simpa [Finset.sum_apply, colVec, mul_comm] using top i
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have := bot 0 (Or.inl rfl)
    simp only [d, Pi.sub_apply] at this
    exact sub_eq_zero.mp this
  · have := congrFun hx0 (Fin.castLE k.isLt.le j)
    rw [hxj] at this
    simp only [d, Pi.sub_apply, Pi.zero_apply] at this
    exact sub_eq_zero.mp this

end KernelSystem

section KernelProgram

open SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (notProgram notProgram_run)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BL" => listBitEncoding boolBitEncoding
local notation "UL" => listBitEncoding unitBitEncoding

/-- The input of the kernel vector of one column: the column, the rows, the flags and the markers. -/
abbrev KerInput (K : Type) := ℕ × ((List (List K) × List Bool) × List Unit)

/-- The bit encoding of kernel inputs. -/
abbrev kerInputBits : BitEncoding (KerInput P.K) :=
  prodBitEncoding NB (prodBitEncoding (prodBitEncoding KLL BL) UL)

/-- `[i = 0] ∨ ¬ flags[i − 1]`: the kept unknowns. -/
def keepB (flags : List Bool) (i : ℕ) : Bool := decide (i = 0) || !(flags[i - (0 + 1)]?.getD true)

/-- The program deciding whether a position is kept by the bit mask. -/
def keepProgram : Program (ℕ × List Bool) Bool (prodBitEncoding NB BL) boolBitEncoding :=
  orBoolProgram.comp
    ((equal.comp ((projectFirst NB BL).fanout (constant (prodBitEncoding NB BL) NB 0))).fanout
      (notProgram.comp ((selectFramedListGetD boolBitEncoding true).comp
        ((subtractSucc.comp ((projectFirst NB BL).fanout (constant (prodBitEncoding NB BL) NB 0))).fanout
          (projectSecond NB BL)))))

/-- The keep program reads the keep bit of an index. -/
theorem keepProgram_run (i : ℕ) (flags : List Bool) : keepProgram.run (i, flags) = keepB flags i := by
  simp [keepProgram, keepB, equal_run, subtractSucc_run, notProgram_run]

/-- One entry of an extra row: `(c, (i, keep)) ↦ [keep][i = c]`. -/
def cellProgram : Program (ℕ × (ℕ × Bool)) P.K (prodBitEncoding NB (prodBitEncoding NB boolBitEncoding)) KB :=
  (selectByBool KB).comp
    (((projectSecond NB boolBitEncoding).comp (projectSecond NB _)).fanout
      (((selectByBool KB).comp
          ((equal.comp (((projectFirst NB boolBitEncoding).comp (projectSecond NB _)).fanout
              (projectFirst NB _))).fanout
            ((constant _ KB 1).fanout (constant _ KB 0)))).fanout (constant _ KB 0)))

/-- The cell program returns one at a flagged diagonal cell and zero otherwise. -/
theorem cellProgram_run (c i : ℕ) (b : Bool) :
    (cellProgram P).run (c, (i, b)) = if b then (if i = c then (1 : P.K) else 0) else 0 := by
  simp [cellProgram, equal_run]

/-- One extra row. -/
def extraRowProgram : Program (ℕ × (List Bool × List ℕ)) (List P.K)
    (prodBitEncoding NB (prodBitEncoding BL NL)) KL := by
  let i := projectFirst NB (prodBitEncoding BL NL)
  let flags := (projectFirst BL NL).comp (projectSecond NB _)
  let cols := (projectSecond BL NL).comp (projectSecond NB _)
  let ik := i.fanout (keepProgram.comp (i.fanout flags))
  exact (mapFramedList (cellProgram P)).comp
    ((attachRetainedToFramedList NB (prodBitEncoding NB boolBitEncoding)).comp (cols.fanout ik))

/-- Running `extraRowProgram` on `(i, (flags, cols))` returns `cols.map fun c => if keepB flags i
    then (if i = c then (1 : P.K) else 0) else 0`. -/
theorem extraRowProgram_run (i : ℕ) (flags : List Bool) (cols : List ℕ) :
    (extraRowProgram P).run (i, (flags, cols)) =
      cols.map fun c => if keepB flags i then (if i = c then (1 : P.K) else 0) else 0 := by
  simp [extraRowProgram, keepProgram_run, cellProgram_run]

/-- **The system of one column as a program.** -/
def kerSystemProgram : Program (KerInput P.K) ((List (List P.K) × List P.K) × List Unit)
    (kerInputBits P) (fieldSystemBits P) := by
  let k := projectFirst NB (prodBitEncoding (prodBitEncoding KLL BL) UL)
  let rest := projectSecond NB (prodBitEncoding (prodBitEncoding KLL BL) UL)
  let rows := (projectFirst KLL BL).comp ((projectFirst _ UL).comp rest)
  let flags := (projectSecond KLL BL).comp ((projectFirst _ UL).comp rest)
  let marks := (projectSecond _ UL).comp rest
  let top := (columnSystemProgram P).comp (k.fanout (rows.fanout marks))
  let cols := (framedPrefixRangeSucc unitBitEncoding).comp (k.fanout marks)
  let extra := (mapFramedList (extraRowProgram P)).comp
    ((attachRetainedToFramedList NB (prodBitEncoding BL NL)).comp (cols.fanout (flags.fanout cols)))
  let coeff := (appendFramedList KL).comp
    (((projectFirst KLL KL).comp ((projectFirst _ UL).comp top)).fanout extra)
  let rhs := (appendFramedList P.bitEncoding).comp
    (((projectSecond KLL KL).comp ((projectFirst _ UL).comp top)).fanout
      ((mapFramedList (constant NB KB 0)).comp cols))
  exact (coeff.fanout rhs).fanout ((projectSecond _ UL).comp top)

/-- The kernel system program writes the kernel system rows. -/
theorem kerSystemProgram_run (k : ℕ) (rows : List (List P.K)) (flags : List Bool) (marks : List Unit) :
    (kerSystemProgram P).run (k, ((rows, flags), marks)) =
      ((rows.map (fun row => 0 :: row.take k) ++
          (List.range (min k marks.length) ++ [k]).map (fun i =>
            (List.range (min k marks.length) ++ [k]).map fun c =>
              if keepB flags i then (if i = c then (1 : P.K) else 0) else 0),
        rows.map (fun row => row[k]?.getD 0) ++ (List.range (min k marks.length) ++ [k]).map fun _ => 0),
        () :: marks.take k) := by
  simp only [kerSystemProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    columnSystemProgram_run, framedPrefixRangeSucc_run, attachRetainedToFramedList_run, mapFramedList_run,
    appendFramedList_run, List.map_map, Function.comp_def, extraRowProgram_run]
  rfl

/-- Case analysis on a cast index uses the first branch. -/
theorem addCases_castLE {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) (i : Fin m)
    (h : m ≤ m + n) : Fin.addCases (motive := fun _ => α) f g (Fin.castLE h i) = f i :=
  Fin.addCases_left (motive := fun _ => α) i

open scoped Classical in
/-- On a matrix, the kernel system program writes its kernel system. -/
theorem kerSystemProgram_eq {m c : ℕ} (B : Matrix (Fin m) (Fin c) P.K) (k : Fin c) :
    (kerSystemProgram P).run (k.val, ((List.ofFn fun i => List.ofFn (B i),
        List.ofFn fun j => decide (Flagged B j)), List.replicate c ())) =
      ((List.ofFn fun r => List.ofFn (kerSys B k r), List.ofFn (kerRhs B k)),
        List.replicate (k.val + 1) ()) := by
  have hmin : min k.val c = k.val := Nat.min_eq_left k.isLt.le
  have hcs : List.range k.val ++ [k.val] = List.ofFn fun i : Fin (k.val + 1) => i.val := by
    rw [← List.range_succ, List.ofFn_eq_map, List.map_coe_finRange_eq_range]
  rw [kerSystemProgram_run, List.length_replicate, hmin, hcs]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [List.ofFn_add (f := fun r => List.ofFn (kerSys B k r))]
    simp only [List.map_ofFn, Function.comp_def]
    congr 1
    · refine congrArg List.ofFn (funext fun i => ?_)
      apply List.ext_getElem
      · simp [k.isLt.le]
      · intro n h1 h2
        cases n with
        | zero => simp [kerSys, addCases_castLE, kerSys.prefixMat']
        | succ n =>
          simp [kerSys, addCases_castLE, kerSys.prefixMat', List.getElem_take]
    · refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun col => ?_))
      have hkeep : keepB (List.ofFn fun j => decide (Flagged B j)) i.val = decide (KerKeep B k i) := by
        unfold keepB KerKeep
        by_cases h0 : i.val = 0
        · simp [h0]
        · have hlt : i.val - 1 < c := by have := i.isLt; have := k.isLt; omega
          simp [h0, hlt]
      rw [hkeep]
      simp only [kerSys, Fin.addCases_right]
      by_cases hk : KerKeep B k i
      · by_cases hic : i = col
        · subst hic; simp [hk]
        · have : ¬ (i.val = col.val) := fun h => hic (Fin.ext h)
          simp [hk, Ne.symm hic, this]
      · simp [hk]
  · rw [List.ofFn_add (f := kerRhs B k)]
    simp only [List.map_ofFn, Function.comp_def]
    congr 1
    · refine congrArg List.ofFn (funext fun i => ?_)
      simp [kerRhs, addCases_castLE]
    · refine congrArg List.ofFn (funext fun i => ?_)
      simp [kerRhs]
  · simp [List.take_replicate, k.isLt.le, List.replicate_succ]

/-- **The kernel vector of one column**: the solution without its first entry, `−1`, then zeros. -/
def kerVectorProgram : Program (KerInput P.K) (List P.K) (kerInputBits P) KL := by
  let k := projectFirst NB (prodBitEncoding (prodBitEncoding KLL BL) UL)
  let marks := (projectSecond _ UL).comp (projectSecond NB (prodBitEncoding (prodBitEncoding KLL BL) UL))
  let z := (fieldSolveProgram P).comp (kerSystemProgram P)
  let tail := (dropVariableFramedList P.bitEncoding).comp ((constant (kerInputBits P) NB 1).fanout z)
  let rest := (dropVariableFramedList unitBitEncoding).comp ((constant (kerInputBits P) NB 1).fanout
    ((dropVariableFramedList unitBitEncoding).comp (k.fanout marks)))
  let zeros := (mapFramedList (constant unitBitEncoding KB 0)).comp rest
  exact (appendFramedList P.bitEncoding).comp (tail.fanout
    ((consFramedList P.bitEncoding).comp ((constant (kerInputBits P) KB (-1)).fanout zeros)))

/-- The kernel vector program writes the solved coefficients followed by minus one and zeros. -/
theorem kerVectorProgram_run (x : KerInput P.K) :
    (kerVectorProgram P).run x =
      ((fieldSolveProgram P).run ((kerSystemProgram P).run x)).drop 1 ++
        (-1 :: List.replicate (x.2.2.length - (x.1 + 1)) (0 : P.K)) := by
  simp [kerVectorProgram]
  rw [show (constant unitBitEncoding P.bitEncoding 0).run = fun _ => (0 : P.K) from rfl, List.map_const',
    List.drop_replicate]

open scoped Classical in
/-- For an unflagged column, the kernel vector program writes its kernel vector. -/
theorem kerVectorProgram_eq {m c : ℕ} (B : Matrix (Fin m) (Fin c) P.K) (k : Fin c) (hk : ¬ Flagged B k) :
    (kerVectorProgram P).run (k.val, ((List.ofFn fun i => List.ofFn (B i),
        List.ofFn fun j => decide (Flagged B j)), List.replicate c ())) = List.ofFn (kerVec B k) := by
  rw [kerVectorProgram_run]
  simp only [List.length_replicate]
  rw [kerSystemProgram_eq, fieldSolveProgram_exact P (kerSys B k) (kerRhs B k) (kerSol B k)
    (kerSol_spec B k hk) (kerSys_injective B k)]
  obtain ⟨hsupp, -⟩ := kerCoeffs_spec B k hk
  have hlen : ((List.ofFn (kerSol B k)).drop 1).length = k.val := by simp
  have hk' := k.isLt
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    have hn : n < c := by simpa using h2
    rw [List.getElem_ofFn]
    simp only [kerVec, Pi.sub_apply, Pi.single_apply]
    rcases lt_trichotomy n k.val with hlt | heq | hgt
    · rw [List.getElem_append_left (by rw [hlen]; exact hlt)]
      rw [List.getElem_drop, List.getElem_ofFn]
      have : (⟨1 + n, by omega⟩ : Fin (k.val + 1)) = (⟨n, hlt⟩ : Fin k.val).succ := by
        ext; simp; omega
      rw [this]
      simp only [kerSol, Fin.cases_succ]
      have hne : (⟨n, hn⟩ : Fin c) ≠ k := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp only [hne, ↓reduceIte, sub_zero]
      rfl
    · rw [List.getElem_append_right (by rw [hlen]; omega)]
      have hidx : n - ((List.ofFn (kerSol B k)).drop 1).length = 0 := by rw [hlen]; omega
      simp only [hidx, List.getElem_cons_zero]
      have hkk : (⟨n, hn⟩ : Fin c) = k := Fin.ext heq
      rw [hkk, hsupp k (Or.inr le_rfl)]
      simp
    · rw [List.getElem_append_right (by rw [hlen]; omega)]
      have hidx : n - ((List.ofFn (kerSol B k)).drop 1).length = (n - k.val - 1) + 1 := by
        rw [hlen]; omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_replicate]
      have hne : (⟨n, hn⟩ : Fin c) ≠ k := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hz : kerCoeffs B k ⟨n, hn⟩ = 0 := hsupp _ (Or.inr (Fin.le_def.mpr hgt.le))
      simp [hz, hne]

open scoped Classical in
/-- The column flags program flags exactly the pivot columns. -/
theorem columnFlagsProgram_eq_flagged {m c : ℕ} (B : Matrix (Fin m) (Fin c) P.K) :
    (columnFlagsProgram P).run (List.ofFn fun i => List.ofFn (B i), List.replicate c ()) =
      List.ofFn fun k => decide (Flagged B k) := by
  rw [columnFlagsProgram_eq]
  refine congrArg List.ofFn (funext fun k => ?_)
  have := prefixMat_solvable_iff P B k
  by_cases h : Flagged B k
  · have hn : ¬ ∃ z : Fin (k.val + 1) → P.K, (prefixMat P B k.val k.isLt.le).mulVec z = fun i => B i k :=
      fun hz => (this.mp hz) h
    simp [h, hn]
  · have hy : ∃ z : Fin (k.val + 1) → P.K, (prefixMat P B k.val k.isLt.le).mulVec z = fun i => B i k :=
      this.mpr h
    simp [h, hy]

/-- **A basis of the kernel**: the kernel vectors of the unflagged columns. -/
def kernelBasisProgram : Program (List (List P.K) × List Unit) (List (List P.K))
    (prodBitEncoding KLL UL) KLL := by
  let rows := projectFirst KLL UL
  let marks := projectSecond KLL UL
  let flags := columnFlagsProgram P
  let ks := (framedPrefixRange unitBitEncoding).comp
    (((lengthFramedList unitBitEncoding).comp marks).fanout marks)
  let inputs := (attachRetainedToFramedList NB (prodBitEncoding (prodBitEncoding KLL BL) UL)).comp
    (ks.fanout ((rows.fanout flags).fanout marks))
  let flagAt : Program (KerInput P.K) Bool (kerInputBits P) boolBitEncoding :=
    (selectFramedListGetD boolBitEncoding false).comp
      ((projectFirst NB _).fanout ((projectSecond KLL BL).comp ((projectFirst _ UL).comp (projectSecond NB _))))
  let one : Program (KerInput P.K) (Option (List P.K)) (kerInputBits P) (optionBitEncoding KL) :=
    (selectByBool (optionBitEncoding KL)).comp (flagAt.fanout
      ((constant (kerInputBits P) (optionBitEncoding KL) none).fanout
        ((optionSome KL).comp (kerVectorProgram P))))
  exact (compactOptionFramedList KL []).comp ((mapFramedList one).comp inputs)

open scoped Classical in
/-- **The kernel basis program prints the kernel vectors of the unflagged columns.** -/
theorem kernelBasisProgram_eq {m c : ℕ} (B : Matrix (Fin m) (Fin c) P.K) :
    (kernelBasisProgram P).run (List.ofFn fun i => List.ofFn (B i), List.replicate c ()) =
      (List.finRange c).filterMap fun k => if Flagged B k then none else some (List.ofFn (kerVec B k)) := by
  simp only [kernelBasisProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    compactOptionFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, framedPrefixRange_run,
    lengthFramedList_run, List.length_replicate, min_self, List.map_map, Function.comp_def,
    columnFlagsProgram_eq_flagged]
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.filterMap_map]
  congr 1
  funext k
  simp only [Function.comp_def, selectByBool_run, selectFramedListGetD_run, constant_run, optionSome_run]
  rw [List.getElem?_ofFn]
  by_cases h : Flagged B k
  · simp [h]
  · simp only [h, k.isLt, decide_false, Option.getD_some, dite_true, Bool.false_eq_true, ite_false]
    rw [kerVectorProgram_eq P B k h]
    rfl

end KernelProgram

end SymPlGH.Statement.FieldSolve
