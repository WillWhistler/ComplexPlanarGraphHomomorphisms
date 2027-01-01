module

public import SymPlGH.Problem.ShoreBalanceCongruences
public import SymPlGH.Complexity.Structured.FixedIntegerDivision
public import SymPlGH.Complexity.Structured.FramedListFixedReplace
public import SymPlGH.Complexity.Structured.IntegerListSum

/-!
# Costed completion of signed demands on two shores

The program sums the two framed demand lists, divides their
difference by the fixed gcd and uses fixed Bézout coefficients to
adjust the first entry on each shore. The corrected residues are
written in the common modulus for the exact incidence solver.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity.Structured
open scoped Matrix

abbrev ShoreBalanceProgram.Integers := listBitEncoding intBitEncoding
open ShoreBalanceProgram
abbrev ShoreBalanceProgram.Naturals := listBitEncoding natBitEncoding

def shiftFirstIntegerProgram :
    Program (List ℤ × ℤ) (List ℤ) (prodBitEncoding Integers intBitEncoding) Integers := by
  let I := prodBitEncoding Integers intBitEncoding
  let entries := projectFirst Integers intBitEncoding
  let shift := projectSecond Integers intBitEncoding
  let first := integerListSum.comp
    ((takeFramedList intBitEncoding).comp ((constant I natBitEncoding 1).fanout entries))
  let shifted := integerAddition.comp (first.fanout shift)
  exact (replaceFixedFramedList intBitEncoding 0).comp (entries.fanout shifted)

private theorem shiftFirstIntegerProgram_run (entries : List ℤ) (shift : ℤ) :
    shiftFirstIntegerProgram.run (entries, shift) =
      (entries.headD 0 + shift) :: entries.drop 1 := by
  cases entries <;> simp [shiftFirstIntegerProgram]

def integerResidueProgram (M : ℕ) (positive : 0 < M) :
    Program ℤ ℕ intBitEncoding natBitEncoding := by
  have hM : (M : ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  exact integerToNatural.comp
    ((projectSecond intBitEncoding intBitEncoding).comp
      (fixedIntegerDivModProgram M hM))

@[simp] theorem integerResidueProgram_run (M : ℕ) (positive : 0 < M) (value : ℤ) :
    (integerResidueProgram M positive).run value = (value : ZMod M).val := by
  let : NeZero M := ⟨positive.ne'⟩
  simp only [integerResidueProgram, Program.comp_run, projectSecond_run,
    fixedIntegerDivModProgram_run, integerToNatural_run, ← ZMod.val_intCast value]
  rfl

def shoreBalanceStepProgram (l r : ℕ) (positive : 0 < l.gcd r) :
    Program (List ℤ × List ℤ) ℤ (prodBitEncoding Integers Integers) intBitEncoding := by
  have hg : (l.gcd r : ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  let left := integerListSum.comp (projectFirst Integers Integers)
  let right := integerListSum.comp (projectSecond Integers Integers)
  let delta := integerSubtraction.comp (left.fanout right)
  exact (projectFirst intBitEncoding intBitEncoding).comp
    ((fixedIntegerDivModProgram (l.gcd r : ℤ) hg).comp delta)

@[simp] theorem shoreBalanceStepProgram_run (l r : ℕ) (positive : 0 < l.gcd r)
    (left right : List ℤ) :
    (shoreBalanceStepProgram l r positive).run (left, right) =
      (left.sum - right.sum) / (l.gcd r : ℤ) := by
  simp [shoreBalanceStepProgram]

/-- Write the Bézout-adjusted demand lists in the common modulus. -/
def balanceShoreDemandWordsProgram (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    Program (List ℤ × List ℤ) (List ℕ × List ℕ)
      (prodBitEncoding Integers Integers) (prodBitEncoding Naturals Naturals) := by
  let I := prodBitEncoding Integers Integers
  let step := shoreBalanceStepProgram l r (Nat.gcd_pos_of_pos_left r hl)
  let leftShift := integerMultiplication.comp
    ((constant I intBitEncoding (-(l : ℤ) * l.gcdA r)).fanout step)
  let rightShift := integerMultiplication.comp
    ((constant I intBitEncoding ((r : ℤ) * l.gcdB r)).fanout step)
  let left := shiftFirstIntegerProgram.comp ((projectFirst Integers Integers).fanout leftShift)
  let right := shiftFirstIntegerProgram.comp ((projectSecond Integers Integers).fanout rightShift)
  let residues := mapFramedList (integerResidueProgram (l.lcm r) (Nat.lcm_pos hl hr))
  exact (residues.comp left).fanout (residues.comp right)

private theorem shiftFirstIntegerProgram_run_ofFn {n : ℕ} (positive : 0 < n)
    (demand : Fin n → ℤ) (c : ℤ) :
    shiftFirstIntegerProgram.run (List.ofFn demand, c) =
      List.ofFn (fun i => demand i + if i = ⟨0, positive⟩ then c else 0) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [shiftFirstIntegerProgram_run, List.ofFn_succ, List.ofFn_succ]
    simp [Fin.succ_ne_zero]

/-- On nonempty shores the physical words agree with the mathematical
corrections at the first vertex of each shore. -/
theorem balanceShoreDemandWordsProgram_run (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (left : Fin m → ℤ) (right : Fin n → ℤ) :
    let M := l.lcm r
    let balanced := balanceShoreDemands l r left right ⟨0, hm⟩ ⟨0, hn⟩
    (balanceShoreDemandWordsProgram l r hl hr).run (List.ofFn left, List.ofFn right) =
      (residueVectorWord (fun i => (balanced.1 i : ZMod M)),
        residueVectorWord (fun j => (balanced.2 j : ZMod M))) := by
  simp only [balanceShoreDemandWordsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, integerMultiplication_run,
    shoreBalanceStepProgram_run, List.sum_ofFn, mapFramedList_run,
    shiftFirstIntegerProgram_run_ofFn hm, shiftFirstIntegerProgram_run_ofFn hn,
    List.map_ofFn, Function.comp_def, integerResidueProgram_run, residueVectorWord,
    balanceShoreDemands]
  congr 1
  apply congrArg List.ofFn
  funext i
  congr 2
  split_ifs <;> ring

/-- Signed target demands, in original vertex order on each shore. -/
abbrev ShoreDemandInput := GraphCode × List ℤ × List ℤ

/-- The bit encoding of `ShoreDemandInput`. -/
def shoreDemandInputBits : BitEncoding ShoreDemandInput :=
  prodBitEncoding graphNumericEncoding (prodBitEncoding Integers Integers)

/-- Pay the corrected shore demands and the incidence system in one
standard-TM2 program for fixed positive moduli. -/
def unequalShoreIncidenceOffsetProgram (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    Program ShoreDemandInput (Option (List ℕ)) shoreDemandInputBits (optionBitEncoding Naturals) := by
  let E := prodBitEncoding Integers Integers
  let graph := projectFirst graphNumericEncoding E
  let demands := projectSecond graphNumericEncoding E
  let correct := (balanceShoreDemandWordsProgram l r hl hr).comp demands
  exact (incidenceDeficitOffsetProgram (l.lcm r) (Nat.lcm_pos hl hr)).comp
    (graph.fanout correct)

/-- On a connected bipartite graph with two nonempty shores, the
compatible demand condition gives one bounded count per literal
edge, paying both original congruences. -/
theorem unequalShoreIncidenceOffsetProgram_some_solution
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) (g : GraphCode) (valid : g.Valid)
    (leftPositive : 0 < g.leftVertices) (rightPositive : 0 < g.rightVertices)
    (connected : ∀ v, Relation.EqvGen
      (SymPlGH.Algorithm.Pfaffian.EndpointStep (g.toGraph valid).src (g.toGraph valid).dst)
        v (.inl ⟨0, leftPositive⟩))
    (left : Fin g.leftVertices → ℤ) (right : Fin g.rightVertices → ℤ)
    (compatible : ShoreDemandsCompatible l r left right) :
    ∃ word, (unequalShoreIncidenceOffsetProgram l r hl hr).run
        (g, List.ofFn left, List.ofFn right) = some word ∧
      word.length = g.edges.length ∧ (∀ n ∈ word, n < l.lcm r) ∧
      (∀ x : Fin g.leftVertices,
        (g.residueIncidenceMatrix l *ᵥ residueWordVector l g.edges.length word)
          (Fin.castAdd g.rightVertices x) = (left x : ZMod l)) ∧
      (∀ y : Fin g.rightVertices,
        (g.residueIncidenceMatrix r *ᵥ residueWordVector r g.edges.length word)
          (Fin.natAdd g.leftVertices y) = (right y : ZMod r)) := by
  obtain ⟨word, exactCounts, laws⟩ := incidenceDeficitOffsetProgram_some_of_gcdBalance
    l r hl hr g valid ⟨0, leftPositive⟩ ⟨0, rightPositive⟩ connected left right compatible
  refine ⟨word, ?_, laws⟩
  change (incidenceDeficitOffsetProgram (l.lcm r) (Nat.lcm_pos hl hr)).run
    (g, (balanceShoreDemandWordsProgram l r hl hr).run (List.ofFn left, List.ofFn right)) = some word
  rw [balanceShoreDemandWordsProgram_run l r hl hr leftPositive rightPositive]
  exact exactCounts

end SymPlGH.TwoSorted
