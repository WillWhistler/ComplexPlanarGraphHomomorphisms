module

public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Statement.FieldPowerProgram

/-!
# Exact recovery of the two-state value from BG hub coefficients

Each physical vertex pays for one exponent slot. For every possible
number of vertices in the second class, the recovery reads the
coefficient indexed by the corresponding threshold power. Division by
the fixed-chart multiplicity followed by summation removes the choices
of hub colours and the original colours in their row classes.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

/-- Ordered colour-class sizes, with one occurrence per selected
ordered hub pair, give the multiplicity of a fixed two-state word. -/
def hubClassMultiplicity {K : Type*} [Semiring K]
    (classes : List (K × K)) (n k : ℕ) : K :=
  (classes.map fun pair => pair.1 ^ (n - k) * pair.2 ^ k).sum

abbrev GraphMatrixBGHubCoefficientReadout.U := listBitEncoding unitBitEncoding
open GraphMatrixBGHubCoefficientReadout
abbrev GraphMatrixBGHubCoefficientReadout.R {d : ℕ} (P : Presentation d) := listBitEncoding P.bitEncoding
abbrev GraphMatrixBGHubCoefficientReadout.Rows {d : ℕ} (P : Presentation d) := prodBitEncoding (R P) (R P)
abbrev GraphMatrixBGHubCoefficientReadout.Classes {d : ℕ} (P : Presentation d) := prodBitEncoding P.bitEncoding P.bitEncoding
abbrev GraphMatrixBGHubCoefficientReadout.Splits := prodBitEncoding U U

/-- The input contains an unweighted vertex frame and two parallel
lists of third-axis keys and recovered coefficients. -/
abbrev Presentation.hubCoefficientReadoutInputEncoding {d : ℕ} (P : Presentation d) :=
  prodBitEncoding U (Rows P)

def hubClassProductProgram {d : ℕ} (P : Presentation d) :
    Program ((List Unit × List Unit) × (P.K × P.K)) P.K
      (prodBitEncoding Splits (Classes P)) P.bitEncoding := by
  let split := projectFirst Splits (Classes P)
  let classes := projectSecond Splits (Classes P)
  let firstFrames := (projectFirst U U).comp split
  let secondFrames := (projectSecond U U).comp split
  let first := (projectFirst P.bitEncoding P.bitEncoding).comp classes
  let second := (projectSecond P.bitEncoding P.bitEncoding).comp classes
  let firstPower := P.fieldPowerMarkersProgram.comp (first.fanout secondFrames)
  let secondPower := P.fieldPowerMarkersProgram.comp (second.fanout firstFrames)
  exact P.multiplicationProgram.comp (firstPower.fanout secondPower)

private theorem hubClassProductProgram_run {d : ℕ} (P : Presentation d)
    (firstFrames secondFrames : List Unit) (pair : P.K × P.K) :
    (hubClassProductProgram P).run ((firstFrames, secondFrames), pair) =
      pair.1 ^ secondFrames.length * pair.2 ^ firstFrames.length := by
  simp [hubClassProductProgram]

def hubClassWeightProgram {d : ℕ} (P : Presentation d)
    (classes : List (P.K × P.K)) :
    Program (List Unit × List Unit) P.K Splits P.bitEncoding := by
  let sizes := constant Splits (listBitEncoding (Classes P)) classes
  let terms := (retainedWordRow (hubClassProductProgram P)).comp
    ((Program.identity Splits).fanout sizes)
  exact P.fieldListSum.comp terms

private theorem hubClassWeightProgram_run {d : ℕ} (P : Presentation d)
    (classes : List (P.K × P.K)) (vertices : List Unit)
    (k : ℕ) (bound : k ≤ vertices.length) :
    (hubClassWeightProgram P classes).run (vertices.take k, vertices.drop k) =
      hubClassMultiplicity classes vertices.length k := by
  simp [hubClassWeightProgram, hubClassProductProgram_run, retainedWordRow_run,
    hubClassMultiplicity, Nat.min_eq_left bound]

def hubCoefficientTermProgram {d : ℕ} (P : Presentation d)
    (s : P.K) (classes : List (P.K × P.K)) :
    Program ((List Unit × (List P.K × List P.K)) × ℕ) P.K
      (prodBitEncoding P.hubCoefficientReadoutInputEncoding natBitEncoding) P.bitEncoding := by
  let input := projectFirst P.hubCoefficientReadoutInputEncoding natBitEncoding
  let index := projectSecond P.hubCoefficientReadoutInputEncoding natBitEncoding
  let vertices := (projectFirst U (Rows P)).comp input
  let rows := (projectSecond U (Rows P)).comp input
  let split := (splitAtFramedList unitBitEncoding).comp (index.fanout vertices)
  let firstFrames := (projectFirst U U).comp split
  let threshold := constant (prodBitEncoding P.hubCoefficientReadoutInputEncoding natBitEncoding)
    P.bitEncoding s
  let key := P.fieldPowerMarkersProgram.comp (threshold.fanout firstFrames)
  let coeff := (firstValueForKey P.bitEncoding P.bitEncoding 0).comp (key.fanout rows)
  let divisor := (hubClassWeightProgram P classes).comp split
  exact P.divisionProgram.comp (coeff.fanout divisor)

private theorem hubCoefficientTermProgram_run {d : ℕ} (P : Presentation d)
    (s : P.K) (classes : List (P.K × P.K)) (vertices : List Unit)
    (nodes coefficients : List P.K) (k : ℕ) (bound : k ≤ vertices.length) :
    (hubCoefficientTermProgram P s classes).run ((vertices, (nodes, coefficients)), k) =
      coefficients[nodes.idxOf (s ^ k)]?.getD 0 /
        hubClassMultiplicity classes vertices.length k := by
  simp [hubCoefficientTermProgram, Nat.min_eq_left bound,
    hubClassWeightProgram_run P classes vertices k bound]

/-- Remove the colour-class multiplicities from the recovered third
axis. Only physical vertex frames control the length of the summation. -/
def Presentation.hubCoefficientReadoutProgram {d : ℕ} (P : Presentation d)
    (s : P.K) (classes : List (P.K × P.K)) :
    Program (List Unit × (List P.K × List P.K)) P.K
      P.hubCoefficientReadoutInputEncoding P.bitEncoding := by
  let indices := (framedRangeSucc unitBitEncoding).comp (projectFirst U (Rows P))
  let terms := (retainedWordRow (hubCoefficientTermProgram P s classes)).comp
    ((Program.identity P.hubCoefficientReadoutInputEncoding).fanout indices)
  exact P.fieldListSum.comp terms

/-- Once each selected fibre equals its multiplicity times the fixed
two-state coefficient, the program returns their exact sum. -/
theorem Presentation.hubCoefficientReadoutProgram_correct {d : ℕ} (P : Presentation d)
    (s : P.K) (classes : List (P.K × P.K)) (vertices : List Unit)
    (nodes : List P.K) (coefficient : P.K → P.K) (expected : ℕ → P.K)
    (cover : ∀ k ≤ vertices.length, s ^ k ∈ nodes)
    (nonzero : ∀ k ≤ vertices.length, hubClassMultiplicity classes vertices.length k ≠ 0)
    (selected : ∀ k ≤ vertices.length,
      coefficient (s ^ k) = hubClassMultiplicity classes vertices.length k * expected k) :
    (P.hubCoefficientReadoutProgram s classes).run
      (vertices, (nodes, List.ofFn fun i : Fin nodes.length => coefficient (nodes.get i))) =
      ∑ k ∈ Finset.range (vertices.length + 1), expected k := by
  simp only [hubCoefficientReadoutProgram, Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run, framedRangeSucc_run, retainedWordRow_run,
    Presentation.fieldListSum_run]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.sum_congr rfl
  intro k hk
  have bound : k ≤ vertices.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [hubCoefficientTermProgram_run P s classes vertices nodes _ k bound]
  have index : nodes.idxOf (s ^ k) < nodes.length := List.idxOf_lt_length_of_mem (cover k bound)
  rw [List.getElem?_eq_getElem (by simpa using index)]
  simp only [List.getElem_ofFn, Option.getD_some, List.get_eq_getElem, List.getElem_idxOf]
  rw [selected k bound]
  exact mul_div_cancel_left₀ _ (nonzero k bound)

end
end SymPlGH.Statement
