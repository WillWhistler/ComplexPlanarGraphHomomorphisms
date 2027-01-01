module

public import SymPlGH.Paper.RealHadamard.CofacialPinsFacesProgramRows

/-!
# The evaluator with pins on several faces in polynomial time

For a fixed number `k` of faces, the evaluator with pins on `k` faces is a standard
polynomial-time program on pinned graph codes with `64k` states. The `4^(8k)`
sectors form a fixed list, so their values are added by a fixed chain of programs,
one per sector. The evaluator multiplies the shore count, the twin factor and `4`
per free vertex of the colours with this sum. A pinned graph code is read as its
vertex count, its ordered edge occurrences and its pins.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.Problem.GraphMatrix
open SymPlGH.Bridge.FiniteNetworkCyclicSmith

noncomputable section

abbrev CofacialPinsFacesProgram.Z := intBitEncoding
open CofacialPinsFacesProgram
abbrev CofacialPinsFacesProgram.GE := pinnedNumericGraphEncoding

/-! ### The sum over the sectors -/

/-- The sum of the values of the systems of a fixed list of sectors of `k` faces. -/
def sectorSumProgram (k : ℕ) : List (List (Bool × Bool)) → Program PinnedNumericGraph ℤ GE Z
  | [] => constant GE Z 0
  | sector :: rest =>
      integerAddition.comp ((sectorSystemValueProgram k sector).fanout (sectorSumProgram k rest))

@[simp] theorem sectorSumProgram_run (k : ℕ) (sectors : List (List (Bool × Bool))) (n : ℕ)
    (edges pins : List (ℕ × ℕ)) :
    (sectorSumProgram k sectors).run ((n, edges), pins) =
      (sectors.map (sectorSystemValue k n edges pins)).sum := by
  induction sectors with
  | nil => simp [sectorSumProgram]
  | cons sector rest ih => simp [sectorSumProgram, ih]

/-! ### The numeric evaluator -/

/-- The numeric evaluator with `k` faces: the shore count, the twin factor and `4`
per free vertex of the colours, times the sum of the sector values. -/
def facesEvaluateNumericProgram (k : ℕ) :
    Program PinnedNumericGraph ℤ pinnedNumericGraphEncoding intBitEncoding := by
  let shore := naturalToInteger.comp (shoreSolutionCountProgram.comp colourInputProgram)
  let twin := twinFactorValueProgram.comp colourInputProgram
  let power := freeVertexPowerProgram.comp colourInputProgram
  let four := naturalToInteger.comp (multiplication.comp (power.fanout power))
  let product := integerMultiplication.comp
    ((integerMultiplication.comp ((integerMultiplication.comp
      (shore.fanout twin)).fanout four)).fanout (sectorSumProgram k (sectorList (8 * k))))
  exact product.transport (fun g => facesEvaluateNumeric k g.1.1 g.1.2 g.2) (by
    rintro ⟨⟨n, edges⟩, pins⟩
    simp only [product, shore, twin, power, four, Program.comp_run, Program.fanout_run,
      integerMultiplication_run, naturalToInteger_run, shoreSolutionCountProgram_run,
      twinFactorValueProgram_run, multiplication_run, freeVertexPowerProgram_run,
      colourInputProgram_run, sectorSumProgram_run, facesEvaluateNumeric]
    congr 2
    rw [← mul_pow]
    norm_num)

@[simp] theorem facesEvaluateNumericProgram_run (k n : ℕ) (edges pins : List (ℕ × ℕ)) :
    (facesEvaluateNumericProgram k).run ((n, edges), pins) = facesEvaluateNumeric k n edges pins :=
  rfl

/-! ### The evaluator on pinned graph codes -/

/-- The evaluator with pins on `k` faces as one program on pinned graph codes with
`64k` states. -/
def facesEvaluateProgram (k : ℕ) :
    Program (PinnedGraphCode (64 * k)) ℤ (pinnedGraphCodeBitEncoding (64 * k)) intBitEncoding :=
  ((facesEvaluateNumericProgram k).comp (pinnedCodeInputProgram (64 * k))).transport
    (fun source => facesEvaluateNumeric k source.val.1.val.variableCount (codeEdges source)
      source.val.2) (fun _ => rfl)

@[simp] theorem facesEvaluateProgram_run (k : ℕ) (source : PinnedGraphCode (64 * k)) :
    (facesEvaluateProgram k).run source =
      facesEvaluateNumeric k source.val.1.val.variableCount (codeEdges source) source.val.2 := rfl

/-- For a fixed number `k` of faces, the evaluator with pins on `k` faces is
computable in polynomial time on pinned graph codes with `64k` states. -/
theorem facesEvaluate_polytime (k : ℕ) :
    PolytimeComputable (pinnedGraphCodeBitEncoding (64 * k)) intBitEncoding
      (fun source : PinnedGraphCode (64 * k) =>
        facesEvaluateNumeric k source.val.1.val.variableCount (codeEdges source) source.val.2) :=
  (facesEvaluateProgram k).polytime

/-- For a fixed number `k` of faces, the numeric evaluator is computable in
polynomial time. -/
theorem facesEvaluateNumeric_polytime (k : ℕ) :
    PolytimeComputable pinnedNumericGraphEncoding intBitEncoding
      fun g => facesEvaluateNumeric k g.1.1 g.1.2 g.2 :=
  (facesEvaluateNumericProgram k).polytime

/-- The value of the system of a fixed sector is computable in polynomial time. -/
theorem sectorSystemValue_polytime (k : ℕ) (sector : List (Bool × Bool)) :
    PolytimeComputable pinnedNumericGraphEncoding intBitEncoding
      fun g => sectorSystemValue k g.1.1 g.1.2 g.2 sector :=
  (sectorSystemValueProgram k sector).polytime

end

end SymPlGH.Paper.RealHadamard
