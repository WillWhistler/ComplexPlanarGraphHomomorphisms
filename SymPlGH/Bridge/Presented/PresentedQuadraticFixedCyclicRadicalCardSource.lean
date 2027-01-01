module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicNumericGramSource
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramCanonicalRadicalProgram
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Paid radical cardinality on a generic fixed-cyclic source

The accepted numeric Gram and the same Smith support coset feed the
fixed-modulus Gram-preimage and generator-redundancy
counters. The source must identify that Gram kernel with the radical
of its normalized quadratic phase; the program computes the actual
two counts and their quotient.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedCyclicRadicalCardSource := natBitEncoding
abbrev NLL_presentedQuadraticFixedCyclicRadicalCardSource := listBitEncoding (listBitEncoding N_presentedQuadraticFixedCyclicRadicalCardSource)

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]
  (modulus : ℕ) (hpositive : 0 < modulus)
  (root : P.K)

/-- A source-paid optional radical-cardinality printer. Outer `none`
means infeasible affine support; inner `none` means a rejected
root-power Gram. -/
noncomputable def fixedCyclicQuadraticRadicalCardProgram :
    Program (FixedCyclicQuadraticNetworkWord P)
      (Option (Option ℕ))
      (fixedCyclicQuadraticNetworkEncoding P)
      (optionBitEncoding (optionBitEncoding N_presentedQuadraticFixedCyclicRadicalCardSource)) := by
  let numeric := fixedCyclicQuadraticSmithNumericGramProgram
    P modulus root hpositive
  let count := gramCanonicalRadicalProgram modulus hpositive
  let withCoset := mapOptionWithRetained count []
  let strip := mapOptionProgram (projectSecond NLL_presentedQuadraticFixedCyclicRadicalCardSource N_presentedQuadraticFixedCyclicRadicalCardSource) ([], 0)
  let inner : Program (CosetWord × Option (List (List ℕ)))
      (Option ℕ)
      (prodBitEncoding cosetEncoding
        (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalCardSource))
      (optionBitEncoding N_presentedQuadraticFixedCyclicRadicalCardSource) :=
    strip.comp (withCoset.comp
      (swapProduct cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalCardSource)))
  exact (mapOptionProgram inner
    ((0, ([], [])), none)).comp numeric

/-- The radical cardinality program computes the radical size. -/
@[simp] theorem fixedCyclicQuadraticRadicalCardProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticRadicalCardProgram P modulus
      hpositive root).run input =
      ((fixedCyclicQuadraticSmithNumericGramProgram
        P modulus root hpositive).run input).map
        fun packet =>
          packet.2.map fun rows =>
            (gramCanonicalRadicalProgram modulus hpositive).run
              (rows, packet.1) := by
  simp only [fixedCyclicQuadraticRadicalCardProgram,
    Program.comp_run, mapOptionProgram_run]
  cases h : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input with
  | none => simp
  | some packet =>
      rcases packet with ⟨coset, numeric⟩
      cases numeric <;>
        simp [Program.comp_run, mapOptionProgram_run,
          mapOptionWithRetained_run, swapProduct_run]

/-- On an accepted Gram, the paid count is the semantic radical
cardinality. The remaining premises state exactly the source's
generator-map and Gram-radical interpretation. -/
theorem fixedCyclicQuadraticRadicalCardProgram_accepted_exact
    {B : Type*} [AddCommGroup B] [Finite B]
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord) (rows : List (List ℕ))
    (hpacket : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input =
        some (coset, some rows))
    (generatorMap :
      (Fin rows.length → ZMod modulus) →+ B)
    (hsurjective : Function.Surjective generatorMap)
    (radical : AddSubgroup B)
    (hpreimage : ∀ coefficients,
      gramTypedRowHom modulus rows.length rows
        coefficients = 0 ↔
      generatorMap coefficients ∈ radical)
    (hkernel : Nat.card generatorMap.ker =
      Nat.card (cosetTypedGeneratorHom modulus coset).ker) :
    (fixedCyclicQuadraticRadicalCardProgram P modulus
      hpositive root).run input =
        some (some (Nat.card radical)) := by
  obtain ⟨_, hvalid, _, hlen, hrows, _⟩ :=
    fixedCyclicQuadraticSmithNumericGramProgram_accepted_exact
      P modulus root hpositive input coset rows hpacket
  have hshape : ∀ row ∈ rows,
      row.length = rows.length := by
    intro row hrow
    rw [hlen]
    exact (hrows row hrow).1
  have hcard := gramCanonicalRadicalProgram_exact
    modulus hpositive rows coset hshape hvalid.2.1
    generatorMap hsurjective radical hpreimage hkernel
  rw [fixedCyclicQuadraticRadicalCardProgram_run,
    hpacket]
  exact congrArg (fun count : ℕ => some (some count)) hcard

end SymPlGH.Bridge
