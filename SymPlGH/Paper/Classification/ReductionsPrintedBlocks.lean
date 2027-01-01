module

public import SymPlGH.Paper.Classification.ReductionsPrintedQueries
public import SymPlGH.Paper.Blocks
public import SymPlGH.Problem.SupportBlockFieldReduction
public import SymPlGH.Problem.SupportBlockRootValue
public import SymPlGH.Problem.Rooted.RootedOrbit
public import SymPlGH.Bridge.Challenge.ChallengeFieldListSum
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Statement.EncodingProperties

/-!
# Theorem 2.2 (ii) as reductions

**Theorem 2.2 (ii).** The problem of every block of `M` reduces to `PlGH(M)`
(`block_reduces`), and the value of a planar graph for `M` is computed in
polynomial time with oracles for the problems of the blocks of `M`
(`reduces_blocks`). In particular `PlGH(M)` is in FP if and only if the
problem of every block is, and it is `#P`-hard if the problem of some block
is. Both reductions hold for every matrix; Theorem 2.2 (ii) states them for
the matrices whose blocks are all of the three kinds.

The oracles for the problems of the blocks are one oracle for their disjoint
union: a question is a pair of a colour `x` and a plane graph `G`, written as
the bracketed pair of the binary word of `x` and the word of `G`, and the
answer is the value of `G` for the block of `x` (`blockOracle`). The
reduction splits the graph into its connected components and asks, for each
component, the value of the component for one colour of every block; the
value of a connected graph is the sum over the blocks of its values for the
blocks, and the value of a graph is the product over its components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Paper (blockPresentation blockColours blockColours_eq_supportBlockFinset)
open PlanarHom.Complexity (numberFieldEncoding)

variable {q : ℕ}

/-! ### The questions to the blocks -/

/-- The word of a question to the oracle of the blocks: the bracketed pair of
the binary word of a colour and the word of a plane graph. -/
def blockQueryWord : Fin q × PlaneGraphInput → List Alphabet :=
  SymPlGH.Statement.encodePair (fun x : Fin q => SymPlGH.Statement.encodeNat x.val)
    encodePlaneGraphInput

theorem blockQueryWord_injective : Function.Injective (blockQueryWord (q := q)) :=
  SymPlGH.Statement.encodePair_injective_of_noComma _ _
    (fun _ _ h => Fin.ext (SymPlGH.Statement.encodeNat_injective h))
    encodePlaneGraphInput_injective (fun _ => by simp [SymPlGH.Statement.encodeNat])

/-- The oracle of the blocks of `P`: the value of a plane graph for the block
of a colour. -/
def blockOracle (P : Presentation q) (question : Fin q × PlaneGraphInput) : P.field.K :=
  value (blockPresentation P question.1) question.2

/-- The physical writer of a pair of words as their bracketed pair. -/
noncomputable def pairWordWitness {α β : Type} (e₁ : α → List Alphabet) (e₂ : β → List Alphabet)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (h : Function.Injective (SymPlGH.Statement.encodePair e₁ e₂)) :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding (bitizedEncoding e₁ h₁) (bitizedEncoding e₂ h₂)).encode
      (bitizedEncoding (SymPlGH.Statement.encodePair e₁ e₂) h).encode
      (id : α × β → α × β) where
  tm := RecoveryPairMachine.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := RecoveryPairMachine.pairWitness.time
  outputsFun pair := by
    simpa [RecoveryPairMachine.pairWitness, bitizedEncoding_encode, prodBitEncoding_encode,
      SymPlGH.Statement.encodePair, id] using
        RecoveryPairMachine.pairWitness.outputsFun (e₁ pair.1, e₂ pair.2)

abbrev ReductionsPrintedBlocks.graphBits : SymPlGH.BitEncoding PlaneGraphInput :=
  bitizedEncoding encodePlaneGraphInput encodePlaneGraphInput_injective
open ReductionsPrintedBlocks

abbrev ReductionsPrintedBlocks.colourBits : SymPlGH.BitEncoding (Fin q) :=
  bitizedEncoding (fun x : Fin q => SymPlGH.Statement.encodeNat x.val)
    (fun _ _ h => Fin.ext (SymPlGH.Statement.encodeNat_injective h))

/-- The encoding of the questions to the blocks. -/
abbrev blockQueryBits : SymPlGH.BitEncoding (Fin q × PlaneGraphInput) :=
  bitizedEncoding (blockQueryWord (q := q)) blockQueryWord_injective

/-- The question about a fixed colour and a plane graph. -/
noncomputable def blockQuestionProgram (x : Fin q) :
    Program PlaneGraphInput (Fin q × PlaneGraphInput) graphBits blockQueryBits :=
  (Program.ofPolytime (prodBitEncoding colourBits graphBits) blockQueryBits id
      ⟨pairWordWitness _ _ _ _ blockQueryWord_injective⟩).comp
    ((constant graphBits colourBits x).fanout (Program.identity graphBits))

theorem blockQuestionProgram_run (x : Fin q) (input : PlaneGraphInput) :
    (blockQuestionProgram x).run input = (x, input) := rfl

/-- A connected nonempty plane graph, read as a plane graph. -/
noncomputable def connectedGraphProgram :
    Program ConnectedNonemptyPlaneGraphInput PlaneGraphInput connectedNonemptyPublicBits
      graphBits where
  run input := input.val.val
  outputSize := by
    obtain ⟨c, e, h⟩ := polynomialOutputSize_id graphBits
    exact ⟨c, e, fun input => h input.val.val⟩
  polytime := by
    obtain ⟨w⟩ := identity_polytime graphBits
    exact ⟨{ w with outputsFun := fun input => w.outputsFun input.val.val }⟩

/-! ### The value of a connected graph as a sum over the blocks -/

open Classical in
/-- One colour of every block of the support of `P`. -/
def blockRepresentatives (P : Presentation q) : List (Fin q) :=
  (Finset.univ : Finset (PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric).ConnectedComponent).toList.map
    fun c => Quot.out c

theorem value_restrictToFinset_congr (P : Presentation q) {S S' : Finset (Fin q)} (h : S = S')
    (input : PlaneGraphInput) :
    value (P.restrictToFinset S) input = value (P.restrictToFinset S') input := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- **The value of a connected graph is the sum of its values for the blocks.** -/
theorem value_eq_sum_blockRepresentatives (P : Presentation q)
    (input : ConnectedNonemptyPlaneGraphInput) :
    value P input.val.val =
      ((blockRepresentatives P).map fun x => blockOracle P (x, input.val.val)).sum := by
  have hrep : ∀ c : (PlanarHom.RootedRestriction.colorSupport P.interaction.table
      P.interaction.symmetric).ConnectedComponent,
      blockOracle P (Quot.out c, input.val.val) =
        value (P.restrictToFinset (supportBlockFinset P c)) input.val.val := by
    intro c
    unfold blockOracle blockPresentation
    refine value_restrictToFinset_congr P ?_ _
    rw [blockColours_eq_supportBlockFinset]
    exact congrArg (supportBlockFinset P) (Quot.out_eq c)
  rw [blockRepresentatives, List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_def, hrep, supportBlock_value_eq_selectedRooted,
    selectedRootedValueAtZero]
  rw [← sum_rootedValueAt_eq_value P input.val.val ⟨0, input.val.property⟩]
  simp only [supportBlockFinset, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun colour _ => ?_
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
  rw [Finset.sum_ite_eq]
  simp

/-- The value bits of the answers in the challenge's value word. -/
abbrev ReductionsPrintedBlocks.ValueBits (P : Presentation q) :=
  SymPlGH.Bridge.valueBitEncoding P.field.toValueCodecPresentation

/-- **A connected graph from the blocks**: one question for every block, on
the same graph, and the sum of the answers. -/
noncomputable def connectedFromBlocksQuery (P : Presentation q) :
    StructuredFiniteQuery connectedNonemptyPublicBits blockQueryBits (ValueBits P) (ValueBits P)
      (fun input : ConnectedNonemptyPlaneGraphInput => value P input.val.val)
      (blockOracle P) where
  queries input := (blockRepresentatives P).map fun x => (x, input.val.val)
  recover _ answers := answers.sum
  correct input := by
    change (List.map (blockOracle P) (List.map (fun x => (x, input.val.val))
      (blockRepresentatives P))).sum = (value P input.val.val : P.field.K)
    rw [List.map_map, value_eq_sum_blockRepresentatives P input]
    rfl
  queryProgram := (listFixedPrograms graphBits blockQueryBits
    ((blockRepresentatives P).map blockQuestionProgram)).comp connectedGraphProgram
  recoveryProgram := (bitizedFieldListSumProgram P.field.toValueCodecPresentation).comp
    (projectSecond connectedNonemptyPublicBits (SymPlGH.listBitEncoding (ValueBits P)))
  queryProgram_run input := by
    simp only [Program.comp_run, listFixedPrograms_run, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    exact blockQuestionProgram_run x _
  recoveryProgram_run input := by
    simp only [Program.comp_run, projectSecond_run, bitizedFieldListSumProgram_run]

/-- **A plane graph from the blocks**: the components, then the blocks on each
component. -/
noncomputable def fromBlocksQuery (P : Presentation q) :
    StructuredFiniteQuery publicInputBits.toFinEncoding blockQueryBits
      (fieldBits P.field) (fieldBits P.field) (value P) (blockOracle P) :=
  ((connectedFromBlocksQuery P).comp (componentNonemptyStructuredFiniteQuery P)).recodeValues
    (ghPublicAnswerReader P.field) (ghFieldAnswerToPublic P.field)
    (ghPublicAnswerReader_run P.field) (ghFieldAnswerToPublic_run P.field)

theorem blockQueryBits_size_ge (question : Fin q × PlaneGraphInput) :
    SymPlGH.BitEncoding.size graphBits question.2 ≤ (blockQueryBits (q := q)).size question := by
  have h1 := bitizedEncoding_size blockQueryWord blockQueryWord_injective question
  have h2 := bitizedEncoding_size encodePlaneGraphInput encodePlaneGraphInput_injective question.2
  change (bitizedEncoding encodePlaneGraphInput encodePlaneGraphInput_injective).size question.2 ≤
    (bitizedEncoding blockQueryWord blockQueryWord_injective).size question
  rw [h1, h2]
  simp [blockQueryWord, SymPlGH.Statement.encodePair]
  omega

/-- The answers of the oracle of the blocks have polynomial size. -/
theorem blockOracle_polynomialOutputSize (P : Presentation q) :
    PolynomialOutputSize (blockQueryBits (q := q)) (fieldBits P.field) (blockOracle P) := by
  choose c e h using fun x : Fin q => ghFieldValue_polynomialOutputSize (blockPresentation P x)
  refine ⟨∑ x, c x, Finset.univ.sup e, fun question => ?_⟩
  have hx := h question.1 question.2
  have hs := blockQueryBits_size_ge (q := q) question
  have hpow : (SymPlGH.BitEncoding.size graphBits question.2 + 1) ^ e question.1 ≤
      ((blockQueryBits (q := q)).size question + 1) ^ Finset.univ.sup e :=
    (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ _)))
  have hc : c question.1 ≤ ∑ x, c x :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  calc (fieldBits P.field).size (blockOracle P question)
      ≤ c question.1 * (SymPlGH.BitEncoding.size graphBits question.2 + 1) ^ e question.1 := hx
    _ ≤ (∑ x, c x) * ((blockQueryBits (q := q)).size question + 1) ^ Finset.univ.sup e :=
      Nat.mul_le_mul hc hpow

/-! ### Theorem 2.2 (ii) -/

/-- **Theorem 2.2 (ii), first half.** The problem of every block of `M`
reduces to `PlGH(M)`. -/
theorem block_reduces (P : Presentation q) (x : Fin q) : Reduces (blockPresentation P x) P := by
  unfold blockPresentation
  rw [blockColours_eq_supportBlockFinset]
  exact reduces_of_publicFiniteQuery (supportBlockAllFieldFiniteQuery P _)

/-- **Theorem 2.2 (ii), second half.** The value of a planar graph for `M` is
computed in polynomial time with oracles for the problems of the blocks of
`M`: an oracle reduction to the oracle `blockOracle` that answers, for a
colour `x` and a plane graph, the value of the graph for the block of `x`. -/
theorem reduces_blocks (P : Presentation q) :
    Nonempty (OracleReduction encodePlaneGraphInput (encodeValue P.field)
      (blockQueryWord (q := q)) (encodeValue P.field) (blockOracle P) (value P)) :=
  ⟨wordQueryOracleReduction encodePlaneGraphInput encodePlaneGraphInput_injective
    wrapped_encodePlaneGraphInput blockQueryWord blockQueryWord_injective (fromBlocksQuery P)
    (blockOracle_polynomialOutputSize P)⟩

/-- **Theorem 2.2 (ii).** The problem of every block of `M` reduces to
`PlGH(M)`, and the value of a planar graph for `M` is computed in polynomial
time with oracles for the problems of the blocks of `M`. In particular,
`PlGH(M)` is in FP if and only if the problem of every block of `M` is, and it
is `#P`-hard if the problem of some block is. -/
theorem blocks_reductions (P : Presentation q) :
    (∀ x : Fin q, Reduces (blockPresentation P x) P) ∧
      Nonempty (OracleReduction encodePlaneGraphInput (encodeValue P.field)
        (blockQueryWord (q := q)) (encodeValue P.field) (blockOracle P) (value P)) ∧
      (HasPolynomialTimeAlgorithm P ↔ ∀ x : Fin q,
        HasPolynomialTimeAlgorithm (blockPresentation P x)) ∧
      ((∃ x : Fin q, IsTuringHard (blockPresentation P x)) → IsTuringHard P) :=
  ⟨block_reduces P, reduces_blocks P, SymPlGH.Paper.hasPolynomialTimeAlgorithm_iff_blocks P,
    fun ⟨x, h⟩ => SymPlGH.Paper.isTuringHard_of_block P x h⟩

end SymPlGH.Classification
