module

public import SymPlGH.Paper.RealHadamard.PrefixSumsPrimaryBridge
public import SymPlGH.Paper.RealHadamard.PrefixSumsPrimaryValue

/-!
# Prefix sums through the pinned primary split

Section 49. Read the odd core coordinates using Section 11 with
terminals: a prefix sum of the physical pinned value, with the original colours read so far as
pins, is the scalar of the split (the reference divisors of the free vertices and the odd
quadratic sum with the pinned odd labels fixed, which can be zero) times the two-power value on
the same graph (`pinnedPrimarySplit_value`). Suppose the residual block `C` is a real sign
Hadamard matrix and the induced degree fields at free vertices are scalars. Then the two-power
value has a scalar or a pin at every vertex, so it is the product of these scalars times a
prefix sum of the core, computed by `prefixSumProgram` (`fieldedValue_eq_prefix`). If some
induced degree field vanishes identically, the product of the scalars is zero and so is every
such prefix sum.

* `leftScalar`, `rightScalar`: the scalar at a vertex of the two-power value: the free degree
  field at a free vertex, the twin phase of the pinned colour to the degree, raised to the
  power of the lift, at a pin.
* `primary_prefix_sum`: the prefix sums in reverse elimination order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity.Structured
open SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open scoped Classical BigOperators

abbrev V_prefixSumsPrimary (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  {m n : ℕ}

/-- The scalar of the two-power value at a left vertex: the free degree field `sL` at its degree
residue if the vertex is free, and the twin phase of its pin to the degree residue, raised to
the power `k` of the lift, if it is pinned. -/
def leftScalar (k : ℕ) (sL : Fin D.period → F.K) (input : PinnedInput D)
    (i : Fin input.val.graph.val.leftVertices) : F.K :=
  (leftPin D input.val i).elim (sL (degreeResidue' D (input.val.graph.val.leftDegree i)))
    fun x => (D.leftPhase x ^ (degreeResidue' D (input.val.graph.val.leftDegree i)).val) ^ k

/-- The scalar of the two-power value at a right vertex, as `leftScalar`. -/
def rightScalar (k : ℕ) (sR : Fin D.period → F.K) (input : PinnedInput D)
    (j : Fin input.val.graph.val.rightVertices) : F.K :=
  (rightPin D input.val j).elim (sR (degreeResidue' D (input.val.graph.val.rightDegree j)))
    fun x => (D.rightPhase x ^ (degreeResidue' D (input.val.graph.val.rightDegree j)).val) ^ k

variable {D}

/-- The field of the projected pinned input at a left vertex is the projected field of its pin
code and degree residue. -/
theorem projected_leftField (lift : TwoPrimaryMarkLift (m := m) (n := n) (pinnedPresentation D)
    (pinnedPalette D))
    (input : PinnedInput D) (i : Fin input.val.graph.val.leftVertices) (y : Fin n) :
    (((lift.projectFieldedInput (pinnedResidueInput D input).val).leftMarks i).map
        (fun label => lift.inducedPalette.leftFields.get label y)).prod =
      lift.projectedField false
        (leftMark D (pinMarkCode (leftPin D input.val i))
            (degreeResidue' D (input.val.graph.val.leftDegree i))) y := by
  change ((lift.projectedWord false
      [leftMark D (pinMarkCode (leftPin D input.val i))
          (degreeResidue' D (input.val.graph.val.leftDegree i))]).map
        (fun label => numberedMarkTable lift.inducedPalette false label y)).prod = _
  rw [projectedWord_read]
  rw [projectedWordValue]
  erw [List.map_singleton, List.prod_singleton]

/-- The field of the projected pinned input at a right vertex is the projected field of its pin
code and degree residue. -/
theorem projected_rightField (lift : TwoPrimaryMarkLift (m := m) (n := n) (pinnedPresentation D)
    (pinnedPalette D))
    (input : PinnedInput D) (j : Fin input.val.graph.val.rightVertices) (y : Fin n) :
    (((lift.projectFieldedInput (pinnedResidueInput D input).val).rightMarks j).map
        (fun label => lift.inducedPalette.rightFields.get label y)).prod =
      lift.projectedField true
        (rightMark D (pinMarkCode (rightPin D input.val j))
            (degreeResidue' D (input.val.graph.val.rightDegree j))) y := by
  change ((lift.projectedWord true
      [rightMark D (pinMarkCode (rightPin D input.val j))
          (degreeResidue' D (input.val.graph.val.rightDegree j))]).map
        (fun label => numberedMarkTable lift.inducedPalette true label y)).prod = _
  rw [projectedWord_read]
  rw [projectedWordValue]
  erw [List.map_singleton, List.prod_singleton]

variable (D)
variable (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]

set_option backward.isDefEq.respectTransparency false in
/-- **Prefix sums in reverse elimination order through the pinned primary split** (Section 49).
Under the conclusions of Theorem 11.1 at the dephased split
`K = χ ⊗ C`, where `C` is the real sign Hadamard matrix `H` read in the coefficient field, take
the lift of the pinned primary split, its odd word fields and the program for its odd quadratic
sum (`pinnedPrimarySplit_value`). Suppose the induced degree fields at free vertices are the
scalars `sL j`, `sR j`.

Let a pinned input carry its pins exactly at the read present vertices `alive \ U` of a legal
run of its one-sorted graph after `k` steps (`U` at most two unread vertices), and let `β` give
the two-power label of the class of each pin. Then the pinned value is the reference divisors of
the free vertices, times the odd quadratic sum, times the product of the vertex scalars
(`leftScalar`, `rightScalar`), times the prefix sum computed by `prefixSumProgram`. -/
theorem primary_prefix_sum
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsRealHadamard H) (sign : ∀ x y, C x y = (H x y : F.K)) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) (pinnedPresentation D) (pinnedPalette D))
      (original : TwoPrimaryOriginalBlock lift) (fields : WholeWordOddFields original),
      lift.projectedBlock = C ∧
      (∃ program : Program (ResidueInput (pinnedPalette D)) F.K (residueInputBits (pinnedPalette D))
          (V_prefixSumsPrimary F),
        ∀ input, program.run input = oddGraphValue fields input.val) ∧
      ∀ (sL sR : Fin D.period → F.K),
        (∀ j y, lift.projectedField false (leftMark D 0 j) y = sL j) →
        (∀ j y, lift.projectedField true (rightMark D 0 j) y = sR j) →
        ∀ (input : PinnedInput D) (β : Fin (flatCode input.val.graph.val).vertices → Fin n)
          {ss : List (EulerStep (Fin (flatCode input.val.graph.val).vertices)
            (Fin (flatCode input.val.graph.val).edges.length))}
          (k : ℕ) (U : List (Fin (flatCode input.val.graph.val).vertices)),
          FlatState.LegalRun ((flatCode input.val.graph.val).toGraph
            (flatCode_valid (Classical.choose input.val.graph.property))) FlatState.initial ss →
                U.Nodup →
          (∀ u ∈ U, u ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive) → U.length ≤ 2 →
          (∀ i, Fin.castAdd _ i ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \
              U.toFinset ↔
            (leftPin D input.val i).isSome) →
          (∀ j, Fin.natAdd _ j ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \
              U.toFinset ↔
            (rightPin D input.val j).isSome) →
          (∀ i x, leftPin D input.val i = some x → β (Fin.castAdd _ i) = (row (D.leftClass x)).2) →
          (∀ j x, rightPin D input.val j = some x → β (Fin.natAdd _ j) =
              (column (D.rightClass x)).2) →
          pinnedPhysicalValue D input =
            pinnedFactor D input * Mul.mul (α := F.K)
                (oddGraphValue fields (pinnedResidueInput D input).val)
              (((∏ i, leftScalar D lift.period.power sL input i) *
                  ∏ j, rightScalar D lift.period.power sR input j) *
                (((prefixSumProgram hH).run (((flatCode input.val.graph.val).edges,
                  List.ofFn (flatSide input.val.graph.val)),
                  (ss.map EulerStep.code, (k, (List.ofFn fun y => (β y).val, U.map Fin.val)))) :
                      ℤ) : F.K)) := by
  obtain ⟨lift, original, fields, core, _, leftPinField, rightPinField, program, value⟩ :=
    pinnedPrimarySplit_value D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots
        innerRoots
      hadC oddRows oddColumns odd read parentPeriod roots laws finite
  refine ⟨lift, original, fields, core, program, ?_⟩
  intro sL sR freeL freeR input β ss k U hss hU hUA hlen pinsL pinsR labelL labelR
  rw [value input]
  congr 2
  have hblock (x y : Fin n) : lift.inducedPalette.block x y =
      (H x y : lift.inducedPalette.field.K) := by
    change lift.projectedBlock x y = _
    rw [core, sign]
  let c : Fin (flatCode input.val.graph.val).vertices → F.K := fun v =>
    Fin.addCases (motive := fun _ => F.K) (leftScalar D lift.period.power sL input)
      (rightScalar D lift.period.power sR input) v
  have hc : ∏ v, c v = (∏ i, leftScalar D lift.period.power sL input i) *
      ∏ j, rightScalar D lift.period.power sR input j := by
    rw [Fin.prod_univ_add]
    simp [c]
  rw [← hc]
  refine fieldedValue_eq_prefix hH (P := lift.inducedPalette) hblock
    (lift.projectFieldedInput (pinnedResidueInput D input).val) β c hss k U hU hUA hlen ?_
  show ∀ (v : Fin (input.val.graph.val.leftVertices + input.val.graph.val.rightVertices))
      (y : Fin n),
    flatWeight
      (fun (i : Fin input.val.graph.val.leftVertices) y =>
        (((lift.projectFieldedInput (pinnedResidueInput D input).val).leftMarks i).map
          (fun label => lift.inducedPalette.leftFields.get label y)).prod)
      (fun (j : Fin input.val.graph.val.rightVertices) y =>
        (((lift.projectFieldedInput (pinnedResidueInput D input).val).rightMarks j).map
          (fun label => lift.inducedPalette.rightFields.get label y)).prod) v y =
    if v ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset then
      (if y = β v then c v else 0) else c v
  intro v y
  induction v using Fin.addCases with
  | left i =>
    rw [flatWeight, Fin.addCases_left, projected_leftField]
    have hmem := pinsL i
    simp only [c, Fin.addCases_left]
    unfold leftScalar
    cases hp : leftPin D input.val i with
    | none =>
      rw [hp] at hmem
      rw [ite_eq_right (by simpa using hmem)]
      exact freeL _ y
    | some x =>
      rw [hp] at hmem
      rw [ite_eq_left (by simpa using hmem), labelL i x hp]
      exact leftPinField x _ y
  | right j =>
    rw [flatWeight, Fin.addCases_right, projected_rightField]
    have hmem := pinsR j
    simp only [c, Fin.addCases_right]
    unfold rightScalar
    cases hp : rightPin D input.val j with
    | none =>
      rw [hp] at hmem
      rw [ite_eq_right (by simpa using hmem)]
      exact freeR _ y
    | some x =>
      rw [hp] at hmem
      rw [ite_eq_left (by simpa using hmem), labelR j x hp]
      exact rightPinField x _ y

end SymPlGH.Paper.RealHadamard
