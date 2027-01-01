module

public import SymPlGH.Paper.RealHadamard.PrefixSumsPrimary

/-!
# A pinned primary split with scalar degree fields

For Lemma 49.4: the label stage, when the residual edge `C` of the primary reduction is a sign Hadamard
matrix and the nonzero degree fields `f_j` are constant on the whole shore. The degree fields
are those of a split of the pinned completed palette (`pinnedPrimarySplit_value`).
`ScalarSplit` records such a split: its lift, its odd word fields, a program for its odd
quadratic sum, its value identity, the induced fields of the pins, the residual block `H`, and
the constants `sL`, `sR` of the induced degree fields at free vertices. Every prefix sum in
reverse elimination order is then a product of computable factors (`ScalarSplit.prefix_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity.Structured
open SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open scoped Classical BigOperators

abbrev V_prefixSumsSplit (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  {m n : ℕ}

/-- **A pinned primary split with residual block `H` and scalar degree fields** (Theorem 11.1 with terminals;
for Lemma 49.4, the label stage): a two-primary lift of the pinned
completed palette whose retained block is the sign matrix `H`, whose induced pin fields are the
twin phases at the two-power labels `(row c).2`, `(column c).2` of the classes, whose odd
quadratic sum is computed by a program, whose pinned value factors through it, and whose
induced degree fields at free vertices are the constants `sL j`, `sR j` at residue `j`. -/
structure ScalarSplit (row column : Fin q ≃ Fin m × Fin n) (H : Matrix (Fin n) (Fin n) ℤ) where
  lift : TwoPrimaryMarkLift (m := m) (n := n) (pinnedPresentation D) (pinnedPalette D)
  original : TwoPrimaryOriginalBlock lift
  fields : WholeWordOddFields original
  core : ∀ x y, lift.projectedBlock x y = (H x y : F.K)
  leftPinField : ∀ (x : Fin l) (j : Fin D.period) (y : Fin n),
    lift.projectedField false (leftMark D x.succ j) y =
      if y = (row (D.leftClass x)).2 then (D.leftPhase x ^ j.val) ^ lift.period.power else 0
  rightPinField : ∀ (x : Fin r) (j : Fin D.period) (y : Fin n),
    lift.projectedField true (rightMark D x.succ j) y =
      if y = (column (D.rightClass x)).2 then (D.rightPhase x ^ j.val) ^ lift.period.power else 0
  program : Program (ResidueInput (pinnedPalette D)) F.K (residueInputBits (pinnedPalette D)) (V_prefixSumsSplit F)
  program_run : ∀ input, program.run input = oddGraphValue fields input.val
  value : ∀ input : PinnedInput D,
    pinnedPhysicalValue D input =
      pinnedFactor D input * Mul.mul (α := F.K) (oddGraphValue fields (pinnedResidueInput D input).val)
        (residueValue (P := lift.inducedPalette) lift.inducedGrading
          (lift.projectInput (pinnedResidueInput D input)))
  sL : Fin D.period → F.K
  sR : Fin D.period → F.K
  freeL : ∀ j y, lift.projectedField false (leftMark D 0 j) y = sL j
  freeR : ∀ j y, lift.projectedField true (rightMark D 0 j) y = sR j

variable {D} {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}

set_option backward.isDefEq.respectTransparency false in
/-- **Prefix sums in reverse elimination order through a scalar split** (for Lemma 49.4, the label
stage). Let a pinned input carry its pins exactly at the read present vertices
`alive \ U` of a legal run of its one-sorted graph after `k` steps (`U` at most two unread
vertices), and let `β` give the two-power label of the class of each pin. Then the pinned value
is the reference divisors of the free vertices, times the odd quadratic sum, times the product of
the vertex scalars, times the prefix sum computed by `prefixSumProgram`. -/
theorem ScalarSplit.prefix_sum (S : ScalarSplit D row column H) (hH : IsRealHadamard H)
    (input : PinnedInput D) (β : Fin (flatCode input.val.graph.val).vertices → Fin n)
    {ss : List (EulerStep (Fin (flatCode input.val.graph.val).vertices)
      (Fin (flatCode input.val.graph.val).edges.length))}
    (k : ℕ) (U : List (Fin (flatCode input.val.graph.val).vertices))
    (hss : FlatState.LegalRun ((flatCode input.val.graph.val).toGraph
      (flatCode_valid (Classical.choose input.val.graph.property))) FlatState.initial ss)
    (hU : U.Nodup)
    (hUA : ∀ u ∈ U, u ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive) (hlen : U.length ≤ 2)
    (pinsL : ∀ i, Fin.castAdd _ i ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset ↔
      (leftPin D input.val i).isSome)
    (pinsR : ∀ j, Fin.natAdd _ j ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset ↔
      (rightPin D input.val j).isSome)
    (labelL : ∀ i x, leftPin D input.val i = some x → β (Fin.castAdd _ i) = (row (D.leftClass x)).2)
    (labelR : ∀ j x, rightPin D input.val j = some x → β (Fin.natAdd _ j) = (column (D.rightClass x)).2) :
    pinnedPhysicalValue D input =
      pinnedFactor D input * Mul.mul (α := F.K) (oddGraphValue S.fields (pinnedResidueInput D input).val)
        (((∏ i, leftScalar D S.lift.period.power S.sL input i) *
            ∏ j, rightScalar D S.lift.period.power S.sR input j) *
          (((prefixSumProgram hH).run (((flatCode input.val.graph.val).edges,
            List.ofFn (flatSide input.val.graph.val)),
            (ss.map EulerStep.code, (k, (List.ofFn fun y => (β y).val, U.map Fin.val)))) : ℤ) : F.K)) := by
  rw [S.value input]
  congr 2
  have hblock (x y : Fin n) : S.lift.inducedPalette.block x y = (H x y : S.lift.inducedPalette.field.K) := by
    change S.lift.projectedBlock x y = _
    rw [S.core]
  let c : Fin (flatCode input.val.graph.val).vertices → F.K := fun v =>
    Fin.addCases (motive := fun _ => F.K) (leftScalar D S.lift.period.power S.sL input)
      (rightScalar D S.lift.period.power S.sR input) v
  have hc : ∏ v, c v = (∏ i, leftScalar D S.lift.period.power S.sL input i) *
      ∏ j, rightScalar D S.lift.period.power S.sR input j := by
    rw [Fin.prod_univ_add]
    simp [c]
  rw [← hc]
  refine fieldedValue_eq_prefix hH (P := S.lift.inducedPalette) hblock
    (S.lift.projectFieldedInput (pinnedResidueInput D input).val) β c hss k U hU hUA hlen ?_
  show ∀ (v : Fin (input.val.graph.val.leftVertices + input.val.graph.val.rightVertices)) (y : Fin n),
    flatWeight
      (fun (i : Fin input.val.graph.val.leftVertices) y =>
        (((S.lift.projectFieldedInput (pinnedResidueInput D input).val).leftMarks i).map
          (fun label => S.lift.inducedPalette.leftFields.get label y)).prod)
      (fun (j : Fin input.val.graph.val.rightVertices) y =>
        (((S.lift.projectFieldedInput (pinnedResidueInput D input).val).rightMarks j).map
          (fun label => S.lift.inducedPalette.rightFields.get label y)).prod) v y =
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
      exact S.freeL _ y
    | some x =>
      rw [hp] at hmem
      rw [ite_eq_left (by simpa using hmem), labelL i x hp]
      exact S.leftPinField x _ y
  | right j =>
    rw [flatWeight, Fin.addCases_right, projected_rightField]
    have hmem := pinsR j
    simp only [c, Fin.addCases_right]
    unfold rightScalar
    cases hp : rightPin D input.val j with
    | none =>
      rw [hp] at hmem
      rw [ite_eq_right (by simpa using hmem)]
      exact S.freeR _ y
    | some x =>
      rw [hp] at hmem
      rw [ite_eq_left (by simpa using hmem), labelR j x hp]
      exact S.rightPinField x _ y

end SymPlGH.Paper.RealHadamard
