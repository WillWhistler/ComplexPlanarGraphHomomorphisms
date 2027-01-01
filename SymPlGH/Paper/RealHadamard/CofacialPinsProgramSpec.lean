module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramCoset
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramEval

/-!
# The evaluation with cofacial pins as a function of the input

The evaluator reads the graph code and its pins and returns the shore count, the
twin factor, `4` per free vertex and the sum over the label system: `0` if the
label system is inconsistent, and otherwise the sign of the phase at the offset of
the coset printed from the elimination, times the real part of the
pair-completion value of the phase table on its generators. Under the promise
(pins on distinct vertices, all on one face) it returns the pinned graph value.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.Bridge
open SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-! ## The phase table on the coset -/

section Units

/-- The unit parameter vectors. -/
def unitParameter (k : ℕ) (i : Fin k) : Fin k → ZMod 2 := Pi.single i 1

theorem boolOneHotFreeRow_eq (k : ℕ) (i : Fin k) :
    boolOneHotFreeRow k i = List.ofFn fun j => decide (unitParameter k i j = 1) := by
  unfold boolOneHotFreeRow
  rw [range_map_eq_ofFn]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp [unitParameter]
  · have h' : ¬ (i : ℕ) = j := fun hh => h (Fin.ext hh.symm)
    simp [unitParameter, h, h']

end Units

section RowsTable

variable {n : ℕ} {rows : List BoolParityRow} {edges : List (ℕ × ℕ)} {pinBits : List (Bool × Bool)}
variable (hwidth : ∀ row ∈ rows, row.1.length = 2 * n)
variable {basis : BoolParityBasis}
variable (hres : boolBasisAddRows (List.replicate (2 * n) none) rows = some basis)
variable {φ : (Fin n → ZMod 2 × ZMod 2) → ZMod 2}
variable (hφ : ∀ w : List Bool, w.length = 2 * n →
  boolToF2 (cofacialPhaseAt n edges pinBits w) = φ (labelOfList n w))

include hwidth hres hφ in
/-- **The printed phase table is the table of the phase on the free parameters.** -/
theorem cofacialPhaseTable_rowsCoset :
    cofacialPhaseTable n edges pinBits
        (booleanCosetOfBasis basis).1 (booleanCosetOfBasis basis).2 =
      (decide ((fun x => φ (rowsCosetPoint n basis x)) 0 = 1),
        (booleanMatrixOfFn (polarMatrix ((fun x => φ (rowsCosetPoint n basis x))) 0
            fun i => unitParameter (boolBasisFreeCount basis) i),
          List.ofFn (phaseRow ((fun x => φ (rowsCosetPoint n basis x))) 0
            fun i => unitParameter (boolBasisFreeCount basis) i))) := by
  set k := boolBasisFreeCount basis
  have hlen : ∀ free, (boolBasisBackSubstituteFree basis free).length = 2 * n := fun free => by
    rw [boolBasisBackSubstituteFree_length, rows_basis_length hwidth hres]
  set f := cofacialPhaseAt n edges pinBits
  have hzero : freeWord basis 0 = List.replicate k false := by simp [freeWord, k]
  have hoff : (booleanCosetOfBasis basis).1 = boolBasisBackSubstituteFree basis
      (freeWord basis 0) := by
    rw [hzero]; rfl
  have hoffL : (booleanCosetOfBasis basis).1.length = 2 * n := by
    rw [hoff, hlen]
  have hgen : (booleanCosetOfBasis basis).2 = (List.range k).map fun i =>
      boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i)) := rfl
  -- labels of the words involved
  have hL0 : labelOfList n (booleanCosetOfBasis basis).1 = rowsCosetPoint n basis 0 := by
    rw [hoff]; rfl
  have hLi : ∀ i : Fin k, labelOfList n (boolRowXorPadded (booleanCosetOfBasis basis).1
      (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i))) =
      rowsCosetPoint n basis 0 + rowsCosetPoint n basis (unitParameter k i) := by
    intro i
    rw [labelOfList_xorPadded hoffL, hL0, boolOneHotFreeRow_eq]
    rfl
  have hLi' : ∀ i : Fin k, (boolRowXorPadded (booleanCosetOfBasis basis).1
      (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i))).length = 2 * n := by
    intro i; simp [boolRowXorPadded, hoffL]
  have hone : ∀ i : Fin k, labelOfList n (boolRowXorPadded (booleanCosetOfBasis basis).1
      (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i)))) =
      rowsCosetPoint n basis (unitParameter k i) := by
    intro i
    rw [labelOfList_xorPadded hoffL, hLi, hL0, ← add_assoc, labelling_add_self, zero_add]
  have htwo : ∀ i j : Fin k, labelOfList n (boolRowXorPadded (boolRowXorPadded
      (booleanCosetOfBasis basis).1
        (boolRowXorPadded (booleanCosetOfBasis basis).1
          (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i))))
      (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k j)))) =
      rowsCosetPoint n basis (unitParameter k i + unitParameter k j) := by
    intro i j
    rw [labelOfList_xorPadded (by simp [boolRowXorPadded, hoffL]), hone, hLi]
    have hadd := rowsCosetPoint_add hwidth hres (unitParameter k i) (unitParameter k j)
    rw [← add_assoc, add_right_comm, ← hadd, add_assoc, labelling_add_self, add_zero]
  have hlen1 : ∀ i : Fin k, (boolRowXorPadded (booleanCosetOfBasis basis).1
      (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i)))).length = 2 * n := by
    intro i; simp [boolRowXorPadded, hoffL]
  have hlen2 : ∀ i j : Fin k, (boolRowXorPadded (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolRowXorPadded (booleanCosetOfBasis basis).1
          (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i))))
      (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k j)))).length = 2 * n := by
    intro i j; simp [boolRowXorPadded, hoffL]
  have hf0 : boolToF2 (f (booleanCosetOfBasis basis).1) =
      (fun x => φ (rowsCosetPoint n basis x)) 0 := by
    rw [hφ _ hoffL, hL0]
  have hf1 : ∀ i : Fin k, boolToF2 (f (boolRowXorPadded (booleanCosetOfBasis basis).1
      (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i))))) =
      (fun x => φ (rowsCosetPoint n basis x)) (unitParameter k i) := by
    intro i; rw [hφ _ (hlen1 i), hone]
  have hf2 : ∀ i j : Fin k, boolToF2 (f (boolRowXorPadded (boolRowXorPadded
      (booleanCosetOfBasis basis).1
        (boolRowXorPadded (booleanCosetOfBasis basis).1
          (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i))))
      (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k j))))) =
      (fun x => φ (rowsCosetPoint n basis x)) (unitParameter k i + unitParameter k j) := by
    intro i j; rw [hφ _ (hlen2 i j), htwo]
  unfold cofacialPhaseTable
  simp only [xorWord]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    rw [← decide_boolToF2 (cofacialPhaseAt n edges pinBits _)]
    exact decide_eq_decide.mpr (by rw [hf0])
  · simp only
    rw [hgen, List.map_map, range_map_eq_ofFn]
    unfold booleanMatrixOfFn
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [List.map_map, range_map_eq_ofFn]
    congr 1
    funext j
    simp only [Function.comp_apply, polarMatrix, polarForm, zero_add]
    rw [← decide_boolToF2 (f _ ^^ _ ^^ _ ^^ _)]
    congr 1
    rw [boolToF2_xor, boolToF2_xor, boolToF2_xor, hf2, hf1, hf1, hf0]
  · simp only
    rw [hgen, List.map_map, range_map_eq_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, phaseRow]
    have hq : boolToF2 (f (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolRowXorPadded (booleanCosetOfBasis basis).1
          (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i)))) ^^
        f (booleanCosetOfBasis basis).1) =
        (fun x => φ (rowsCosetPoint n basis x)) (unitParameter k i) +
            (fun x => φ (rowsCosetPoint n basis x)) 0 := by
      rw [boolToF2_xor, hf1, hf0]
    apply Fin.ext
    simp only []
    rw [zero_add, ← hq]
    generalize (f (boolRowXorPadded (booleanCosetOfBasis basis).1
        (boolRowXorPadded (booleanCosetOfBasis basis).1
          (boolBasisBackSubstituteFree basis (boolOneHotFreeRow k i)))) ^^
        f (booleanCosetOfBasis basis).1) = q
    cases q <;> rfl

end RowsTable

section Table

variable {source : PinnedGraphCode 64} {basis : BoolParityBasis}
variable (hnodup : (source.pins.map Prod.fst).Nodup)
variable (hres : boolBasisAddRows (List.replicate (2 * source.val.1.val.variableCount) none)
    (labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2)) = some basis)

include hnodup in
theorem phaseAt_list {w : List Bool} (hw : w.length = 2 * source.val.1.val.variableCount) :
    boolToF2 (cofacialPhaseAt source.val.1.val.variableCount (codeEdges source)
        (pinFrequencyBits (pinTable source.val.1.val.variableCount source.val.2)) w) =
      pinPhase (codeGraph source.val.1) (pinnedSet source)
        (pinIndexBits twistDecode (pinColours source)) (labelOfList _ w) := by
  have h := cofacialPhaseAt_eq source hnodup (fun j => w.getD j false)
  rw [ofFn_getD_eq hw, labelOfWord_eq_labelOfList, ofFn_getD_eq hw] at h
  exact h

include hnodup hres in
/-- **The printed phase table is the table of the phase on the free parameters.** -/
theorem cofacialPhaseTable_coset :
    cofacialPhaseTable source.val.1.val.variableCount (codeEdges source)
        (pinFrequencyBits (pinTable source.val.1.val.variableCount source.val.2))
        (booleanCosetOfBasis basis).1 (booleanCosetOfBasis basis).2 =
      (decide (cosetPhase source basis 0 = 1),
        (booleanMatrixOfFn (polarMatrix (cosetPhase source basis) 0
            fun i => unitParameter (boolBasisFreeCount basis) i),
          List.ofFn (phaseRow (cosetPhase source basis) 0
            fun i => unitParameter (boolBasisFreeCount basis) i))) :=
  cofacialPhaseTable_rowsCoset (length_of_mem_labelRows _ _ _) hres fun _ hw => phaseAt_list hnodup
      hw

end Table


/-! ## The value of the label system -/

/-- The square root of `-1` in the Gaussian integers. -/
def gaussI : GaussianInt := ⟨0, 1⟩

theorem gaussI_sq : gaussI ^ 2 = -1 := by
  ext <;> simp [gaussI, sq]

theorem re_bitSign_mul_gaussianPairValue (b : ZMod 2) (pair : GaussianPair) :
    (bitSign GaussianInt b * gaussianPairValue gaussI pair).re =
        (if b = 1 then -1 else 1) * pair.1 := by
  rcases zmod_two_cases b with rfl | rfl
  · simp [bitSign_zero, gaussianPairValue, gaussI]
  · simp [bitSign_one, gaussianPairValue, gaussI]

theorem sum_unitParameter {k : ℕ} (c : Fin k → ZMod 2) :
    ∑ i, c i • unitParameter k i = c := by
  funext j
  simp [unitParameter, Finset.sum_apply, Pi.single_apply]

variable {source : PinnedGraphCode 64}

/-- **The label system is evaluated by elimination and pair completion.** With the
pins on one face and a proper shore assignment, the value of the label system is
the solution sum. -/
theorem labelSystemValue_eq (hnodup : (source.pins.map Prod.fst).Nodup)
    (hplane : (apexGraph (codeGraph source.val.1) (pinnedSet source)).IsPlane)
    {side : Fin source.val.1.val.variableCount → Bool}
        (hside : (codeGraph source.val.1).ProperSide side) :
    labelSystemValue source.val.1.val.variableCount (codeEdges source)
        (pinTable source.val.1.val.variableCount source.val.2) =
      solutionSum (codeGraph source.val.1) (pinnedSet source)
        (pinLabelBits twistDecode (pinColours source))
            (pinIndexBits twistDecode (pinColours source)) := by
  unfold labelSystemValue
  cases hres : boolBasisAddRows (List.replicate (2 * source.val.1.val.variableCount) none)
    (labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2)) with
  | none =>
    rw [solutionSum_eq_labelRows hnodup]
    symm
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun hsat => ?_
    have hnone : boolSolveRows (2 * source.val.1.val.variableCount)
        (labelRows source.val.1.val.variableCount (codeEdges source)
        (pinTable source.val.1.val.variableCount source.val.2)) = none := by
      simp [boolSolveRows, hres]
    have hw : ∀ row ∈ labelRows source.val.1.val.variableCount (codeEdges source)
        (pinTable source.val.1.val.variableCount source.val.2),
        row.1.length = 2 * source.val.1.val.variableCount :=
      length_of_mem_labelRows _ _ _
    exact boolSolveRows_none_no_solution (2 * source.val.1.val.variableCount) _ hw hnone
      ⟨List.ofFn a, by simp, hsat⟩
  | some basis =>
    simp only
    rw [cofacialPhaseTable_coset hnodup hres, solutionSum_eq_free hnodup hres]
    simp only [decide_eq_true_eq]
    have hg := sum_bitSign_family_eq_gaussianPair (M := Fin (boolBasisFreeCount basis) → ZMod 2)
      (W := ⊤) gaussI gaussI_sq (thirdDifferences_cosetPhase hnodup hres hplane hside)
      (fun i => ⟨unitParameter _ i, Submodule.mem_top⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, zero_add, sum_unitParameter] at hg
    have hre := congrArg Zsqrtd.re hg
    rw [re_bitSign_mul_gaussianPairValue] at hre
    rw [← hre]
    rw [← Zsqrtd.re_intCast (d := -1) (∑ bits : Fin (boolBasisFreeCount basis) → Bool,
      bitSign ℤ (cosetPhase source basis fun i => boolToF2 (bits i)))]
    push_cast [cast_bitSign]
    rfl

/-- **The evaluator computes the pinned graph value under the promise.** -/
theorem cofacialEvaluate_eq (source : PinnedGraphCode 64) (h : CofacialPinsPromise source) :
    cofacialEvaluate source = pinnedGraphValue twistDoubleTable source := by
  classical
  rw [pinnedGraphValue_twistDoubleTable source h.1,
    pinnedPartitionFunction_eq_solutionSum (dec := twistDecode) twist16_eq_bitSign]
  unfold cofacialEvaluate cofacialEvaluateNumeric
  rw [shoreSolutionCount_eq source h.1, twinFactorValue_eq source h.1,
      freeVertexCount_eq source h.1]
  by_cases hc : shoreCount (codeGraph source.val.1) (pinnedSet source)
      (fun v => (twistColour (pinState (by norm_num) source v)).1) = 0
  · simp only [hc, Nat.cast_zero, zero_mul]
  obtain ⟨side, hside⟩ := Finset.card_ne_zero.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hside
  rw [labelSystemValue_eq h.1 h.2 hside.1]
  simp only [mul_assoc]
  rfl

end SymPlGH.Paper.RealHadamard
