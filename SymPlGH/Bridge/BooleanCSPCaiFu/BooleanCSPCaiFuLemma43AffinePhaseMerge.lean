module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma43AffineChartMerge
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma217PhysicalSections
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps

/-!
# Affine phases under an adjacent dependent-port merge

When the two merged ports are outside a free basis of the support,
the physical parity merge reads the entire source table on a linear
chart. A quadratic phase on the child would pull back to a quadratic
phase on the source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine
  binaryWordBits binaryWordBitsEquiv binaryWordBits_xor binaryXor)

noncomputable section

private theorem affine_of_exactLinearReadout
    {f g : SymPlGH.Statement.Signature ℂ 2}
    (chart : BinaryAffineCoordinateChart f) (support : IsBinaryAffineSupport f)
    (linear : (Fin chart.dimension → ZMod 2) →ₗ[ZMod 2] (Fin g.arity → ZMod 2))
    (read : ∀ x, g.table ((binaryWordBitsEquiv g.arity).symm (linear x)) =
      f.table (chart.word x))
    (affine : IsCFGWBinaryAffine Complex.I g) : IsCFGWBinaryAffine Complex.I f := by
  obtain ⟨_, phase, values⟩ := affine.exists_fourthPhase_on_affineChart g 0 linear (fun x => by
    rw [zero_add, read]
    exact (chart.supportEquiv x).property)
  refine chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I
    (g.table ((binaryWordBitsEquiv g.arity).symm 0)) support phase (fun x => ?_)
  rw [← read]
  simpa only [zero_add] using values x

private def xorMergeLinear (n : ℕ) :
    (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun x := Fin.cons (x 0 + x 1) (fun i : Fin n => x i.succ.succ)
  map_add' a b := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    change (a 0 + b 0) + (a 1 + b 1) = (a 0 + a 1) + (b 0 + b 1)
    ac_rfl
  map_smul' s x := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    change s * x 0 + s * x 1 = s * (x 0 + x 1)
    rw [mul_add]

private theorem xorMergeLinear_bits (n : ℕ) (word : Fin (n + 2) → Fin 2) :
    xorMergeLinear n (binaryWordBits word) = binaryWordBits (caiFuXorMergeWord word) := by
  funext i
  refine Fin.cases ?_ (fun j => rfl) i
  have bitAdd : ∀ a b : Fin 2,
      (if a = 1 then 1 else 0 : ZMod 2) + (if b = 1 then 1 else 0) =
        (if a + b = 1 then 1 else 0) := by decide
  exact bitAdd (word 0) (word 1)

private theorem xorMergeLift_merge_surviving {n : ℕ} (word : Fin (n + 2) → Fin 2)
    (port : Fin (n + 2)) (notFirst : port ≠ 0) (notSecond : port ≠ 1) :
    caiFuXorMergeLift 0 (caiFuXorMergeWord word) port = word port := by
  revert notFirst notSecond
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j _ _ => rfl) i) port
  · intro notFirst _
    exact (notFirst rfl).elim
  · intro _ notSecond
    exact (notSecond rfl).elim

private theorem chartWord_xor {f : SymPlGH.Statement.Signature ℂ 2}
    (chart : BinaryAffineCoordinateChart f) (x y : Fin chart.dimension → ZMod 2) :
    chart.word (x + y) = binaryXor (chart.word x) (chart.word y) := by
  apply (binaryWordBitsEquiv f.arity).injective
  change binaryWordBits (chart.word (x + y)) = binaryWordBits (binaryXor (chart.word x) (chart.word y))
  rw [binaryWordBits_xor, chart.bits_word, chart.bits_word, chart.bits_word, map_add]

private theorem chartWord_selected {f : SymPlGH.Statement.Signature ℂ 2}
    (chart : BinaryAffineCoordinateChart f) (x : Fin chart.dimension → Fin 2)
    (i : Fin chart.dimension) : chart.word (binaryWordBits x) (chart.ports i) = x i := by
  have bitInjective : Function.Injective
      (fun b : Fin 2 => (if b = 1 then 1 else 0 : ZMod 2)) := by decide
  apply bitInjective
  have read : binaryWordBits (chart.word (binaryWordBits x)) (chart.ports i) = binaryWordBits x i := by
    rw [chart.bits_word, chart.selected]
  exact read

private def rotatedSupportChart
    (P : Presentation 2) (n : ℕ) (cut : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (away : ∀ i, finCycle cut (chart.ports i) ≠ 0 ∧ finCycle cut (chart.ports i) ≠ 1) :
    CaiFuLemma43Chart n chart.dimension
      (fun word => source.sourceValue (rotateAssignmentN cut.val word)) := by
  let turn := finCycle cut
  let word (x : Fin chart.dimension → Fin 2) := chart.word (binaryWordBits x) ∘ turn.symm
  let read (y : Fin (n + 1) → Fin 2) (i : Fin chart.dimension) :=
    caiFuXorMergeLift 0 y (turn (chart.ports i))
  have turned (x : Fin chart.dimension → Fin 2) :
      rotateAssignmentN cut.val (word x) = chart.word (binaryWordBits x) := by
    rw [rotateAssignmentN_eq_finCycle]
    funext i
    exact congrArg (chart.word (binaryWordBits x)) (turn.symm_apply_apply i)
  refine ⟨word, read, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro present
      have mapped : (caiFuComplexBoundarySignature P source).table (rotateAssignmentN cut.val y) ≠ 0 :=
        (map_ne_zero (presentationComplexEmbedding P)).mpr present
      obtain ⟨a, ha⟩ := (chart.support_iff _).mp mapped
      refine ⟨(binaryWordBitsEquiv chart.dimension).symm a, ?_⟩
      have equal : chart.word a = rotateAssignmentN cut.val y :=
        (binaryWordBitsEquiv (n + 2)).injective ((chart.bits_word a).trans ha)
      change chart.word (binaryWordBits ((binaryWordBitsEquiv chart.dimension).symm a)) ∘ turn.symm = y
      rw [SymPlGH.GHStatement.binaryWordBits_wordBitsEquiv_symm, equal, rotateAssignmentN_eq_finCycle]
      funext i
      exact congrArg y (turn.apply_symm_apply i)
    · rintro ⟨a, rfl⟩
      rw [turned]
      exact (map_ne_zero (presentationComplexEmbedding P)).mp
        (chart.supportEquiv (binaryWordBits a)).property
  · intro x
    funext i
    change caiFuXorMergeLift 0 (caiFuXorMergeWord (word x)) (turn (chart.ports i)) = x i
    rw [xorMergeLift_merge_surviving (word x) _ (away i).1 (away i).2]
    change chart.word (binaryWordBits x) (turn.symm (turn (chart.ports i))) = x i
    calc
      _ = chart.word (binaryWordBits x) (chart.ports i) :=
        congrArg (chart.word (binaryWordBits x)) (turn.symm_apply_apply (chart.ports i))
      _ = x i := chartWord_selected chart x i
  · intro a b
    have zeroWord : word (fun _ => 0) = fun _ => 0 := by
      have chartZero : chart.word 0 = fun _ => 0 := by
        change (binaryWordBitsEquiv (n + 2)).symm (chart.lift 0) = _
        rw [map_zero]
        rfl
      change chart.word 0 ∘ turn.symm = _
      rw [chartZero]
      rfl
    change chart.word (binaryWordBits (binaryXor a b)) ∘ turn.symm = _
    rw [binaryWordBits_xor, chartWord_xor, zeroWord]
    funext i
    change chart.word (binaryWordBits a) (turn.symm i) + chart.word (binaryWordBits b) (turn.symm i) =
      (chart.word (binaryWordBits a) (turn.symm i) + chart.word (binaryWordBits b) (turn.symm i)) + 0
    exact (add_zero _).symm

/-- An adjacent parity merge outside the selected free ports keeps
even support and affine nonmembership. The cut maps the two merged
source ports to positions zero and one of the rotated boundary. -/
theorem caiFuActualAdjacentDependentMerge_nonaffineEven_of_leftGate
    (P : Presentation 2) (n : ℕ) (positive : 0 < n) (cut : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (parityValue : ∀ output x y : Fin 2, parity.sourceValue ![output,x,y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (support : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (away : ∀ i, finCycle cut (chart.ports i) ≠ 0 ∧ finCycle cut (chart.ports i) ≠ 1)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    let child := caiFuActualAdjacentParityMergeRightBoundary n positive cut.val source parity wire
    (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      ∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0 := by
  intro child
  let rotated := rotatedSupportChart P n cut source chart away
  let turn := finCycle cut
  let back : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (n + 2) → ZMod 2) := {
    toFun := fun z => z ∘ turn.symm
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let projection := (xorMergeLinear n).comp (back.comp chart.lift)
  have actualValue (word : Fin (n + 1) → Fin 2) :
      child.sourceValue word = caiFuXorMergeValue
        (fun x => source.sourceValue (rotateAssignmentN cut.val x)) word := by
    have read := caiFuActualAdjacentParityMergeRightBoundary_xor n positive cut.val source parity
      parityValue wire wireValue (Fin.tail word) (word 0)
    simpa only [Fin.cons_self_tail, caiFuXorMergeValue, caiFuXorMergeLift, zero_add] using read
  constructor
  · intro affine
    apply outside
    refine affine_of_exactLinearReadout chart support projection (fun x => ?_) affine
    let free := (binaryWordBitsEquiv chart.dimension).symm x
    have rotatedWord : rotated.word free = chart.word x ∘ turn.symm := by
      change chart.word (binaryWordBits ((binaryWordBitsEquiv chart.dimension).symm x)) ∘ turn.symm = _
      rw [SymPlGH.GHStatement.binaryWordBits_wordBitsEquiv_symm]
    have projectionWord : (binaryWordBitsEquiv (n + 1)).symm (projection x) =
        caiFuXorMergeWord (rotated.word free) := by
      apply (binaryWordBitsEquiv (n + 1)).injective
      rw [Equiv.apply_symm_apply, rotatedWord]
      change xorMergeLinear n (chart.lift x ∘ turn.symm) =
        binaryWordBits (caiFuXorMergeWord (chart.word x ∘ turn.symm))
      rw [← chart.bits_word, ← xorMergeLinear_bits]
      rfl
    have sourceWord : rotateAssignmentN cut.val (rotated.word free) = chart.word x := by
      rw [rotatedWord, rotateAssignmentN_eq_finCycle]
      funext i
      exact congrArg (chart.word x) (turn.symm_apply_apply i)
    have read := (actualValue (caiFuXorMergeWord (rotated.word free))).trans
      (rotated.compressed_value free)
    change presentationComplexEmbedding P
      (child.sourceValue ((binaryWordBitsEquiv (n + 1)).symm (projection x))) =
      presentationComplexEmbedding P (source.sourceValue (chart.word x))
    rw [projectionWord, read, sourceWord]
  · intro word odd
    rw [actualValue]
    exact caiFuXorMergeValue_parity (fun y => source.sourceValue (rotateAssignmentN cut.val y))
      0 (fun y h => even _ (by rwa [booleanHammingWeight_rotateAssignmentN])) word odd

/-- The adjacent dependent-port merge in the four-copy presentation. -/
theorem caiFuActualAdjacentDependentMerge_nonaffineEven
    (P : Presentation 2) (n : ℕ) (positive : 0 < n) (cut : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (support : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (away : ∀ i, finCycle cut (chart.ports i) ≠ 0 ∧ finCycle cut (chart.ports i) ≠ 1)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    let child := caiFuActualTransferredParityMergeRight n positive cut.val source
      eqFour wire parity copyValue wireValue
    (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      ∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0 := by
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  exact caiFuActualAdjacentDependentMerge_nonaffineEven_of_leftGate P n positive cut source
    wire (caiFuActualLeftTernaryOfRight caps parity) wireValue
    (caiFuActualLeftTernaryOfRight_ternaryTable caps parity (fun bits => congrFun parityValue bits))
    support chart away outside even

end

end SymPlGH.Bridge
