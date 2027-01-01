module

public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapLast
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoin

/-!
# Ordered positive–negative bundle closure with a positive output block

An all-positive host block meets the negative input block of an
actual operator, followed by that operator's positive outputs.
Closing the middle pairs one at a time keeps the untouched positive
prefix and all operator outputs in their cyclic order. The positive
prefix supplies the third boundary port required for planar gluing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

/-- Boundary colours before joining an `m`-port positive host block
to an `m`-port negative operator input, with `a` untouched positive
host ports and `b` positive operator output ports. -/
def positiveNegativePositiveWord (a m b : ℕ) :
    Fin ((a+m)+(m+b)) → Bool :=
  fun i => decide (i.val < a+m ∨ a+2*m ≤ i.val)

theorem positiveNegativePositiveWord_step_input (a m b : ℕ) :
    positiveNegativePositiveWord a (m+1) b ∘
        Fin.cast (by omega : ((a+m)+(m+b))+2 =
          (a+(m+1))+((m+1)+b)) =
      (fun i : Fin (((a+m)+(m+b))+2) =>
        decide (i.val < a+m+1 ∨ a+2*(m+1) ≤ i.val)) := by
  funext i
  rfl

theorem positiveNegativePositiveWord_step_deleted (a m b : ℕ) :
    PaletteFormalBoundary.deleteBoundaryWord
        (fun i : Fin (((a+m)+(m+b))+2) =>
          decide (i.val < a+m+1 ∨ a+2*(m+1) ≤ i.val))
        (middlePairFirst (a+m) (m+b))
        (middlePairSecond (a+m) (m+b))
        (middlePair_distinct (a+m) (m+b)) =
      positiveNegativePositiveWord a m b ∘
        Fin.cast (by omega : (((a+m)+(m+b))+2)-2 =
          (a+m)+(m+b)) := by
  funext i
  let j : Fin ((a+m)+(m+b)) :=
    Fin.cast (by omega : (((a+m)+(m+b))+2)-2 =
      (a+m)+(m+b)) i
  have h := deleteBoundaryWord_middlePair (a+m) (m+b)
    (fun k : Fin (((a+m)+(m+b))+2) =>
      decide (k.val < a+m+1 ∨ a+2*(m+1) ≤ k.val)) j
  calc
    _ = decide ((middlePairExpanded (a+m) (m+b) j).val < a+m+1 ∨
        a+2*(m+1) ≤ (middlePairExpanded (a+m) (m+b) j).val) := by
      convert h using 1
      congr 1
    _ = (positiveNegativePositiveWord a m b ∘
        Fin.cast (by omega : (((a+m)+(m+b))+2)-2 =
          (a+m)+(m+b))) i := by
      change decide ((middlePairExpanded (a+m) (m+b) j).val < a+m+1 ∨
        a+2*(m+1) ≤ (middlePairExpanded (a+m) (m+b) j).val) =
          decide (j.val < a+m ∨ a+2*m ≤ j.val)
      apply Bool.decide_congr
      by_cases hj : j.val < a+m
      · simp [middlePairExpanded, hj]
        omega
      · simp [middlePairExpanded, hj]
        omega

/-- One actual adjacent closure of a positive host port with a
negative operator input port. -/
def positiveNegativePositiveJoinStep (a m b : ℕ) (ha : 0 < a)
    (palette : Palette F d)
    (diagram : PaletteFormalBoundary palette
      (positiveNegativePositiveWord a (m+1) b)) :
    PaletteFormalBoundary palette
      (positiveNegativePositiveWord a m b) :=
  let normalized := (diagram.castPortCount
    (by omega : (a+(m+1))+((m+1)+b) =
      ((a+m)+(m+b))+2)).relabelColour
        (positiveNegativePositiveWord_step_input a m b)
  ((normalized.closeMiddleCanonical (by omega : 0 < a+m)
    (by
      change decide (a+m < a+m+1 ∨
          a+2*(m+1) ≤ a+m) ≠
        decide (a+m+1 < a+m+1 ∨
          a+2*(m+1) ≤ a+m+1)
      simp
      omega)).castPortCount
        (by omega : (((a+m)+(m+b))+2)-2 =
          (a+m)+(m+b))).relabelColour (by
            funext i
            have h := congrFun
              (positiveNegativePositiveWord_step_deleted a m b)
                (Fin.cast (by omega : (a+m)+(m+b) =
                  (((a+m)+(m+b))+2)-2) i)
            simpa using h)

/-- One physical pair closure evaluates by one exact label sum. The
surviving left and right boundary blocks retain their numerical order. -/
theorem positiveNegativePositiveJoinStep_value
    (a m b : ℕ) (ha : 0 < a) (palette : Palette F d)
    (diagram : PaletteFormalBoundary palette
      (positiveNegativePositiveWord a (m+1) b))
    (left : Fin (a+m) → Domain d)
    (right : Fin (m+b) → Domain d) :
    (positiveNegativePositiveJoinStep a m b ha palette diagram).sourceValue
        (Fin.append left right) =
      ∑ x : Domain d,
        diagram.sourceValue
          ((Fin.append (Fin.snoc left x) (Fin.cons x right)) ∘
            Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
              ((a+m)+1)+((m+b)+1))) := by
  unfold positiveNegativePositiveJoinStep
  unfold PaletteFormalBoundary.closeMiddleCanonical
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  dsimp only
  rw [PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  change diagram.sourceValue
    ((extendBoundaryAssignment
      (middlePairFirst (a+m) (m+b))
      (middlePairSecond (a+m) (m+b))
      ((Fin.append left right) ∘
        Fin.cast (by omega : (((a+m)+(m+b))+2)-2 = (a+m)+(m+b)) ∘
        removeTwoEquivOfDistinct
          (middlePairFirst (a+m) (m+b))
          (middlePairSecond (a+m) (m+b))
          (middlePair_distinct (a+m) (m+b))) x) ∘
      Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
        ((a+m)+(m+b))+2)) = _
  have h := lastFirstJoin_extendedAssignment (a+m) (m+b) left right x
  apply congrArg diagram.sourceValue
  funext i
  have hi := congrFun h
    (Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
      ((a+m)+1)+((m+b)+1)) i)
  have hcast :
      Fin.cast (by omega : ((a+m)+1)+((m+b)+1) =
        ((a+m)+(m+b))+2)
        (Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
          ((a+m)+1)+((m+b)+1)) i) =
      Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
        ((a+m)+(m+b))+2) i := Fin.ext rfl
  simp only [Function.comp_apply] at hi ⊢
  rw [hcast] at hi
  exact hi

/-- Consecutively join all `m` positive-to-negative pairs. -/
def closePositiveNegativePositiveBundle (a b : ℕ) (ha : 0 < a)
    (palette : Palette F d) :
    (m : ℕ) →
      PaletteFormalBoundary palette
        (positiveNegativePositiveWord a m b) →
      PaletteFormalBoundary palette
        (positiveNegativePositiveWord a 0 b)
  | 0, diagram => diagram
  | m+1, diagram =>
      closePositiveNegativePositiveBundle a b ha palette m
        (positiveNegativePositiveJoinStep a m b ha palette diagram)

/-- Exact recursive contraction of the middle positive–negative
bundle. Its input and output assignments retain the cyclic order of
every free port. -/
def positiveNegativePositiveBundleContract (a b : ℕ) :
    (m : ℕ) →
      ((Fin ((a+m)+(m+b)) → Domain d) → F) →
      ((Fin ((a+0)+(0+b)) → Domain d) → F)
  | 0, value => value
  | m+1, value =>
      positiveNegativePositiveBundleContract a b m
        (fun assignment =>
          let left : Fin (a+m) → Domain d :=
            assignment ∘ Fin.castAdd (m+b)
          let right : Fin (m+b) → Domain d :=
            assignment ∘ Fin.natAdd (a+m)
          ∑ x : Domain d,
            value ((Fin.append (Fin.snoc left x)
                (Fin.cons x right)) ∘
              Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
                ((a+m)+1)+((m+b)+1))))

/-- Every actual bundle closure has exactly its recursively specified
finite contraction value. -/
theorem closePositiveNegativePositiveBundle_value
    (a b : ℕ) (ha : 0 < a) (palette : Palette F d) :
    ∀ (m : ℕ) (diagram : PaletteFormalBoundary palette
      (positiveNegativePositiveWord a m b)),
      (closePositiveNegativePositiveBundle a b ha palette m diagram).sourceValue =
        positiveNegativePositiveBundleContract a b m diagram.sourceValue := by
  intro m
  induction m with
  | zero =>
      intro diagram
      rfl
  | succ m ih =>
      intro diagram
      change (closePositiveNegativePositiveBundle a b ha palette m
        (positiveNegativePositiveJoinStep a m b ha palette diagram)).sourceValue = _
      rw [ih]
      change positiveNegativePositiveBundleContract a b m
        (positiveNegativePositiveJoinStep a m b ha palette diagram).sourceValue =
          positiveNegativePositiveBundleContract a b m
            (fun assignment =>
              let left : Fin (a+m) → Domain d :=
                assignment ∘ Fin.castAdd (m+b)
              let right : Fin (m+b) → Domain d :=
                assignment ∘ Fin.natAdd (a+m)
              ∑ x : Domain d,
                diagram.sourceValue
                  ((Fin.append (Fin.snoc left x)
                    (Fin.cons x right)) ∘
                    Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
                      ((a+m)+1)+((m+b)+1))))
      congr 1
      funext assignment
      let left : Fin (a+m) → Domain d :=
        assignment ∘ Fin.castAdd (m+b)
      let right : Fin (m+b) → Domain d :=
        assignment ∘ Fin.natAdd (a+m)
      have hsplit : Fin.append left right = assignment :=
        Fin.append_castAdd_natAdd
      rw [← hsplit]
      have hleft : Fin.append left right ∘ Fin.castAdd (m+b) = left := by
        funext i
        simp
      have hright : Fin.append left right ∘ Fin.natAdd (a+m) = right := by
        funext i
        simp
      rw [hleft, hright]
      exact positiveNegativePositiveJoinStep_value
        a m b ha palette diagram left right

theorem positiveNegativePositiveWord_eq_append (a m b : ℕ) :
    positiveNegativePositiveWord a m b =
      Fin.append (fun _ : Fin (a+m) => true)
        (oppositeParallelWord m b) := by
  funext i
  cases i using Fin.addCases with
  | left j =>
      simp [positiveNegativePositiveWord]
  | right j =>
      simp [positiveNegativePositiveWord, oppositeParallelWord]
      omega

theorem positiveNegativePositiveWord_zero (a b : ℕ) :
    positiveNegativePositiveWord a 0 b =
      (fun _ : Fin ((a+0)+(0+b)) => true) := by
  funext i
  simp [positiveNegativePositiveWord]
  omega

/-- Apply an actual negative-input/positive-output operator to the
last `m` ports of an all-positive host. At least one host port must
survive to certify each planar adjacent closure. -/
def applyLastPositiveBlockOperator
    (a m b : ℕ) (ha : 0 < a) (palette : Palette F d)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (a+m) => true))
    (operator : PaletteFormalBoundary palette
      (oppositeParallelWord m b)) :
    PaletteFormalBoundary palette (fun _ : Fin (a+b) => true) :=
  let placed := (host.juxtapose operator).relabelColour
    (positiveNegativePositiveWord_eq_append a m b).symm
  ((closePositiveNegativePositiveBundle a b ha palette m placed).relabelColour
    (positiveNegativePositiveWord_zero a b)).castPortCount
      (by omega : (a+0)+(0+b) = a+b) |>.relabelColour (by rfl)

/-- Applying an actual block operator is exactly the finite
positive–negative bundle contraction of the two source tensors. -/
theorem applyLastPositiveBlockOperator_value
    (a m b : ℕ) (ha : 0 < a) (palette : Palette F d)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (a+m) => true))
    (operator : PaletteFormalBoundary palette
      (oppositeParallelWord m b))
    (assignment : Fin (a+b) → Domain d) :
    (applyLastPositiveBlockOperator a m b ha palette host operator).sourceValue
        assignment =
      positiveNegativePositiveBundleContract a b m
        (juxtaposeBoundaryTensor (a+m) (m+b)
          host.sourceValue operator.sourceValue)
        (assignment ∘ Fin.cast
          (by omega : (a+0)+(0+b) = a+b)) := by
  unfold applyLastPositiveBlockOperator
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  dsimp only
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [congrFun (closePositiveNegativePositiveBundle_value
    a b ha palette m _) _]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]

end SymPlGH.Bridge
