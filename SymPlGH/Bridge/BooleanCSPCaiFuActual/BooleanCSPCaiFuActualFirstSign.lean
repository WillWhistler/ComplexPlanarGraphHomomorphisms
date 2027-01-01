module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma47AdjacentMergeBoundary
public import SymPlGH.Problem.Binary.BinarySignedXorMerge

/-!
# A physical sign at the first right port

Unit equality collars turn the right binary sign to the left. Two
first-port joins multiply by the sign and bring the free leg back to
the right, retaining the exact scalar of the original sign gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Turn a right binary tensor through two unit equality collars. -/
def caiFuActualLeftBinaryOfRight (caps : ActualEqualityCaps palette)
    (right : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  (((⟨fun _ : Fin 2 => false, right⟩ : ActualWordBoundary palette 2).turnRotateN caps 2).diagram).relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- The left binary obtained from a right binary by equality collars has the right binary's value. -/
theorem caiFuActualLeftBinaryOfRight_value (caps : ActualEqualityCaps palette)
    (right : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    (caiFuActualLeftBinaryOfRight caps right).sourceValue = right.sourceValue := by
  funext bits
  unfold caiFuActualLeftBinaryOfRight
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  exact congrFun ((⟨fun _ : Fin 2 => false, right⟩ : ActualWordBoundary palette 2).sourceValue_turnRotateN_full caps) bits

/-- Attach a left binary box at the first right port, then transfer
its output back to the right through an actual equality cap. -/
def caiFuActualRightFirstBox (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  ((source.attachTwoPortAtFirst box (by decide)).attachTwoPortAtFirst wire (by simp)).relabelColour (by
    funext i
    cases i using Fin.cases <;> rfl)

private theorem box_pair (x y : Fin 2) :
    (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → Fin 2) = ![x,y] := by
  funext i
  fin_cases i <;> rfl

/-- The actual right equality transfer is neutral at the exposed
value, so the first-port box has exactly its usual matrix action. -/
theorem caiFuActualRightFirstBox_value (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightFirstBox n source box wire).sourceValue word =
      ∑ u : Fin 2, source.sourceValue (Fin.cons u (Fin.tail word)) * box.sourceValue ![u,word 0] := by
  unfold caiFuActualRightFirstBox
  rw [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp_rw [box_pair, wireValue]
  rw [Finset.sum_eq_single (word 0)]
  · rw [ite_eq_left rfl, mul_one, Fin.cons_self_tail,
      PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
    simp only [box_pair]
  · intro b _ different
    simp [different]
  · simp

/-- Dressing the first leg by a scaled diagonal sign preserves the
right shore and yields the source table multiplied by that sign. -/
theorem caiFuActualRightFirstSign_value (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightFirstBox n source sign wire).sourceValue word = scale * caiFuSignFirst source.sourceValue word := by
  rw [caiFuActualRightFirstBox_value n source sign wire wireValue]
  simp_rw [signValue]
  rw [Finset.sum_eq_single (word 0)]
  · rw [ite_eq_left rfl, Fin.cons_self_tail]
    by_cases zero : word 0 = 0 <;> simp [caiFuSignFirst, zero, mul_comm]
  · intro b _ different
    simp [different]
  · simp

/-- The signed planar merge with an actual left parity gate and an
actual left sign box, retaining the sign scale. -/
theorem caiFuActualSignedParityMergeRight_value_of_leftGates
    (n : ℕ) (positive : 0 < n)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (parity : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (parityValue : ∀ output x y : Fin 2, parity.sourceValue ![output,x,y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0) :
    ∃ merge : PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false),
      ∀ word, merge.sourceValue word = scale * caiFuSignedXorMergeValue source.sourceValue word := by
  let signed := caiFuActualRightFirstBox (n + 1) source sign wire
  have dressed := caiFuActualRightFirstSign_value (n + 1) source sign wire wireValue scale signValue
  refine ⟨caiFuActualAdjacentParityMergeRightBoundary n positive 0 signed parity wire, ?_⟩
  intro word
  have liftValue := caiFuActualAdjacentParityMergeRightBoundary_xor n positive 0 signed parity
    parityValue wire wireValue (Fin.tail word) (word 0)
  rw [Fin.cons_self_tail, rotateAssignmentN_zero, rotateAssignmentN_zero] at liftValue
  change _ = (caiFuActualRightFirstBox (n + 1) source sign wire).sourceValue _ +
    (caiFuActualRightFirstBox (n + 1) source sign wire).sourceValue _ at liftValue
  rw [dressed, dressed, ← mul_add] at liftValue
  rw [caiFuSignedXorMergeValue_eq_mergeSign]
  simpa only [caiFuXorMergeValue, caiFuXorMergeLift, zero_add, Fin.cons_self_tail] using liftValue

end

end SymPlGH.Bridge
