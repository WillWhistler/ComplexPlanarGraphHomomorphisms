module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48ZeroChart
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredAdjacentPath

/-!
# One-coordinate sections with the adjacent bit toggled

A named paired-one right boundary supplies two simultaneous
disequalities. Flip the chosen right port and its cyclic successor,
then cap the first port by an actual zero pin. The result is the
ordered one section with a toggle on its first remaining bit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryXor binaryOneCount_xor_mod_two
  binaryXorShiftSignature isCFGWBinaryAffine_xorShift_iff)

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The first surviving bit is toggled by the paired-one cap. -/
def caiFuOneCapTailMask (n : ℕ) : Fin (n + 1) → Fin 2 :=
  Fin.cons 1 (fun _ : Fin n => 0)

private theorem firstPairFlip_xor {n : ℕ} (word : Fin (n + 2) → Fin 2) :
    caiFuAdjacentPairFlipAssignment n 0 word = binaryXor word (caiFuXorMergeFlip n) := by
  have flip : ∀ bit : Fin 2, caiFuPairFlipBit bit = bit + 1 := by decide
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [caiFuAdjacentPairFlipAssignment, caiFuXorMergeFlip, binaryXor, flip]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [caiFuAdjacentPairFlipAssignment, caiFuXorMergeFlip, binaryXor, flip]
    · simp [caiFuAdjacentPairFlipAssignment, caiFuXorMergeFlip, binaryXor]

private theorem firstPairFlip_zeroWord (n : ℕ) (tail : Fin (n + 1) → Fin 2) :
    caiFuAdjacentPairFlipAssignment n 0 (Fin.cons 0 tail) =
      Fin.cons 1 (binaryXor tail (caiFuOneCapTailMask n)) := by
  rw [firstPairFlip_xor]
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The physical Lemma 4.2 section of any selected original port.
The remaining ports follow the cyclic cut after that port. -/
noncomputable def caiFuActualSelectedOneCap (n : ℕ) (positive : 0 < n)
    (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (zero : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pairedOne : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (leftParity : CaiFuEvenParityGateResource palette 2)
    (caps : ActualEqualityCaps palette) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  let steps := n + 2 - slot.val
  let rotated := (source.rotateN steps).relabelColour (caiFuAllNegative_rotateWord steps (n + 2))
  let block := caiFuActualTwoPinDoubleDisequality pairedOne leftParity
  caiFuActualFirstZeroCap n (caiFuActualAdjacentPairFlipAt n positive 0 caps rotated block) zero

/-- The paired-one factor is paid once, with the surviving first
bit complemented. -/
theorem caiFuActualSelectedOneCap_value (n : ℕ) (positive : 0 < n)
    (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (zero : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pairedOne : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (leftParity : CaiFuEvenParityGateResource palette 2)
    (caps : ActualEqualityCaps palette)
    (zeroValue : ∀ bit : Fin 2, zero.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (scale : K) (oneValue : pairedOne.sourceValue (fun _ => 1) = scale)
    (onlyOne : ∀ bits, pairedOne.sourceValue bits ≠ 0 → bits = fun _ => 1)
    (tail : Fin (n + 1) → Fin 2) :
    (caiFuActualSelectedOneCap n positive slot source zero pairedOne leftParity caps).sourceValue tail =
      scale * source.sourceValue
        (caiFuSelectedRightFibreWord (n + 1) slot 1 (binaryXor tail (caiFuOneCapTailMask n))) := by
  have block (v u x y : Fin 2) :
      ((caiFuActualTwoPinDoubleDisequality pairedOne leftParity).rotate).sourceValue ![v,u,x,y] =
        scale * (if u ≠ x then 1 else 0) * (if y ≠ v then 1 else 0) := by
    rw [PaletteFormalBoundary.sourceValue_rotate]
    have rotate : ![v,u,x,y] ∘ finRotate 4 = ![u,x,y,v] := by
      funext i
      fin_cases i <;> rfl
    change (caiFuActualTwoPinDoubleDisequality pairedOne leftParity).sourceValue
      (![v,u,x,y] ∘ finRotate 4) = _
    rw [rotate]
    exact caiFuActualTwoPinDoubleDisequality_table pairedOne leftParity scale oneValue onlyOne u x y v
  rw [caiFuActualSelectedOneCap, caiFuActualFirstZeroCap_value _ _ _ zeroValue,
    caiFuActualAdjacentPairFlipAt_value _ _ _ _ _ _ scale block, firstPairFlip_zeroWord,
    PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]
  rfl

/-- Odd output assignments vanish for an even source. The doubled
disequality toggles two bits before the actual zero cap. -/
theorem caiFuActualSelectedOneCap_even (n : ℕ) (positive : 0 < n)
    (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (zero : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pairedOne : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (leftParity : CaiFuEvenParityGateResource palette 2)
    (caps : ActualEqualityCaps palette)
    (zeroValue : ∀ bit : Fin 2, zero.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (scale : K) (oneValue : pairedOne.sourceValue (fun _ => 1) = scale)
    (onlyOne : ∀ bits, pairedOne.sourceValue bits ≠ 0 → bits = fun _ => 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    ∀ tail, booleanHammingWeight tail % 2 ≠ 0 →
      (caiFuActualSelectedOneCap n positive slot source zero pairedOne leftParity caps).sourceValue tail = 0 := by
  intro tail odd
  rw [caiFuActualSelectedOneCap_value n positive slot source zero pairedOne leftParity caps
    zeroValue scale oneValue onlyOne]
  suffices oddSource : booleanHammingWeight
      (caiFuSelectedRightFibreWord (n + 1) slot 1 (binaryXor tail (caiFuOneCapTailMask n))) % 2 ≠ 0 by
    rw [even _ oddSource, mul_zero]
  rw [caiFuSelectedRightFibreWord, booleanHammingWeight_rotateAssignmentN,
    ← firstPairFlip_zeroWord, firstPairFlip_xor]
  have parity := binaryOneCount_xor_mod_two (Fin.cons 0 tail) (caiFuXorMergeFlip n)
  simp only [← caiFuHammingWeight_eq_binaryOneCount] at parity
  have mask : booleanHammingWeight (caiFuXorMergeFlip n) = 2 := by
    simp [booleanHammingWeight, caiFuXorMergeFlip, Fin.sum_univ_succ]
  have snoc : booleanHammingWeight (Fin.cons 0 tail) = booleanHammingWeight tail := by
    simp [booleanHammingWeight, Fin.sum_univ_succ]
  rw [mask, snoc] at parity
  omega

private theorem scaled_affine_iff
    (f : SymPlGH.Statement.Signature ℂ 2) (scale : ℂ) (nonzero : scale ≠ 0) :
    IsCFGWBinaryAffine Complex.I ⟨f.arity, fun x => scale * f.table x⟩ ↔
      IsCFGWBinaryAffine Complex.I f := by
  constructor
  · intro affine
    have reduced := affine.divide Complex.I ⟨f.arity, fun x => scale * f.table x⟩ scale
    change IsCFGWBinaryAffine Complex.I ⟨f.arity, fun x => scale * f.table x / scale⟩ at reduced
    have values : (fun x => scale * f.table x / scale) = f.table :=
      funext fun x => mul_div_cancel_left₀ (f.table x) nonzero
    rw [values] at reduced
    cases f
    exact reduced
  · intro affine
    have multiplied := affine.divide Complex.I f scale⁻¹
    have values : (fun x => f.table x / scale⁻¹) = fun x => scale * f.table x := by
      funext word
      rw [div_inv_eq_mul, mul_comm]
    rw [values] at multiplied
    exact multiplied

/-- The physical one cap is affine exactly when the literal
one-coordinate section of the source table is affine. -/
theorem caiFuActualSelectedOneCap_affine_iff (P : Presentation 2) (n : ℕ) (positive : 0 < n)
    (slot : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (zero : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (leftParity : CaiFuEvenParityGateResource P.palette 2)
    (caps : ActualEqualityCaps P.palette)
    (zeroValue : ∀ bit : Fin 2, zero.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (scale : P.K) (nonzero : scale ≠ 0)
    (oneValue : pairedOne.sourceValue (fun _ => 1) = scale)
    (onlyOne : ∀ bits, pairedOne.sourceValue bits ≠ 0 → bits = fun _ => 1) :
    IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P
      (caiFuActualSelectedOneCap n positive slot source zero pairedOne leftParity caps)) ↔
    IsCFGWBinaryAffine Complex.I ⟨n + 1, fun tail => presentationComplexEmbedding P
      (source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot 1 tail))⟩ := by
  let emb := presentationComplexEmbedding P
  let f : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 1, fun tail => emb
    (source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot 1 tail))⟩
  let shift := binaryXorShiftSignature f (caiFuOneCapTailMask n)
  let result := caiFuActualSelectedOneCap n positive slot source zero pairedOne leftParity caps
  have comparison : caiFuComplexBoundarySignature P result =
      ⟨n + 1, fun word => emb scale * shift.table word⟩ := by
    change (⟨n + 1, fun word => emb (result.sourceValue word)⟩ : SymPlGH.Statement.Signature ℂ 2) = _
    congr 1
    funext word
    rw [caiFuActualSelectedOneCap_value n positive slot source zero pairedOne leftParity caps
      zeroValue scale oneValue onlyOne, map_mul]
    rfl
  change IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P result) ↔ IsCFGWBinaryAffine Complex.I f
  rw [comparison]
  exact (scaled_affine_iff shift (emb scale) ((map_ne_zero emb).mpr nonzero)).trans
    (isCFGWBinaryAffine_xorShift_iff Complex.I f (caiFuOneCapTailMask n))

end SymPlGH.Bridge
