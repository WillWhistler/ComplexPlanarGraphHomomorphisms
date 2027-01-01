module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstZeroCap
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import SymPlGH.Problem.Binary.BinaryIndicatorDescent

/-!
# Actual arity descent for an even indicator

The semantic cyclic cut is applied to the planar disk. Either the
actual zero cap is nonaffine, or the actual adjacent parity merge is
nonaffine. The child retains even support and its coefficients lie
in the original fixed field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine)
open SymPlGH.Diagram.OrderedGadget

noncomputable section

/-- Interpret the exact original-field table of an actual boundary in
Cai–Fu's complex affine class. -/
def caiFuComplexBoundarySignature (P : Presentation 2) {m : ℕ}
    (boundary : PaletteFormalBoundary P.palette (fun _ : Fin m => false)) :
    SymPlGH.Statement.Signature ℂ 2 :=
  ⟨m, fun x => presentationComplexEmbedding P (boundary.sourceValue x)⟩

private theorem complexAffine_div {m : ℕ} (f : (Fin m → Fin 2) → ℂ)
    (scale : ℂ)
    (affine : IsCFGWBinaryAffine Complex.I ⟨m, f⟩) :
    IsCFGWBinaryAffine Complex.I ⟨m, fun x => f x / scale⟩ := by
  obtain ⟨scalar, rows, phase, exactTable⟩ := affine
  refine ⟨scalar / scale, rows, phase, fun word => ?_⟩
  change f word / scale = _
  have evaluated := exactTable word
  change f word = _ at evaluated
  rw [evaluated]
  split_ifs
  · ring
  · simp

/-- Cai–Fu's indicator descent with a supplied actual adjacent merge.
`mergeValue` specifies the two XOR lifts on the original-field table.
The cyclic cut and the allowed zero cap are actual disk constructions. -/
theorem cai_fu_actual_scaled_indicator_descent (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (merge : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false) →
      PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false))
    (mergeValue : ∀ boundary, (merge boundary).sourceValue = caiFuXorMergeValue boundary.sourceValue)
    (scale : P.K) (hscale : scale ≠ 0)
    (indicator : ∀ x, source.sourceValue x = 0 ∨ source.sourceValue x = scale)
    (vacuum : source.sourceValue (fun _ => 0) = scale)
    (even : ∀ x, booleanHammingWeight x % 2 ≠ 0 → source.sourceValue x = 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      (∀ x, booleanHammingWeight x % 2 ≠ 0 → child.sourceValue x = 0) ∧
      (child.sourceValue (fun _ => 0) = scale ∨ child.sourceValue (fun _ => 0) = 2 * scale) ∧
      (∀ x, child.sourceValue x = 0 ∨ child.sourceValue x = scale ∨ child.sourceValue x = 2 * scale) := by
  let embed := presentationComplexEmbedding P
  let complexScale := embed scale
  have hc : complexScale ≠ 0 := (map_ne_zero embed).mpr hscale
  let normalized := fun x => embed (source.sourceValue x) / complexScale
  have normIndicator : ∀ x, normalized x = 0 ∨ normalized x = 1 := by
    intro x
    rcases indicator x with zero | supported
    · left
      simp [normalized, zero]
    · right
      simp [normalized, supported, complexScale, hc]
  have normVacuum : normalized (fun _ => 0) ≠ 0 := by
    have value : normalized (fun _ => 0) = 1 := by
      change embed (source.sourceValue (fun _ => 0)) / complexScale = 1
      rw [vacuum]
      exact div_self hc
    rw [value]
    exact one_ne_zero
  have normNonaffine : ¬ IsCFGWBinaryAffine Complex.I ⟨n + 2, normalized⟩ := by
    intro affine
    have denorm := complexAffine_div normalized complexScale⁻¹ affine
    have recover : (fun word => normalized word / complexScale⁻¹) =
        (fun word => embed (source.sourceValue word)) := by
      funext word
      simpa only [normalized, div_inv_eq_mul] using div_mul_cancel₀ (embed (source.sourceValue word)) hc
    rw [recover] at denorm
    exact nonaffine denorm
  obtain ⟨shift, choice⟩ := caiFuIndicator_zeroCap_or_merge normalized normIndicator normVacuum normNonaffine
  let rotated := (source.rotateN shift.val).relabelColour (caiFuAllNegative_rotateWord shift.val (n + 2))
  have rotateValue (x : Fin (n + 2) → Fin 2) :
      rotated.sourceValue x = source.sourceValue (x ∘ finCycle shift) := by
    dsimp only [rotated]
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotateN, rotateAssignmentN_eq_finCycle]
  have rotIndicator (x : Fin (n + 2) → Fin 2) : rotated.sourceValue x = 0 ∨ rotated.sourceValue x = scale := by
    rw [rotateValue]
    exact indicator _
  have rotVac : rotated.sourceValue (fun _ => 0) = scale := (rotateValue _).trans vacuum
  have rotEven (x : Fin (n + 2) → Fin 2) (odd : booleanHammingWeight x % 2 ≠ 0) :
      rotated.sourceValue x = 0 := by
    dsimp only [rotated]
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotateN]
    apply even
    rwa [booleanHammingWeight_rotateAssignmentN]
  have zeroWord (m : ℕ) :
      (Fin.cons 0 (fun _ : Fin m => 0) : Fin (m + 1) → Fin 2) = fun _ => 0 := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  have preserveNonaffine
      (child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false))
      (table : (Fin (n + 1) → Fin 2) → ℂ)
      (exactTable : ∀ word, embed (child.sourceValue word) / complexScale = table word)
      (h : ¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, table⟩) :
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child) := by
    intro affine
    apply h
    have based := complexAffine_div (fun x => embed (child.sourceValue x)) complexScale affine
    simpa only [exactTable] using based
  rcases choice with capNonaffine | mergeNonaffine
  · let child := caiFuActualFirstZeroCap n rotated pin
    have capValue (x : Fin (n + 1) → Fin 2) : child.sourceValue x = rotated.sourceValue (Fin.cons 0 x) :=
      caiFuActualFirstZeroCap_value n rotated pin pinValue x
    refine ⟨child, preserveNonaffine child _ (fun x => ?_) capNonaffine, ?_, ?_, ?_⟩
    · rw [capValue, rotateValue]
    · intro x hodd
      rw [capValue]
      apply rotEven
      simpa [booleanHammingWeight, Fin.sum_univ_succ] using hodd
    · left
      rw [capValue, zeroWord (n + 1)]
      exact rotVac
    · intro x
      rw [capValue]
      exact (rotIndicator _).imp_right Or.inl
  · let child := merge rotated
    have value (x : Fin (n + 1) → Fin 2) :
        child.sourceValue x = caiFuXorMergeValue rotated.sourceValue x := congrFun (mergeValue rotated) x
    refine ⟨child, preserveNonaffine child _ (fun x => ?_) mergeNonaffine, ?_, ?_, ?_⟩
    · rw [value, caiFuXorMergeValue, map_add, add_div, rotateValue, rotateValue]
      rfl
    · intro x hodd
      rw [value]
      exact caiFuXorMergeValue_parity rotated.sourceValue 0 rotEven x hodd
    · rw [value, caiFuXorMergeValue]
      have first : caiFuXorMergeLift (n := n) 0 (fun _ => 0) = fun _ => 0 := by
        unfold caiFuXorMergeLift
        change Fin.cons 0 (Fin.cons 0 (fun _ : Fin n => 0)) = _
        rw [zeroWord n, zeroWord (n + 1)]
      rw [first, rotVac]
      rcases rotIndicator (caiFuXorMergeLift 1 (fun _ => 0)) with zero | one
      · left
        rw [zero, add_zero]
      · right
        rw [one, two_mul]
    · intro x
      rw [value, caiFuXorMergeValue]
      rcases rotIndicator (caiFuXorMergeLift 0 x) with lzero | lone <;>
        rcases rotIndicator (caiFuXorMergeLift 1 x) with rzero | rone
      · simp [lzero, rzero]
      · simp [lzero, rone]
      · simp [lone, rzero]
      · simp [lone, rone, two_mul]

end

end SymPlGH.Bridge
