module

public import SymPlGH.Evaluation.Odd.Selection.PinCornerCount
public import SymPlGH.Evaluation.Odd.Selection.CutRepresentation

/-!
# Block units of a matching cut read on a pad with several far pins (Lemma 15.17)

See Lemma 15.17.

A block unit `p_a` of a matching cut has `(Tr p_a)² = M · s Tr p_a · n` and `M n s² = s Tr p_a` when far pins `Q_m`
are central in the span of the grades, which contains every matrix on the range of each pin
(`CentralBlocks.trace_sq_of_far_pins`), `n` the number of grades fixing the block and `M` the number of pins it meets.
Read on a wire through a representation `ρ` with standard traces, `Tr ρ(x) = κ Tr x`, with the pins on the wire
central for the represented grades: `(Tr ρ(p_a))² = M · s Tr p_a · n`, `s Tr p_a` being the dimension of the
block measured on the cut (`CentralBlocks.trace_sq_transport_of_far_pins`); for the graded blocks of a matching cut with
its parity `s Tr p_a = dim B_a` (`SuperCutAlgebra.trace_sq_transport_superBlock_of_far_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix Finset

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) {μ : Type} [Fintype μ] [DecidableEq μ]

open Classical in
/-- **A block unit spread over several far pins** (Lemma 15.17): the number `M` of pins met by `p_a` has
`M n s² = s Tr p_a` and `(Tr p_a)² = M · s Tr p_a · n`, `n` the number of grades fixing the block. -/
theorem trace_sq_of_far_pins (Q : μ → Matrix A.ι A.ι ℂ) (hQs : ∑ m, Q m = 1) (hQh : ∀ m, (Q m)ᴴ = Q m)
    (hQi : ∀ m, Q m * Q m = Q m) (hQc : ∀ m g, ∀ b ∈ A.part g, b * Q m = Q m * b)
    (fullAt : ∀ m (y : Matrix A.ι A.ι ℂ), Q m * y * Q m = y → y ∈ A.C) (a : Fin Z.r) :
    ((univ.filter (fun m => (Z.p a * Q m).trace ≠ 0)).card : ℂ) *
        (((univ.filter (fun g => Z.move g a = a)).card : ℂ) * (A.gramScalar : ℂ) ^ 2) =
          (A.gramScalar : ℂ) * (Z.p a).trace ∧
      (Z.p a).trace ^ 2 = ((univ.filter (fun m => (Z.p a * Q m).trace ≠ 0)).card : ℂ) *
        (((A.gramScalar : ℂ) * (Z.p a).trace) * ((univ.filter (fun g => Z.move g a = a)).card : ℂ)) :=
  A.trace_sq_of_far_pins Q hQs hQh hQi hQc fullAt (Z.herm a) (Z.idem a)
    (fun m => hQc m 0 (Z.p a) (Z.central a).1) (fun g => Z.move g a = a)
    (fun _ hg _ hb => Z.mul_p_of_move hg hb) (fun _ hg _ hb => Z.p_mul_mul_p_of_move hg hb) rfl

variable {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation A κ)

open Classical in
/-- **A block unit read on a pad with several far pins** (Lemma 15.17): pins `Q_m` on the wire summing to
the identity, commuting with the represented grades, every matrix on the range of a pin in the span of the
represented grades. The number `M` of pins met by `ρ(p_a)` has `M n (s/κ)² = s Tr p_a` and
`(Tr ρ(p_a))² = M · s Tr p_a · n`. -/
theorem trace_sq_transport_of_far_pins (Q : μ → Matrix κ κ ℂ) (hQs : ∑ m, Q m = 1) (hQh : ∀ m, (Q m)ᴴ = Q m)
    (hQi : ∀ m, Q m * Q m = Q m) (hQc : ∀ m g, ∀ x ∈ A.part g, R.ρ x * Q m = Q m * R.ρ x)
    (fullAt : ∀ m (y : Matrix κ κ ℂ), Q m * y * Q m = y → y ∈ (A.transport R).C) (a : Fin Z.r) :
    ((univ.filter (fun m => (R.ρ (Z.p a) * Q m).trace ≠ 0)).card : ℂ) *
        (((univ.filter (fun g => Z.move g a = a)).card : ℂ) * ((A.gramScalar / R.scale : ℝ) : ℂ) ^ 2) =
          (A.gramScalar : ℂ) * (Z.p a).trace ∧
      (R.ρ (Z.p a)).trace ^ 2 = ((univ.filter (fun m => (R.ρ (Z.p a) * Q m).trace ≠ 0)).card : ℂ) *
        (((A.gramScalar : ℂ) * (Z.p a).trace) * ((univ.filter (fun g => Z.move g a = a)).card : ℂ)) := by
  have hQc' : ∀ m g, ∀ b ∈ (A.transport R).part g, b * Q m = Q m * b := by
    rintro m g _ ⟨x, hx, rfl⟩
    exact hQc m g x hx
  have hs : ((A.transport R).gramScalar : ℂ) * ((Z.transport R).p a).trace = (A.gramScalar : ℂ) * (Z.p a).trace := by
    rw [Z.trace_transport_p R a]
    change ((A.gramScalar / R.scale : ℝ) : ℂ) * ((R.scale : ℂ) * (Z.p a).trace) = _
    rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ R.scale_ne_zero]
  have hmv : ∀ g, (Z.transport R).move g a = a ↔ Z.move g a = a := fun g => by rw [Z.transport_move R g a]
  have hfil : univ.filter (fun g => (Z.transport R).move g a = a) = univ.filter (fun g => Z.move g a = a) :=
    Finset.filter_congr fun g _ => hmv g
  have h := (Z.transport R).trace_sq_of_far_pins Q hQs hQh hQi hQc' fullAt a
  rw [hs, hfil] at h
  exact h

end CentralBlocks

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra) {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  (R : CutRepresentation A.toMatchingCutAlgebra κ)

open Classical in
/-- **A graded block read on a pad with several far pins** (Lemma 15.17; `dim S_i = ρ dim(h_i R)`): the
number `M` of far pins met by `ρ(p_a)` has `(Tr ρ(p_a))² = M · dim B_a · n` and `M n (s/κ)² = dim B_a`, `n` the number
of grades fixing the block. -/
theorem trace_sq_transport_superBlock_of_far_pins (Q : μ → Matrix κ κ ℂ) (hQs : ∑ m, Q m = 1)
    (hQh : ∀ m, (Q m)ᴴ = Q m) (hQi : ∀ m, Q m * Q m = Q m)
    (hQc : ∀ m g, ∀ x ∈ A.part g, R.ρ x * Q m = Q m * R.ρ x)
    (fullAt : ∀ m (y : Matrix κ κ ℂ), Q m * y * Q m = y → y ∈ (A.toMatchingCutAlgebra.transport R).C)
    (a : Fin A.superBlocks.r) :
    ((univ.filter (fun m => (R.ρ (A.superBlocks.p a) * Q m).trace ≠ 0)).card : ℂ) *
        (((univ.filter (fun g => A.superBlocks.move g a = a)).card : ℂ) * ((A.gramScalar / R.scale : ℝ) : ℂ) ^ 2) =
          (Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) ∧
      (R.ρ (A.superBlocks.p a)).trace ^ 2 =
        ((univ.filter (fun m => (R.ρ (A.superBlocks.p a) * Q m).trace ≠ 0)).card : ℂ) *
          ((Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) *
            ((univ.filter (fun g => A.superBlocks.move g a = a)).card : ℂ)) := by
  rw [A.finrank_superBlock_eq_trace a]
  exact A.superBlocks.trace_sq_transport_of_far_pins R Q hQs hQh hQi hQc fullAt a

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
