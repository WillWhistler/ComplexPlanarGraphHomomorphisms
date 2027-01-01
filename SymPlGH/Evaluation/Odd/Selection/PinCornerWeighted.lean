module

public import SymPlGH.Evaluation.Odd.Selection.CornerFrameAlg
public import SymPlGH.Evaluation.Odd.Selection.PinCornerCount

/-!
# A block unit spread over far pins of several sizes (Lemma 15.17)

See Lemma 15.17.

The corner `p C p` of the span `C` of the grades has the cut grade frames as a Parseval frame for every projection
`p ∈ C` (not only in the vacuum), so `dim p C p = n s Tr p` when every grade commutes with `p` or vanishes on its corner
(`MatchingCutAlgebra.finrank_cutCorner_of_grades_C`). Let the far pins `Q_m ∈ C` be central for the grades, summing to
the identity, of weight `w_m`: every projection `p ∈ C` under `Q_m` has `dim(p C p) · w_m² = (Tr p)²` (a pin carrying a
matrix block of size `w_m` of the reference; `w_m = 1` when every matrix on the range of the pin lies in `C`). A
projection `P ∈ C` commuting with the pins meets the pin `m` in trace `0` or `n s w_m²`, and with `d = s Tr P` the
weight `M = ∑ w_m²` of the pins it meets (`dim(h R)`) has `M n s² = d` and `(Tr P)² = M · d · n`
(`MatchingCutAlgebra.trace_sq_of_weighted_pins`, `CentralBlocks.trace_sq_of_weighted_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix Finset

namespace MatchingCutAlgebra

variable {A : MatchingCutAlgebra}

/-- The cut grade frames are a Parseval frame of the corner `p C p` of a projection of `C`. -/
theorem cutCornerGrades_isParseval_C {p : Matrix A.ι A.ι ℂ} (hpC : p ∈ A.C) (hh : pᴴ = p) (hp : p * p = p) :
    IsParsevalFrame (A.cutCorner p) (fun x : Σ g : A.G, (A.frame g).κ => p * (A.frame x.1).b x.2 * p) := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun y hy => ?_⟩
  · exact A.mul_mem_C (A.mul_mem_C hpC (A.part_le_C x.1 ((A.frame x.1).mem x.2))) hpC
  · change p * (p * (A.frame x.1).b x.2 * p) * p = p * (A.frame x.1).b x.2 * p
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc _ p p, hp]
  · obtain ⟨hyC, hy⟩ := mem_cutCorner.mp hy
    have hcoef : ∀ x : Σ g : A.G, (A.frame g).κ,
        ((p * (A.frame x.1).b x.2 * p)ᴴ * y).trace = (((A.frame x.1).b x.2)ᴴ * y).trace := fun x =>
      trace_cut_corner hh _ hy
    simp only [hcoef]
    rw [Fintype.sum_sigma]
    calc y = p * y * p := hy.symm
      _ = p * (∑ g, A.gradeProj g y) * p := by rw [A.sum_gradeProj hyC]
      _ = _ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [MatchingCutAlgebra.gradeProj_apply, Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **The dimension of the corner of `C` at a projection of `C`** (Lemma 15.17): if every grade either commutes with
`p` (`fix g`) or vanishes on its corner, `dim p C p = n · s · Tr p`. -/
theorem finrank_cutCorner_of_grades_C {p : Matrix A.ι A.ι ℂ} (hpC : p ∈ A.C) (hh : pᴴ = p) (hp : p * p = p)
    (fix : A.G → Prop) [DecidablePred fix] (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * p = p * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, p * b * p = 0) :
    (Module.finrank ℂ (A.cutCorner p) : ℂ) =
      ((Finset.univ.filter fix).card : ℂ) * ((A.gramScalar : ℂ) * p.trace) := by
  rw [finrank_eq_of_parsevalFrame (cutCornerGrades_isParseval_C hpC hh hp), Fintype.sum_sigma]
  have term : ∀ g : A.G, ∑ k, ((p * (A.frame g).b k * p)ᴴ * (p * (A.frame g).b k * p)).trace =
      if fix g then (A.gramScalar : ℂ) * p.trace else 0 := fun g => by
    split_ifs with hg
    · have e : ∀ k, ((p * (A.frame g).b k * p)ᴴ * (p * (A.frame g).b k * p)).trace =
          (p * (((A.frame g).b k)ᴴ * (A.frame g).b k) * p).trace := fun k => by
        have hc := hfix g hg _ ((A.frame g).mem k)
        have hcp : p * (p * (A.frame g).b k * p) * p = p * (A.frame g).b k * p := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc _ p p, hp]
        set b := (A.frame g).b k
        have l : (bᴴ * (p * b * p)).trace = (bᴴ * b * p).trace := by
          rw [← hc, Matrix.mul_assoc b p p, hp, Matrix.mul_assoc]
        have r : (p * (bᴴ * b) * p).trace = (bᴴ * b * p).trace := by
          rw [Matrix.trace_mul_comm (p * (bᴴ * b)) p, ← Matrix.mul_assoc, hp, Matrix.trace_mul_comm]
        rw [trace_cut_corner hh _ hcp, l, r]
      simp only [e]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, (A.frame g).gram, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hp, Matrix.trace_smul, smul_eq_mul]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [hmove g hg _ ((A.frame g).mem k), Matrix.mul_zero, Matrix.trace_zero]
  rw [Finset.sum_congr rfl fun g _ => term g, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]

variable (A) {μ : Type} [Fintype μ] [DecidableEq μ]

open Classical in
/-- **The square of the rank of a projection spread over far pins of weights `w_m`** (Lemma 15.17): pins `Q_m ∈ C`
central for the grades, summing to the identity, each projection `p ∈ C` under `Q_m` having
`dim(p C p) · w_m² = (Tr p)²`; `P ∈ C` commuting with the pins, every grade commuting with `P` or vanishing on its
corner, and `d = s Tr P`. The weight `M = ∑ w_m²` of the pins met by `P` has `M n s² = d` and `(Tr P)² = M · d · n`. -/
theorem trace_sq_of_weighted_pins (Q : μ → Matrix A.ι A.ι ℂ) (hQs : ∑ m, Q m = 1) (hQh : ∀ m, (Q m)ᴴ = Q m)
    (hQi : ∀ m, Q m * Q m = Q m) (hQC : ∀ m, Q m ∈ A.C) (hQc : ∀ m g, ∀ b ∈ A.part g, b * Q m = Q m * b)
    (w : μ → ℕ) (hw : ∀ m (p : Matrix A.ι A.ι ℂ), pᴴ = p → p * p = p → p ∈ A.C → p * Q m = p →
      (Module.finrank ℂ (A.cutCorner p) : ℂ) * (w m : ℂ) ^ 2 = p.trace ^ 2)
    {P : Matrix A.ι A.ι ℂ} (hPC : P ∈ A.C) (hPh : Pᴴ = P) (hPi : P * P = P) (hPQ : ∀ m, P * Q m = Q m * P)
    (fix : A.G → Prop) [DecidablePred fix]
    (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * P = P * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, P * b * P = 0) {d : ℂ} (hd : d = (A.gramScalar : ℂ) * P.trace) :
    (∑ m ∈ univ.filter (fun m => (P * Q m).trace ≠ 0), ((w m : ℂ) ^ 2)) *
        (((univ.filter fix).card : ℂ) * (A.gramScalar : ℂ) ^ 2) = d ∧
      P.trace ^ 2 = (∑ m ∈ univ.filter (fun m => (P * Q m).trace ≠ 0), ((w m : ℂ) ^ 2)) *
        (d * ((univ.filter fix).card : ℂ)) := by
  set n : ℂ := ((univ.filter fix).card : ℂ)
  set κ : ℂ := (A.gramScalar : ℂ)
  set T := univ.filter (fun m => (P * Q m).trace ≠ 0)
  have hr : ∀ m, (P * Q m).trace ≠ 0 → (P * Q m).trace = n * κ * (w m : ℂ) ^ 2 := fun m h => by
    have hh : (P * Q m)ᴴ = P * Q m := by rw [Matrix.conjTranspose_mul, hQh, hPh, hPQ]
    have hp : P * Q m * (P * Q m) = P * Q m := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q m), ← hPQ, Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, hPi]
    have hpC : P * Q m ∈ A.C := A.mul_mem_C hPC (hQC m)
    have hpQ : P * Q m * Q m = P * Q m := by rw [Matrix.mul_assoc, hQi]
    have hf := A.finrank_cutCorner_of_grades_C hpC hh hp fix
      (fun g hg b hb => by
        rw [← Matrix.mul_assoc, hfix g hg b hb, Matrix.mul_assoc, hQc m g b hb, Matrix.mul_assoc])
      (fun g hg b hb => by
        calc P * Q m * b * (P * Q m) = P * (b * Q m) * (P * Q m) := by
              rw [hQc m g b hb]; simp only [Matrix.mul_assoc]
          _ = P * b * (Q m * P) * Q m := by simp only [Matrix.mul_assoc]
          _ = P * b * P * (Q m * Q m) := by rw [← hPQ]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hmove g hg b hb, Matrix.zero_mul])
    have e := hw m (P * Q m) hh hp hpC hpQ
    rw [hf] at e
    have e' : (P * Q m).trace * (P * Q m).trace = (n * κ * (w m : ℂ) ^ 2) * (P * Q m).trace := by
      rw [← sq, ← e]; ring
    exact mul_right_cancel₀ h e'
  have htr : P.trace = (∑ m ∈ T, ((w m : ℂ) ^ 2)) * (n * κ) := by
    have h0 : P.trace = ∑ m, (P * Q m).trace := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, hQs, Matrix.mul_one]
    rw [h0, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun m hm => hr m (Finset.mem_filter.mp hm).2,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hd, htr]; ring
  · rw [sq, hd]
    nth_rewrite 1 [htr]
    ring

end MatchingCutAlgebra

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) {μ : Type} [Fintype μ] [DecidableEq μ]

open Classical in
/-- **A block unit spread over far pins of weights `w_m`** (Lemma 15.17; `dim S_i = ρ dim(h_i R)`): the weight
`M = ∑ w_m²` of the pins met by `p_a` has `M n s² = s Tr p_a` and `(Tr p_a)² = M · s Tr p_a · n`, `n` the number of
grades fixing the block. -/
theorem trace_sq_of_weighted_pins (Q : μ → Matrix A.ι A.ι ℂ) (hQs : ∑ m, Q m = 1) (hQh : ∀ m, (Q m)ᴴ = Q m)
    (hQi : ∀ m, Q m * Q m = Q m) (hQC : ∀ m, Q m ∈ A.C) (hQc : ∀ m g, ∀ b ∈ A.part g, b * Q m = Q m * b)
    (w : μ → ℕ) (hw : ∀ m (p : Matrix A.ι A.ι ℂ), pᴴ = p → p * p = p → p ∈ A.C → p * Q m = p →
      (Module.finrank ℂ (A.cutCorner p) : ℂ) * (w m : ℂ) ^ 2 = p.trace ^ 2) (a : Fin Z.r) :
    (∑ m ∈ univ.filter (fun m => (Z.p a * Q m).trace ≠ 0), ((w m : ℂ) ^ 2)) *
        (((univ.filter (fun g => Z.move g a = a)).card : ℂ) * (A.gramScalar : ℂ) ^ 2) =
          (A.gramScalar : ℂ) * (Z.p a).trace ∧
      (Z.p a).trace ^ 2 = (∑ m ∈ univ.filter (fun m => (Z.p a * Q m).trace ≠ 0), ((w m : ℂ) ^ 2)) *
        (((A.gramScalar : ℂ) * (Z.p a).trace) * ((univ.filter (fun g => Z.move g a = a)).card : ℂ)) :=
  A.trace_sq_of_weighted_pins Q hQs hQh hQi hQC hQc w hw (A.part_le_C 0 (Z.central a).1) (Z.herm a) (Z.idem a)
    (fun m => hQc m 0 (Z.p a) (Z.central a).1) (fun g => Z.move g a = a)
    (fun _ hg _ hb => Z.mul_p_of_move hg hb) (fun _ hg _ hb => Z.p_mul_mul_p_of_move hg hb) rfl

end CentralBlocks

end SymPlGH.Evaluation.Odd.Selection
