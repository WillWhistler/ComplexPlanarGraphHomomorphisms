module

public import SymPlGH.Evaluation.Odd.Selection.CornerFrameCount
public import SymPlGH.Evaluation.Odd.Selection.CornerMoritaFactor

/-!
# The dimension of a corner of the neutral algebra (Lemma 15.17; `dim C_i = d_B n`)

See Lemma 15.17.

In any reading of a matching cut (not only at one column) the corner `p C p = {y ∈ C | p y p = y}` of a projection `p`
of the vacuum has the cut grade frames `p b p` as a Parseval frame. If every grade either commutes with `p` or vanishes
on its corner, `dim p C p = n · s · Tr p`, `n` the number of grades commuting with `p`
(`MatchingCutAlgebra.finrank_corner_of_grades`). For a graded block, `s · Tr p_a = dim B_a`, so
`dim p_a C p_a = dim B_a · n` (`SuperCutAlgebra.finrank_corner_superBlock`). At one column `p C p = p M p` has
dimension `(Tr p)²` (`SuperCutAlgebra.trace_sq_superBlock`); more generally, read faithfully onto a full matrix
algebra, `dim p C p = (Tr ρ(p))²` (`MatchingCutAlgebra.finrank_cutCorner_of_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- **The corner `p C p` of the neutral algebra.** -/
def cutCorner (p : Matrix A.ι A.ι ℂ) : Submodule ℂ (Matrix A.ι A.ι ℂ) := A.C ⊓ projCornerSub p

variable {A}

theorem mem_cutCorner {p y : Matrix A.ι A.ι ℂ} : y ∈ A.cutCorner p ↔ y ∈ A.C ∧ p * y * p = y := Iff.rfl

/-- The cut grade frames are a Parseval frame of the corner of a projection of the vacuum. -/
theorem cutCornerGrades_isParseval {p : Matrix A.ι A.ι ℂ} (hp0 : p ∈ A.part 0) (hh : pᴴ = p) (hp : p * p = p) :
    IsParsevalFrame (A.cutCorner p) (fun x : Σ g : A.G, (A.frame g).κ => p * (A.frame x.1).b x.2 * p) := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun y hy => ?_⟩
  · have h1 := A.mul_mem (A.mul_mem hp0 ((A.frame x.1).mem x.2)) hp0
    rw [zero_add, add_zero] at h1
    exact A.part_le_C x.1 h1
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

/-- **The dimension of the corner of the neutral algebra at a projection of the vacuum** (Lemma 15.17): if every
grade either commutes with `p` (`fix g`) or vanishes on its corner, `dim p C p = n · s · Tr p`. -/
theorem finrank_cutCorner_of_grades {p : Matrix A.ι A.ι ℂ} (hp0 : p ∈ A.part 0) (hh : pᴴ = p) (hp : p * p = p)
    (fix : A.G → Prop) [DecidablePred fix] (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * p = p * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, p * b * p = 0) :
    (Module.finrank ℂ (A.cutCorner p) : ℂ) =
      ((Finset.univ.filter fix).card : ℂ) * ((A.gramScalar : ℂ) * p.trace) := by
  rw [finrank_eq_of_parsevalFrame (cutCornerGrades_isParseval hp0 hh hp), Fintype.sum_sigma]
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

/-- **The corner of the neutral algebra read on a full matrix algebra** (Lemma 15.17; `C_i = End(S_i)` at one column):
a linear map `ρ`, injective and multiplicative on `C` and onto all matrices of `ℂ^κ`, carries the corner `p C p` onto
the corner `ρ(p) M ρ(p)`, so `dim p C p = (Tr ρ(p))²` when `ρ(p)` is self-adjoint. -/
theorem finrank_cutCorner_of_read {κ : Type} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (inj : ∀ x ∈ A.C, ∀ y ∈ A.C, ρ x = ρ y → x = y)
    (mul : ∀ x ∈ A.C, ∀ y ∈ A.C, ρ (x * y) = ρ x * ρ y) (onto : ∀ z, ∃ y ∈ A.C, ρ y = z)
    {p : Matrix A.ι A.ι ℂ} (hp0 : p ∈ A.part 0) (hh : (ρ p)ᴴ = ρ p) (hp : p * p = p) :
    (Module.finrank ℂ (A.cutCorner p) : ℂ) = (ρ p).trace ^ 2 := by
  have hpC : p ∈ A.C := A.part_le_C 0 hp0
  have hcut : ∀ y ∈ A.C, ρ (p * y * p) = ρ p * ρ y * ρ p := fun y hy => by
    rw [mul (p * y) (A.mul_mem_C hpC hy) p hpC, mul p hpC y hy]
  have hρp : ρ p * ρ p = ρ p := by rw [← mul p hpC p hpC, hp]
  let f : A.cutCorner p →ₗ[ℂ] Matrix κ κ ℂ := ρ.comp (A.cutCorner p).subtype
  have finj : Function.Injective f := fun x y h => Subtype.ext (inj _ x.2.1 _ y.2.1 h)
  have frange : LinearMap.range f = projCornerSub (ρ p) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      change ρ p * ρ y * ρ p = ρ y
      rw [← hcut y y.2.1, y.2.2]
    · intro hz
      change ρ p * z * ρ p = z at hz
      obtain ⟨y, hyC, rfl⟩ := onto z
      refine ⟨⟨p * y * p, A.mul_mem_C (A.mul_mem_C hpC hyC) hpC, ?_⟩, ?_⟩
      · change p * (p * y * p) * p = p * y * p
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc _ p p, hp]
      · change ρ (p * y * p) = ρ y
        rw [hcut y hyC, hz]
  rw [← LinearMap.finrank_range_of_inj finj, frange, finrank_projCornerSub hh hρp]

end MatchingCutAlgebra

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- **`dim C_i = d_B n`** (Lemma 15.17): the corner of the neutral algebra at a graded block unit has the dimension of
the block times the number of grades fixing the block, in any reading of the matching cut. -/
theorem finrank_cutCorner_superBlock (a : Fin A.superBlocks.r) :
    (Module.finrank ℂ (A.cutCorner (A.superBlocks.p a)) : ℂ) =
      (Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) *
        ((Finset.univ.filter (fun g => A.superBlocks.move g a = a)).card : ℂ) := by
  rw [A.finrank_cutCorner_of_grades (A.superBlocks.central a).1 (A.superBlocks.herm a) (A.superBlocks.idem a)
    (fun g => A.superBlocks.move g a = a) (fun _ hg _ hb => A.superBlocks.mul_p_of_move hg hb)
    (fun _ hg _ hb => A.superBlocks.p_mul_mul_p_of_move hg hb), A.finrank_superBlock_eq_trace a, mul_comm]

/-- **The square of the rank of a block unit read faithfully onto a full matrix algebra** (Lemma 15.17): with `ρ`
injective and multiplicative on `C` and onto all matrices, `(Tr ρ(p_a))² = dim B_a · n`. -/
theorem trace_sq_of_faithfulRead {κ : Type} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (inj : ∀ x ∈ A.C, ∀ y ∈ A.C, ρ x = ρ y → x = y)
    (mul : ∀ x ∈ A.C, ∀ y ∈ A.C, ρ (x * y) = ρ x * ρ y) (onto : ∀ z, ∃ y ∈ A.C, ρ y = z)
    (a : Fin A.superBlocks.r) (hh : (ρ (A.superBlocks.p a))ᴴ = ρ (A.superBlocks.p a)) :
    (ρ (A.superBlocks.p a)).trace ^ 2 =
      (Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) *
        ((Finset.univ.filter (fun g => A.superBlocks.move g a = a)).card : ℂ) := by
  rw [← A.finrank_cutCorner_of_read ρ inj mul onto (A.superBlocks.central a).1 hh (A.superBlocks.idem a),
    A.finrank_cutCorner_superBlock a]

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
