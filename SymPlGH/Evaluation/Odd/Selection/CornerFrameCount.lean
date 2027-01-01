module

public import SymPlGH.Evaluation.Odd.Selection.SuperBlocks
public import SymPlGH.Evaluation.Odd.Selection.GradeCode
public import SymPlGH.Evaluation.Odd.Selection.BlockPartTrace

/-!
# The dimension of a corner of the matching cut (Lemma 15.17)

See Lemma 15.17.

The dimension of a subspace with a Parseval frame `c` for the Hilbert–Schmidt form is `∑ Tr (c_kᴴ c_k)`
(`finrank_eq_of_parsevalFrame`): the frame operator is an idempotent with that range and that trace.

At one column of the matching cut the grades span all matrices. For a block unit `p_a` the corner `p_a C p_a` then
has two Parseval frames: the cut matrix units `p_a E_(ij) p_a`, whose squared norms add up to `(Tr p_a)²`, and the cut
frames `p_a b p_a` of the grades. A grade `g` either fixes the block, and then commutes with `p_a`, or moves it, and
then `p_a C_g p_a = 0`, so the second frame has squared norms adding up to `n · s · Tr p_a`, `n` the number of grades
fixing the block and `s` the Gram scalar. Hence `(Tr p_a)² = n · s · Tr p_a` (`CentralBlocks.trace_sq_of_full`), and
for a graded block `(Tr p_a)² = dim B_a · n` (`SuperCutAlgebra.trace_sq_superBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

section Frames

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The frame operator `x ↦ ∑ Tr (c_kᴴ x) c_k` of a family of matrices. -/
def parsevalFrameOp {κ : Type} [Fintype κ] (c : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ k, ((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ (c k)ᴴ)).smulRight (c k)

theorem parsevalFrameOp_apply {κ : Type} [Fintype κ] (c : κ → Matrix ι ι ℂ) (x : Matrix ι ι ℂ) :
    parsevalFrameOp c x = ∑ k, ((c k)ᴴ * x).trace • c k := by
  simp [parsevalFrameOp, LinearMap.sum_apply]

/-- **The dimension of a subspace with a Parseval frame is the sum of the squared norms of the frame.** -/
theorem finrank_eq_of_parsevalFrame {κ : Type} [Fintype κ] {V : Submodule ℂ (Matrix ι ι ℂ)}
    {c : κ → Matrix ι ι ℂ} (hc : IsParsevalFrame V c) :
    (Module.finrank ℂ V : ℂ) = ∑ k, ((c k)ᴴ * c k).trace := by
  have hmem : ∀ x, parsevalFrameOp c x ∈ V := fun x => by
    rw [parsevalFrameOp_apply]
    exact Submodule.sum_mem _ fun k _ => V.smul_mem _ (hc.1 k)
  have hfix : ∀ x ∈ V, parsevalFrameOp c x = x := fun x hx => by rw [parsevalFrameOp_apply]; exact (hc.2 x hx).symm
  have hidem : IsIdempotentElem (parsevalFrameOp c) := by
    refine LinearMap.ext fun x => ?_
    change parsevalFrameOp c (parsevalFrameOp c x) = parsevalFrameOp c x
    exact hfix _ (hmem x)
  have hrange : LinearMap.range (parsevalFrameOp c) = V := by
    refine le_antisymm ?_ fun x hx => ⟨x, hfix x hx⟩
    rintro _ ⟨x, rfl⟩
    exact hmem x
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace
  rw [hrange] at htr
  rw [← htr, parsevalFrameOp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.trace_smulRight]
  rfl

/-- The corner `p M p` of a projection, as a subspace. -/
def projCornerSub (p : Matrix ι ι ℂ) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {y | p * y * p = y}
  add_mem' {x y} hx hy := by
    change p * (x + y) * p = x + y
    rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
  zero_mem' := by change p * 0 * p = 0; rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' t y hy := by
    change p * (t • y) * p = t • y
    rw [Matrix.mul_smul, Matrix.smul_mul, hy]

omit [DecidableEq ι] in
theorem mem_projCornerSub {p y : Matrix ι ι ℂ} : y ∈ projCornerSub p ↔ p * y * p = y := Iff.rfl

omit [DecidableEq ι] in
/-- `Tr (p a p y) = Tr (a (p y p))`. -/
theorem trace_cut_mul (p a y : Matrix ι ι ℂ) : (p * a * p * y).trace = (a * (p * y * p)).trace := by
  calc (p * a * p * y).trace = (p * (a * p * y)).trace := by simp only [Matrix.mul_assoc]
    _ = (a * p * y * p).trace := Matrix.trace_mul_comm _ _
    _ = (a * (p * y * p)).trace := by simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem conjTranspose_cut {p : Matrix ι ι ℂ} (hh : pᴴ = p) (a : Matrix ι ι ℂ) : (p * a * p)ᴴ = p * aᴴ * p := by
  rw [conjTranspose_mul, conjTranspose_mul, hh, Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- A cut element is a Parseval frame member against the corner: `Tr ((p a p)ᴴ y) = Tr (aᴴ y)` on `p M p`. -/
theorem trace_cut_corner {p : Matrix ι ι ℂ} (hh : pᴴ = p) (a : Matrix ι ι ℂ) {y : Matrix ι ι ℂ}
    (hy : p * y * p = y) : ((p * a * p)ᴴ * y).trace = (aᴴ * y).trace := by
  rw [conjTranspose_cut hh, trace_cut_mul, hy]

theorem single_cut_apply (p : Matrix ι ι ℂ) (i j : ι) : (p * Matrix.single i j (1 : ℂ) * p) i j = p i i * p j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro b _ hb; rw [Matrix.mul_single_apply_of_ne (hbj := hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The cut matrix units are a Parseval frame of the corner of a projection. -/
theorem cornerUnits_isParseval {p : Matrix ι ι ℂ} (hh : pᴴ = p) (hp : p * p = p) :
    IsParsevalFrame (projCornerSub p) (fun x : ι × ι => p * Matrix.single x.1 x.2 (1 : ℂ) * p) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · change p * (p * Matrix.single x.1 x.2 (1 : ℂ) * p) * p = p * Matrix.single x.1 x.2 (1 : ℂ) * p
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc _ p p, hp]
  · rw [mem_projCornerSub] at hy
    have hcoef : ∀ x : ι × ι, ((p * Matrix.single x.1 x.2 (1 : ℂ) * p)ᴴ * y).trace = y x.1 x.2 := fun x => by
      rw [trace_cut_corner hh _ hy, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul, one_smul]
    simp only [hcoef]
    have hsum : y = ∑ x : ι × ι, y x.1 x.2 • Matrix.single x.1 x.2 (1 : ℂ) := by
      rw [Fintype.sum_prod_type]
      conv_lhs => rw [Matrix.matrix_eq_sum_single y]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    calc y = p * y * p := hy.symm
      _ = p * (∑ x : ι × ι, y x.1 x.2 • Matrix.single x.1 x.2 (1 : ℂ)) * p := by rw [← hsum]
      _ = _ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **The corner of a projection has dimension `(Tr p)²`.** -/
theorem finrank_projCornerSub {p : Matrix ι ι ℂ} (hh : pᴴ = p) (hp : p * p = p) :
    (Module.finrank ℂ (projCornerSub p) : ℂ) = p.trace ^ 2 := by
  rw [finrank_eq_of_parsevalFrame (cornerUnits_isParseval hh hp), Fintype.sum_prod_type]
  have e : ∀ i j : ι, ((p * Matrix.single i j (1 : ℂ) * p)ᴴ * (p * Matrix.single i j (1 : ℂ) * p)).trace =
      p i i * p j j := fun i j => by
    have hc : p * (p * Matrix.single i j (1 : ℂ) * p) * p = p * Matrix.single i j (1 : ℂ) * p := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc _ p p, hp]
    rw [trace_cut_corner hh _ hc, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul, one_smul,
      single_cut_apply]
  simp only [e]
  rw [sq, Matrix.trace, Finset.sum_mul_sum]
  rfl

end Frames

namespace MatchingCutAlgebra

variable {A : MatchingCutAlgebra}

/-- **The cut grade frames are a Parseval frame of the corner of a projection whose corner lies in the span of the
grades**: only the corner matrices `y = p y p` need to lie in `C`. -/
theorem cornerGrades_isParseval_at {p : Matrix A.ι A.ι ℂ} (hh : pᴴ = p) (hp : p * p = p)
    (fullAt : ∀ y : Matrix A.ι A.ι ℂ, p * y * p = y → y ∈ A.C) :
    IsParsevalFrame (projCornerSub p) (fun x : Σ g : A.G, (A.frame g).κ => p * (A.frame x.1).b x.2 * p) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · change p * (p * (A.frame x.1).b x.2 * p) * p = p * (A.frame x.1).b x.2 * p
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc _ p p, hp]
  · rw [mem_projCornerSub] at hy
    have hcoef : ∀ x : Σ g : A.G, (A.frame g).κ,
        ((p * (A.frame x.1).b x.2 * p)ᴴ * y).trace = (((A.frame x.1).b x.2)ᴴ * y).trace := fun x =>
      trace_cut_corner hh _ hy
    simp only [hcoef]
    rw [Fintype.sum_sigma]
    calc y = p * y * p := hy.symm
      _ = p * (∑ g, A.gradeProj g y) * p := by rw [A.sum_gradeProj (fullAt y hy)]
      _ = _ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [MatchingCutAlgebra.gradeProj_apply, Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The cut grade frames are a Parseval frame of the corner of a projection when the grades span all matrices. -/
theorem cornerGrades_isParseval (full : ∀ x : Matrix A.ι A.ι ℂ, x ∈ A.C) {p : Matrix A.ι A.ι ℂ} (hh : pᴴ = p)
    (hp : p * p = p) :
    IsParsevalFrame (projCornerSub p) (fun x : Σ g : A.G, (A.frame g).κ => p * (A.frame x.1).b x.2 * p) :=
  A.cornerGrades_isParseval_at hh hp fun y _ => full y

/-- **The square of the trace of a projection from the grades it meets, its corner lying in the span of the grades**
(Lemma 15.17): when every corner matrix `y = p y p` lies in `C`, and every grade either commutes with `p` (`fix g`) or
vanishes on the corner of `p`, `(Tr p)² = n · s · Tr p`, `n` the number of grades commuting with `p`, `s` the Gram
scalar. -/
theorem trace_sq_of_grades_at {p : Matrix A.ι A.ι ℂ} (hh : pᴴ = p) (hp : p * p = p)
    (fullAt : ∀ y : Matrix A.ι A.ι ℂ, p * y * p = y → y ∈ A.C) (fix : A.G → Prop) [DecidablePred fix]
    (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * p = p * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, p * b * p = 0) :
    p.trace ^ 2 = ((Finset.univ.filter fix).card : ℂ) * ((A.gramScalar : ℂ) * p.trace) := by
  rw [← finrank_projCornerSub hh hp, finrank_eq_of_parsevalFrame (A.cornerGrades_isParseval_at hh hp fullAt),
    Fintype.sum_sigma]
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

/-- **The square of the trace of a projection from the grades it meets** (Lemma 15.17): when the grades span all
matrices, and every grade either commutes with `p` (`fix g`) or vanishes on the corner of `p`,
`(Tr p)² = n · s · Tr p`, `n` the number of grades commuting with `p`, `s` the Gram scalar. -/
theorem trace_sq_of_grades (full : ∀ x : Matrix A.ι A.ι ℂ, x ∈ A.C) {p : Matrix A.ι A.ι ℂ} (hh : pᴴ = p)
    (hp : p * p = p) (fix : A.G → Prop) [DecidablePred fix]
    (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * p = p * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, p * b * p = 0) :
    p.trace ^ 2 = ((Finset.univ.filter fix).card : ℂ) * ((A.gramScalar : ℂ) * p.trace) :=
  A.trace_sq_of_grades_at hh hp (fun y _ => full y) fix hfix hmove

end MatchingCutAlgebra

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

/-- A grade fixing a block commutes with its unit. -/
theorem mul_p_of_move {g : A.G} {a : Fin Z.r} (hg : Z.move g a = a) {b : Matrix A.ι A.ι ℂ}
    (hb : b ∈ A.part g) : b * Z.p a = Z.p a * b := by
  rw [(A.split g).mul_eq_theta_mul (Z.central a) hb, Z.theta_eq, hg]

/-- A grade moving a block vanishes on its corner. -/
theorem p_mul_mul_p_of_move {g : A.G} {a : Fin Z.r} (hg : Z.move g a ≠ a) {b : Matrix A.ι A.ι ℂ}
    (hb : b ∈ A.part g) : Z.p a * b * Z.p a = 0 := by
  rw [Matrix.mul_assoc, (A.split g).mul_eq_theta_mul (Z.central a) hb, Z.theta_eq, ← Matrix.mul_assoc,
    Z.orth (Ne.symm hg), Matrix.zero_mul]

/-- **The square of the trace of a block unit at one column** (Lemma 15.17): when the grades span all matrices,
`(Tr p_a)² = n · s · Tr p_a`, `n` the number of grades fixing the block and `s` the Gram scalar. -/
theorem trace_sq_of_full (full : ∀ x : Matrix A.ι A.ι ℂ, x ∈ A.C) (a : Fin Z.r) :
    (Z.p a).trace ^ 2 =
      ((Finset.univ.filter (fun g => Z.move g a = a)).card : ℂ) * ((A.gramScalar : ℂ) * (Z.p a).trace) :=
  A.trace_sq_of_grades full (Z.herm a) (Z.idem a) (fun g => Z.move g a = a)
    (fun _ hg _ hb => Z.mul_p_of_move hg hb) (fun _ hg _ hb => Z.p_mul_mul_p_of_move hg hb)

end CentralBlocks

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- **The corner of a graded block is the block times its loops** (Lemma 15.17; `dim C_i = d_B n`): when the grades
span all matrices, `(Tr p_a)² = dim B_a · n`, `n` the number of grades fixing the block. -/
theorem trace_sq_superBlock (full : ∀ x : Matrix A.ι A.ι ℂ, x ∈ A.C) (a : Fin A.superBlocks.r) :
    (A.superBlocks.p a).trace ^ 2 =
      (Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) *
        ((Finset.univ.filter (fun g => A.superBlocks.move g a = a)).card : ℂ) := by
  rw [A.superBlocks.trace_sq_of_full full a, A.finrank_superBlock_eq_trace a, mul_comm]

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
