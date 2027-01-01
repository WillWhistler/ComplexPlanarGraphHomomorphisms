module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitBasis
public import SymPlGH.Algebra.Super.Statements
public import SymPlGH.Algebra.SuperStar.MatrixChartTrivial
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.SiteBasis

@[expose] public section

attribute [local simp] Function.swap

/-!
# Homogeneous coherent bases of graded matrix units

See Section 17.

A grading of a coordinate space is given by the parities of the coordinates, with the parity operator `gradingOp`. A
map is even when it commutes with the parity operator, so that its nonzero entries join coordinates of equal parity
(`even_apply`), and it then commutes with the indicators of the parities (`gradeInd`). A complete family of even
orthogonal projections with algebraic entries is diagonal in an algebraic orthonormal basis of homogeneous vectors
(`exists_algDiag_grade`): the projections cut by the indicators of the parities are such a family. Corner vectors
taken from a homogeneous basis are homogeneous (`cornerVecs_grading`). When the units move the parity by the parities
of their two indices (`UnitsGraded`), the coherent basis of homogeneous corner vectors is homogeneous, of the parity of
the row index plus that of the column index plus that of the corner vector (`unitBasis_grading`), and the gauge of a
basis of eigenvectors of a map makes the map diagonal (`basisGauge_diag`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Matrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open SymPlGH.Algebra.Super (gradingOp sgn sgn_add sgn_zero sgn_one sgn_mul_self gradingOp_mul_self)
open scoped Matrix BigOperators

section Parity

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The parities of `ZMod 2` are told apart by their signs. -/
alias eq_of_sgn_eq := SymPlGH.Evaluation.Odd.Overlap.ShiftClock.sgn_inj

/-- A parity added to itself vanishes. -/
theorem parity_add_self (e : ZMod 2) : e + e = 0 := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h2 e

/-- The grading operator is self-adjoint. -/
theorem gradingOp_conjTranspose (p : α → ZMod 2) : (gradingOp p)ᴴ = gradingOp p := by
  rw [gradingOp, diagonal_conjTranspose]
  congr 1
  funext x
  unfold sgn
  by_cases h : p x = 0 <;> simp [h]

/-- **The nonzero entries of an even map join coordinates of equal parity.** -/
theorem even_apply {p : α → ZMod 2} {M : Matrix α α ℂ} (h : M * gradingOp p = gradingOp p * M) {y x : α}
    (hM : M y x ≠ 0) : p y = p x := by
  have e := congrFun (congrFun h y) x
  simp only [gradingOp, mul_diagonal, diagonal_mul] at e
  exact (eq_of_sgn_eq ((mul_left_cancel₀ hM (e.trans (mul_comm _ _))).symm))

/-- A map whose nonzero entries join coordinates of equal parity is even. -/
theorem even_of_apply {p : α → ZMod 2} {M : Matrix α α ℂ} (h : ∀ y x, M y x ≠ 0 → p y = p x) :
    M * gradingOp p = gradingOp p * M := by
  ext y x
  simp only [gradingOp, mul_diagonal, diagonal_mul]
  by_cases hM : M y x = 0
  · rw [hM, zero_mul, mul_zero]
  · rw [h y x hM, mul_comm]

/-- **The indicator of a parity.** -/
def gradeInd (p : α → ZMod 2) (s : ZMod 2) : Matrix α α ℂ := diagonal fun x => if p x = s then 1 else 0

/-- An even map commutes with the indicators of the parities. -/
theorem gradeInd_comm {p : α → ZMod 2} {M : Matrix α α ℂ} (h : M * gradingOp p = gradingOp p * M) (s : ZMod 2) :
    M * gradeInd p s = gradeInd p s * M := by
  ext y x
  simp only [gradeInd, mul_diagonal, diagonal_mul]
  by_cases hM : M y x = 0
  · rw [hM, zero_mul, mul_zero]
  · rw [even_apply h hM, mul_comm]

/-- The grade indicators are self-adjoint. -/
theorem gradeInd_conjTranspose (p : α → ZMod 2) (s : ZMod 2) : (gradeInd p s)ᴴ = gradeInd p s := by
  rw [gradeInd, diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : p x = s <;> simp [h]

/-- The grade indicators are idempotent. -/
theorem gradeInd_mul_self (p : α → ZMod 2) (s : ZMod 2) : gradeInd p s * gradeInd p s = gradeInd p s := by
  simp only [gradeInd, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

/-- Grade indicators of distinct grades are orthogonal. -/
theorem gradeInd_mul_ne (p : α → ZMod 2) {s t : ZMod 2} (hst : s ≠ t) : gradeInd p s * gradeInd p t = 0 := by
  simp only [gradeInd, diagonal_mul_diagonal]
  rw [← diagonal_zero]
  congr 1
  funext x
  split_ifs with h1 h2 <;> simp_all

/-- The grade indicators sum to the identity. -/
theorem sum_gradeInd (p : α → ZMod 2) : ∑ s, gradeInd p s = 1 := by
  ext y x
  simp only [gradeInd, Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp only [hyx, ite_false, Finset.sum_const_zero]

/-- The parity operator is the signed sum of the indicators of the parities. -/
theorem gradingOp_eq_sum (p : α → ZMod 2) : gradingOp p = ∑ s, sgn s • gradeInd p s := by
  ext y x
  simp only [gradingOp, gradeInd, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  · simp only [hyx, ite_false, mul_zero, Finset.sum_const_zero]

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **A complete family of even orthogonal projections with algebraic entries is diagonal in an algebraic orthonormal
basis of homogeneous vectors** (Section 17): the projections cut by the indicators of
the parities form such a family (`exists_algDiag`); the basis makes the parity operator the parity operator of new
parities `q`. -/
theorem exists_algDiag_grade (T : G → Matrix α α ℂ) (hH : ∀ g, (T g)ᴴ = T g) (hidem : ∀ g, T g * T g = T g)
    (horth : ∀ g h, g ≠ h → T g * T h = 0) (hsum : ∑ g, T g = 1) (halg : ∀ g i j, T g i j ∈ algNum)
    (p : α → ZMod 2) (heven : ∀ g, T g * gradingOp p = gradingOp p * T g) :
    ∃ (W : Matrix α α ℂ) (fam : α → G) (q : α → ZMod 2), (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
      (∀ g, W * T g * Wᴴ = diagonal fun i => if fam i = g then 1 else 0) ∧
      W * gradingOp p * Wᴴ = gradingOp q ∧ ∀ i j, W i j ∈ algNum := by
  classical
  let T' : G × ZMod 2 → Matrix α α ℂ := fun g => T g.1 * gradeInd p g.2
  have hc : ∀ g s, T g * gradeInd p s = gradeInd p s * T g := fun g s => gradeInd_comm (heven g) s
  have hH' : ∀ g, (T' g)ᴴ = T' g := fun g => by
    show (T g.1 * gradeInd p g.2)ᴴ = T g.1 * gradeInd p g.2
    rw [conjTranspose_mul, gradeInd_conjTranspose, hH, hc]
  have hidem' : ∀ g, T' g * T' g = T' g := fun g => by
    show T g.1 * gradeInd p g.2 * (T g.1 * gradeInd p g.2) = T g.1 * gradeInd p g.2
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gradeInd p g.2), ← hc, Matrix.mul_assoc, gradeInd_mul_self,
      ← Matrix.mul_assoc, hidem]
  have horth' : ∀ g h, g ≠ h → T' g * T' h = 0 := fun g h hgh => by
    show T g.1 * gradeInd p g.2 * (T h.1 * gradeInd p h.2) = 0
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gradeInd p g.2), ← hc]
    by_cases h1 : g.1 = h.1
    · have h2 : g.2 ≠ h.2 := fun h2 => hgh (Prod.ext h1 h2)
      rw [Matrix.mul_assoc, gradeInd_mul_ne p h2, Matrix.mul_zero, Matrix.mul_zero]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, horth _ _ h1, Matrix.zero_mul, Matrix.zero_mul]
  have hsum' : ∑ g, T' g = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [T', ← Matrix.mul_sum, sum_gradeInd, Matrix.mul_one, hsum]
  have halg' : ∀ g i j, T' g i j ∈ algNum := fun g i j => by
    show (T g.1 * gradeInd p g.2) i j ∈ algNum
    rw [gradeInd, mul_diagonal]
    split_ifs
    · rw [mul_one]; exact halg _ _ _
    · rw [mul_zero]; exact zero_mem _
  obtain ⟨W, fam', hWu, hWd, hWa⟩ := exists_algDiag T' hH' hidem' horth' hsum' halg'
  refine ⟨W, fun i => (fam' i).1, fun i => (fam' i).2, hWu, fun g => ?_, ?_, hWa⟩
  · have e : T g = ∑ s, T' (g, s) := by
      simp only [T', ← Matrix.mul_sum, sum_gradeInd, Matrix.mul_one]
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    simp only [hWd]
    ext y x
    simp only [Matrix.sum_apply, diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true]
      rw [Fintype.sum_eq_single (fam' y).2 fun s hs => ite_eq_right fun h => hs (congrArg Prod.snd h).symm]
      exact if_congr ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩ rfl rfl
    · simp only [hyx, ite_false, Finset.sum_const_zero]
  · have e : gradingOp p = ∑ g, sgn g.2 • T' g := by
      rw [Fintype.sum_prod_type, gradingOp_eq_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [T', ← Finset.smul_sum, ← Matrix.sum_mul, hsum, Matrix.one_mul]
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hWd]
    ext y x
    simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, gradingOp, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_eq_single (fam' y) fun g hg => ite_eq_right fun h => hg h.symm, ite_eq_left rfl]
    · simp only [hyx, ite_false, mul_zero, Finset.sum_const_zero]

/-- A matrix whose columns are eigenvectors of a parity operator. -/
theorem gradingOp_mul_eq_of {κ : Type} [Fintype κ] [DecidableEq κ] {p : α → ZMod 2} {M : Matrix α κ ℂ}
    {f : κ → ℂ} (h : ∀ x k, sgn (p x) * M x k = M x k * f k) : gradingOp p * M = M * diagonal f := by
  ext x k
  rw [gradingOp, diagonal_mul, mul_diagonal]
  exact h x k

/-- The parities of the columns of the adjoint of a basis that makes a parity operator diagonal. -/
theorem gradingOp_mul_conjTranspose {W : Matrix α α ℂ} (hW : Wᴴ * W = 1) {p q : α → ZMod 2}
    (hq : W * gradingOp p * Wᴴ = gradingOp q) : gradingOp p * Wᴴ = Wᴴ * gradingOp q := by
  rw [← hq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- **Corner vectors taken from a homogeneous basis are homogeneous.** -/
theorem cornerVecs_grading {G' : Type} (W : Matrix α α ℂ) (fam : α → G') (Sc : G' → Prop) [DecidablePred Sc]
    (hW : Wᴴ * W = 1) {p q : α → ZMod 2} (hq : W * gradingOp p * Wᴴ = gradingOp q) :
    gradingOp p * cornerVecs W fam Sc = cornerVecs W fam Sc * diagonal fun k => sgn (q k.1) := by
  have h := gradingOp_mul_conjTranspose hW hq
  refine gradingOp_mul_eq_of fun x k => ?_
  have e := congrFun (congrFun h x) k.1
  simp only [gradingOp, mul_diagonal, diagonal_mul, conjTranspose_apply] at e
  exact e

end Parity

section Units

variable {α : Type} [Fintype α] [DecidableEq α] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- **Graded matrix units** (Section 17): the units `L i r s` and `R i r s` move the
parity by the parities of their two indices at the block `i`. -/
structure UnitsGraded (L R : Blk → Fin B → Fin B → Matrix α α ℂ) (p : α → ZMod 2) (u : Blk → Fin B → ZMod 2) :
    Prop where
  gradL : ∀ i r s, gradingOp p * L i r s = sgn (u i r + u i s) • (L i r s * gradingOp p)
  gradR : ∀ i r s, gradingOp p * R i r s = sgn (u i r + u i s) • (R i r s * gradingOp p)

/-- Units homogeneous for the conjugation by the parity operator are graded. -/
theorem UnitsGraded.of_conj {L R : Blk → Fin B → Fin B → Matrix α α ℂ} {p : α → ZMod 2}
    {u : Blk → Fin B → ZMod 2}
    (hL : ∀ i r s, gradingOp p * L i r s * gradingOp p = sgn (u i r + u i s) • L i r s)
    (hR : ∀ i r s, gradingOp p * R i r s * gradingOp p = sgn (u i r + u i s) • R i r s) : UnitsGraded L R p u where
  gradL i r s := by
    rw [← Matrix.smul_mul, ← hL, Matrix.mul_assoc _ (gradingOp p) (gradingOp p), gradingOp_mul_self, Matrix.mul_one]
  gradR i r s := by
    rw [← Matrix.smul_mul, ← hR, Matrix.mul_assoc _ (gradingOp p) (gradingOp p), gradingOp_mul_self, Matrix.mul_one]

/-- Every map is even for the zero grading. -/
theorem even_zero (M : Matrix α α ℂ) : M * gradingOp (fun _ : α => (0 : ZMod 2)) =
    gradingOp (fun _ : α => (0 : ZMod 2)) * M := by
  rw [SymPlGH.Algebra.SuperStar.gradingOp_zero, Matrix.mul_one, Matrix.one_mul]

variable {L R : Blk → Fin B → Fin B → Matrix α α ℂ} {p : α → ZMod 2} {u : Blk → Fin B → ZMod 2}

/-- The diagonal units are even. -/
theorem UnitsGraded.even_l (h : UnitsGraded L R p u) (i : Blk) (r : Fin B) :
    L i r r * gradingOp p = gradingOp p * L i r r := by
  rw [h.gradL, parity_add_self, sgn_zero, one_smul]

/-- The diagonal right units of a graded basis are even. -/
theorem UnitsGraded.even_r (h : UnitsGraded L R p u) (i : Blk) (r : Fin B) :
    R i r r * gradingOp p = gradingOp p * R i r r := by
  rw [h.gradR, parity_add_self, sgn_zero, one_smul]

/-- Products of even maps are even. -/
theorem even_mul {M M' : Matrix α α ℂ} (h : M * gradingOp p = gradingOp p * M)
    (h' : M' * gradingOp p = gradingOp p * M') : M * M' * gradingOp p = gradingOp p * (M * M') := by
  rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- Sums of even maps are even. -/
theorem even_sum {ι : Type} (s : Finset ι) {M : ι → Matrix α α ℂ} (h : ∀ i, M i * gradingOp p = gradingOp p * M i) :
    (∑ i ∈ s, M i) * gradingOp p = gradingOp p * ∑ i ∈ s, M i := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- **The block tags of graded units are even.** -/
theorem UnitsGraded.even_blockTags (h : UnitsGraded L R p u) (ij : Blk × Blk) :
    blockTags L R ij * gradingOp p = gradingOp p * blockTags L R ij :=
  even_mul (even_sum _ fun r => h.even_l ij.1 r) (even_sum _ fun r => h.even_r ij.2 r)

/-- **Even tags refined by graded units are even.** -/
theorem UnitsGraded.even_refineTags {G' : Type} (h : UnitsGraded L R p u) (blkOf : G' → Blk × Blk)
    (TA : G' → Matrix α α ℂ) (hT : ∀ g, TA g * gradingOp p = gradingOp p * TA g) (g : G' × Fin B × Fin B) :
    refineTags L R blkOf TA g * gradingOp p = gradingOp p * refineTags L R blkOf TA g :=
  even_mul (even_mul (hT g.1) (h.even_l _ _)) (h.even_r _ _)

/-- **The coherent basis of homogeneous corner vectors is homogeneous** (Section 17): the vector of index `(k, r, q)`
has the parity of the row index plus that of the column index, each at its block, plus that of the corner vector `ξ_k`
shifted by the parities of the index `z` of the corner at the two blocks. -/
theorem unitBasis_grading {κ : Type} [Fintype κ] [DecidableEq κ] (h : UnitsGraded L R p u)
    (blk : κ → Blk × Blk) (Ξ : Matrix α κ ℂ) (z : Fin B) (d : κ → ZMod 2)
    (hΞ : gradingOp p * Ξ = Ξ * diagonal fun k => sgn (d k)) :
    gradingOp p * unitBasis L R blk Ξ z =
      unitBasis L R blk Ξ z * diagonal fun t => sgn (u (blk t.1).1 t.2.1 + u (blk t.1).2 t.2.2 +
        (d t.1 + u (blk t.1).1 z + u (blk t.1).2 z)) := by
  refine gradingOp_mul_eq_of fun x t => ?_
  have e : gradingOp p * (L (blk t.1).1 t.2.1 z * R (blk t.1).2 z t.2.2 * Ξ) =
      sgn (u (blk t.1).1 t.2.1 + u (blk t.1).2 t.2.2 + (u (blk t.1).1 z + u (blk t.1).2 z)) •
        (L (blk t.1).1 t.2.1 z * R (blk t.1).2 z t.2.2 * Ξ * diagonal fun k => sgn (d k)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.gradL, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc _ _ (R _ _ _),
      h.gradR, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, Matrix.mul_assoc, hΞ, ← sgn_add]
    simp only [Matrix.mul_assoc]
    congr 2
    ring
  have e2 := congrFun (congrFun e x) t.1
  simp only [mul_diagonal, Matrix.smul_apply, smul_eq_mul, gradingOp, diagonal_mul] at e2
  change sgn (p x) * (L (blk t.1).1 t.2.1 z * R (blk t.1).2 z t.2.2 * Ξ) x t.1 =
    (L (blk t.1).1 t.2.1 z * R (blk t.1).2 z t.2.2 * Ξ) x t.1 * sgn (u (blk t.1).1 t.2.1 + u (blk t.1).2 t.2.2 +
      (d t.1 + u (blk t.1).1 z + u (blk t.1).2 z))
  rw [e2, show u (blk t.1).1 t.2.1 + u (blk t.1).2 t.2.2 + (d t.1 + u (blk t.1).1 z + u (blk t.1).2 z) =
    u (blk t.1).1 t.2.1 + u (blk t.1).2 t.2.2 + (u (blk t.1).1 z + u (blk t.1).2 z) + d t.1 by ring,
    sgn_add (u (blk t.1).1 t.2.1 + u (blk t.1).2 t.2.2 + (u (blk t.1).1 z + u (blk t.1).2 z))]
  ring

end Units

section Gauge

variable {α σ : Type} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]

/-- **The gauge of an orthonormal basis of eigenvectors of a map makes the map diagonal.** -/
theorem basisGauge_diag (E : Matrix α σ ℂ) (e : α ≃ σ) (hE : Eᴴ * E = 1) (M : Matrix α α ℂ) (f : σ → ℂ)
    (hM : M * E = E * diagonal f) : basisGauge E e * M * (basisGauge E e)ᴴ = diagonal fun x => f (e x) := by
  rw [basisGauge_conj, Matrix.mul_assoc, hM, ← Matrix.mul_assoc, hE, Matrix.one_mul, submatrix_diagonal_equiv]
  rfl

/-- **On a space of at most one coordinate a unitary keeps every parity operator.** -/
theorem gradingOp_conj_of_card_le_one {α : Type} [Fintype α] [DecidableEq α] (h : Fintype.card α ≤ 1)
    {V : Matrix α α ℂ} (hV : V * Vᴴ = 1) (p : α → ZMod 2) : V * gradingOp p * Vᴴ = gradingOp p := by
  have hs : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 h
  have hc : V * gradingOp p = gradingOp p * V := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp only [gradingOp, mul_diagonal, diagonal_mul, mul_comm]
  rw [hc, Matrix.mul_assoc, hV, Matrix.mul_one]

end Gauge

section SelfDual

variable {J₀ : Type} {X : J₀ → J₀ → Type} [∀ a b, Fintype (X a b)] [∀ a b, DecidableEq (X a b)]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} {G' : Type} [DecidableEq G']

/-- Conjugation by a unitary is multiplicative. -/
theorem unitary_conj_mul_conj {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {V : Matrix β α ℂ} (hV : Vᴴ * V = 1)
    (M M' : Matrix α α ℂ) : V * M * Vᴴ * (V * M' * Vᴴ) = V * (M * M') * Vᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

/-- A map commuting with the diagonal indicator of a property joins only coordinates that agree on it. -/
theorem diag_comm_iff {α : Type} [Fintype α] [DecidableEq α] {M : Matrix α α ℂ} {f : α → Prop} [DecidablePred f]
    (h : M * diagonal (fun x => if f x then (1 : ℂ) else 0) = diagonal (fun x => if f x then (1 : ℂ) else 0) * M)
    {y x : α} (hM : M y x ≠ 0) : f y ↔ f x := by
  have e := congrFun (congrFun h y) x
  simp only [mul_diagonal, diagonal_mul] at e
  by_cases hy : f y <;> by_cases hx : f x <;> simp_all

/-- Two parities with equal signs of their sum and zero are equal. -/
theorem eq_of_sgn_mul_eq_one {e f : ZMod 2} (h : sgn e * sgn f = 1) : e = f := by
  rw [← sgn_add, ← sgn_zero] at h
  have h' := eq_of_sgn_eq h
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact h2 e f h'

/-- **A coherent matrix-unit gauge of a self-dual letter is graded** (Section 17): when the tags are even, the units
graded by the parities `u` of the matrix indices and the cup even, the parity operator in the gauge is diagonal, of
the parity of the row index plus that of the column index plus a parity `τA` of the corner of the tag at the pair of
labels; the cup gives the corners of partner tags at reversed labels the same parity. In the gauge
the parity operator commutes with the
diagonal tags and the diagonal units, which single out the coordinates, so it is diagonal; the units moving the row and
column indices fix the differences of the parities. -/
theorem exists_gradeSelf (L R : Blk → Fin B → Fin B → ∀ a b, Matrix (X a b) (X a b) ℂ)
    (TA : G' → ∀ a b, Matrix (X a b) (X a b) ℂ) (blkOf : G' → Blk × Blk) (ιg : G' → G')
    (c : ∀ a b, Matrix (X a b) (X b a) ℂ) (V : ∀ a b, Matrix (X a b) (X a b) ℂ) (famA : ∀ a b, X a b → G')
    (rowA colA : ∀ a b, X a b → Fin B) (pr : ∀ a b, X a b → ZMod 2) (u : Blk → Fin B → ZMod 2)
    (hu : ∀ a b, (V a b)ᴴ * V a b = 1 ∧ V a b * (V a b)ᴴ = 1)
    (hd : ∀ g a b, V a b * TA g a b * (V a b)ᴴ = diagonal fun x => if famA a b x = g then 1 else 0)
    (hi : ∀ a b x x', famA a b x = famA a b x' → rowA a b x = rowA a b x' → colA a b x = colA a b x' → x = x')
    (hr : ∀ a b x r, ∃ x', famA a b x' = famA a b x ∧ rowA a b x' = r ∧ colA a b x' = colA a b x)
    (hl : ∀ i r s a b, V a b * L i r s a b * (V a b)ᴴ = Matrix.of fun x' x =>
      if (blkOf (famA a b x)).1 = i ∧ rowA a b x = s ∧ famA a b x' = famA a b x ∧ rowA a b x' = r ∧
        colA a b x' = colA a b x then 1 else 0)
    (hR : ∀ i r s a b, V a b * R i r s a b * (V a b)ᴴ = Matrix.of fun x' x =>
      if (blkOf (famA a b x)).2 = i ∧ colA a b x = r ∧ famA a b x' = famA a b x ∧ rowA a b x' = rowA a b x ∧
        colA a b x' = s then 1 else 0)
    (hcup : ∀ a b x' x, (V a b * c a b * (V b a)ᵀ) x' x =
      if famA a b x' = ιg (famA b a x) ∧ rowA a b x' = colA b a x ∧ colA a b x' = rowA b a x then 1 else 0)
    (hp : ∀ a b (x : X b a), ∃ x' : X a b, famA a b x' = ιg (famA b a x) ∧ rowA a b x' = colA b a x ∧
      colA a b x' = rowA b a x)
    (hι : Function.Involutive ιg) (hblk : ∀ g, blkOf (ιg g) = (blkOf g).swap)
    (hTe : ∀ g a b, TA g a b * gradingOp (pr a b) = gradingOp (pr a b) * TA g a b)
    (hG : ∀ a b, UnitsGraded (fun i r s => L i r s a b) (fun i r s => R i r s a b) (pr a b) u)
    (hce : ∀ a b, gradingOp (pr a b) * c a b * gradingOp (pr b a) = c a b) :
    ∃ τA : J₀ → J₀ → G' → ZMod 2,
      (∀ a b, V a b * gradingOp (pr a b) * (V a b)ᴴ =
        gradingOp fun x => u (blkOf (famA a b x)).1 (rowA a b x) + u (blkOf (famA a b x)).2 (colA a b x) +
          τA a b (famA a b x)) ∧
      ∀ a b g, τA b a (ιg g) = τA a b g := by
  classical
  let Γ' : ∀ a b, Matrix (X a b) (X a b) ℂ := fun a b => V a b * gradingOp (pr a b) * (V a b)ᴴ
  have hconj : ∀ a b (M : Matrix (X a b) (X a b) ℂ), M * gradingOp (pr a b) = gradingOp (pr a b) * M →
      V a b * M * (V a b)ᴴ * Γ' a b = Γ' a b * (V a b * M * (V a b)ᴴ) := fun a b M hM => by
    show V a b * M * (V a b)ᴴ * (V a b * gradingOp (pr a b) * (V a b)ᴴ) =
      V a b * gradingOp (pr a b) * (V a b)ᴴ * (V a b * M * (V a b)ᴴ)
    rw [unitary_conj_mul_conj (hu a b).1, unitary_conj_mul_conj (hu a b).1, hM]
  -- the diagonal units in the gauge
  have hLd : ∀ i r a b, V a b * L i r r a b * (V a b)ᴴ =
      diagonal fun z => if (blkOf (famA a b z)).1 = i ∧ rowA a b z = r then 1 else 0 := fun i r a b => by
    rw [hl]
    ext x' x
    rw [Matrix.of_apply, diagonal_apply]
    by_cases hx : x' = x
    · subst hx
      rw [ite_eq_left rfl]
      exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, h.2, rfl⟩⟩ rfl rfl
    · rw [ite_eq_right hx]
      exact ite_eq_right fun h => absurd (hi a b _ _ h.2.2.1 (h.2.2.2.1.trans h.2.1.symm) h.2.2.2.2) hx
  have hRd : ∀ i r a b, V a b * R i r r a b * (V a b)ᴴ =
      diagonal fun z => if (blkOf (famA a b z)).2 = i ∧ colA a b z = r then 1 else 0 := fun i r a b => by
    rw [hR]
    ext x' x
    rw [Matrix.of_apply, diagonal_apply]
    by_cases hx : x' = x
    · subst hx
      rw [ite_eq_left rfl]
      exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, rfl, h.2⟩⟩ rfl rfl
    · rw [ite_eq_right hx]
      exact ite_eq_right fun h => absurd (hi a b _ _ h.2.2.1 h.2.2.2.1 (h.2.2.2.2.trans h.2.1.symm)) hx
  -- the parity operator in the gauge is diagonal
  have hdiagG : ∀ a b y x, Γ' a b y x ≠ 0 → y = x := fun a b y x h => by
    have e1 := hconj a b _ (hTe (famA a b x) a b)
    rw [hd] at e1
    have h1 := (diag_comm_iff e1.symm h).2 rfl
    have e2 := hconj a b _ ((hG a b).even_l (blkOf (famA a b x)).1 (rowA a b x))
    rw [hLd] at e2
    have h2 := (diag_comm_iff e2.symm h).2 ⟨rfl, rfl⟩
    have e3 := hconj a b _ ((hG a b).even_r (blkOf (famA a b x)).2 (colA a b x))
    rw [hRd] at e3
    have h3 := (diag_comm_iff e3.symm h).2 ⟨rfl, rfl⟩
    exact hi a b _ _ h1 h2.2 h3.2
  have hsq : ∀ a b, Γ' a b * Γ' a b = 1 := fun a b => by
    show V a b * gradingOp (pr a b) * (V a b)ᴴ * (V a b * gradingOp (pr a b) * (V a b)ᴴ) = 1
    rw [unitary_conj_mul_conj (hu a b).1, gradingOp_mul_self, Matrix.mul_one, (hu a b).2]
  have hΓd : ∀ a b, Γ' a b = diagonal fun x => Γ' a b x x := fun a b => by
    ext y x
    rw [diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hyx]
      exact not_not.1 (mt (hdiagG a b y x) hyx)
  have hpm : ∀ a b x, Γ' a b x x = 1 ∨ Γ' a b x x = -1 := fun a b x => by
    have e := congrFun (congrFun (hsq a b) x) x
    rw [hΓd, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at e
    exact mul_self_eq_one_iff.1 e
  let p : ∀ a b, X a b → ZMod 2 := fun a b x => if Γ' a b x x = 1 then 0 else 1
  have hΓp : ∀ a b, Γ' a b = gradingOp (p a b) := fun a b => by
    rw [hΓd, gradingOp]
    congr 1
    funext x
    show Γ' a b x x = sgn (if Γ' a b x x = 1 then 0 else 1)
    rcases hpm a b x with h | h
    · rw [ite_eq_left h, sgn_zero, h]
    · rw [ite_eq_right (by rw [h]; norm_num), sgn_one, h]
  -- the units fix the differences of the parities
  have hmoveL : ∀ a b i r s x' x, (V a b * L i r s a b * (V a b)ᴴ) x' x ≠ 0 →
      p a b x' = u i r + u i s + p a b x :=
    fun a b i r s x' x hne => by
      have hg := (hG a b).gradL i r s
      have e : Γ' a b * (V a b * L i r s a b * (V a b)ᴴ) =
          sgn (u i r + u i s) • (V a b * L i r s a b * (V a b)ᴴ * Γ' a b) := by
        show V a b * gradingOp (pr a b) * (V a b)ᴴ * (V a b * L i r s a b * (V a b)ᴴ) =
          sgn (u i r + u i s) • (V a b * L i r s a b * (V a b)ᴴ * (V a b * gradingOp (pr a b) * (V a b)ᴴ))
        rw [unitary_conj_mul_conj (hu a b).1, unitary_conj_mul_conj (hu a b).1, hg, Matrix.mul_smul, Matrix.smul_mul]
      rw [hΓp, gradingOp] at e
      have e2 := congrFun (congrFun e x') x
      simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at e2
      have e3 : sgn (p a b x') = sgn (u i r + u i s + p a b x) := by
        rw [sgn_add]
        exact mul_right_cancel₀ hne (e2.trans (by ring))
      exact eq_of_sgn_eq e3
  have hmoveR : ∀ a b i r s x' x, (V a b * R i r s a b * (V a b)ᴴ) x' x ≠ 0 →
      p a b x' = u i r + u i s + p a b x :=
    fun a b i r s x' x hne => by
      have hg := (hG a b).gradR i r s
      have e : Γ' a b * (V a b * R i r s a b * (V a b)ᴴ) =
          sgn (u i r + u i s) • (V a b * R i r s a b * (V a b)ᴴ * Γ' a b) := by
        show V a b * gradingOp (pr a b) * (V a b)ᴴ * (V a b * R i r s a b * (V a b)ᴴ) =
          sgn (u i r + u i s) • (V a b * R i r s a b * (V a b)ᴴ * (V a b * gradingOp (pr a b) * (V a b)ᴴ))
        rw [unitary_conj_mul_conj (hu a b).1, unitary_conj_mul_conj (hu a b).1, hg, Matrix.mul_smul, Matrix.smul_mul]
      rw [hΓp, gradingOp] at e
      have e2 := congrFun (congrFun e x') x
      simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at e2
      have e3 : sgn (p a b x') = sgn (u i r + u i s + p a b x) := by
        rw [sgn_add]
        exact mul_right_cancel₀ hne (e2.trans (by ring))
      exact eq_of_sgn_eq e3
  let q : ∀ a b, X a b → ZMod 2 := fun a b x =>
    p a b x + u (blkOf (famA a b x)).1 (rowA a b x) + u (blkOf (famA a b x)).2 (colA a b x)
  have key : ∀ e f g h : ZMod 2, e + f + g + e + h = g + f + h := by decide
  have hrow : ∀ a b x x', famA a b x' = famA a b x → colA a b x' = colA a b x → q a b x' = q a b x :=
    fun a b x x' hf hc => by
      have h := hmoveL a b (blkOf (famA a b x)).1 (rowA a b x') (rowA a b x) x' x (by
        rw [hl, Matrix.of_apply, ite_eq_left ⟨rfl, rfl, hf, rfl, hc⟩]
        exact one_ne_zero)
      show p a b x' + u (blkOf (famA a b x')).1 (rowA a b x') + u (blkOf (famA a b x')).2 (colA a b x') =
        p a b x + u (blkOf (famA a b x)).1 (rowA a b x) + u (blkOf (famA a b x)).2 (colA a b x)
      rw [h, hc, hf, key]
  have hcol : ∀ a b x x', famA a b x' = famA a b x → rowA a b x' = rowA a b x → q a b x' = q a b x :=
    fun a b x x' hf hrw => by
      have h := hmoveR a b (blkOf (famA a b x)).2 (colA a b x) (colA a b x') x' x (by
        rw [hR, Matrix.of_apply, ite_eq_left ⟨rfl, rfl, hf, hrw, rfl⟩]
        exact one_ne_zero)
      show p a b x' + u (blkOf (famA a b x')).1 (rowA a b x') + u (blkOf (famA a b x')).2 (colA a b x') =
        p a b x + u (blkOf (famA a b x)).1 (rowA a b x) + u (blkOf (famA a b x)).2 (colA a b x)
      rw [h, hrw, hf]
      have key2 : ∀ e f g h : ZMod 2, e + f + g + h + f = g + h + e := by decide
      exact key2 _ _ _ _
  have htag : ∀ a b x y, famA a b y = famA a b x → q a b y = q a b x := fun a b x y hf => by
    obtain ⟨z, hz1, hz2, hz3⟩ := hr a b x (rowA a b y)
    exact (hcol a b z y (hf.trans hz1.symm) hz2.symm).trans (hrow a b x z hz1 hz3)
  let τA : J₀ → J₀ → G' → ZMod 2 := fun a b g => if h : ∃ x, famA a b x = g then q a b h.choose else 0
  have hτ : ∀ a b x, τA a b (famA a b x) = q a b x := fun a b x => by
    have h : ∃ x', famA a b x' = famA a b x := ⟨x, rfl⟩
    show (if h : ∃ x', famA a b x' = famA a b x then q a b h.choose else 0) = q a b x
    rw [dite_eq_left h]
    exact htag a b x _ h.choose_spec
  -- the cup is even in the gauge
  have hcupE : ∀ a b x' x, (V a b * c a b * (V b a)ᵀ) x' x ≠ 0 → p a b x' = p b a x := fun a b x' x hne => by
    have h1 : Γ' a b * V a b = V a b * gradingOp (pr a b) := by
      show V a b * gradingOp (pr a b) * (V a b)ᴴ * V a b = _
      rw [Matrix.mul_assoc, (hu a b).1, Matrix.mul_one]
    have h2 : (V b a)ᵀ * Γ' b a = gradingOp (pr b a) * (V b a)ᵀ := by
      have hT : (Γ' b a)ᵀ = Γ' b a := by rw [hΓp, gradingOp, diagonal_transpose]
      have hT2 : (gradingOp (pr b a))ᵀ = gradingOp (pr b a) := by rw [gradingOp, diagonal_transpose]
      have h3 : Γ' b a * V b a = V b a * gradingOp (pr b a) := by
        show V b a * gradingOp (pr b a) * (V b a)ᴴ * V b a = _
        rw [Matrix.mul_assoc, (hu b a).1, Matrix.mul_one]
      rw [← hT, ← transpose_mul, h3, transpose_mul, hT2]
    have e : Γ' a b * (V a b * c a b * (V b a)ᵀ) * Γ' b a = V a b * c a b * (V b a)ᵀ := by
      rw [show Γ' a b * (V a b * c a b * (V b a)ᵀ) * Γ' b a =
          Γ' a b * V a b * c a b * ((V b a)ᵀ * Γ' b a) by simp only [Matrix.mul_assoc], h1, h2]
      rw [show V a b * gradingOp (pr a b) * c a b * (gradingOp (pr b a) * (V b a)ᵀ) =
          V a b * (gradingOp (pr a b) * c a b * gradingOp (pr b a)) * (V b a)ᵀ by simp only [Matrix.mul_assoc],
        hce]
    rw [hΓp, hΓp, gradingOp, gradingOp] at e
    have e2 := congrFun (congrFun e x') x
    simp only [diagonal_mul, mul_diagonal] at e2
    refine eq_of_sgn_mul_eq_one (mul_right_cancel₀ hne ?_)
    rw [one_mul]
    conv_rhs => rw [← e2]
    ring
  refine ⟨τA, fun a b => ?_, fun a b g => ?_⟩
  · show Γ' a b = _
    rw [hΓp]
    congr 1
    funext x
    rw [hτ]
    show p a b x = u (blkOf (famA a b x)).1 (rowA a b x) + u (blkOf (famA a b x)).2 (colA a b x) +
      (p a b x + u (blkOf (famA a b x)).1 (rowA a b x) + u (blkOf (famA a b x)).2 (colA a b x))
    have key3 : ∀ e f g : ZMod 2, e = f + g + (e + f + g) := by decide
    exact key3 _ _ _
  · by_cases h : ∃ x, famA a b x = g
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨x', h1, h2, h3⟩ := hp b a x
      rw [← h1, hτ, hτ]
      show p b a x' + u (blkOf (famA b a x')).1 (rowA b a x') + u (blkOf (famA b a x')).2 (colA b a x') =
        p a b x + u (blkOf (famA a b x)).1 (rowA a b x) + u (blkOf (famA a b x)).2 (colA a b x)
      rw [hcupE b a x' x (by rw [hcup, ite_eq_left ⟨h1, h2, h3⟩]; exact one_ne_zero), h1, hblk, h2, h3]
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    · have h' : ¬∃ x, famA b a x = ιg g := fun ⟨x, hx⟩ => by
        obtain ⟨x', h1, -, -⟩ := hp a b x
        exact h ⟨x', h1.trans (by rw [hx, hι g])⟩
      show (if h : ∃ x, famA b a x = ιg g then q b a h.choose else 0) =
        (if h : ∃ x, famA a b x = g then q a b h.choose else 0)
      rw [dite_eq_right h, dite_eq_right h']

end SelfDual

section Split

variable {J₀ G' : Type} [Fintype J₀] [DecidableEq J₀] [Fintype G'] [DecidableEq G']

end Split

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
