module

public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# Ranges of projections of bimodules

See Section 43: the range of a
self-adjoint idempotent map `q : M ⟶ M` of bimodules over the reference is a bimodule
(`rangeObj`), the actions compressed by an isometry `v` with `v vᴴ = q` (`isoMat`); `v` is a map of
bimodules (`rangeι`) with `rangeι ≫ adj rangeι = 𝟙` and `adj rangeι ≫ rangeι = q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Steps

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- For an isometry `v` with range projection `P`, `P` fixes `v`. -/
theorem bim_proj_v (P : Matrix I I ℂ) (v : Matrix I J ℂ) (h1 : vᴴ * v = 1) (h2 : v * vᴴ = P) :
    P * v = v := by
  rw [← h2, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- For an isometry `v` with range projection `P`, `vᴴ` absorbs `P`. -/
theorem bim_vH_proj (P : Matrix I I ℂ) (v : Matrix I J ℂ) (h1 : vᴴ * v = 1) (h2 : v * vᴴ = P) :
    vᴴ * P = vᴴ := by
  rw [← h2, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- Compression by an isometry with range `P` is multiplicative when the first factor commutes with
    `P`. -/
theorem bim_rc_mul [DecidableEq I] (P A B : Matrix I I ℂ) (v : Matrix I J ℂ) (h1 : vᴴ * v = 1)
    (h2 : v * vᴴ = P) (hA : P * A = A * P) :
    vᴴ * (A * B) * v = vᴴ * A * v * (vᴴ * B * v) := by
  calc vᴴ * (A * B) * v = (vᴴ * P) * A * B * v := by
        rw [bim_vH_proj P v h1 h2]; simp only [Matrix.mul_assoc]
    _ = vᴴ * (A * P) * B * v := by rw [← hA]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc]

end Steps

namespace BimCat

variable {M : BimCat F} (q : M ⟶ M) (idem : q ≫ q = q) (sa : adj q = q)

include idem sa in
/-- The isometry `isoMat (mat q)` is an isometry whose range projection is `mat q`. -/
theorem range_spec : (isoMat (mat q))ᴴ * isoMat (mat q) = 1 ∧
    isoMat (mat q) * (isoMat (mat q))ᴴ = mat q :=
  isoMat_spec (congrArg BimHom.mat sa) (congrArg BimHom.mat idem)

include idem sa in
/-- The projection `q` fixes its range isometry. -/
theorem range_q_v : mat q * isoMat (mat q) = isoMat (mat q) :=
  bim_proj_v _ _ (range_spec q idem sa).1 (range_spec q idem sa).2

include idem sa in
/-- The adjoint of the range isometry absorbs `q`. -/
theorem range_vH_q : (isoMat (mat q))ᴴ * mat q = (isoMat (mat q))ᴴ :=
  bim_vH_proj _ _ (range_spec q idem sa).1 (range_spec q idem sa).2

/-- The compression of a matrix to the range. -/
abbrev rc (A : Matrix M.bim.ι M.bim.ι ℂ) : Matrix (Fin (isoRank (mat q))) (Fin (isoRank (mat q))) ℂ :=
  (isoMat (mat q))ᴴ * A * isoMat (mat q)

include idem sa in
/-- Compression to the range of `q` is multiplicative when the first factor commutes with `q`. -/
theorem rc_mul (A B : Matrix M.bim.ι M.bim.ι ℂ) (hA : mat q * A = A * mat q) :
    rc q (A * B) = rc q A * rc q B :=
  bim_rc_mul _ _ _ _ (range_spec q idem sa).1 (range_spec q idem sa).2 hA

/-- **The range of a self-adjoint idempotent map of bimodules.** -/
def rangeRef : RefBimodule K where
  ι := Fin (isoRank (mat q))
  left :=
    { toFun := fun a => rc q (M.bim.left a)
      map_one' := by simp [rc, (range_spec q idem sa).1]
      map_mul' := fun a b => by
        rw [map_mul]; exact rc_mul q idem sa _ _ (q.left_comm a)
      map_zero' := by simp [rc]
      map_add' := fun a b => by simp [rc, Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp [rc, Algebra.algebraMap_eq_smul_one, (range_spec q idem sa).1] }
  right :=
    { toFun := fun b => rc q (M.bim.right b)
      map_one' := by simp [rc, (range_spec q idem sa).1]
      map_mul' := fun a b => by
        rw [map_mul]; exact rc_mul q idem sa _ _ (q.right_comm a)
      map_zero' := by simp [rc]
      map_add' := fun a b => by simp [rc, Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp [rc, Algebra.algebraMap_eq_smul_one, (range_spec q idem sa).1] }
  left_star a := by
    change rc q (M.bim.left (star a)) = (rc q (M.bim.left a))ᴴ
    rw [M.bim.left_star]; simp [rc, conjTranspose_mul, Matrix.mul_assoc]
  right_star a := by
    change rc q (M.bim.right (op (star a))) = (rc q (M.bim.right (op a)))ᴴ
    rw [M.bim.right_star]; simp [rc, conjTranspose_mul, Matrix.mul_assoc]
  commute a b := by
    change rc q (M.bim.left a) * rc q (M.bim.right (op b)) =
      rc q (M.bim.right (op b)) * rc q (M.bim.left a)
    rw [← rc_mul q idem sa _ _ (q.left_comm a), ← rc_mul q idem sa _ _ (q.right_comm _),
      M.bim.commute]

/-- The range as an object. -/
def rangeObj : BimCat F := ⟨rangeRef q idem sa⟩

/-- **The inclusion of the range**, a map of bimodules. -/
def rangeι : rangeObj q idem sa ⟶ M :=
  ⟨isoMat (mat q), fun a => by
      change isoMat (mat q) * rc q (M.bim.left a) = M.bim.left a * isoMat (mat q)
      unfold rc
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (range_spec q idem sa).2, (q.left_comm a),
        Matrix.mul_assoc, range_q_v q idem sa],
    fun b => by
      change isoMat (mat q) * rc q (M.bim.right b) = M.bim.right b * isoMat (mat q)
      unfold rc
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (range_spec q idem sa).2, (q.right_comm b),
        Matrix.mul_assoc, range_q_v q idem sa]⟩

/-- The inclusion of the range of `q` is an isometry. -/
theorem rangeι_iso : rangeι q idem sa ≫ adj (rangeι q idem sa) = 𝟙 _ :=
  BimHom.ext (range_spec q idem sa).1

/-- The range projection of the inclusion of the range of `q` is `q`. -/
theorem rangeι_range : adj (rangeι q idem sa) ≫ rangeι q idem sa = q :=
  BimHom.ext (range_spec q idem sa).2

end BimCat

end SymPlGH.Evaluation.Odd.Chains
