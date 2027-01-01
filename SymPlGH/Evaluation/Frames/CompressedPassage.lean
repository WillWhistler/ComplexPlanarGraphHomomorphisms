module

public import SymPlGH.Evaluation.Frames.Frame
public import SymPlGH.Evaluation.Odd.Opened.Cable
public import SymPlGH.Evaluation.Frames.CompressedPassUnitary

/-!
# The passage of the regular algebra through a carrier, in coordinates of the regular range

Lemma 13.19 (the passage of the reference through a carrier is the cable of the code passages, restricted to
the regular range), Section 13 (the frame on slots; the cable transports the regular pattern).

For a carrier `P` of a code family, the cable of its code passages over the slots `sort` is the
passage of the frame through `P` (`cablePass`). It is unitary (`cablePass_unitary`). On orthonormal
coordinates `ι` of a subspace of the frame whose range projection commutes with the cable (the
regular range, by Lemma 13.28), the compressed passage `compPass P sort ι = (1 ⊗ ιᴴ) c (ι ⊗ 1)` is
unitary (`compPass_unitary`), in the convention of the record datum (entry `((y', v), (u, y))`), and
the compressed unit `ιᴴ 1` passes it (`compPass_unit`). The unitarity is the instance at the cable of the frame of
`compressedPass_unitary`: any unitary passage compressed by orthonormal coordinates whose range it preserves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The cable of magic passages is unitary.** -/
theorem cablePass_unitary {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ) (magic : ∀ i, CheckerboardBlockProjections (P i)) :
    cablePass P * (cablePass P)ᴴ = 1 ∧ (cablePass P)ᴴ * cablePass P = 1 := by
  have right : cablePass P * (cablePass P)ᴴ = 1 := by
    ext ⟨y, a⟩ ⟨y', b⟩
    have h := congrFun₂ (cableBlocks_unitary P magic a b) y y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq]
    change ∑ c, ∑ z, cableBlocks P a c y z * star (cableBlocks P b c y' z) = _
    rw [h]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply, and_comm]
    · simp [hab]
  refine ⟨right, ?_⟩
  let e := Equiv.prodComm Y (∀ i, D i)
  have sq : (cablePass P).submatrix id e * ((cablePass P).submatrix id e)ᴴ = 1 := by
    rw [Matrix.conjTranspose_submatrix]
    change (cablePass P).submatrix (Equiv.refl _) e * ((cablePass P)ᴴ).submatrix e (Equiv.refl _) = 1
    rw [Matrix.submatrix_mul_equiv, right]
    exact Matrix.submatrix_one_equiv _
  have sq' := mul_eq_one_comm.mp sq
  rw [Matrix.conjTranspose_submatrix] at sq'
  change ((cablePass P)ᴴ).submatrix e (Equiv.refl _) * (cablePass P).submatrix (Equiv.refl _) e = 1 at sq'
  rw [Matrix.submatrix_mul_equiv] at sq'
  have := congrArg (fun M => M.submatrix e.symm e.symm) sq'
  simpa [Matrix.submatrix_submatrix, Matrix.submatrix_one_equiv] using this

/-- The passage of the frame on the slots `sort` through a carrier: the cable of its code
passages. -/
abbrev framePassage (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) :
    Matrix (Y × F.Tup sort) (F.Tup sort × Y) ℂ :=
  cablePass (fun i => P.pass (sort i))

/-- **The compressed passage** of the frame through a carrier, on coordinates `ι` of the frame:
`(1 ⊗ ιᴴ) c (ι ⊗ 1)`, at `((y', v), (u, y))`. -/
def compPass (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) : Matrix (Y × Fin k) (Fin k × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * F.framePassage P sort * (ι ⊗ₖ (1 : Matrix Y Y ℂ))

/-- **The compressed passage is unitary** when the coordinates are orthonormal and their range
projection commutes with the cable (Lemma 13.28 for the regular range): the instance of `compressedPass_unitary` at
the cable of the frame. -/
theorem compPass_unitary (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (iso : ιᴴ * ι = 1)
    (comm : F.framePassage P sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage P sort) :
    (F.compPass P sort ι)ᴴ * F.compPass P sort ι = 1 ∧
      F.compPass P sort ι * (F.compPass P sort ι)ᴴ = 1 :=
  compressedPass_unitary (F.framePassage P sort) ι iso
    ⟨(cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).2,
      (cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).1⟩ comm

/-- Entrywise formula for the compressed passage of a carrier: the cable blocks of the passage are
    conjugated by the coordinates `ι` of the regular range. -/
theorem compPass_apply (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (y' : Y) (v u : Fin k) (y : Y) :
    F.compPass P sort ι (y', v) (u, y) =
      ∑ c, ∑ a, star (ι a v) * cableBlocks (fun i => P.pass (sort i)) a c y' y * ι c u := by
  simp only [compPass, framePassage, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [↓reduceIte]
  rfl

/-- **The unit law of the compressed passage** (Lemma 13.19, unit): the unit `ιᴴ 1` of the
compressed frame passes every carrier, when the coordinates are orthonormal and their range
projection commutes with the cable. The cable fixes `1 ⊗ y` (its blocks have row sums `1`), and the
range projection is moved through the cable. -/
theorem compPass_unit (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (iso : ιᴴ * ι = 1)
    (comm : F.framePassage P sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage P sort) (y' : Y) (v : Fin k) (y : Y) :
    ∑ u, (ιᴴ *ᵥ F.frameUnit sort) u * F.compPass P sort ι (y', v) (u, y) =
      if y' = y then (ιᴴ *ᵥ F.frameUnit sort) v else 0 := by
  set w := ιᴴ *ᵥ F.frameUnit sort with hw
  set B := cableBlocks (fun i => P.pass (sort i)) with hB
  set Q := ι * ιᴴ with hQ
  have rows : ∀ a, ∑ c, B a c = 1 :=
    cableBlocks_rowSum _ (fun i => (P.magic (sort i)).rowSum)
  have hc : ∀ a e, ∑ c, B a c y' y * Q c e = ∑ b, Q a b * B b e y' y := by
    intro a e
    have h := congrFun₂ comm (y', a) (e, y)
    simp only [framePassage, cablePass, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have unitC : ∀ c, ∑ u, ι c u * w u = ∑ e, Q c e := by
    intro c
    simp only [hw, hQ, Matrix.mulVec, dotProduct, frameUnit, mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have QA : ∀ b, ∑ a, star (ι a v) * Q a b = star (ι b v) := by
    intro b
    have h := congrFun₂ (show ιᴴ * Q = ιᴴ by rw [hQ, ← Matrix.mul_assoc, iso, Matrix.one_mul]) v b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  simp only [compPass_apply]
  calc ∑ u, w u * ∑ c, ∑ a, star (ι a v) * B a c y' y * ι c u
      = ∑ a, star (ι a v) * ∑ c, B a c y' y * ∑ u, ι c u * w u := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun c _ => ?_).trans Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
    _ = ∑ a, star (ι a v) * ∑ b, Q a b * (∑ e, B b e) y' y := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        simp only [unitC, Finset.mul_sum, Matrix.sum_apply]
        rw [Finset.sum_comm]
        simp only [hc]
        exact Finset.sum_comm
    _ = if y' = y then w v else 0 := by
        simp only [rows, Matrix.one_apply, mul_ite, mul_one, mul_zero]
        split_ifs
        · simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [QA]
          simp only [hw, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, frameUnit, mul_one]
        · simp

end SymPlGH.Evaluation.Frames.CodeFamily
