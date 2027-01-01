module

public import SymPlGH.Even.Support.GateRestrict
public import SymPlGH.Problem.Checkerboard.CheckerboardMatrixCopyAlgebra
public import SymPlGH.Core.ProbeCopyBlocks

/-!
# The own code passes a carrier through the gate of its strand

See Section 14.

For a magic passage `R` of a strand through a carrier, the cable of `R` on the two rails of the matrix host passes the
diagonal (`passNatural_coordinateCopy`) and the matrix product (`passNatural_matrixHostProduct`). So the two charts
`F_l = s μ(δ ⊗ J)`, `F_r = s μ(J ⊗ δ)` of a code `J` in the matrix host carry the passages of the strand and of the
code through the carrier to the cable (`passNatural_leftChart`, `passNatural_rightChart`), and the own passage
`F_rᴴ F_l` of the strand through the code, with `F_r` an isometry and `F_r F_rᴴ F_l = F_l`, makes the gate square of
the strand and the code through the carrier, with the inverse of the own passage as the passage of the code through
the strand (`carrier_ownCodeCube`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition SymPlGH.TwoSorted Matrix
open scoped Matrix Kronecker BigOperators

variable {X I Z : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- **The cable of a magic passage passes the diagonal** (Section 14, the COPY of the strand): on the two rails of the
matrix host, the cable of `R` carries the copied diagonal `δ` as `R`. -/
theorem passNatural_coordinateCopy (R : Matrix (X × I) (I × X) ℂ) (blocks : CheckerboardBlockProjections R) :
    MatrixPassNatural R (successiveCablePassage R R) (coordinateCopy (C := I)) := by
  have product : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := I))ᴴ :=
    (matrixPassNatural_copyProduct_iff R).mpr blocks.rowProduct
  have pair := successiveCablePassage_unitary R R blocks.unitary.1 blocks.unitary.2 blocks.unitary.1 blocks.unitary.2
  simpa only [Matrix.conjTranspose_conjTranspose] using MatrixPassNatural.adjoint product pair.2 blocks.unitary.1

/-- **The cable of a magic passage passes the matrix product** (Section 14): the product `μ` of the matrix host
contracts the inner rails of two cables of `R` to one cable. -/
theorem passNatural_matrixHostProduct (R : Matrix (X × I) (I × X) ℂ) (blocks : CheckerboardBlockProjections R) :
    MatrixPassNatural (successiveCablePassage (successiveCablePassage R R) (successiveCablePassage R R))
      (successiveCablePassage R R) (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) := by
  have middle (b b' : I) : (∑ m : I, passageBlock R m b * passageBlock R m b') = if b = b' then 1 else 0 := by
    simp only [blocks.rowProduct]
    by_cases e : b = b'
    · simp only [e, ite_true]
      exact blocks.columnSum b'
    · simp [e]
  have entry (p : I × I) (w : (I × I) × (I × I)) :
      (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) p w =
        if p.1 = w.1.1 ∧ w.1.2 = w.2.1 ∧ p.2 = w.2.2 then 1 else 0 := rfl
  apply (matrixPassNatural_iff_block _ _ _).mpr
  rintro ⟨v₁, v₂⟩ ⟨⟨a, b⟩, ⟨b', c⟩⟩
  have lhs : (∑ w : I × I, (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) w ((a, b), (b', c)) •
      passageBlock (successiveCablePassage R R) (v₁, v₂) w) =
      if b = b' then passageBlock R v₁ a * passageBlock R v₂ c else 0 := by
    rw [Finset.sum_eq_single (a, c)]
    · simp only [matrixHostProductMatrix, Matrix.of_apply, true_and, and_true, passageBlock_successiveCablePassage]
      split_ifs <;> simp
    · rintro ⟨x, y⟩ _ hne
      rw [entry]
      split_ifs with h
      · exact (hne (Prod.ext h.1 h.2.2)).elim
      · exact zero_smul _ _
    · simp
  have rhs : (∑ w : (I × I) × (I × I), (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) (v₁, v₂) w •
      passageBlock (successiveCablePassage (successiveCablePassage R R) (successiveCablePassage R R)) w
        ((a, b), (b', c))) =
      ∑ m : I, (passageBlock R v₁ a * passageBlock R m b) * (passageBlock R m b' * passageBlock R v₂ c) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single v₁]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (m, v₂)]
      · rw [entry]
        simp [passageBlock_successiveCablePassage]
      · rintro ⟨y₁, y₂⟩ _ hy
        rw [entry]
        split_ifs with h
        · exact (hy (Prod.ext h.2.1.symm h.2.2.symm)).elim
        · exact zero_smul _ _
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w _ => ?_
      rw [entry]
      split_ifs with h
      · exact (hx h.1.symm).elim
      · exact zero_smul _ _
    · simp
  rw [lhs, rhs]
  have assoc : (∑ m : I, (passageBlock R v₁ a * passageBlock R m b) * (passageBlock R m b' * passageBlock R v₂ c)) =
      passageBlock R v₁ a * (∑ m : I, passageBlock R m b * passageBlock R m b') * passageBlock R v₂ c := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [assoc, middle]
  split_ifs <;> simp

/-- **The left chart of a code passes the carrier** (Section 14): `F_l = s μ(δ ⊗ J)` carries the strand followed by the
code through the carrier to the cable of the strand. -/
theorem passNatural_leftChart (R : Matrix (X × I) (I × X) ℂ) (blocks : CheckerboardBlockProjections R)
    (J : Matrix (I × I) Z ℂ) (h : Matrix (X × Z) (Z × X) ℂ) (hR : MatrixPassNatural h (successiveCablePassage R R) J)
    (s : ℂ) :
    MatrixPassNatural (successiveCablePassage R h) (successiveCablePassage R R) (checkerboardCurrentLeftChart s J) := by
  have e : checkerboardCurrentLeftChart s J =
      s • ((matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) * (coordinateCopy (C := I) ⊗ₖ J)) := by
    calc
      _ = s • checkerboardCurrentLeftChart 1 J := by simp [checkerboardCurrentLeftChart]
      _ = _ := congrArg (s • ·) (matrixHostProduct_coordinateCopy_left J).symm
  rw [e]
  exact MatrixPassNatural.smul s (MatrixPassNatural.mul (passNatural_matrixHostProduct R blocks)
    (MatrixPassNatural.kronecker (passNatural_coordinateCopy R blocks) hR))

/-- **The right chart of a code passes the carrier** (Section 14): `F_r = s μ(J ⊗ δ)` carries the code followed by the
strand through the carrier to the cable of the strand. -/
theorem passNatural_rightChart (R : Matrix (X × I) (I × X) ℂ) (blocks : CheckerboardBlockProjections R)
    (J : Matrix (I × I) Z ℂ) (h : Matrix (X × Z) (Z × X) ℂ) (hR : MatrixPassNatural h (successiveCablePassage R R) J)
    (s : ℂ) :
    MatrixPassNatural (successiveCablePassage h R) (successiveCablePassage R R) (checkerboardCurrentRightChart s J) := by
  have e : checkerboardCurrentRightChart s J =
      s • ((matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) * (J ⊗ₖ coordinateCopy (C := I))) := by
    calc
      _ = s • checkerboardCurrentRightChart 1 J := by simp [checkerboardCurrentRightChart]
      _ = _ := congrArg (s • ·) (matrixHostProduct_coordinateCopy_right J).symm
  rw [e]
  exact MatrixPassNatural.smul s (MatrixPassNatural.mul (passNatural_matrixHostProduct R blocks)
    (MatrixPassNatural.kronecker hR (passNatural_coordinateCopy R blocks)))

/-- **The own code passes a carrier through the gate of its strand** (Section 14, the case `W`, `P = Q_s`,
`A = A_s`): for a magic passage `R` of the strand through a carrier and the restriction `h` of its cable to a code `J`
in the matrix host, if the right chart of the code is an isometry and carries the own passage `F_rᴴ F_l` to the left
chart, the inverse `(F_rᴴ F_l)ᴴ` of the own passage passes the gate: the cube of `R`, `h` with
`c^a = c^b = (F_rᴴ F_l)ᴴ`. -/
theorem carrier_ownCodeCube (R : Matrix (X × I) (I × X) ℂ) (blocks : CheckerboardBlockProjections R)
    (J : Matrix (I × I) Z ℂ) (h : Matrix (X × Z) (Z × X) ℂ) (hR : MatrixPassNatural h (successiveCablePassage R R) J)
    (s : ℂ) (rightIso : (checkerboardCurrentRightChart s J)ᴴ * checkerboardCurrentRightChart s J = 1)
    (chart : checkerboardCurrentRightChart s J * checkerboardCurrentOppositePassage s J =
      checkerboardCurrentLeftChart s J)
    (ownIso : (checkerboardCurrentOppositePassage s J)ᴴ * checkerboardCurrentOppositePassage s J = 1)
    (ownCoiso : checkerboardCurrentOppositePassage s J * (checkerboardCurrentOppositePassage s J)ᴴ = 1) :
    successiveCablePassage R h * ((checkerboardCurrentOppositePassage s J)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ (checkerboardCurrentOppositePassage s J)ᴴ) * successiveCablePassage h R := by
  set O := checkerboardCurrentOppositePassage s J with hO
  set Fl := checkerboardCurrentLeftChart s J with hFl
  set Fr := checkerboardCurrentRightChart s J with hFr
  have left := passNatural_leftChart R blocks J h hR s
  have right := passNatural_rightChart R blocks J h hR s
  unfold MatrixPassNatural at left right
  rw [← hFl] at left
  rw [← hFr] at right
  have frIso : ((1 : Matrix X X ℂ) ⊗ₖ Fr)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ Fr) = 1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      rightIso, Matrix.one_kronecker_one]
  have key : ((1 : Matrix X X ℂ) ⊗ₖ Fr) * (successiveCablePassage h R * (O ⊗ₖ (1 : Matrix X X ℂ))) =
      ((1 : Matrix X X ℂ) ⊗ₖ Fr) * (((1 : Matrix X X ℂ) ⊗ₖ O) * successiveCablePassage R h) := by
    calc
      _ = (((1 : Matrix X X ℂ) ⊗ₖ Fr) * successiveCablePassage h R) * (O ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [Matrix.mul_assoc]
      _ = successiveCablePassage R R * ((Fr * O) ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [← right, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = ((1 : Matrix X X ℂ) ⊗ₖ (Fr * O)) * successiveCablePassage R h := by
        first | rw [chart, left] | (rw [chart]; dsimp only; rw [left])
      _ = _ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have cancel := congrArg (fun M => ((1 : Matrix X X ℂ) ⊗ₖ Fr)ᴴ * M) key
  simp only [← Matrix.mul_assoc, frIso, Matrix.one_mul] at cancel
  -- cancel : succ h R * (O ⊗ 1) = (1 ⊗ O) * succ R h
  calc
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Oᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ O) * successiveCablePassage R h *
          (Oᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ownIso, Matrix.one_kronecker_one, Matrix.one_mul]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Oᴴ) * (successiveCablePassage h R * (O ⊗ₖ (1 : Matrix X X ℂ))) *
          (Oᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
      rw [cancel, Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ Oᴴ)]
    _ = _ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ownCoiso,
        Matrix.one_kronecker_one, Matrix.mul_one]

end SymPlGH.Even.Support
