module

public import SymPlGH.Paper.Section15LoopsMulAssoc
public import SymPlGH.Paper.Section15GradeZeroSwapLetters
public import SymPlGH.Paper.Section15StepsSymmetryPassages
public import SymPlGH.Paper.Section15StepsLiftsMapRule
public import SymPlGH.Paper.Section15LoopsProjectionShore

@[expose] public section

/-!
# Section 15.12, Lemma 15.67: the passages of the two orders of the doubled wire are conjugate

`T = F_R F_L` and `F = F_L F_R` are the two orders of the letters of the doubled wire, and `U = c_{R,L} : T → F` the
passage of `F_R` through `F_L` read on them (`loopSwap`). The exchange of the two letters of Lemma 15.30 is `U*`
(`letterSwapAt_eq_loopSwap`). The exchange is natural for the passage of a string through every wire that the fine
classes pass. With the two ways of passing a string (`stringWireA` and `stringWireB`), this gives naturality on both
sides of the passage `C(X, Z)` of a string `X` through a string `Z`:

  `(1 ⊗ U) C(T, Z) = C(F, Z) (U ⊗ 1)`,  `(U ⊗ 1) C(Z, T) = C(Z, F) (1 ⊗ U)`,

and so `(U ⊗ U) C(T, T) = C(F, F) (U ⊗ U)`, the passage of the doubled wire through itself (`loopSwap_loopCross`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The exchange of the two letters of the doubled wire is `c_{R,L}*`.** -/
theorem letterSwapAt_eq_loopSwap :
    (letterSwapAt d false false [] [] : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord false)) ℂ) =
      (loopSwap d)ᴴ := by
  ext ⟨t₁, t₂, ⟨⟩⟩ ⟨z₁, z₂, ⟨⟩⟩
  have e : (finePass d true false)ᴴ = finePass d false true := finePass_adjoint_of_ne d (by decide)
  have e' := congrFun (congrFun e (t₁, t₂)) (z₁, z₂)
  rw [Matrix.conjTranspose_apply] at e'
  rw [Matrix.conjTranspose_apply, loopSwap_apply]
  refine Eq.trans ?_ e'.symm
  simp [letterSwapAt, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]

theorem loopSwap_unitary : (loopSwap d)ᴴ * loopSwap d = 1 ∧ loopSwap d * (loopSwap d)ᴴ = 1 :=
  ⟨loopSwap_iso d, loopSwap_coiso d⟩

/-- Cancelling a unitary conjugation: from `A (Vᴴ ⊗ 1) = (1 ⊗ Vᴴ) B`, `(1 ⊗ V) A = B (V ⊗ 1)`. -/
theorem kron_conj_cancel {P P' Z : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] [Fintype Z]
    [DecidableEq Z] (V : Matrix P' P ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)
    (A : Matrix (Z × P) (P × Z) ℂ) (B : Matrix (Z × P') (P' × Z) ℂ)
    (h : A * (Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ Vᴴ) * B) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ V) * A = B * (V ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have e1 : ((1 : Matrix Z Z ℂ) ⊗ₖ V) * ((1 : Matrix Z Z ℂ) ⊗ₖ Vᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h2, Matrix.one_kronecker_one]
  have e2 : (Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (V ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, Matrix.one_kronecker_one]
  calc ((1 : Matrix Z Z ℂ) ⊗ₖ V) * A = ((1 : Matrix Z Z ℂ) ⊗ₖ V) * A *
        ((Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (V ⊗ₖ (1 : Matrix Z Z ℂ))) := by rw [e2, Matrix.mul_one]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ V) * (A * (Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ))) * (V ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = B * (V ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        rw [h, ← Matrix.mul_assoc, e1, Matrix.one_mul]

/-- **Naturality of the passage through a string in the passing string**:
`(1 ⊗ U) C(T, Z) = C(F, Z) (U ⊗ 1)`. -/
theorem loopSwap_cross_left (Z : List FineLetter) :
    ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ loopSwap d) * stringCross d (loopWord true) Z =
      stringCross d (loopWord false) Z * (loopSwap d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) := by
  set W := stringWireA d Z
  have hW := stringWireA_bothSides d Z
  have n := letterSwapAt_natural false false [] W.pass (fun i => (W.pass_blocks i).hermitian)
    (hW.1 false true (by decide)) []
  have n' : stringCross d (loopWord true) Z * ((loopSwap d)ᴴ ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ (loopSwap d)ᴴ) * stringCross d (loopWord false) Z := by
    have := n
    rw [MatrixPassNatural, letterSwapAt_eq_loopSwap] at this
    exact this
  exact kron_conj_cancel (loopSwap d) (loopSwap_iso d) (loopSwap_coiso d) _ _ n'


/-- Cancelling a unitary conjugation: from `A (1 ⊗ Vᴴ) = (Vᴴ ⊗ 1) B`, `(V ⊗ 1) A = B (1 ⊗ V)`. -/
theorem kron_conj_cancel' {P P' Z : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] [Fintype Z]
    [DecidableEq Z] (V : Matrix P' P ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)
    (A : Matrix (P × Z) (Z × P) ℂ) (B : Matrix (P' × Z) (Z × P') ℂ)
    (h : A * ((1 : Matrix Z Z ℂ) ⊗ₖ Vᴴ) = (Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * B) :
    (V ⊗ₖ (1 : Matrix Z Z ℂ)) * A = B * ((1 : Matrix Z Z ℂ) ⊗ₖ V) := by
  have e1 : (V ⊗ₖ (1 : Matrix Z Z ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h2, Matrix.one_kronecker_one]
  have e2 : ((1 : Matrix Z Z ℂ) ⊗ₖ Vᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ V) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, Matrix.one_kronecker_one]
  calc (V ⊗ₖ (1 : Matrix Z Z ℂ)) * A = (V ⊗ₖ (1 : Matrix Z Z ℂ)) * A *
        (((1 : Matrix Z Z ℂ) ⊗ₖ Vᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ V)) := by rw [e2, Matrix.mul_one]
    _ = (V ⊗ₖ (1 : Matrix Z Z ℂ)) * (A * ((1 : Matrix Z Z ℂ) ⊗ₖ Vᴴ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ V) := by
        simp only [Matrix.mul_assoc]
    _ = B * ((1 : Matrix Z Z ℂ) ⊗ₖ V) := by
        rw [h, ← Matrix.mul_assoc, e1, Matrix.one_mul]

/-- **Naturality of the passage through a string in the string passed**:
`(U ⊗ 1) C(Z, T) = C(Z, F) (1 ⊗ U)`. -/
theorem loopSwap_cross_right (Z : List FineLetter) :
    (loopSwap d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) * stringCross d Z (loopWord true) =
      stringCross d Z (loopWord false) * ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ loopSwap d) := by
  set W := stringWireB d Z
  have hW := stringWireB_bothSides d Z
  have n := letterSwapAt_natural false false [] W.pass (fun i => (W.pass_blocks i).hermitian)
    (hW.1 false true (by decide)) []
  have n' : (stringCross d Z (loopWord true))ᴴ *
        ((loopSwap d)ᴴ ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ (loopSwap d)ᴴ) *
        (stringCross d Z (loopWord false))ᴴ := by
    have := n
    rw [MatrixPassNatural, letterSwapAt_eq_loopSwap, stringPass_wireB, stringPass_wireB] at this
    exact this
  have h2 := congrArg Matrix.conjTranspose (kron_conj_cancel (loopSwap d) (loopSwap_iso d) (loopSwap_coiso d) _ _ n')
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h2
  exact kron_conj_cancel' (loopSwap d) (loopSwap_iso d) (loopSwap_coiso d) _ _ h2

/-- **The passage of the doubled wire through itself, in the two orders of its letters, is conjugate by
`c_{R,L} ⊗ c_{R,L}`**: `(U ⊗ U) c_T = c_F (U ⊗ U)`. -/
theorem loopSwap_loopCross :
    (loopSwap d ⊗ₖ loopSwap d) * loopCross d true = loopCross d false * (loopSwap d ⊗ₖ loopSwap d) := by
  have eU : loopSwap d ⊗ₖ loopSwap d =
      ((1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) ⊗ₖ loopSwap d) *
        (loopSwap d ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have eU' : loopSwap d ⊗ₖ loopSwap d =
      (loopSwap d ⊗ₖ (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ)) *
        ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ loopSwap d) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hB := loopSwap_cross_right d (loopWord true)
  have hA := loopSwap_cross_left d (loopWord false)
  show (loopSwap d ⊗ₖ loopSwap d) * stringCross d (loopWord true) (loopWord true) =
    stringCross d (loopWord false) (loopWord false) * (loopSwap d ⊗ₖ loopSwap d)
  rw [eU, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← eU', ← eU]

end SymPlGH.Paper.Section15Steps
