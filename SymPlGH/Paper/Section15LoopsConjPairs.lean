module

public import SymPlGH.Paper.Section15LoopsEntryConj
public import SymPlGH.Paper.Section15LoopsSwapPairs
public import SymPlGH.Paper.Section15LoopsSwapProj
public import SymPlGH.Paper.Section15PairsOfLoopsLaws

/-!
# Lemma 15.66, clause 3: the object `J′` and its product are real

The object `J′` of the pairs of loops with the two letters of the doubled wire in the other order is carried from `J`
by the passage `W = U ⊗ U` of Step 1 (`loopPairSwap_pairLoopsProj`, `loopPairSwap_pairsMul`). Conjugation carries `W`
to `W̄ = W K` with the unitary `K = W^* W̄` of the string `𝖢 𝖢` of `J`. If `E_J` is real, `K` commutes with `E_J`, and
`K` carries the product of `J` to its conjugate on `J` (`E_J v̄ (E_J ⊗ E_J) = K^* E_J v ((E_J K) ⊗ (E_J K))`), then
`E_{J′}` is real (`pairLoopsProj_false_entryConj`) and the product of `J′` is real on `J′`
(`pairsMul_false_entryConj_compress`), so that for an isometry `ι` onto `J′` the product read through `ῑ` is the
conjugate of the product read through `ι` (`pairsMul₀_false_entryConj`).

Paper: Lemma 15.66; Lemma 15.67.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Transport

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem kron_mul_kron_self {C : Type} [Fintype C] [DecidableEq C] {D : Type} (P : Matrix D B ℂ) (Q : Matrix B C ℂ) :
    (P ⊗ₖ P) * (Q ⊗ₖ Q) = (P * Q) ⊗ₖ (P * Q) := (Matrix.mul_kronecker_mul P Q P Q).symm

/-- **Transport of a compressed product along a passage with a defect**: for an isometry `W : A → B`, a unitary `K`
of `A` commuting with a projection `E`, and a map `v̄` with `E v̄ (E ⊗ E) = K^* E v ((E K) ⊗ (E K))`, the products
`W K v̄ (W K ⊗ W K)^*` and `W v (W ⊗ W)^*` agree after the compression by `W E W^*`. -/
theorem compress_transport (W : Matrix B A ℂ) (K E : Matrix A A ℂ) (v vb : Matrix A (A × A) ℂ)
    (hiso : Wᴴ * W = 1) (hKK : K * Kᴴ = 1) (hKE : K * E = E * K) (hKa : Kᴴ * E = E * Kᴴ)
    (hKv : E * vb * (E ⊗ₖ E) = Kᴴ * E * v * ((E * K) ⊗ₖ (E * K))) :
    W * E * Wᴴ * (W * K * vb * ((W * K) ⊗ₖ (W * K))ᴴ) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ)) =
      W * E * Wᴴ * (W * v * (W ⊗ₖ W)ᴴ) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ)) := by
  have hW : ∀ R : Matrix A A ℂ, Wᴴ * (W * R) = R := fun R => by rw [← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have e1 : Kᴴ * Wᴴ * (W * E * Wᴴ) = E * Kᴴ * Wᴴ := by
    rw [show Kᴴ * Wᴴ * (W * E * Wᴴ) = Kᴴ * (Wᴴ * W) * E * Wᴴ by simp only [Matrix.mul_assoc], hiso, Matrix.mul_one,
      hKa]
  have e2 : Wᴴ * (W * E * Wᴴ) = E * Wᴴ := by
    rw [show Wᴴ * (W * E * Wᴴ) = (Wᴴ * W) * E * Wᴴ by simp only [Matrix.mul_assoc], hiso, Matrix.one_mul]
  have eL : W * E * Wᴴ * (W * K * vb * ((W * K) ⊗ₖ (W * K))ᴴ) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ)) =
      W * (E * v * ((E * Wᴴ) ⊗ₖ (E * Wᴴ))) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul]
    calc W * E * Wᴴ * (W * K * vb * ((Kᴴ * Wᴴ) ⊗ₖ (Kᴴ * Wᴴ))) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ))
        = W * (E * (Wᴴ * W) * K * vb * (((Kᴴ * Wᴴ) ⊗ₖ (Kᴴ * Wᴴ)) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ)))) := by
          simp only [Matrix.mul_assoc]
      _ = W * (K * (E * vb * (E ⊗ₖ E)) * ((Kᴴ * Wᴴ) ⊗ₖ (Kᴴ * Wᴴ))) := by
          rw [hiso, Matrix.mul_one, kron_mul_kron_self, e1, ← hKE,
            show E * Kᴴ * Wᴴ = E * (Kᴴ * Wᴴ) from Matrix.mul_assoc _ _ _, ← kron_mul_kron_self E (Kᴴ * Wᴴ)]
          simp only [Matrix.mul_assoc]
      _ = W * (K * Kᴴ * E * v * (((E * K) ⊗ₖ (E * K)) * ((Kᴴ * Wᴴ) ⊗ₖ (Kᴴ * Wᴴ)))) := by
          rw [hKv]; simp only [Matrix.mul_assoc]
      _ = W * (E * v * ((E * Wᴴ) ⊗ₖ (E * Wᴴ))) := by
          rw [hKK, Matrix.one_mul, kron_mul_kron_self,
            show E * K * (Kᴴ * Wᴴ) = E * (K * Kᴴ) * Wᴴ by simp only [Matrix.mul_assoc], hKK, Matrix.mul_one]
  have eR : W * E * Wᴴ * (W * v * (W ⊗ₖ W)ᴴ) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ)) =
      W * (E * v * ((E * Wᴴ) ⊗ₖ (E * Wᴴ))) := by
    rw [Matrix.conjTranspose_kronecker]
    calc W * E * Wᴴ * (W * v * (Wᴴ ⊗ₖ Wᴴ)) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ))
        = W * (E * (Wᴴ * W) * v * ((Wᴴ ⊗ₖ Wᴴ) * ((W * E * Wᴴ) ⊗ₖ (W * E * Wᴴ)))) := by
          simp only [Matrix.mul_assoc]
      _ = W * (E * v * ((E * Wᴴ) ⊗ₖ (E * Wᴴ))) := by
          rw [hiso, Matrix.mul_one, kron_mul_kron_self, e2]
  rw [eL, eR]

end Transport

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The defect of the passage `W = U ⊗ U` under conjugation**: `K = W^* W̄` on the string `𝖢 𝖢` of `J`. -/
def pairSwapDefect : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ :=
  (loopPairSwap d)ᴴ * entryConj (loopPairSwap d)

theorem entryConj_loopPairSwap_iso : (entryConj (loopPairSwap d))ᴴ * entryConj (loopPairSwap d) = 1 := by
  rw [← entryConj_conjTranspose, ← entryConj_mul, loopPairSwap_iso, entryConj_one]

theorem entryConj_loopPairSwap_coiso : entryConj (loopPairSwap d) * (entryConj (loopPairSwap d))ᴴ = 1 := by
  rw [← entryConj_conjTranspose, ← entryConj_mul, loopPairSwap_coiso, entryConj_one]

/-- `W̄ = W K`. -/
theorem entryConj_loopPairSwap_eq : entryConj (loopPairSwap d) = loopPairSwap d * pairSwapDefect d := by
  rw [pairSwapDefect, ← Matrix.mul_assoc, loopPairSwap_coiso, Matrix.one_mul]

theorem pairSwapDefect_coiso : pairSwapDefect d * (pairSwapDefect d)ᴴ = 1 := by
  rw [pairSwapDefect, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (entryConj _), entryConj_loopPairSwap_coiso, Matrix.one_mul, loopPairSwap_iso]

theorem pairSwapDefect_iso : (pairSwapDefect d)ᴴ * pairSwapDefect d = 1 := by
  rw [pairSwapDefect, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (loopPairSwap d), loopPairSwap_coiso, Matrix.one_mul, entryConj_loopPairSwap_iso]

variable {d}

/-- **`E_J` is real** when the projections of grade zero are real (Lemma 15.66, (B1)) and the projection `Λ` of the
loops is real. -/
theorem pairLoopsProj_entryConj_of (b : Bool)
    (hB1 : ∀ L, entryConj (gradeZeroProj d L) = gradeZeroProj d L)
    (hΛ : entryConj (loopProj d b) = loopProj d b) :
    entryConj (pairLoopsProj d b) = pairLoopsProj d b := by
  rw [pairLoopsProj, loopPairProj, entryConj_mul, hB1, entryConj_submatrix, entryConj_kronecker, hΛ]

/-- **`E_{J′}` is real** when `E_J` is real and the defect `K` commutes with `E_J`. -/
theorem pairLoopsProj_false_entryConj (hET : entryConj (pairLoopsProj d true) = pairLoopsProj d true)
    (hKE : pairSwapDefect d * pairLoopsProj d true = pairLoopsProj d true * pairSwapDefect d) :
    entryConj (pairLoopsProj d false) = pairLoopsProj d false := by
  rw [loopPairSwap_pairLoopsProj, entryConj_mul, entryConj_mul, entryConj_conjTranspose, hET,
    entryConj_loopPairSwap_eq, Matrix.conjTranspose_mul]
  calc loopPairSwap d * pairSwapDefect d * pairLoopsProj d true *
        ((pairSwapDefect d)ᴴ * (loopPairSwap d)ᴴ)
      = loopPairSwap d * (pairSwapDefect d * pairLoopsProj d true) * (pairSwapDefect d)ᴴ * (loopPairSwap d)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = loopPairSwap d * pairLoopsProj d true * (pairSwapDefect d * (pairSwapDefect d)ᴴ) * (loopPairSwap d)ᴴ := by
        rw [hKE]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [pairSwapDefect_coiso, Matrix.mul_one]

/-- The adjoint of the defect commutes with `E_J` as the defect does. -/
theorem pairSwapDefect_adj_comm
    (hKE : pairSwapDefect d * pairLoopsProj d true = pairLoopsProj d true * pairSwapDefect d) :
    (pairSwapDefect d)ᴴ * pairLoopsProj d true = pairLoopsProj d true * (pairSwapDefect d)ᴴ := by
  have hE := ((pairLoopsProj_spec d true).1)
  have h := congrArg Matrix.conjTranspose hKE
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE] at h
  exact h.symm

/-- **The product of `J′` is real on `J′`**: `E_{J′} v̄_F (E_{J′} ⊗ E_{J′}) = E_{J′} v_F (E_{J′} ⊗ E_{J′})`, when `K`
commutes with `E_J` and carries the product of `J` to its conjugate on `J`. -/
theorem pairsMul_false_entryConj_compress
    (hKE : pairSwapDefect d * pairLoopsProj d true = pairLoopsProj d true * pairSwapDefect d)
    (hKv : pairLoopsProj d true * entryConj (pairsMul d true) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      (pairSwapDefect d)ᴴ * pairLoopsProj d true * pairsMul d true *
        ((pairLoopsProj d true * pairSwapDefect d) ⊗ₖ (pairLoopsProj d true * pairSwapDefect d))) :
    pairLoopsProj d false * entryConj (pairsMul d false) * (pairLoopsProj d false ⊗ₖ pairLoopsProj d false) =
      pairLoopsProj d false * pairsMul d false * (pairLoopsProj d false ⊗ₖ pairLoopsProj d false) := by
  rw [loopPairSwap_pairLoopsProj, loopPairSwap_pairsMul, entryConj_mul, entryConj_mul, entryConj_conjTranspose,
    entryConj_kronecker, entryConj_loopPairSwap_eq]
  exact compress_transport (loopPairSwap d) (pairSwapDefect d) (pairLoopsProj d true) (pairsMul d true)
    (entryConj (pairsMul d true)) (loopPairSwap_iso d) (pairSwapDefect_coiso d) hKE (pairSwapDefect_adj_comm hKE) hKv

/-- **The product of `J′` read through the conjugate of an isometry onto `J′` is the conjugate of the product**:
for `ι` with `ι ι^* = E_{J′}`, `conj(ι^* v_F (ι ⊗ ι)) = ῑ^* v_F (ῑ ⊗ ῑ)`. -/
theorem pairsMul₀_false_entryConj (hET : entryConj (pairLoopsProj d true) = pairLoopsProj d true)
    (hKE : pairSwapDefect d * pairLoopsProj d true = pairLoopsProj d true * pairSwapDefect d)
    (hKv : pairLoopsProj d true * entryConj (pairsMul d true) * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) =
      (pairSwapDefect d)ᴴ * pairLoopsProj d true * pairsMul d true *
        ((pairLoopsProj d true * pairSwapDefect d) ⊗ₖ (pairLoopsProj d true * pairSwapDefect d)))
    {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (pairWord false)) Xo ℂ)
    (hι : ι * ιᴴ = pairLoopsProj d false) (hιi : ιᴴ * ι = 1) :
    entryConj (pairsMul₀ d false ι) = pairsMul₀ d false (entryConj ι) := by
  have hEr := pairLoopsProj_false_entryConj hET hKE
  have hEι : pairLoopsProj d false * ι = ι := by rw [← hι, Matrix.mul_assoc, hιi, Matrix.mul_one]
  have hEιb : pairLoopsProj d false * entryConj ι = entryConj ι := by
    rw [← hEr, ← entryConj_mul, hEι]
  have hιE : ιᴴ * pairLoopsProj d false = ιᴴ := by
    have := congrArg Matrix.conjTranspose hEι
    rwa [Matrix.conjTranspose_mul, (pairLoopsProj_spec d false).1] at this
  have hιEb : (entryConj ι)ᴴ * pairLoopsProj d false = (entryConj ι)ᴴ := by
    have := congrArg Matrix.conjTranspose hEιb
    rwa [Matrix.conjTranspose_mul, (pairLoopsProj_spec d false).1] at this
  have core := pairsMul_false_entryConj_compress hKE hKv
  set E := pairLoopsProj d false with hE
  have kk : ∀ (P : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)
      (Q : Matrix (stringWire d (pairWord false)) Xo ℂ), (P ⊗ₖ P) * (Q ⊗ₖ Q) = (P * Q) ⊗ₖ (P * Q) := fun P Q =>
    (Matrix.mul_kronecker_mul P Q P Q).symm
  have k1 : ∀ M : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false) × stringWire d (pairWord false)) ℂ,
      (entryConj ι)ᴴ * M * (entryConj ι ⊗ₖ entryConj ι) =
        (entryConj ι)ᴴ * (E * M * (E ⊗ₖ E)) * (entryConj ι ⊗ₖ entryConj ι) := by
    intro M
    simp only [Matrix.mul_assoc]
    rw [kron_mul_kron_self, hEιb, ← Matrix.mul_assoc (entryConj ι)ᴴ E, hιEb]
  unfold pairsMul₀
  rw [entryConj_mul, entryConj_mul, entryConj_conjTranspose, entryConj_kronecker, k1, core, ← k1]

end SymPlGH.Paper.Section15Steps
