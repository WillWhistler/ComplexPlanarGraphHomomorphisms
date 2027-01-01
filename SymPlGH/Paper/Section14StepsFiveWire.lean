module

public import SymPlGH.Paper.Section14StepsRuns

/-!
# A wire with matched vectors runs from `a` to `b` (Lemma 14.14, the matrix form)

Let `X` be a wire with a passage `L` of the left colour and a passage `R` of the right colour
(arrays `L z x`, `R ŷ y` of operators on `X`). A vector `p` of `X` is *matched* at the left colour
`x` if `L_{z x} p = [z = x] p` for all `z` (`Matched`), and likewise at a right colour.

The proof of Lemma 14.14 has two parts. The lemma on five wires (Lemma 13.9), applied to the
colour wires, the passage of `C^{∘a}` between them and the induced passages on the matrices of `X`,
gives the relation (14.host) (`FiveWireHost`): for every matrix `Z` of `X` and all colours,
`∑ ⟨x', y' | y, x⟩_a L_{z'x'} R_{ŷ'y'} Z R_{ŷ'ŷ} L_{z'z} = ∑ ⟨z, ŷ | y'', x''⟩_a R_{ŷ'y} L_{z'x} Z L_{z'x''} R_{ŷ'y''}`.
The second part inserts the matched vectors (`runsFrom_of_matched`): with `Z = ψ q_ŷ^*`, applied to
`p_z`, both sides carry the factor `λ_{zŷ} = ⟨q_ŷ, p_z⟩`, and the identity (14.calib) turns the right
side into the right side of (14.yb) from `a` to `b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.Paper.StepsRuns
open scoped BigOperators ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]

/-- **A vector matched at a colour**: `A_{z x} p = [z = x] p` for all `z`. -/
def Matched (A : ι → ι → Matrix X X ℂ) (p : X → ℂ) (x : ι) : Prop :=
  ∀ z, A z x *ᵥ p = if z = x then p else 0

/-- **The relation (14.host)**: the Yang–Baxter relation of the passage of `C^{∘a}` with the
induced passages of `L` and `R` on the matrices of the wire, in entries. -/
def FiveWireHost (C : Matrix ι ι ℂ) (a : ℤ) (L R : ι → ι → Matrix X X ℂ) : Prop :=
  ∀ (Z : Matrix X X ℂ) (z yh y x : ι),
    ∑ x', ∑ y', ∑ z', ∑ yh', coef C a x' y' y x • ((L z' x' * R yh' y') * Z * (R yh' yh * L z' z)) =
      ∑ x'', ∑ y'', ∑ z', ∑ yh', coef C a z yh y'' x'' • ((R yh' y * L z' x) * Z * (L z' x'' * R yh' y''))

/-- **The identity (14.calib)** for vectors `p_z`, `q_ŷ` and the exponents `a`, `b`. -/
def Calibrated (C : Matrix ι ι ℂ) (a b : ℤ) (L R : ι → ι → Matrix X X ℂ) (p q : ι → X → ℂ) : Prop :=
  ∀ z yh z' yh', ∑ x', ∑ y', coef C a z yh y' x' * (star (q yh) ⬝ᵥ ((L z' x' * R yh' y') *ᵥ p z)) =
    (star (q yh) ⬝ᵥ p z) * coef C b z yh yh' z'

theorem sandwich_mulVec (A B : Matrix X X ℂ) (ψ w v : X → ℂ) :
    (A * vecMulVec ψ w * B) *ᵥ v = (w ⬝ᵥ (B *ᵥ v)) • (A *ᵥ ψ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul]

theorem ext_of_mulVec {A B : Matrix X X ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

/-- Pairing with a vector matched on the right: for a Hermitian array `R`, `⟨q_ŷ, R_{ŷ' ŷ} v⟩ =
[ŷ' = ŷ] ⟨q_ŷ, v⟩`. -/
theorem pair_matched {R : ι → ι → Matrix X X ℂ} (herm : ∀ i j, (R i j)ᴴ = R i j) {q : X → ℂ} {yh : ι}
    (mq : Matched R q yh) (yh' : ι) (v : X → ℂ) :
    star q ⬝ᵥ (R yh' yh *ᵥ v) = if yh' = yh then star q ⬝ᵥ v else 0 := by
  rw [dotProduct_mulVec]
  have e : star q ᵥ* R yh' yh = star (R yh' yh *ᵥ q) := by
    rw [star_mulVec, herm]
  rw [e, mq yh']
  split_ifs <;> simp

/-- **Lemma 14.14 (Step 1), the matrix form.** Let `C` be a Hadamard matrix, `L`, `R` arrays of
operators of a wire `X` with `R` Hermitian, satisfying the five-wire relation (14.host) at the
exponent `a`. Let `p_z` be matched at `z` for `L`, `q_ŷ` matched at `ŷ` for `R`, with
`λ_{zŷ} = ⟨q_ŷ, p_z⟩ ≠ 0`, and let (14.calib) hold. Then the wire runs from `a` to `b`. -/
theorem runsFrom_of_matched {C : Matrix ι ι ℂ} {a b : ℤ} {L R : ι → ι → Matrix X X ℂ}
    (host : FiveWireHost C a L R) (herm : ∀ i j, (R i j)ᴴ = R i j) {p q : ι → X → ℂ}
    (mp : ∀ z, Matched L (p z) z) (mq : ∀ yh, Matched R (q yh) yh)
    (live : ∀ z yh, star (q yh) ⬝ᵥ p z ≠ 0) (calib : Calibrated C a b L R p q) :
    RunsFrom C L R a b := by
  intro z yh y x
  apply ext_of_mulVec
  intro ψ
  have h := congrArg (· *ᵥ p z) (host (vecMulVec ψ (star (q yh))) z yh y x)
  simp only [sum_mulVec, smul_mulVec, sandwich_mulVec] at h
  set lam := star (q yh) ⬝ᵥ p z with hlam
  -- the left side
  have left : ∀ x' y', ∑ z', ∑ yh', coef C a x' y' y x • ((star (q yh) ⬝ᵥ
      ((R yh' yh * L z' z) *ᵥ p z)) • ((L z' x' * R yh' y') *ᵥ ψ)) =
      lam • (coef C a x' y' y x • ((L z x' * R yh y') *ᵥ ψ)) := by
    intro x' y'
    have s : ∀ z' yh', star (q yh) ⬝ᵥ ((R yh' yh * L z' z) *ᵥ p z) =
        if z' = z then (if yh' = yh then lam else 0) else 0 := by
      intro z' yh'
      rw [← Matrix.mulVec_mulVec, mp z z']
      by_cases hz : z' = z
      · simp only [hz, ite_true]
        rw [pair_matched herm (mq yh) yh' (p z)]
      · simp [hz]
    simp_rw [s]
    rw [Finset.sum_eq_single z (fun z' _ hz => by simp [hz]) (by simp)]
    rw [Finset.sum_eq_single yh (fun yh' _ hy => by simp [hy]) (by simp)]
    simp only [ite_true]
    rw [smul_comm]
  -- the right side
  have right : ∑ x'', ∑ y'', ∑ z', ∑ yh', coef C a z yh y'' x'' • ((star (q yh) ⬝ᵥ
      ((L z' x'' * R yh' y'') *ᵥ p z)) • ((R yh' y * L z' x) *ᵥ ψ)) =
      lam • ∑ z', ∑ yh', coef C b z yh yh' z' • ((R yh' y * L z' x) *ᵥ ψ) := by
    have swap : ∀ (F : ι → ι → ι → ι → X → ℂ), ∑ x'', ∑ y'', ∑ z', ∑ yh', F x'' y'' z' yh' =
        ∑ z', ∑ yh', ∑ x'', ∑ y'', F x'' y'' z' yh' := fun F => (sum4_swap _).symm.trans rfl
    rw [swap]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun yh' _ => ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    rw [calib z yh z' yh']
  rw [Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => left x' y', right] at h
  simp_rw [← Finset.smul_sum] at h
  have h' := smul_right_injective (X → ℂ) (live z yh) h
  simpa only [sum_mulVec, smul_mulVec] using h'

end SymPlGH.Paper.StepsFiveWire
