module

public import SymPlGH.Paper.Section15StepsLiftsLaws

/-!
# Section 15.11, Lemma 15.43(i): an object passes the host

For an object `X` with its passage `s = c_{X,E} : X ⊗ E → E ⊗ X` through the host `E = (V Vᵛ)^c` at the
place, the three properties that the lift of `X` at the place (Lemma 15.43(iv)) is built from:

* `HostUnitary s`: `s` is a unitary between `X ⊗ E` and `E ⊗ X`, cut to the host;
* `HostProduct s`: `s (1 ⊗ m_E) = (m_E ⊗ 1)(1 ⊗ s)(s ⊗ 1)`, the object passes the product of the host;
* `HostUnit s`: `s (x ⊗ u_E) = u_E ⊗ x`, the unit of the host is transparent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) {Xo : Type} [Fintype Xo] [DecidableEq Xo]

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])

/-- **The passage through the host is unitary on the host**: `s^* s = 1 ⊗ E`, `s s^* = E ⊗ 1`, for the
projection `E` of the string `V Vᵛ` returning to the place. -/
def HostUnitary (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop :=
  sᴴ * s = (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded []) ∧
    s * sᴴ = returning (shoreKindCharts M) sort pc (padded []) ⊗ₖ (1 : Matrix Xo Xo ℂ)

/-- **The object passes the product of the host**: `s (1 ⊗ m_E) = (m_E ⊗ 1)(1 ⊗ s)(s ⊗ 1)`. -/
def HostProduct (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop :=
  s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostMul M sort pc) =
    (hostMul M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Eh Eh ℂ) ⊗ₖ s).submatrix (Equiv.prodAssoc Eh Eh Xo) id) *
      ((s ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix (Equiv.prodAssoc Eh Xo Eh).symm (Equiv.prodAssoc Xo Eh Eh).symm)

/-- **The unit of the host passes the object unchanged**: `s (x ⊗ u_E) = u_E ⊗ x` for every `x`. -/
def HostUnit (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop :=
  ∀ x : Xo → ℂ, s *ᵥ (fun p => x p.1 * hostUnit M sort pc p.2) = fun r => hostUnit M sort pc r.1 * x r.2

end SymPlGH.Paper.Section15Steps
