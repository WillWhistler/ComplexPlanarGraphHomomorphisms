module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsHostLaws

/-!
# Lemma 15.43(i): an object passes the host over a variable `K`

The declarations of `Section15StepsLiftsHostLaws` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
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

variable (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) {Xo : Type} [Fintype Xo] [DecidableEq Xo]

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])

/-- **The passage through the host is unitary on the host**: `s^* s = 1 ⊗ E`, `s s^* = E ⊗ 1`, for the
projection `E` of the string `V Vᵛ` returning to the place. -/
def HostUnitaryGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop :=
  sᴴ * s = (1 : Matrix Xo Xo ℂ) ⊗ₖ returning K sort pc (padded []) ∧
    s * sᴴ = returning K sort pc (padded []) ⊗ₖ (1 : Matrix Xo Xo ℂ)

/-- **The object passes the product of the host**: `s (1 ⊗ m_E) = (m_E ⊗ 1)(1 ⊗ s)(s ⊗ 1)`. -/
def HostProductGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop :=
  s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostMulGen M K sort pc) =
    (hostMulGen M K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Eh Eh ℂ) ⊗ₖ s).submatrix (Equiv.prodAssoc Eh Eh Xo) id) *
      ((s ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix (Equiv.prodAssoc Eh Xo Eh).symm (Equiv.prodAssoc Xo Eh Eh).symm)

/-- **The unit of the host passes the object unchanged**: `s (x ⊗ u_E) = u_E ⊗ x` for every `x`. -/
def HostUnitGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) : Prop :=
  ∀ x : Xo → ℂ, s *ᵥ (fun p => x p.1 * hostUnitGen M K sort pc p.2) = fun r => hostUnitGen M K sort pc r.1 * x r.2

end SymPlGH.Paper.Section15Steps
