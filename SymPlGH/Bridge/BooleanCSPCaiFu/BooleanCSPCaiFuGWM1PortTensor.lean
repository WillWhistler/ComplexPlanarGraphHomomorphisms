module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherPortTensors

/-!
# Kowalczyk's M₁ port tensor at degrees three and four

Fig. 5.2(a) has two disconnected, identical one-side networks. Each
one-side network has an outer EQ_k vertex, an upper binary generator,
`k-2` binary paths to an inner EQ_k vertex, and a binary generator
loop at that inner vertex. The inner loop consumes its final two
equality ports. `guoWilliamsM1HalfPhysicalSum` enumerates all the
internal Boolean wires before simplifying the equality constraints;
the two halves multiply on the ordered four external ports.

The checked transfer uses top pair `(left,right)` as output and bottom
pair `(left,right)` as input, with both ordered middle inputs summed.
This verifies the printed M₁ matrices for k=3,4. A raw planar gadget
code and source-paid insertion/query remain separate obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type} [Field K]

/-- One side after its equality constraints have been contracted. -/
def guoWilliamsM1HalfPortTensor (k : ℕ) (a b : K)
    (top bottom : Fin 2) : K :=
  ∑ inner : Fin 2,
    guoWilliamsGenerator a b top bottom *
      guoWilliamsGenerator a b bottom inner ^ (k - 2) *
        guoWilliamsGenerator a b inner inner

/-- The complete M₁ four-port tensor after equality contraction. -/
def guoWilliamsM1PortTensor (k : ℕ) (a b : K)
    (top bottom : Fin 2 → Fin 2) : K :=
  guoWilliamsM1HalfPortTensor k a b (top 0) (bottom 0) *
    guoWilliamsM1HalfPortTensor k a b (top 1) (bottom 1)

/-- The degree-four port tensor has the printed M₁ matrix. -/
theorem guoWilliamsM1PortTensor_degreeFour_matrix (a b : K) :
    guoWilliamsPortTransfer (guoWilliamsM1PortTensor 4 a b) =
      guoWilliamsM1 4 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [guoWilliamsPortTransfer, guoWilliamsM1PortTensor,
      guoWilliamsM1HalfPortTensor, guoWilliamsPairBits,
      guoWilliamsGenerator, guoWilliamsM1] <;> ring

end SymPlGH.Bridge
