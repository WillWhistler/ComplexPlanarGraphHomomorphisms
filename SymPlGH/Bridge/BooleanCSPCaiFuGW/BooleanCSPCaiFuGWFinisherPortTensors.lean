module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWZeroProductFinishers

/-!
# Port tensors for Kowalczyk's degree-three/four finishers

The M₂ and F₂ networks in Fig. 5.2 have two equality vertices of
arity `k`, connected by `k-2` parallel binary generator paths. M₂
also has one generator between each upper external port and its
equality vertex. The physical sums below enumerate all internal
Boolean wires. The middle column of the symmetric transfer counts
both ordered `01` and `10` input assignments.

At degree three, F₂ has the same transition matrix as the printed F₁.
At degree four, F₃ is a single four-port equality vertex. This file
checks the exact tensor/matrix identities. Ambient planar gadget codes
and paid query programs remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type} [Field K]

/-- Representatives of symmetric binary occupations 00, 01, 11. -/
def guoWilliamsPairBits : Fin 3 → Fin 2 → Fin 2 :=
  ![![0, 0], ![0, 1], ![1, 1]]

/-- Four-port tensor on symmetric binary coordinates, summing 01 and 10. -/
def guoWilliamsPortTransfer
    (tensor : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → K) :
    Matrix (Fin 3) (Fin 3) K :=
  fun i =>
    ![tensor (guoWilliamsPairBits i) (guoWilliamsPairBits 0),
      tensor (guoWilliamsPairBits i) ![0, 1] + tensor (guoWilliamsPairBits i) ![1, 0],
      tensor (guoWilliamsPairBits i) (guoWilliamsPairBits 2)]

/-- M₂ after equality contraction. -/
def guoWilliamsM2PortTensor (k : ℕ) (a b : K)
    (top bottom : Fin 2 → Fin 2) : K :=
  guoWilliamsGenerator a b (top 0) (bottom 0) *
    guoWilliamsGenerator a b (top 1) (bottom 1) *
      guoWilliamsGenerator a b (bottom 0) (bottom 1) ^ (k - 2)

/-- F₂ after equality contraction. -/
def guoWilliamsF2PortTensor (k : ℕ) (a b : K)
    (top bottom : Fin 2 → Fin 2) : K :=
  if top 0 = top 1 ∧ bottom 0 = bottom 1 then
    guoWilliamsGenerator a b (top 0) (bottom 0) ^ (k - 2)
  else 0

/-- F₃ at degree four is equality on all four external ports. -/
def guoWilliamsF3PortTensor (top bottom : Fin 2 → Fin 2) : K :=
  if top 0 = top 1 ∧ top 0 = bottom 0 ∧ top 0 = bottom 1 then 1 else 0

/-- One equality vertex with one external bit, one distinguished
internal bit, and `k-2` path bits. -/
def guoWilliamsDegreeKEqConstraint (k : ℕ) (external internal : Fin 2)
    (paths : Fin (k - 2) → Fin 2) : K :=
  (if internal = external then 1 else 0) *
    (if paths = fun _ => external then 1 else 0)

/-- Summing against a degree-`k` equality constraint with external value `external` evaluates the
    summand at internal value `external` with every path equal to `external`. -/
theorem degreeKEqConstraint_sum
    (k : ℕ) (external : Fin 2)
    (f : Fin 2 → (Fin (k - 2) → Fin 2) → K) :
    (∑ internal : Fin 2, ∑ paths : Fin (k - 2) → Fin 2,
      guoWilliamsDegreeKEqConstraint (K := K) k external internal paths *
        f internal paths) = f external (fun _ => external) := by
  simp [guoWilliamsDegreeKEqConstraint, ite_mul, Finset.sum_ite_eq']

/-- Full internal-wire sum for M₂. -/
def guoWilliamsM2PhysicalSum (k : ℕ) (a b : K)
    (top bottom : Fin 2 → Fin 2) : K :=
  ∑ leftInternal : Fin 2, ∑ leftPaths : Fin (k - 2) → Fin 2,
    guoWilliamsDegreeKEqConstraint (K := K) k (bottom 0) leftInternal leftPaths *
      (∑ right_internal : Fin 2, ∑ rightPaths : Fin (k - 2) → Fin 2,
        guoWilliamsDegreeKEqConstraint (K := K) k (bottom 1) right_internal rightPaths *
          (guoWilliamsGenerator a b (top 0) leftInternal *
            guoWilliamsGenerator a b (top 1) right_internal *
              ∏ i : Fin (k - 2),
                guoWilliamsGenerator a b (leftPaths i) (rightPaths i)))

/-- Equality contracts the M₂ network to its port tensor. -/
theorem guoWilliamsM2PhysicalSum_eq (k : ℕ) (a b : K)
    (top bottom : Fin 2 → Fin 2) :
    guoWilliamsM2PhysicalSum k a b top bottom = guoWilliamsM2PortTensor k a b top bottom := by
  unfold guoWilliamsM2PhysicalSum
  rw [degreeKEqConstraint_sum]
  rw [degreeKEqConstraint_sum]
  simp [guoWilliamsM2PortTensor]

/-- Degree-four M₂ has the printed transition matrix. -/
theorem guoWilliamsM2PortTensor_degreeFour_matrix (a b : K) :
    guoWilliamsPortTransfer (guoWilliamsM2PortTensor 4 a b) = guoWilliamsM2 4 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [guoWilliamsPortTransfer, guoWilliamsM2PortTensor, guoWilliamsPairBits,
      guoWilliamsGenerator, guoWilliamsM2] <;> ring

/-- The actual Boolean wire sum for M₂ gives the printed degree-four matrix. -/
theorem guoWilliamsM2PhysicalSum_degreeFour_matrix (a b : K) :
    guoWilliamsPortTransfer (guoWilliamsM2PhysicalSum 4 a b) =
      guoWilliamsM2 4 a b := by
  have hsum : guoWilliamsM2PhysicalSum 4 a b =
      guoWilliamsM2PortTensor 4 a b := by
    funext top bottom
    exact guoWilliamsM2PhysicalSum_eq 4 a b top bottom
  rw [hsum]
  exact guoWilliamsM2PortTensor_degreeFour_matrix a b

end SymPlGH.Bridge
