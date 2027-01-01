module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3CapSupport

/-!
# The displayed cap rows of XZZ Equation (5)

The paper prints a sparse three-by-sixteen matrix for endpoint states
`00`, `10`, `11`. The physical hub weights are nonzero on every corner
state, but the `B_s` vector vanishes when either corner pair is `00`.
The displayed zeros are therefore an exact linear functional on every
literal `B_s` chain, though not a pointwise copy of the raw cap weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

noncomputable section

/-- The three endpoint states of the displayed cap rows. -/
def xzzFig3CapPaperEndpoint : Fin 3 → Bool × Bool :=
  ![(false, false), (true, false), (true, true)]

/-- Rows, columns and each two-bit index are in physical lexical order.
The three rows are exactly the digits displayed in Equation (5). -/
def xzzFig3CapPaperCoefficient (row : Fin 3)
    (state : XZZFourBoundaryState) : ℕ :=
  (![![![0, 0, 0, 0], ![0, 1, 1, 1],
       ![0, 1, 1, 1], ![0, 1, 1, 1]],
     ![![0, 0, 0, 0], ![0, 1, 1, 1],
       ![0, 1, 2, 2], ![0, 1, 2, 2]],
     ![![0, 0, 0, 0], ![0, 2, 1, 2],
       ![0, 1, 2, 2], ![0, 2, 2, 4]]]
      : Fin 3 → Fin 4 → Fin 4 → ℕ)
    row (xzzFig3PairIndex state.1) (xzzFig3PairIndex state.2)

/-- The boundary state is not supported by the cap. -/
def XzzFig3CapUnsupported (state : XZZFourBoundaryState) : Prop :=
  (state.1 0 = false ∧ state.1 1 = false) ∨
  (state.2 0 = false ∧ state.2 1 = false)

/-- The predicate `XzzFig3CapUnsupported` is decidable. -/
instance xzzFig3CapUnsupported_decidable :
    DecidablePred XzzFig3CapUnsupported := fun state => by
  unfold XzzFig3CapUnsupported
  infer_instance

/-- The printed cap coefficient of a row at a boundary state is zero for an unsupported state and
    the cap weight of the row's endpoints otherwise. -/
theorem xzzFig3CapPaperCoefficient_eq_weight (row : Fin 3)
    (state : XZZFourBoundaryState) :
    xzzFig3CapPaperCoefficient row state =
      if XzzFig3CapUnsupported state then 0 else
        xzzFourCapWeightMatrix (xzzFig3CapPaperEndpoint row).1
          (xzzFig3CapPaperEndpoint row).2 state := by
  classical
  rcases state with ⟨left, right⟩
  have hleft : left = ![left 0, left 1] := by
    funext port
    fin_cases port <;> rfl
  have hright : right = ![right 0, right 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hleft, hright]
  fin_cases row <;>
    cases left 0 <;> cases left 1 <;>
    cases right 0 <;> cases right 1 <;>
    decide +kernel

/-- The cover count vanishes at an unsupported boundary state. -/
theorem xzzFig3Part_zero_of_unsupported (n : ℕ)
    (state : XZZFourBoundaryState)
    (hunsupported : XzzFig3CapUnsupported state) :
    xzzFourBoundaryVector
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
        (xzzFourSwapDevice xzzFig3Device) n) state = 0 := by
  rcases state with ⟨left, right⟩
  rcases hunsupported with hleft | hright
  · change left 0 = false ∧ left 1 = false at hleft
    have hpair : left = ![false, false] := by
      funext port
      fin_cases port
      · exact hleft.1
      · exact hleft.2
    rw [hpair]
    exact xzzFig3Part_leftPair00_zero n right
  · change right 0 = false ∧ right 1 = false at hright
    have hpair : right = ![false, false] := by
      funext port
      fin_cases port
      · exact hright.1
      · exact hright.2
    rw [hpair]
    exact xzzFig3Part_rightPair00_zero n left

/-- The literal capped graph's endpoint count equals the paper's
displayed row applied to the checked sixteen-state `B_s` vector. -/
theorem xzzFig3CapCoverCount_eq_paperRow (n : ℕ) (row : Fin 3) :
    xzzFourCapCoverCount
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
        (xzzFourSwapDevice xzzFig3Device) n)
      (xzzFig3CapPaperEndpoint row).1
      (xzzFig3CapPaperEndpoint row).2 =
    ∑ state : XZZFourBoundaryState,
      xzzFig3CapPaperCoefficient row state *
        xzzFourBoundaryVector
          (xzzFourIteratedGraph
            (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
            (xzzFourSwapDevice xzzFig3Device) n) state := by
  classical
  rw [xzzFourCapCoverCount_eq_matrixSum]
  apply Finset.sum_congr rfl
  intro state _
  rw [xzzFig3CapPaperCoefficient_eq_weight]
  by_cases hunsupported : XzzFig3CapUnsupported state
  · simp [hunsupported,
      xzzFig3Part_zero_of_unsupported n state hunsupported]
  · simpa [hunsupported] using
      (mul_comm
        (xzzFourBoundaryVector
          (xzzFourIteratedGraph
            (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
            (xzzFourSwapDevice xzzFig3Device) n) state)
        (xzzFourCapWeightMatrix
          (xzzFig3CapPaperEndpoint row).1
          (xzzFig3CapPaperEndpoint row).2 state))

end

end SymPlGH.Bridge
