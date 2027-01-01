module

public import SymPlGH.Core.XZZConcreteTransferPower
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3BlockSize

/-!
# The literal XZZ block and its invertible spectral coordinates

The graph modules count the exact Fig. 3 chain and Fig. 2 cap.  The
core transfer module proves an invertible three-mode representation
for the printed matrices. This file identifies their state order and
connects the physical counts to that representation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open Matrix
open scoped BigOperators

/-- The four paper boundary words in lexical bit order. -/
def xzzFig3PairBits : Fin 4 → XZZPairState :=
  ![![false, false], ![false, true],
    ![true, false], ![true, true]]

/-- A numbering of the four pair states. -/
def xzzFig3PairEquiv : XZZPairState ≃ Fin 4 where
  toFun := xzzFig3PairIndex
  invFun := xzzFig3PairBits
  left_inv := by
    intro pair
    funext port
    fin_cases port <;>
      cases hfirst : pair 0 <;>
      cases hsecond : pair 1 <;>
      simp [xzzFig3PairIndex, xzzFig3PairBits,
        hfirst, hsecond]
  right_inv := by
    intro index
    fin_cases index <;>
      decide +kernel

/-- A numbering of the sixteen boundary states. -/
def xzzFig3StateEquiv : XZZFourBoundaryState ≃ Fin 16 :=
  (Equiv.prodCongr xzzFig3PairEquiv xzzFig3PairEquiv).trans
    finProdFinEquiv

/-- Numeric transfer table on the four numbered boundary states. -/
def xzzFig3TransferNat : Matrix (Fin 4) (Fin 4) ℕ :=
  fun row column =>
    xzzFig3PrintedTable
      (xzzFig3PairBits row) (xzzFig3PairBits column)

/-- The natural transfer matrix of the device of Figure 3 maps to the rational transfer matrix. -/
theorem xzzFig3TransferNat_toRat :
    xzzFig3TransferNat.map (Nat.castRingHom ℚ) =
      SymPlGH.XZZ.xzzTransfer := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    decide +kernel

/-- The printed table of Figure 3 agrees with the natural transfer matrix. -/
theorem xzzFig3PaperTable_to_transfer (row column : XZZPairState) :
    xzzFig3PrintedTable row column =
      xzzFig3TransferNat
        (xzzFig3PairIndex row) (xzzFig3PairIndex column) := by
  have hrow := xzzFig3PairEquiv.left_inv row
  have hcolumn := xzzFig3PairEquiv.left_inv column
  simp only [xzzFig3PairEquiv] at hrow hcolumn
  simp [xzzFig3TransferNat, hrow, hcolumn]

/-- The printed cap coefficients of Figure 3 agree with the rational cap rows. -/
theorem xzzFig3CapPaperCoefficient_toRat
    (row : Fin 3) (state : XZZFourBoundaryState) :
    (xzzFig3CapPaperCoefficient row state : ℚ) =
      SymPlGH.XZZ.xzzCapRows row
        (finProdFinEquiv
          (xzzFig3PairIndex state.1,
            xzzFig3PairIndex state.2)) := by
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

/-- On the supported left boundary, the physical chain vector is
exactly a column of the numbered four-state transfer power. -/
theorem xzzFig3MainPart_boundary_transfer (n : ℕ)
    (left right : XZZPairState)
    (hleft : left 0 = true ∨ left 1 = true) :
    xzzFourBoundaryVector (xzzFig3MainPart n) (left, right) =
      (xzzFig3TransferNat ^ (n + 1))
        (xzzFig3PairIndex right)
        (xzzFig3PairIndex left) := by
  induction n generalizing right with
  | zero =>
      change xzzFourCoverCount
          (xzzFourAnchoredDevice
            (xzzFourSwapDevice xzzFig3Device))
          left right = _
      rw [xzzFourAnchoredDevice_coverCount]
      simp only [hleft, ↓reduceIte,
        xzzFourSwapDevice_coverCount]
      change xzzFourTransfer xzzFig3Device right left = _
      rw [xzzFig3Device_table,
        xzzFig3PaperTable_to_transfer]
      simp
  | succ n ih =>
      change xzzFourBoundaryVector
          (xzzFourSeries (xzzFig3MainPart n)
            (xzzFourSwapDevice xzzFig3Device))
          (left, right) = _
      rw [xzzFourBoundaryVector_series_paperOrder]
      calc
        (∑ seam : XZZPairState,
            xzzFourCoverCount (xzzFig3MainPart n) left seam *
              xzzFourCoverCount xzzFig3Device right seam) =
          ∑ seam : XZZPairState,
            (xzzFig3TransferNat ^ (n + 1))
              (xzzFig3PairIndex seam)
              (xzzFig3PairIndex left) *
              xzzFig3TransferNat
                (xzzFig3PairIndex right)
                (xzzFig3PairIndex seam) := by
          apply Finset.sum_congr rfl
          intro seam _
          change xzzFourBoundaryVector
              (xzzFig3MainPart n) (left, seam) *
                xzzFourCoverCount xzzFig3Device right seam = _
          rw [ih seam]
          change _ * xzzFourTransfer xzzFig3Device right seam = _
          rw [xzzFig3Device_table,
            xzzFig3PaperTable_to_transfer]
        _ = ∑ j : Fin 4,
            (xzzFig3TransferNat ^ (n + 1)) j
              (xzzFig3PairIndex left) *
              xzzFig3TransferNat
                (xzzFig3PairIndex right) j := by
          apply Fintype.sum_equiv xzzFig3PairEquiv
          intro seam
          rfl
        _ = (xzzFig3TransferNat *
              xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex right)
            (xzzFig3PairIndex left) := by
          simp [Matrix.mul_apply, mul_comm]
        _ = (xzzFig3TransferNat ^ (n + 1 + 1))
            (xzzFig3PairIndex right)
            (xzzFig3PairIndex left) := by
          exact congrArg
            (fun matrix : Matrix (Fin 4) (Fin 4) ℕ =>
              matrix (xzzFig3PairIndex right)
                (xzzFig3PairIndex left))
            (pow_succ' xzzFig3TransferNat (n + 1)).symm

/-- The displayed paper row applied to the actual capped graph is
the same row applied to a numerical transfer power. -/
theorem xzzFig3SBlock_coverCount_eq_natTransfer (n : ℕ)
    (row : Fin 3) :
    xzzTwoTerminalCoverCount (xzzFig3SBlock n)
        (xzzFig3CapPaperEndpoint row).1
        (xzzFig3CapPaperEndpoint row).2 =
      ∑ state : XZZFourBoundaryState,
        xzzFig3CapPaperCoefficient row state *
          (xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1) := by
  rw [xzzFig3SBlock_coverCount_eq_paperRow]
  apply Finset.sum_congr rfl
  intro state _
  by_cases hleft : state.1 0 = true ∨ state.1 1 = true
  · rw [xzzFig3MainPart_boundary_transfer n
      state.1 state.2 hleft]
  · have hunsupported : XzzFig3CapUnsupported state := by
      left
      constructor <;> cases h : state.1 0 <;> cases h' : state.1 1 <;>
        simp_all
    have hzero : xzzFig3CapPaperCoefficient row state = 0 := by
      rw [xzzFig3CapPaperCoefficient_eq_weight]
      simp [hunsupported]
    simp [hzero]

/-- The exact physical block count is the rational cap functional
whose spectral coordinates are proved in the core transfer module. -/
theorem xzzFig3SBlock_coverCount_eq_cappedTransfer (n : ℕ)
    (row : Fin 3) :
    (xzzTwoTerminalCoverCount (xzzFig3SBlock n)
      (xzzFig3CapPaperEndpoint row).1
      (xzzFig3CapPaperEndpoint row).2 : ℚ) =
        SymPlGH.XZZ.xzzCappedTransfer (n + 1) row := by
  have hnat := xzzFig3SBlock_coverCount_eq_natTransfer n row
  have hmap :
      (xzzFig3TransferNat ^ (n + 1)).map (Nat.castRingHom ℚ) =
        SymPlGH.XZZ.xzzTransfer ^ (n + 1) := by
    rw [Matrix.map_pow, xzzFig3TransferNat_toRat]
  have hcast :
      (xzzTwoTerminalCoverCount (xzzFig3SBlock n)
        (xzzFig3CapPaperEndpoint row).1
        (xzzFig3CapPaperEndpoint row).2 : ℚ) =
      ∑ state : XZZFourBoundaryState,
        (xzzFig3CapPaperCoefficient row state : ℚ) *
          ((xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1) : ℚ) := by
    exact_mod_cast hnat
  rw [hcast]
  calc
    (∑ state : XZZFourBoundaryState,
        (xzzFig3CapPaperCoefficient row state : ℚ) *
          ((xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1) : ℚ)) =
      ∑ index : Fin 16,
        SymPlGH.XZZ.xzzCapRows row index *
          SymPlGH.XZZ.xzzTransferBoundary (n + 1) index := by
      apply Fintype.sum_equiv xzzFig3StateEquiv
      intro state
      rw [xzzFig3CapPaperCoefficient_toRat]
      have hentry := congrFun (congrFun hmap
        (xzzFig3PairIndex state.2))
        (xzzFig3PairIndex state.1)
      simp only [Matrix.map_apply] at hentry
      change (((xzzFig3TransferNat ^ (n + 1))
        (xzzFig3PairIndex state.2)
        (xzzFig3PairIndex state.1) : ℕ) : ℚ) = _ at hentry
      have hindex : xzzFig3StateEquiv state =
          finProdFinEquiv
            (xzzFig3PairIndex state.1,
              xzzFig3PairIndex state.2) := rfl
      rw [hindex]
      simp only [SymPlGH.XZZ.xzzTransferBoundary,
        Equiv.symm_apply_apply]
      change SymPlGH.XZZ.xzzCapRows row
          (finProdFinEquiv
            (xzzFig3PairIndex state.1,
              xzzFig3PairIndex state.2)) *
          (((xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1) : ℕ) : ℚ) =
        SymPlGH.XZZ.xzzCapRows row
          (finProdFinEquiv
            (xzzFig3PairIndex state.1,
              xzzFig3PairIndex state.2)) *
          (SymPlGH.XZZ.xzzTransfer ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1)
      exact congrArg
        (fun value : ℚ =>
          SymPlGH.XZZ.xzzCapRows row
            (finProdFinEquiv
              (xzzFig3PairIndex state.1,
                xzzFig3PairIndex state.2)) * value)
        hentry
    _ = SymPlGH.XZZ.xzzCappedTransfer (n + 1) row := by
      simp [SymPlGH.XZZ.xzzCappedTransfer,
        Matrix.mulVec, dotProduct]

/-- The sparse coefficient row for the omitted endpoint `01`, in the
same lexical order as the three displayed paper rows. -/
def xzzFig3Cap01Coefficient (state : XZZFourBoundaryState) : ℕ :=
  ((![0, 0, 0, 0, 0, 2, 1, 2,
      0, 1, 1, 1, 0, 2, 1, 2] : Fin 16 → ℕ)
    (xzzFig3StateEquiv state))

/-- The cap coefficient of a state is zero on unsupported states and the cap weight otherwise. -/
theorem xzzFig3Cap01Coefficient_eq_weight
    (state : XZZFourBoundaryState) :
    xzzFig3Cap01Coefficient state =
      if XzzFig3CapUnsupported state then 0 else
        xzzFourCapWeightMatrix false true state := by
  rcases state with ⟨left, right⟩
  have hleft : left = ![left 0, left 1] := by
    funext port
    fin_cases port <;> rfl
  have hright : right = ![right 0, right 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hleft, hright]
  cases left 0 <;> cases left 1 <;>
    cases right 0 <;> cases right 1 <;>
    decide +kernel

/-- The cap coefficients agree with the rational cap row. -/
theorem xzzFig3Cap01Coefficient_toRat
    (state : XZZFourBoundaryState) :
    (xzzFig3Cap01Coefficient state : ℚ) =
      SymPlGH.XZZ.xzzCapRow01 0
        (xzzFig3StateEquiv state) := by
  rcases state with ⟨left, right⟩
  have hleft : left = ![left 0, left 1] := by
    funext port
    fin_cases port <;> rfl
  have hright : right = ![right 0, right 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hleft, hright]
  cases left 0 <;> cases left 1 <;>
    cases right 0 <;> cases right 1 <;>
    decide +kernel

/-- The physical `01` cap count as the omitted sparse functional on
the literal four-corner chain vector. -/
theorem xzzFig3SBlock_coverCount01_eq_sparseRow (n : ℕ) :
    xzzTwoTerminalCoverCount (xzzFig3SBlock n) false true =
      ∑ state : XZZFourBoundaryState,
        xzzFig3Cap01Coefficient state *
          xzzFourBoundaryVector (xzzFig3MainPart n) state := by
  change xzzFourCapCoverCount (xzzFig3MainPart n) false true = _
  rw [xzzFourCapCoverCount_eq_matrixSum]
  apply Finset.sum_congr rfl
  intro state _
  rw [xzzFig3Cap01Coefficient_eq_weight]
  by_cases hunsupported : XzzFig3CapUnsupported state
  · have hzero :
        xzzFourBoundaryVector (xzzFig3MainPart n) state = 0 :=
        xzzFig3Part_zero_of_unsupported n state hunsupported
    simp [hunsupported, hzero]
  · simpa [hunsupported] using
      (mul_comm
        (xzzFourBoundaryVector (xzzFig3MainPart n) state)
        (xzzFourCapWeightMatrix false true state))

/-- The cover count of the `S`-block with terminal states `0, 1` is the capped sum of powers of the
    natural transfer matrix. -/
theorem xzzFig3SBlock_coverCount01_eq_natTransfer (n : ℕ) :
    xzzTwoTerminalCoverCount (xzzFig3SBlock n) false true =
      ∑ state : XZZFourBoundaryState,
        xzzFig3Cap01Coefficient state *
          (xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1) := by
  rw [xzzFig3SBlock_coverCount01_eq_sparseRow]
  apply Finset.sum_congr rfl
  intro state _
  by_cases hleft : state.1 0 = true ∨ state.1 1 = true
  · rw [xzzFig3MainPart_boundary_transfer n
      state.1 state.2 hleft]
  · have hunsupported : XzzFig3CapUnsupported state := by
      left
      constructor <;> cases h : state.1 0 <;> cases h' : state.1 1 <;>
        simp_all
    have hzero : xzzFig3Cap01Coefficient state = 0 := by
      rw [xzzFig3Cap01Coefficient_eq_weight]
      simp [hunsupported]
    simp [hzero]

/-- The cover count of the `S`-block with terminal states `0, 1` is the capped rational transfer
    power. -/
theorem xzzFig3SBlock_coverCount01_eq_cappedTransfer (n : ℕ) :
    (xzzTwoTerminalCoverCount (xzzFig3SBlock n) false true : ℚ) =
      SymPlGH.XZZ.xzzCappedTransfer01 (n + 1) := by
  have hnat := xzzFig3SBlock_coverCount01_eq_natTransfer n
  have hmap :
      (xzzFig3TransferNat ^ (n + 1)).map (Nat.castRingHom ℚ) =
        SymPlGH.XZZ.xzzTransfer ^ (n + 1) := by
    rw [Matrix.map_pow, xzzFig3TransferNat_toRat]
  have hcast :
      (xzzTwoTerminalCoverCount (xzzFig3SBlock n) false true : ℚ) =
      ∑ state : XZZFourBoundaryState,
        (xzzFig3Cap01Coefficient state : ℚ) *
          ((xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1) : ℚ) := by
    exact_mod_cast hnat
  rw [hcast]
  calc
    (∑ state : XZZFourBoundaryState,
        (xzzFig3Cap01Coefficient state : ℚ) *
          ((xzzFig3TransferNat ^ (n + 1))
            (xzzFig3PairIndex state.2)
            (xzzFig3PairIndex state.1) : ℚ)) =
      ∑ index : Fin 16,
        SymPlGH.XZZ.xzzCapRow01 0 index *
          SymPlGH.XZZ.xzzTransferBoundary (n + 1) index := by
      apply Fintype.sum_equiv xzzFig3StateEquiv
      intro state
      rw [xzzFig3Cap01Coefficient_toRat]
      have hentry := congrFun (congrFun hmap
        (xzzFig3PairIndex state.2))
        (xzzFig3PairIndex state.1)
      simp only [Matrix.map_apply] at hentry
      change (((xzzFig3TransferNat ^ (n + 1))
        (xzzFig3PairIndex state.2)
        (xzzFig3PairIndex state.1) : ℕ) : ℚ) = _ at hentry
      have hindex : xzzFig3StateEquiv state =
          finProdFinEquiv
            (xzzFig3PairIndex state.1,
              xzzFig3PairIndex state.2) := rfl
      rw [hindex]
      simp only [SymPlGH.XZZ.xzzTransferBoundary,
        Equiv.symm_apply_apply]
      exact congrArg
        (fun value : ℚ =>
          SymPlGH.XZZ.xzzCapRow01 0
            (finProdFinEquiv
              (xzzFig3PairIndex state.1,
                xzzFig3PairIndex state.2)) * value)
        hentry
    _ = SymPlGH.XZZ.xzzCappedTransfer01 (n + 1) := by
      simp [SymPlGH.XZZ.xzzCappedTransfer01,
        Matrix.mulVec, dotProduct]

/-- Reflection of the literal capped block: endpoint `01` has the
same cover count as endpoint `10` for every chain length. -/
theorem xzzFig3SBlock_coverCount01_eq_10 (n : ℕ) :
    xzzTwoTerminalCoverCount (xzzFig3SBlock n) false true =
      xzzTwoTerminalCoverCount (xzzFig3SBlock n) true false := by
  have h01 := xzzFig3SBlock_coverCount01_eq_cappedTransfer n
  have h10 := xzzFig3SBlock_coverCount_eq_cappedTransfer n 1
  have hreflection :=
    SymPlGH.XZZ.xzzCappedTransfer01_eq_10 (n + 1)
  have h :
      (xzzTwoTerminalCoverCount (xzzFig3SBlock n) false true : ℚ) =
        (xzzTwoTerminalCoverCount (xzzFig3SBlock n) true false : ℚ) := by
    calc
      _ = SymPlGH.XZZ.xzzCappedTransfer01 (n + 1) := h01
      _ = SymPlGH.XZZ.xzzCappedTransfer (n + 1) 1 := hreflection
      _ = _ := by simpa [xzzFig3CapPaperEndpoint] using h10.symm
  exact_mod_cast h

end SymPlGH.Bridge
