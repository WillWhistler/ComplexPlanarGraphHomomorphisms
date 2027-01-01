module

public import SymPlGH.Bridge.DiagonalIdentificationPrefixInvariant
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize

/-!
# Source-paid bit cap for identification transcripts

The current label row and every route table have at most the original
source width entries, and all their numeric IDs are smaller than that
width. The resulting nested list encoding has a fixed cubic bound.
The cap below is evaluated from the physical source word length, so
the full capped fold needs no externally supplied numeric budget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev DiagonalIdentificationSourceCap.N := natBitEncoding
open DiagonalIdentificationSourceCap
abbrev DiagonalIdentificationSourceCap.L := listBitEncoding N
abbrev DiagonalIdentificationSourceCap.LL := listBitEncoding L
abbrev DiagonalIdentificationSourceCap.State := prodBitEncoding (prodBitEncoding N L) LL

private theorem natSize_le_succ (value : ℕ) :
    N.size value ≤ value + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    value < 2 ^ value := Nat.lt_two_pow_self
    _ < 2 ^ (value + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)

/-- A deliberately explicit bound on the complete encoded state. -/
def numericIdentificationStateCap (source : ℕ) : ℕ :=
  let rowBound := 2 * (source * (source + 2) + 1)
  let historyBound := 2 * (source * (rowBound + 1) + 1)
  2 * (2 * (source + 1) + 1 + rowBound) + 1 + historyBound

/-- The identification state cap is monotone. -/
theorem numericIdentificationStateCap_mono
    {first second : ℕ} (h : first ≤ second) :
    numericIdentificationStateCap first ≤
      numericIdentificationStateCap second := by
  simp only [numericIdentificationStateCap]
  gcongr

/-- The current finite target table and a bounded route history fit
the explicit cap. -/
theorem numericIdentification_stateSize_le_cap
    (source target width : ℕ)
    (hleTarget : target ≤ source)
    (current : Fin width → Fin target)
    (history : List (List ℕ))
    (hwidth : width ≤ source)
    (hhistory : history.length ≤ source)
    (hbound : NumericRouteHistoryBound source history) :
    State.size
      ((target, List.ofFn (fun port : Fin width =>
        (current port).val)), history) ≤
      numericIdentificationStateCap source := by
  let rowBound := 2 * (source * (source + 2) + 1)
  let historyBound := 2 * (source * (rowBound + 1) + 1)
  have htargetSize : N.size target ≤ source + 1 := by
    have h := natSize_le_succ target
    omega
  have hrowValue : ∀ value ∈
      List.ofFn (fun port : Fin width => (current port).val),
      N.size value ≤ source + 1 := by
    intro value hmem
    obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hmem
    have hvalue := (current port).isLt
    have hsize := natSize_le_succ (current port).val
    omega
  have hrowSize : L.size
      (List.ofFn (fun port : Fin width =>
        (current port).val)) ≤ rowBound := by
    have h := listBitEncoding_size_le N
      (List.ofFn (fun port : Fin width =>
        (current port).val)) (source + 1) hrowValue
    simp only [List.length_ofFn] at h
    dsimp only [rowBound]
    nlinarith
  have hrouteSize : ∀ route ∈ history,
      L.size route ≤ rowBound := by
    intro route hroute
    obtain ⟨hlength, hvalues⟩ := hbound route hroute
    have hbits : ∀ value ∈ route,
        N.size value ≤ source + 1 := by
      intro value hvalue
      have hlt := hvalues value hvalue
      have hsize := natSize_le_succ value
      omega
    have h := listBitEncoding_size_le N route
      (source + 1) hbits
    dsimp only [rowBound]
    nlinarith
  have hhistorySize : LL.size history ≤ historyBound := by
    have h := listBitEncoding_size_le L history
      rowBound hrouteSize
    dsimp only [historyBound]
    nlinarith
  simp only [State, prodBitEncoding_size]
  change 2 * (2 * N.size target + 1 +
      L.size (List.ofFn (fun port : Fin width =>
        (current port).val))) + 1 + LL.size history ≤
    2 * (2 * (source + 1) + 1 + rowBound) + 1 +
      historyBound
  omega

/-- Every valid physical prefix fits a cap depending only on the
original source width. -/
theorem numericIdentification_sourcePrefixCap
    {source target : ℕ}
    (index : Fin source → Fin target)
    (hsurj : Function.Surjective index)
    (consumed remaining : List Unit)
    (hsplit : List.replicate (source - target) () =
      consumed ++ remaining) :
    State.size
      (stateAfter numericIdentificationFoldStepProgram.run
        ((target,
          List.ofFn (fun port : Fin source =>
            (index port).val)), []) consumed) ≤
      numericIdentificationStateCap source := by
  have hk : consumed.length ≤ source - target := by
    have hlen := congrArg List.length hsplit
    simp at hlen
    omega
  have hunit : consumed = List.replicate consumed.length () :=
    List.eq_replicate_length.mpr (by intro value _; cases value; rfl)
  obtain ⟨width, current, history, hcurrent,
    hwidth, hhistory, hbound, hstate⟩ :=
    numericIdentification_prefixInvariant index hsurj
      consumed.length hk
  have hleTarget : target ≤ source := by
    simpa using Fintype.card_le_of_surjective index hsurj
  have hwidthLe : width ≤ source := by omega
  have hhistoryLe : history.length ≤ source := by omega
  rw [hunit, hstate]
  exact numericIdentification_stateSize_le_cap source target
    width hleTarget current history hwidthLe hhistoryLe hbound

/-- The fixed natural polynomial whose value is exactly the
complete-state cap. -/
noncomputable def numericIdentificationCapPolynomial :
    Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let rowBound := 2 * (x * (x + 2) + 1)
  let historyBound := 2 * (x * (rowBound + 1) + 1)
  2 * (2 * (x + 1) + 1 + rowBound) + 1 + historyBound

/-- The cap polynomial evaluates to the identification state cap. -/
theorem numericIdentificationCapPolynomial_eval (n : ℕ) :
    numericIdentificationCapPolynomial.eval n =
      numericIdentificationStateCap n := by
  simp [numericIdentificationCapPolynomial,
    numericIdentificationStateCap]

/-- Standard-TM2 writer for a unary state cap. Its input is the
complete framed numeric occurrence row, whose bit length pays for
the output polynomial. -/
noncomputable def numericIdentificationSourceCapProgram :
    Program (List ℕ) ℕ L unaryNatBitEncoding :=
  (fixedNaturalPolynomialEval
    numericIdentificationCapPolynomial).comp
      (physicalEncodingSizeUnary L)

/-- The source cap program computes the state cap of the row size. -/
@[simp] theorem numericIdentificationSourceCapProgram_run
    (row : List ℕ) :
    numericIdentificationSourceCapProgram.run row =
      numericIdentificationStateCap (L.size row) := by
  simp [numericIdentificationSourceCapProgram,
    numericIdentificationCapPolynomial_eval]

/-- The encoded source row itself pays for the cap on every valid
identification prefix. -/
theorem numericIdentification_sourcePaidPrefixCap
    {source target : ℕ}
    (index : Fin source → Fin target)
    (hsurj : Function.Surjective index)
    (consumed remaining : List Unit)
    (hsplit : List.replicate (source - target) () =
      consumed ++ remaining) :
    State.size
      (stateAfter numericIdentificationFoldStepProgram.run
        ((target,
          List.ofFn (fun port : Fin source =>
            (index port).val)), []) consumed) ≤
      numericIdentificationSourceCapProgram.run
        (List.ofFn (fun port : Fin source =>
          (index port).val)) := by
  rw [numericIdentificationSourceCapProgram_run]
  have hsource : source ≤
      L.size (List.ofFn (fun port : Fin source =>
        (index port).val)) := by
    have h := length_le_listBitEncodingSize N
      (List.ofFn (fun port : Fin source =>
        (index port).val))
    simpa only [List.length_ofFn] using h
  exact (numericIdentification_sourcePrefixCap index hsurj
    consumed remaining hsplit).trans
      (numericIdentificationStateCap_mono hsource)

end SymPlGH.Bridge
