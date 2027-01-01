module

public import SymPlGH.Problem.Binary.BinarySymmetricBinomial
public import SymPlGH.Problem.RankTwoExceptionalShapes

/-!
# Boolean classified forms used by the rank-two GH obstruction

The symmetric weighted-equality normal form in Cai–Fu–Guo–Williams,
after Definition 2.6, is a sum of two tensor powers at positive arity.
An order-two recurrence in Definition 2.16 forces a phase-linear factor
of multiplicity `n-1` for every symmetric Boolean signature. These are
table-level implications into the exceptional-shape predicate, with no
classification or hardness theorem assumed.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Polynomial
open SymPlGH.Statement
open SymPlGH.Problem.Holographic
variable {K : Type} [Field K]

/-- The symmetric weighted-equality table: only the all-zero and all-one
assignments may carry nonzero weights. -/
def binaryWeightedEqualitySignature (a b : K) (n : ℕ) : Statement.Signature K 2 :=
  ⟨n, fun x =>
    if binaryOneCount x = 0 then a
    else if binaryOneCount x = n then b else 0⟩

/-- The paired-power table. At `sign = 1` or `sign = -1`, this is the
two parity-power forms in the symmetric matchgate normal-form list. -/
def binaryPairedPowerSignature
    (p q scale sign : K) (n : ℕ) : Statement.Signature K 2 :=
  ⟨n, fun x =>
    scale * (∏ j : Fin n, if x j = 1 then q else p) +
    sign * scale * (∏ j : Fin n, if x j = 1 then -q else p)⟩

/-- The paired-power table is a two-term tensor-power sum. -/
theorem binaryPairedPowerSignature_eq_twoPowers
    (p q scale sign : K) (n : ℕ) :
    (binaryPairedPowerSignature p q scale sign n).table =
      (binaryPowerSignature
        (fun i : Fin 2 => if i = 0 then q else -q)
        (fun _ : Fin 2 => p)
        (fun i : Fin 2 => if i = 0 then scale else sign * scale)
        n).table := by
  change (fun x : Fin n → Fin 2 =>
      scale * (∏ j : Fin n, if x j = 1 then q else p) +
        sign * scale * (∏ j : Fin n, if x j = 1 then -q else p)) =
    (binaryPowerSignature
      (fun i : Fin 2 => if i = 0 then q else -q)
      (fun _ : Fin 2 => p)
      (fun i : Fin 2 => if i = 0 then scale else sign * scale)
      n).table
  funext x
  rw [binaryPowerSignature_table_tensor]
  simp [Fin.sum_univ_two]

end SymPlGH.GHStatement
