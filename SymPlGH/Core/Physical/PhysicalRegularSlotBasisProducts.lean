module

public import SymPlGH.Core.Physical.PhysicalRegularPointReadout

/-!
# The code basis projections in a single slot

The final-slot reader is the regular projection times the
diagonal test of the final coordinate. The other slots
are obtained by physical conjugation. This identifies the
two-colour products even when the two code inputs differ.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "W" => (Fin (n + 3) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "L" => physicalRegularLastSlotCopy (n := n) R square braid self fix natural
local notation "last" => Fin.last (n + 1)
local notation "E[" a "]" => (appendCodePointMatrix (oneWireBasisPoint a) : Matrix W H ℂ)
local notation "D" => (copyLastWireMatrix : Matrix W H ℂ)
private def lastWireBasisProjection (a : H₁) : Matrix H H ℂ :=
  Matrix.diagonal (fun x : H => if (fun _ => x last) = a then (1 : ℂ) else 0)

local notation "S[" a "]" => lastWireBasisProjection (n := n) a

private theorem last_wire_basis_read (a : H₁) : Dᴴ * E[a] = S[a] := by
  have diagonal : (E[a])ᴴ * D = S[a] :=
    appendCodePointMatrix_copied_eq_diagonal (oneWireBasisPoint a) a (fun _ => rfl)
  have hermitian : ((E[a])ᴴ * D)ᴴ = (E[a])ᴴ * D :=
    appendCodePointMatrix_copied_adjoint (oneWireBasisPoint a) (oneWireBasisPoint_copyPoint a)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hermitian
  exact hermitian.trans diagonal

private theorem lastWireBasisRead_product (a b : H₁) :
    S[a] * S[b] = if a = b then S[a] else 0 := by
  unfold lastWireBasisProjection
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    apply congrArg Matrix.diagonal
    funext x
    by_cases eq : (fun _ => x last) = a <;> simp [eq]
  · rw [ite_eq_right h, ← Matrix.diagonal_zero]
    apply congrArg Matrix.diagonal
    funext x
    by_cases ha : (fun _ => x last) = a
    · simp [ha, h]
    · simp [ha]

private theorem lastSlotBasisRead_product (a b : H₁) :
    (Lᴴ * E[a]) * (Lᴴ * E[b]) = if a = b then Lᴴ * E[a] else 0 := by
  let Q : Matrix H H ℂ := P
  have adj : Qᴴ = Q := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have squareQ : Q * Q = Q := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have commute (d : H₁) : Q * S[d] = S[d] * Q := by
    have read := physicalRegularPoint_selector_commutes (n := n) R square braid self fix natural
      (oneWireBasisPoint d)
    change Q * (Dᴴ * E[d]) = (Dᴴ * E[d]) * Q at read
    rwa [last_wire_basis_read] at read
  have form : Lᴴ = Q * Dᴴ := by
    change (D * Q)ᴴ = Q * Dᴴ
    rw [Matrix.conjTranspose_mul, adj]
  simp_rw [form, Matrix.mul_assoc Q Dᴴ, last_wire_basis_read]
  calc
    _ = Q * ((S[a] * Q) * S[b]) := by simp only [Matrix.mul_assoc]
    _ = Q * (S[a] * S[b]) := by
      rw [← commute a, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, squareQ, Matrix.mul_assoc]
    _ = _ := by
      rw [lastWireBasisRead_product]
      by_cases equal : a = b <;> simp [equal]

include flip in
/-- In one fixed slot, different basis points give mutually
annihilating right readers. Each is a projection, and the
product of two equal points is that same reader. -/
theorem physicalRegularSlotPoint_basisReads_product (i : Fin q) (a b : H₁) :
    let A : H₁ → Matrix H H ℂ := fun d => m * insertRightUnit (z (oneWireBasisPoint d) i)
    A a * A b = if a = b then A a else 0 := by
  let σ := swap last i
  let N : Matrix H H ℂ := physicalExchangeRepresentation R square braid σ⁻¹
  have moves : σ last = i := swap_apply_left _ _
  have reflect : N * Nᴴ = 1 := by
    change (physicalExchangeRepresentation R square braid σ⁻¹) *
      (physicalExchangeRepresentation R square braid σ⁻¹)ᴴ = 1
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, ← map_mul,
      mul_inv_cancel, map_one]
  have read (d : H₁) : m * insertRightUnit (z (oneWireBasisPoint d) i) =
      Nᴴ * (Lᴴ * E[d]) * N := by
    rw [← physicalRegularSlotPoint_rightRead R square braid self fix natural flip]
    have transport := physicalRegularSlotPoint_read_conjugateLast R square braid self fix natural
      (oneWireBasisPoint d) σ
    rwa [moves] at transport
  dsimp only
  simp_rw [read]
  calc
    _ = Nᴴ * ((Lᴴ * E[a]) * (N * Nᴴ) * (Lᴴ * E[b])) * N := by simp only [Matrix.mul_assoc]
    _ = Nᴴ * ((Lᴴ * E[a]) * (Lᴴ * E[b])) * N := by first | rw [reflect, Matrix.mul_one] | (rw [reflect]; dsimp only; rw [Matrix.mul_one])
    _ = _ := by
      rw [lastSlotBasisRead_product R square braid self fix natural]
      by_cases same : a = b <;> simp [same]

end SymPlGH.CopyPartition
