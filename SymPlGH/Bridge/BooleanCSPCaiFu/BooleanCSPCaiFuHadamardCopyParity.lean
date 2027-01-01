module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcLabelPrinter
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryHadamardParityCharacterization
public import SymPlGH.Problem.HolographicLocal

/-!
# Hadamard transform of arbitrary-arity Boolean copy

The direct copy tensor sums the two constant colourings. Under the
unnormalized Boolean Hadamard matrix, it becomes twice the even-parity
`EQᶜ` tensor at every arity, including arity zero. This is the local
algebra needed when the physical fixed-copy spider compiler is moved
through a holographic basis change.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped Classical BigOperators Matrix

variable {F : Type} [Field F]

/-- The unnormalized Boolean Hadamard matrix, using the same entry
convention as the unary and binary chart checks. -/
def caiFuHadamardMatrix : Matrix (Fin 2) (Fin 2) F :=
  fun row column => booleanHadamardEntry row column

/-- The Hadamard matrix has determinant `-2`. -/
@[simp] theorem caiFuHadamardMatrix_det :
    (caiFuHadamardMatrix (F := F)).det = -(2 : F) := by
  rw [Matrix.det_fin_two]
  simp [caiFuHadamardMatrix, booleanHadamardEntry]
  ring

/-- Every exact presentation field has characteristic zero, so this
fixed Hadamard basis is valid for holographic transfer. -/
theorem caiFuHadamardMatrix_isUnit
    (P : Presentation 2) :
    IsUnit (caiFuHadamardMatrix (F := P.K)).det := by
  letI : CharZero P.K := algebraRat.charZero P.K
  rw [caiFuHadamardMatrix_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The direct copy tensor counts constant Boolean colourings. For
arity zero there are two, giving the free-variable factor. -/
def caiFuCopySignature (arity : ℕ) :
    Statement.Signature F 2 where
  arity := arity
  table bits :=
    (if bits = (fun _ => (0 : Fin 2)) then 1 else 0) +
      (if bits = (fun _ => (1 : Fin 2)) then 1 else 0)

private theorem caiFuSum_delta
    {arity : ℕ} (state : Fin 2)
    (weight : (Fin arity → Fin 2) → F) :
    (∑ bits : Fin arity → Fin 2,
      (if bits = (fun _ => state) then 1 else 0) * weight bits) =
        weight (fun _ => state) := by
  simp [Finset.sum_ite_eq']

private theorem caiFuHadamard_zeroProduct
    (arity : ℕ) (output : Fin arity → Fin 2) :
    ∏ port : Fin arity,
        (caiFuHadamardMatrix (F := F)) 0 (output port) = 1 := by
  simp [caiFuHadamardMatrix, booleanHadamardEntry]

private theorem caiFuHadamard_oneProduct
    (arity : ℕ) (output : Fin arity → Fin 2) :
    (∏ port : Fin arity,
        (caiFuHadamardMatrix (F := F)) 1 (output port)) =
      (-1 : F) ^ booleanHammingWeight output := by
  have hpoint (state : Fin 2) :
      (caiFuHadamardMatrix (F := F)) 1 state =
        (-1 : F) ^ state.val := by
    fin_cases state <;>
      simp [caiFuHadamardMatrix, booleanHadamardEntry]
  calc
    _ = ∏ port : Fin arity, (-1 : F) ^ (output port).val := by
      apply Finset.prod_congr rfl
      intro port _
      exact hpoint (output port)
    _ = (-1 : F) ^ booleanHammingWeight output := by
      simp [booleanHammingWeight, Finset.prod_pow_eq_pow_sum]

private theorem cai_fu_parity_power
    (weight : ℕ) :
    (1 : F) + (-1 : F) ^ weight =
      if weight % 2 = 0 then 2 else 0 := by
  by_cases h : weight % 2 = 0
  · have heven : Even weight := Nat.even_iff.mpr h
    simp [h, heven.neg_one_pow]
    ring
  · have hodd : Odd weight := Nat.odd_iff.mpr
      ((Nat.mod_two_eq_zero_or_one weight).resolve_left h)
    simp [h, hodd.neg_one_pow]

/-- At every arity the left Hadamard transform of copy is exactly
`2·EQᶜ`, with the physical ordered ports unchanged. -/
theorem caiFuHadamard_copy_eq_two_evenParity
    (arity : ℕ) (output : Fin arity → Fin 2) :
    (SymPlGH.Problem.Holographic.leftSignature
      (caiFuHadamardMatrix (F := F))
      (caiFuCopySignature (F := F) arity)).table output =
        2 * (caiFuEvenParitySignature (F := F) arity).table
          output := by
  let weight : (Fin arity → Fin 2) → F := fun bits =>
    ∏ port : Fin arity,
      (caiFuHadamardMatrix (F := F))
        (bits port) (output port)
  change (∑ bits : Fin arity → Fin 2,
      ((if bits = (fun _ => (0 : Fin 2)) then 1 else 0) +
        (if bits = (fun _ => (1 : Fin 2)) then 1 else 0)) *
          weight bits) =
    2 * (if booleanHammingWeight output % 2 = 0 then 1 else 0)
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  rw [caiFuSum_delta (0 : Fin 2) weight,
    caiFuSum_delta (1 : Fin 2) weight]
  rw [show weight (fun _ => (0 : Fin 2)) = 1 from
      caiFuHadamard_zeroProduct arity output,
    show weight (fun _ => (1 : Fin 2)) =
      (-1 : F) ^ booleanHammingWeight output from
      caiFuHadamard_oneProduct arity output]
  rw [cai_fu_parity_power]
  by_cases h : booleanHammingWeight output % 2 = 0 <;>
    simp [h]

end SymPlGH.Bridge
