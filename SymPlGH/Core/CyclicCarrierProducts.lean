module

public import SymPlGH.Core.CyclicCarrierPowers
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# COPY products of carrier powers

Each coefficient power stays inside its original support. Distinct
supports kill cross terms in a same-grade carrier merge, and the
two powers add on the copied diagonal. The two unitary laws also
give the adjacent split by taking adjoints.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {D X : Type} [Fintype D] [DecidableEq D]

private theorem power_support (M : Matrix D D ℂ)
    (normal : Mᴴ*M = M*Mᴴ) (idem : IsIdempotentElem (Mᴴ*M)) (n : ℕ) :
    let E := Mᴴ*M
    let A := supportedCarrierPower M n
    E*A = A ∧ A*E = A :=
  ⟨by simpa only [supportedCarrierPower_zero,zero_add] using supportedCarrierPower_add M normal idem 0 n,
   by simpa only [supportedCarrierPower_zero,add_zero] using supportedCarrierPower_add M normal idem n 0⟩

omit [DecidableEq D] in
private theorem mul_eq_zero_of_corners (M N E F : Matrix D D ℂ)
    (right : M*E = M) (left : F*N = N) (orthogonal : E*F = 0) : M*N = 0 := by
  calc
    _ = (M*E)*(F*N) := by rw [right,left]
    _ = M*((E*F)*N) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [orthogonal,Matrix.zero_mul,Matrix.mul_zero]

private theorem power_grams (M : Matrix D D ℂ)
    (normal : Mᴴ*M = M*Mᴴ) (idem : IsIdempotentElem (Mᴴ*M)) (n : ℕ) :
    let A := supportedCarrierPower M n
    let E := Mᴴ*M
    Aᴴ*A = E ∧ A*Aᴴ = E := by
  let E := Mᴴ*M
  have adj : Eᴴ = E := by simp only [E,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  induction n with
  | zero =>
    simp only [supportedCarrierPower_zero,show (Mᴴ*M)ᴴ = Mᴴ*M from adj]
    exact ⟨idem,idem⟩
  | succ n step =>
    let A := supportedCarrierPower M n
    have after : supportedCarrierPower M (n+1) = A*M := by
      rw [← supportedCarrierPower_add M normal idem,supportedCarrierPower_one M normal idem]
    have before : supportedCarrierPower M (n+1) = M*A := by
      rw [Nat.add_comm n 1,← supportedCarrierPower_add M normal idem,supportedCarrierPower_one M normal idem]
    have left : Aᴴ*A = E := step.1
    have right : A*Aᴴ = E := step.2
    have fixed := power_support M normal idem 1
    rw [supportedCarrierPower_one M normal idem] at fixed
    constructor
    · rw [after,Matrix.conjTranspose_mul,Matrix.mul_assoc Mᴴ,← Matrix.mul_assoc Aᴴ,left,
        show E*M = M from fixed.1]
    · rw [before,Matrix.conjTranspose_mul,Matrix.mul_assoc M,← Matrix.mul_assoc A,right,
        ← Matrix.mul_assoc M E,show M*E = M from fixed.2,← normal]

/-- A common seam makes all exponents read through their residues. -/
theorem supportedCarrierPower_mod (M : Matrix D D ℂ)
    (normal : Mᴴ*M = M*Mᴴ) (idem : IsIdempotentElem (Mᴴ*M))
    (N : ℕ) (seam : supportedCarrierPower M N = Mᴴ*M) (n : ℕ) :
    supportedCarrierPower M (n % N) = supportedCarrierPower M n := by
  have multiples (k : ℕ) : supportedCarrierPower M (N*k) = Mᴴ*M := by
    induction k with
    | zero => simp
    | succ k step =>
      first | rw [Nat.mul_succ,← supportedCarrierPower_add M normal idem,step,seam] | (rw [Nat.mul_succ, ← supportedCarrierPower_add M normal idem, step]; dsimp only; rw [seam])
      exact idem
  calc
    _ = supportedCarrierPower M (n % N) * (Mᴴ*M) := (power_support M normal idem _).2.symm
    _ = supportedCarrierPower M (n % N + N*(n/N)) := by
      rw [← supportedCarrierPower_add M normal idem,multiples]
    _ = _ := by rw [Nat.mod_add_div]

variable [Fintype X] [DecidableEq X]
  (T : Matrix (X × D) (D × X) ℂ)

local notation "B" => carrierCodePassageBlock T
local notation "E" => fun a b => (B a b)ᴴ * B a b

/-- Each power is unitary on the original code and carrier cut. -/
theorem carrierPowerPassage_unitary
    (normal : ∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage B)) (n : ℕ) :
    let Tn := carrierPowerPassage T n
    Tnᴴ*Tn = 1 ∧ Tn*Tnᴴ = 1 := by
  let Tn := carrierPowerPassage T n
  let N := carrierCodePassageBlock Tn
  have read (a b : X) : N a b = supportedCarrierPower (B a b) n := carrierPowerPassage_block T n a b
  have source (a b c : X) : (N a b)ᴴ * N a c = if b = c then E a b else 0 := by
    by_cases same : b = c
    · subst c
      simp only [ite_true,read]
      exact (power_grams (B a b) (normal a b) (magic.idempotent a b) n).1
    · have left (x : X) : E a x * N a x = N a x := by
        rw [read]
        exact (power_support (B a x) (normal a x) (magic.idempotent a x) n).1
      have right : (N a b)ᴴ * E a b = (N a b)ᴴ := by
        have adj := congrArg Matrix.conjTranspose (left b)
        simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using adj
      have off : E a b * E a c = 0 := (magic.rowProduct a b c).trans (ite_eq_right same)
      exact (mul_eq_zero_of_corners _ _ _ _ right (left c) off).trans (ite_eq_right same).symm
  have iso : Tnᴴ*Tn = 1 := by
    ext ⟨i,b⟩ ⟨j,c⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    change (∑ a, ((N a b)ᴴ * N a c) i j) = _
    by_cases same : b = c
    · subst c
      have total := congrFun (congrFun (magic.columnSum b) i) j
      simpa only [source,ite_true,Matrix.sum_apply,carrierSupportPassage_block,Matrix.one_apply,
        Prod.mk.injEq,and_true] using total
    · simp [source,same]
  exact ⟨iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp iso⟩

omit [Fintype X] in
private theorem copyProduct_entry (a : X) (b : X × X) :
    (coordinateCopy (C := X))ᴴ a b = if b = (a,a) then 1 else 0 := by
  by_cases same : b = (a,a) <;> simp [coordinateCopy,same]

/-- The product of two charged carrier powers reads COPY at the
sum of their exponents on the original colour cut. -/
theorem carrierPowerPassage_copyProduct
    (normal : ∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage B)) (n m : ℕ) :
    let U := successiveCarrierPassage (carrierPowerPassage T n) (carrierPowerPassage T m)
    let V := carrierPowerPassage T (n+m)
    let C := coordinateCopy (C := X)
    V * ((1 : Matrix D D ℂ) ⊗ₖ Cᴴ) = (Cᴴ ⊗ₖ (1 : Matrix D D ℂ)) * U := by
  intro U V C
  rw [matrixCarrierNaturality_iff_block]
  intro j i
  ext a ⟨b,c⟩
  have left :
      (passageBlock V j i * Cᴴ) a (b,c) =
        if b = c then supportedCarrierPower (B a b) (n+m) j i else 0 := by
    rw [Matrix.mul_apply]
    simp only [C,copyProduct_entry]
    by_cases same : b = c
    · subst c
      simp only [Prod.mk.injEq,and_self,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rfl
    · have off (x : X) : (b,c) ≠ (x,x) := fun h => same
        ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
      simp [same,off]
  have right :
      (Cᴴ * passageBlock U j i) a (b,c) =
        (supportedCarrierPower (B a c) m * supportedCarrierPower (B a b) n) j i := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (a,a)]
    · rw [show Cᴴ a (a,a) = 1 from (copyProduct_entry a (a,a)).trans (ite_eq_left rfl),one_mul]
      change U ((a,a),j) (i,(b,c)) = _
      dsimp only [U]
      rw [successiveCarrierPassage_apply,Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    · intro x _ off
      rw [show Cᴴ a x = 0 from (copyProduct_entry a x).trans (ite_eq_right off),zero_mul]
    · simp
  rw [left,right]
  by_cases same : b = c
  · subst c
    rw [ite_eq_left rfl,supportedCarrierPower_add _ (normal a b) (magic.idempotent a b),Nat.add_comm m n]
  · have off : E a c * E a b = 0 := (magic.rowProduct a c b).trans (ite_eq_right (Ne.symm same))
    have zero := mul_eq_zero_of_corners _ _ _ _
      (power_support (B a c) (normal a c) (magic.idempotent a c) m).2
      (power_support (B a b) (normal a b) (magic.idempotent a b) n).1 off
    rw [ite_eq_right same,zero,Matrix.zero_apply]

/-- The adjoint of the copied carrier merge is natural on the
same two original signed cuts. -/
theorem carrierPowerPassage_copyCoproduct
    (normal : ∀ a b, (B a b)ᴴ * B a b = B a b * (B a b)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage B)) (n m : ℕ) :
    let U := successiveCarrierPassage (carrierPowerPassage T n) (carrierPowerPassage T m)
    let V := carrierPowerPassage T (n+m)
    let C := coordinateCopy (C := X)
    U * ((1 : Matrix D D ℂ) ⊗ₖ C) = (C ⊗ₖ (1 : Matrix D D ℂ)) * V := by
  intro U V C
  have u := carrierPowerPassage_unitary T normal magic n
  have v := carrierPowerPassage_unitary T normal magic m
  have both := successiveCarrierPassage_unitary (carrierPowerPassage T n) (carrierPowerPassage T m)
    u.1 u.2 v.1 v.2
  have single := carrierPowerPassage_unitary T normal magic (n+m)
  have adj : ((1 : Matrix D D ℂ) ⊗ₖ C) * Vᴴ = Uᴴ * (C ⊗ₖ (1 : Matrix D D ℂ)) := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (carrierPowerPassage_copyProduct T normal magic n m)
  calc
    _ = U * (((1 : Matrix D D ℂ) ⊗ₖ C) * Vᴴ) * V := by
      rw [Matrix.mul_assoc U,Matrix.mul_assoc _ Vᴴ,show Vᴴ*V = 1 from single.1,Matrix.mul_one]
    _ = _ := by rw [adj,← Matrix.mul_assoc U,show U*Uᴴ = 1 from both.2,Matrix.one_mul]

end SymPlGH.CopyPartition
