module

public import SymPlGH.Problem.Actual.ActualCrossAdjoint
public import SymPlGH.Problem.Actual.ActualCrossTorus
public import SymPlGH.Problem.Native.NativePhaseCycleUniform
public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Core.AffineTorusPowerRelations

/-!
# The cross cone of a sorted edge

Section 40, sorted mode, with Section 18. A sorted edge
`B` is twin-phase data with one class per colour, unit phases and core `B`
(`trivialTwinData`); its original presentation is the unmarked edge.

On the closure of the actual cross cone (left shore to right shore):

* zero-preserving specializations stay in the closure, since the positive
  parallel powers of a point do (`mem_crossConeClosure_of_specialization`),
  in particular images under a homomorphism of a group carrying the entries
  (`mem_crossConeClosure_of_groupHom`);
* a positive rational point respects the saturated cross relations
  (`respects_of_positiveRational`): the actual cone has a uniform exponent
  killing every character that is torsion on actual gadgets, and a positive
  rational root of unity is one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Structure.Tools
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH
open scoped Classical

variable {F : ExactFieldPresentation} {l r : ℕ}

/-- A sorted edge as twin-phase data: one class per colour, unit phases,
core the edge itself. -/
def trivialTwinData (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    TwinPhaseCompletionData F l r l r where
  leftClass := id
  rightClass := id
  core := B
  leftPhase := 1
  rightPhase := 1
  period := 1
  period_pos := Nat.one_pos
  leftPhase_pow := fun _ => by simp
  rightPhase_pow := fun _ => by simp
  couponExponent := 0

/-- The trivial twin data has the given block. -/
theorem trivialTwinData_block (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    (trivialTwinData F B).originalPresentation.block = B := by
  funext x y
  simp [originalPresentation, trivialTwinData, phasedPresentation, phasedBlock]

/-- The native table of the trivial twin data is the block. -/
theorem trivialTwinData_native (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (i : Fin l) (j : Fin r) :
    (trivialTwinData F B).nativeTable (leftDomainEquiv l r i).val (rightDomainEquiv l r j).val =
      B i j := by
  have left : (leftDomainEquiv l r i).val = Fin.castAdd r i := by
    simp [leftDomainEquiv]
  have right : (rightDomainEquiv l r j).val = Fin.natAdd l j := by
    simp [rightDomainEquiv]
  rw [left, right]
  change symmetricBlock (trivialTwinData F B).originalPresentation.block (Fin.castAdd r i)
    (Fin.natAdd l j) = B i j
  rw [symmetricBlock_left_right]
  simp [originalPresentation, trivialTwinData, phasedPresentation, phasedBlock]

local notation "Dom" => crossDomains l r

variable {c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- Positive parallel powers of a point of the closure stay in the closure. -/
theorem pow_mem_crossConeClosure {s t : Fin 2} {A : Dom s × Dom t → Qbar}
    (hA : A ∈ polynomialClosure (D.actualBinaryCone s t)) (n : ℕ) :
    A ^ (n + 1) ∈ polynomialClosure (D.actualBinaryCone s t) := by
  induction n with
  | zero => rw [zero_add, pow_one]; exact hA
  | succ n ih => rw [pow_succ]; exact D.polynomialClosure_actualBinaryCone_parallel ih hA

/-- Section 18 on the cross cone. -/
theorem mem_crossConeClosure_of_specialization {s t : Fin 2} {A B : Dom s × Dom t → Qbar}
    (hA : A ∈ polynomialClosure (D.actualBinaryCone s t))
    (special : IsZeroPreservingSpecialization A B) :
    B ∈ polynomialClosure (D.actualBinaryCone s t) := by
  have closure := mem_polynomialClosure_of_specialization A B special
  rw [← polynomialClosure_idempotent]
  refine polynomialClosure_mono ?_ closure
  rintro _ ⟨n, rfl⟩
  exact pow_mem_crossConeClosure D hA n

/-- Entries read through an injective group homomorphism: any other
homomorphism of the group gives a point of the closure. -/
theorem mem_crossConeClosure_of_groupHom {s t : Fin 2} {Γ : Type} [CommGroup Γ]
    (v : Dom s × Dom t → Γ) (ι f : Γ →* Qbar) (injective : Function.Injective ι)
    (hA : (fun i => ι (v i)) ∈ polynomialClosure (D.actualBinaryCone s t)) :
    (fun i => f (v i)) ∈ polynomialClosure (D.actualBinaryCone s t) := by
  refine mem_crossConeClosure_of_specialization D hA ⟨fun i h => ?_, fun m n _ same => ?_⟩
  · have unit : ι (v i) * ι (v i)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    change ι (v i) = 0 at h
    rw [h, zero_mul] at unit
    exact absurd unit zero_ne_one
  · have read (g : Γ →* Qbar) (k : Dom s × Dom t → ℕ) :
        ∏ i, g (v i) ^ k i = g (∏ i, v i ^ k i) := by
      rw [map_prod]; simp only [map_pow]
    rw [read, read] at same ⊢
    rw [injective same]

/-- A positive rational point of the closure of the cross cone respects the
saturated cross relations. -/
theorem respects_of_positiveRational {shore s t : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (T : Dom s × Dom t → ℚ) (positive : ∀ i, 0 < T i)
    (member : (fun i => ((T i : ℚ) : Qbar)) ∈ polynomialClosure (D.actualBinaryCone s t)) :
    D.RespectsActualCrossRelations
      (fun i => Units.mk0 ((T i : ℚ) : Qbar) (Rat.cast_ne_zero.mpr (positive i).ne')) := by
  intro e torsion
  obtain ⟨n, npos, uniform⟩ := D.exists_uniform_actualBinaryCone_exponent (s := s) (t := t) large
  have power := torusCharacter_pow_eq_one_of_mem_polynomialClosure (D.actualBinaryCone s t) e n
    (uniform e torsion)
    (fun i => Units.mk0 ((T i : ℚ) : Qbar) (Rat.cast_ne_zero.mpr (positive i).ne')) member
  have read : ((torusCharacter e (fun i => Units.mk0 ((T i : ℚ) : Qbar)
      (Rat.cast_ne_zero.mpr (positive i).ne')) : Qbarˣ) : Qbar) =
      ((∏ i, T i ^ e i : ℚ) : Qbar) := by
    change ((∏ i, Units.mk0 ((T i : ℚ) : Qbar) _ ^ e i : Qbarˣ) : Qbar) = _
    rw [Units.coe_prod]
    push_cast
    rfl
  have ratPower : (∏ i, T i ^ e i) ^ n = 1 := by
    have h := congrArg (fun u : Qbarˣ => (u : Qbar)) power
    simp only [Units.val_pow_eq_pow_val, read, Units.val_one] at h
    exact_mod_cast h
  have pos : 0 ≤ ∏ i, T i ^ e i := (Finset.prod_pos fun i _ => zpow_pos (positive i) _).le
  have one : ∏ i, T i ^ e i = 1 := (pow_eq_one_iff_of_nonneg pos npos.ne').mp ratPower
  apply Units.ext
  rw [read, one, Rat.cast_one, Units.val_one]

end SymPlGH.Structure
