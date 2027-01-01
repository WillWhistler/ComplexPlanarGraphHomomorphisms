module

public import SymPlGH.Core.FiveRailOuterUnits
public import SymPlGH.Core.ProbeHalfBraidMatrices

/-!
# Read the five-rail commutation on three strands

The controlled blocks keep their exterior labels. Closing the
outer pair after applying the crossing uses the counit of the
first crossing and the unit of its adjoint. The two remaining
host blocks give precisely the successive passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {P Q X : Type*} [Fintype P] [Fintype Q] [Fintype X]
  [DecidableEq P] [DecidableEq Q] [DecidableEq X]

/-- The controlled sandwich reads a product of host blocks,
between the two fixed exterior crossing coefficients. -/
theorem fiveRailControl_switch_control_apply (C : Matrix (Q×P) (P×Q) ℂ)
    (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ)
    (a : FiveRail Q P X) (b : FiveRail P Q X) :
    (fiveRailControl (P := Q) R * fiveRailSwitch (X := X) C * fiveRailControl (P := P) S) a b =
      C a.1 b.1 * Cᴴ a.2.2 b.2.2 *
        (passageBlock R a.2.2.1 a.1.2 * passageBlock S b.2.2.1 b.1.2) a.2.1 b.2.1 := by
  rw [Matrix.mul_assoc,fiveRailControl_mul_apply]
  simp only [mul_fiveRailControl_apply,fiveRailSwitch_apply,Matrix.conjTranspose_apply]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single y]
  · simp only [ite_true,one_mul]
    ring
  · intro z _ off
    simp [Ne.symm off]
  · simp

/-- Closing the two controlled passages with the unit maps
removes the exterior rails and returns the ordered host passage. -/
theorem fiveRailControl_unrail (C : Matrix (Q×P) (P×Q) ℂ)
    (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ)
    (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap) :
    fiveRailUnitOutput * (fiveRailControl (P := Q) R * fiveRailSwitch (X := X) C * fiveRailControl (P := P) S) *
        fiveRailUnitInput = successiveCablePassage R S := by
  ext ⟨x,e,d⟩ ⟨⟨a,b⟩,y⟩
  rw [mul_fiveRailUnitInput_apply]
  simp only [fiveRailUnitOutput_mul_apply,fiveRailControl_switch_control_apply]
  simp only [Fintype.sum_prod_type]
  let f (v : P) (i : Q) := (passageBlock R e v * passageBlock S i b) x y
  change (∑ i : Q, ∑ j : P, ∑ u : Q, ∑ v : P, C (u,v) (a,b) * Cᴴ (e,d) (i,j) * f v i) = f a d
  calc
    _ = ∑ i : Q, ∑ v : P, ∑ j : P, ∑ u : Q, C (u,v) (a,b) * Cᴴ (e,d) (i,j) * f v i := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j : P, ∑ v : P, ∑ u : Q, C (u,v) (a,b) * Cᴴ (e,d) (i,j) * f v i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ i : Q, ∑ v : P, (∑ u : Q, C (u,v) (a,b)) * (∑ j : P, Cᴴ (e,d) (i,j)) * f v i := by
      simp only [Finset.sum_mul,Finset.mul_sum]
    _ = f a d := by
      simp only [unit.counit_first reflect,(unit.adjoint reflect).second,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- The controlled commutation is precisely the half-braid
after removing the outer unit rails on each of its two paths. -/
theorem probeHalfBraid_of_fiveRail_commutation (C : Matrix (Q×P) (P×Q) ℂ)
    (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ)
    (coiso : C*Cᴴ=1) (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap)
    (commute : Commute (fiveRailControl (P := P) S)
      ((fiveRailSwitch (X := X) C)ᴴ * fiveRailControl (P := Q) R * fiveRailSwitch (X := X) C)) :
    ProbeHalfBraid C R S := by
  let T := fiveRailSwitch (X := X) C
  let A := fiveRailControl (P := P) S
  let B := fiveRailControl (P := Q) R
  have iso : Cᴴ*C=1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm Q P)).mp coiso
  have tCoiso : T*Tᴴ=1 := (fiveRailSwitch_unitary (X := X) C iso coiso).2
  have move : B*T*A = T * (A*Tᴴ*B) * T := by
    have h := congrArg (T * ·) commute.eq.symm
    calc
      _ = T * ((Tᴴ*B*T)*A) := by rw [← Matrix.mul_assoc T,← Matrix.mul_assoc T,← Matrix.mul_assoc T,tCoiso,Matrix.one_mul]
      _ = T * (A*(Tᴴ*B*T)) := h
      _ = _ := by simp only [Matrix.mul_assoc]
  have other : ∀ (p : P×Q) (q : Q×P), Cᴴ p q = Cᴴ q.swap p.swap := by
    intro p q
    exact congrArg star (reflect q p)
  have read := congrArg (fun M => fiveRailUnitOutput * M * fiveRailUnitInput) move
  have lhs : fiveRailUnitOutput * (B*T*A) * fiveRailUnitInput = successiveCablePassage R S :=
    fiveRailControl_unrail C R S unit reflect
  have rhs :
      fiveRailUnitOutput * (T * (A*Tᴴ*B) * T) * fiveRailUnitInput =
        ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * successiveCablePassage S R * (C ⊗ₖ (1 : Matrix X X ℂ)) := by
    have unrail : fiveRailUnitOutput * (A*Tᴴ*B) * fiveRailUnitInput = successiveCablePassage S R := by
      change fiveRailUnitOutput * (A*(fiveRailSwitch (X := X) C)ᴴ*B) * fiveRailUnitInput = _
      rw [fiveRailSwitch_adjoint]
      exact fiveRailControl_unrail Cᴴ S R (unit.adjoint reflect) other
    calc
      _ = (fiveRailUnitOutput*T) * (A*Tᴴ*B) * (T*fiveRailUnitInput) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        change (fiveRailUnitOutput*fiveRailSwitch C) * (A*Tᴴ*B) * (fiveRailSwitch (X := X) C*fiveRailUnitInput) = _
        rw [fiveRailUnitOutput_mul_switch C unit reflect,fiveRailSwitch_mul_unitInput C unit reflect]
        rw [← unrail]
        simp only [Matrix.mul_assoc]
  rw [lhs,rhs] at read
  have both := congrArg (((1 : Matrix X X ℂ) ⊗ₖ C) * ·) read
  have cancel : ((1 : Matrix X X ℂ) ⊗ₖ C) * ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,coiso,Matrix.one_kronecker_one]
  simp only [← Matrix.mul_assoc,cancel,Matrix.one_mul] at both
  intro a e b d
  have natural : MatrixPassNatural (successiveCablePassage R S) (successiveCablePassage S R) C := both.symm
  exact ((matrixPassNatural_iff_block _ _ _).mp natural (d,e) (a,b)).symm

end SymPlGH.CopyPartition
