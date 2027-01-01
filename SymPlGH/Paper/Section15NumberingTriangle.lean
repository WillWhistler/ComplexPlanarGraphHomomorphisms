module

public import SymPlGH.Paper.Section15NumberingStages

/-!
# The equality elements of the centre tower as cups between two positions

For two positions `P, Q` of the algebra in a reference (`PosMap`), the cup between them is
`m (γ_P ⊗ γ_Q) mNᴴ ηN`. This file shows:

* `posMap_comm`: **two positions commute up to the self-passage**, `m (γ_Q ⊗ γ_P) = m (γ_P ⊗ γ_Q) σᴴ`;
* `cup_swap`: the self-passage fixes the cup; so the cup between two positions is symmetric (`posCup_symm`), and
  the cup between a position and itself is the unit (`posCup_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Generic

variable {X N : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N] {m : Matrix X (X × X) ℂ}
  {η : Matrix X Unit ℂ} {mN : Matrix N (N × N) ℂ} {ηN : Matrix N Unit ℂ} {ρ : Matrix (N × X) (X × N) ℂ}
  {σ : Matrix (N × N) (N × N) ℂ}

/-- The cup between two positions, `m (γ_P ⊗ γ_Q) mNᴴ ηN`. -/
def posCup (m : Matrix X (X × X) ℂ) (γ γ' : Matrix X N ℂ) (mN : Matrix N (N × N) ℂ) (ηN : Matrix N Unit ℂ) :
    Matrix X Unit ℂ :=
  m * (γ ⊗ₖ γ') * algCup mN ηN

/-- **Two positions commute up to the self-passage.** -/
theorem posMap_comm (P Q : PosMap m η mN ηN ρ σ) (hρ : ρᴴ * ρ = 1) (hσu : σ * σᴴ = 1) :
    m * (Q.γ ⊗ₖ P.γ) = m * (P.γ ⊗ₖ Q.γ) * σᴴ := by
  have hpc' : ρᴴ * ((1 : Matrix N N ℂ) ⊗ₖ P.γ) = (P.γ ⊗ₖ (1 : Matrix N N ℂ)) * σᴴ := by
    have hpc := P.pass
    unfold MatrixPassNatural at hpc
    calc ρᴴ * ((1 : Matrix N N ℂ) ⊗ₖ P.γ) = ρᴴ * ((1 : Matrix N N ℂ) ⊗ₖ P.γ) * (σ * σᴴ) := by
          rw [hσu, Matrix.mul_one]
      _ = ρᴴ * (((1 : Matrix N N ℂ) ⊗ₖ P.γ) * σ) * σᴴ := by simp only [Matrix.mul_assoc]
      _ = ρᴴ * (ρ * (P.γ ⊗ₖ (1 : Matrix N N ℂ))) * σᴴ := by rw [hpc]
      _ = _ := by rw [← Matrix.mul_assoc, hρ, Matrix.one_mul]
  calc m * (Q.γ ⊗ₖ P.γ) = m * (Q.γ ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix N N ℂ) ⊗ₖ P.γ) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = m * ((1 : Matrix X X ℂ) ⊗ₖ Q.γ) * (ρᴴ * ((1 : Matrix N N ℂ) ⊗ₖ P.γ)) := by
        rw [Q.braid, Matrix.mul_assoc]
    _ = m * (((1 : Matrix X X ℂ) ⊗ₖ Q.γ) * (P.γ ⊗ₖ (1 : Matrix N N ℂ))) * σᴴ := by
        rw [hpc']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The self-passage fixes the cup.** -/
theorem cup_swap (hσh : σᴴ = σ) (hcomm : mN * σ = mN) : σᴴ * algCup mN ηN = algCup mN ηN := by
  have h : σᴴ * mNᴴ = mNᴴ := by rw [← Matrix.conjTranspose_mul, hcomm]
  rw [algCup, ← Matrix.mul_assoc, h]

/-- **The cup between two positions is symmetric.** -/
theorem posCup_symm (P Q : PosMap m η mN ηN ρ σ) (hρ : ρᴴ * ρ = 1) (hσu : σ * σᴴ = 1) (hσh : σᴴ = σ)
    (hcomm : mN * σ = mN) : posCup m Q.γ P.γ mN ηN = posCup m P.γ Q.γ mN ηN := by
  rw [posCup, posMap_comm P Q hρ hσu, Matrix.mul_assoc, cup_swap hσh hcomm, posCup]

/-- **The cup between a position and itself is the unit.** -/
theorem posCup_self (P : PosMap m η mN ηN ρ σ) (lawsN : SpecialDaggerFrobeniusMatrix mN ηN 1) :
    posCup m P.γ P.γ mN ηN = η := by
  rw [posCup, ← P.mul, algCup, Matrix.mul_assoc, ← Matrix.mul_assoc mN, lawsN.special, Matrix.one_mul, P.unit]

end Generic

namespace PassedAlgebra

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (E : PassedAlgebra m η)

/-- An old position beside the new copy: `(γ(u) ⊗ ηN)(η ⊗ v) = γ(u) ⊗ v`. -/
theorem extMul_extK_newPos (laws : SpecialDaggerFrobeniusMatrix m η 1) (γ : Matrix X E.N ℂ) :
    E.extMul * ((E.extK * γ) ⊗ₖ E.newPos) = γ ⊗ₖ (1 : Matrix E.N E.N ℂ) := by
  have h1 : (E.extK * γ) ⊗ₖ E.newPos =
      ((1 : Matrix (X × E.N) (X × E.N) ℂ) ⊗ₖ E.newPos) * ((E.extK * γ) ⊗ₖ (1 : Matrix E.N E.N ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h1, ← Matrix.mul_assoc, E.extMul_one_newPos laws]
  have hu := unit_left_apply E.lawsN
  ext ⟨g, y⟩ ⟨u, w⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, extK_γ_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_eq_single g fun a ha => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm ha)]
  simp only [ite_true]
  have e : ∀ y', E.mN y (y', w) * (E.ηN y' () * γ g u) = (E.mN y (y', w) * E.ηN y' ()) * γ g u :=
    fun _ => by ring
  simp only [e, ← Finset.sum_mul, hu]
  split_ifs <;> simp

theorem posCup_extK_newPos (laws : SpecialDaggerFrobeniusMatrix m η 1) (γ : Matrix X E.N ℂ) :
    posCup E.extMul (E.extK * γ) E.newPos E.mN E.ηN = posWire γ E.mN E.ηN := by
  rw [posCup, E.extMul_extK_newPos laws, posWire]

theorem posCup_extK_extK (laws : SpecialDaggerFrobeniusMatrix m η 1) (γ γ' : Matrix X E.N ℂ) :
    posCup E.extMul (E.extK * γ) (E.extK * γ') E.mN E.ηN = E.extK * posCup m γ γ' E.mN E.ηN := by
  rw [posCup, posCup, Matrix.mul_kronecker_mul, ← Matrix.mul_assoc E.extMul, ← E.extK_mul_mat laws]
  simp only [Matrix.mul_assoc]

end PassedAlgebra

namespace CentreTowerData

variable (D : CentreTowerData)

/-- **The equality element of two copies is the cup between their positions.** -/
theorem equal_eq_posCup : ∀ (n : ℕ) (a b : Fin n), (D.stage n).equal a b =
    posCup (D.stage n).m (D.newCopy.copyPos n a).γ (D.newCopy.copyPos n b).γ D.E₀.mN D.E₀.ηN
  | 0, a, _ => a.elim0
  | n + 1, a, b => by
    have hρ : (D.stage (n + 1)).ρᴴ * (D.stage (n + 1)).ρ = 1 := (D.stage (n + 1)).ρu
    have hσu : D.σ * D.σᴴ = 1 := D.self.cu'
    have hold : ∀ a : Fin n, (D.stage n).wire a = posCup (D.stage (n + 1)).m
        (D.newCopy.copyPos (n + 1) a.castSucc).γ (D.newCopy.copyPos (n + 1) (Fin.last n)).γ D.E₀.mN D.E₀.ηN :=
      fun a => by
        rw [NewCopy.copyPos_castSucc, NewCopy.copyPos_last, PassedAlgebra.liftPos_γ, D.newCopy.wire_eq n a]
        exact ((D.stage n).E.posCup_extK_newPos (D.stage n).laws _).symm
    change (D.stage n).succ.equal a b = _
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last =>
        rw [CentreStage.succ_equal_last_last, posCup_self _ D.E₀.lawsN]
        rfl
      | cast b =>
        rw [CentreStage.succ_equal_last_castSucc, posCup_symm _ _ hρ hσu D.σ_herm D.σ_comm]
        exact hold b
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        rw [CentreStage.succ_equal_castSucc_last]
        exact hold a
      | cast b =>
        rw [CentreStage.succ_equal_castSucc_castSucc, equal_eq_posCup n a b, NewCopy.copyPos_castSucc,
          NewCopy.copyPos_castSucc, PassedAlgebra.liftPos_γ, PassedAlgebra.liftPos_γ]
        exact ((D.stage n).E.posCup_extK_extK (D.stage n).laws _ _).symm

/-- **The two relations of the wires of two positions with the new copy** (named input): at every stage, for
two positions `P, Q`, `w_P w_Q = (e_PQ ⊗ ηN) w_P` and `(e_PQ ⊗ ηN) w_P = (e_PQ ⊗ ηN) w_Q`, where `e_PQ` is the
cup between the positions. -/
structure WireRelations : Prop where
  mul_wire : ∀ (n : ℕ) (P Q : PosMap (D.stage n).m (D.stage n).η D.E₀.mN D.E₀.ηN (D.stage n).ρ D.σ),
    frobeniusLeftAction (D.stage n).E.extMul (posWire P.γ D.E₀.mN D.E₀.ηN) * posWire Q.γ D.E₀.mN D.E₀.ηN =
      frobeniusLeftAction (D.stage n).E.extMul ((D.stage n).E.extK * posCup (D.stage n).m P.γ Q.γ D.E₀.mN D.E₀.ηN) *
        posWire P.γ D.E₀.mN D.E₀.ηN
  pair_wire : ∀ (n : ℕ) (P Q : PosMap (D.stage n).m (D.stage n).η D.E₀.mN D.E₀.ηN (D.stage n).ρ D.σ),
    frobeniusLeftAction (D.stage n).E.extMul ((D.stage n).E.extK * posCup (D.stage n).m P.γ Q.γ D.E₀.mN D.E₀.ηN) *
        posWire P.γ D.E₀.mN D.E₀.ηN =
      frobeniusLeftAction (D.stage n).E.extMul ((D.stage n).E.extK * posCup (D.stage n).m P.γ Q.γ D.E₀.mN D.E₀.ηN) *
        posWire Q.γ D.E₀.mN D.E₀.ηN

variable {D} in
/-- **The triangle relation of the equality elements at every stage**: `e_ac e_bc = e_ab e_ac`. -/
theorem equal_tri_elt (WR : D.WireRelations) : ∀ (n : ℕ) (a b c : Fin n),
    frobeniusLeftAction (D.stage n).m ((D.stage n).equal a c) * (D.stage n).equal b c =
      frobeniusLeftAction (D.stage n).m ((D.stage n).equal a b) * (D.stage n).equal a c
  | 0, a, _, _ => a.elim0
  | n + 1, a, b, c => by
    set A := D.stage n with hA
    show frobeniusLeftAction A.succ.m (A.succ.equal a c) * A.succ.equal b c =
      frobeniusLeftAction A.succ.m (A.succ.equal a b) * A.succ.equal a c
    have hone : frobeniusLeftAction A.succ.m A.succ.η = 1 := A.succ.laws.leftUnit
    have hunit : ∀ v : Matrix A.succ.X Unit ℂ, frobeniusLeftAction A.succ.m v * A.succ.η = v :=
      fun v => by rw [frobeniusLeftAction_at_unit _ v _ 1 A.succ.laws.rightUnit, Matrix.one_mul]
    have hll : A.succ.equal (Fin.last n) (Fin.last n) = A.succ.η := CentreStage.succ_equal_last_last _
    have hsym : ∀ i : Fin n, A.succ.equal (Fin.last n) i.castSucc = A.succ.equal i.castSucc (Fin.last n) :=
      fun i => by rw [CentreStage.succ_equal_last_castSucc, CentreStage.succ_equal_castSucc_last]
    have hw : ∀ i : Fin n, A.succ.equal i.castSucc (Fin.last n) = posWire (D.newCopy.copyPos n i).γ D.E₀.mN D.E₀.ηN :=
      fun i => by rw [CentreStage.succ_equal_castSucc_last, D.newCopy.wire_eq n i]
    have he : ∀ i j : Fin n, A.succ.equal i.castSucc j.castSucc =
        A.E.extK * posCup A.m (D.newCopy.copyPos n i).γ (D.newCopy.copyPos n j).γ D.E₀.mN D.E₀.ηN :=
      fun i j => by rw [CentreStage.succ_equal_castSucc_castSucc, D.equal_eq_posCup n i j]
    have hcen : ∀ (i : Fin n) (v : Matrix A.succ.X Unit ℂ),
        frobeniusLeftAction A.succ.m (A.succ.equal i.castSucc (Fin.last n)) * v =
          frobeniusLeftAction A.succ.m v * A.succ.equal i.castSucc (Fin.last n) := fun i v => by
      rw [← rightAction_mul_eq A.succ.m (A.succ.equal i.castSucc (Fin.last n)) v, hw]
      exact congrArg (fun T : Matrix A.succ.X A.succ.X ℂ => T * v)
        (A.E.posWire_central A.laws (D.newCopy.copyPos n i) D.σ_sq D.σ_herm D.σ_comm D.σ_natMul D.σ_natUnit)
    have hidem : ∀ i : Fin n, frobeniusLeftAction A.succ.m (A.succ.equal i.castSucc (Fin.last n)) *
        A.succ.equal i.castSucc (Fin.last n) = A.succ.equal i.castSucc (Fin.last n) := fun i => by
      rw [hw]
      exact A.E.posWire_idem _ D.σ_sq D.σ_herm D.σ_comm D.σ_natMul D.σ_natUnit
    have h1 : ∀ i j : Fin n, frobeniusLeftAction A.succ.m (A.succ.equal i.castSucc (Fin.last n)) *
        A.succ.equal j.castSucc (Fin.last n) =
        frobeniusLeftAction A.succ.m (A.succ.equal i.castSucc j.castSucc) * A.succ.equal i.castSucc (Fin.last n) :=
      fun i j => by
        rw [hw, hw, he]
        exact WR.mul_wire n _ _
    have h2 : ∀ i j : Fin n, frobeniusLeftAction A.succ.m (A.succ.equal i.castSucc j.castSucc) *
        A.succ.equal i.castSucc (Fin.last n) =
        frobeniusLeftAction A.succ.m (A.succ.equal i.castSucc j.castSucc) * A.succ.equal j.castSucc (Fin.last n) :=
      fun i j => by
        rw [hw, hw, he]
        exact WR.pair_wire n _ _
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last =>
        induction c using Fin.lastCases with
        | last => rfl
        | cast c => rw [hsym, hll, hone, Matrix.one_mul, hidem]
      | cast b =>
        induction c using Fin.lastCases with
        | last => rw [hll, hsym, hone, Matrix.one_mul, hunit]
        | cast c => rw [hsym, hsym, h1 b c, h2 b c, hcen c]
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        induction c using Fin.lastCases with
        | last => rw [hll, hunit, hidem]
        | cast c => rw [hsym, hcen a, h2 a c]
      | cast b =>
        induction c using Fin.lastCases with
        | last => rw [h1 a b]
        | cast c =>
          rw [CentreStage.succ_equal_castSucc_castSucc, CentreStage.succ_equal_castSucc_castSucc,
            CentreStage.succ_equal_castSucc_castSucc]
          exact (A.E.extK_mul _ _).symm.trans ((congrArg (A.E.extK * ·) (equal_tri_elt WR n a b c)).trans
            (A.E.extK_mul _ _))

variable {D} in
/-- **The triangle relation of the left multiplications by the equality elements**:
`L(e_ac) L(e_bc) = L(e_ab) L(e_ac)`. -/
theorem equal_tri (WR : D.WireRelations) (n : ℕ) (a b c : Fin n) :
    frobeniusLeftAction (D.stage n).m ((D.stage n).equal a c) *
        frobeniusLeftAction (D.stage n).m ((D.stage n).equal b c) =
      frobeniusLeftAction (D.stage n).m ((D.stage n).equal a b) *
        frobeniusLeftAction (D.stage n).m ((D.stage n).equal a c) := by
  rw [← leftAction_leftAction (D.stage n).laws, ← leftAction_leftAction (D.stage n).laws, equal_tri_elt WR]

/-- **The wire relations hold at every stage** (`posWire_mul_posWire`, `pair_mul_posWire`, with the commutation
of two positions `posMap_comm`). -/
theorem wireRelations : D.WireRelations where
  mul_wire n P Q := PassedAlgebra.posWire_mul_posWire (E := (D.stage n).E) (D.stage n).laws P Q D.σ_sq D.σ_herm
    D.σ_comm D.σ_natMul D.σ_natUnit (posMap_comm P Q (D.stage n).ρu D.self.cu')
  pair_wire n P Q := PassedAlgebra.pair_mul_posWire (E := (D.stage n).E) (D.stage n).laws P Q D.σ_sq D.σ_herm
    D.σ_comm D.σ_natMul D.σ_natUnit (posMap_comm P Q (D.stage n).ρu D.self.cu')

/-- **The triangle relation of the equality elements at every stage**, closed:
`L(e_ac) L(e_bc) = L(e_ab) L(e_ac)`. -/
theorem equal_triangle (n : ℕ) (a b c : Fin n) :
    frobeniusLeftAction (D.stage n).m ((D.stage n).equal a c) *
        frobeniusLeftAction (D.stage n).m ((D.stage n).equal b c) =
      frobeniusLeftAction (D.stage n).m ((D.stage n).equal a b) *
        frobeniusLeftAction (D.stage n).m ((D.stage n).equal a c) :=
  equal_tri D.wireRelations n a b c

end CentreTowerData

end SymPlGH.Paper.Section15
