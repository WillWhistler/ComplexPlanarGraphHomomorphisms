module

public import SymPlGH.Paper.IsingTorus.Parametrisation
public import SymPlGH.Core.SaturatedTorusPolynomialDensity
public import SymPlGH.Problem.Actual.ActualCrossConeMembership

/-!
# The Ising torus of a block

For a phased block `D` and an ordered pair of shores `(s,t)`, the binary
gadget values from shore `s` to shore `t` are the tables `actualBinaryValue A`.
The lattice of relations consists of the integer vectors `γ` on the positions
whose coordinates add up to zero and for which `F^γ` is a root of unity for
every zero-free gadget value `F`. The Ising torus over a field `K` is the set
of tables `Π` without zero entry with `Π^γ = 1` for all relations `γ`.

* `isingTorus_monomialParametrisation`: the torus is an algebraic torus, with
  a monomial parametrisation whose exponents do not depend on `K`, and it
  contains the nonzero multiples of the all-ones table.
* `mem_isingTorus_of_respectsActualCrossRelations`,
  `respectsActualCrossRelations_of_mem_isingTorus`: the algebraic points of the
  torus are the tables satisfying the saturated relations of the gadget values.
* `isingTorus_mem_polynomialClosure`: for a field `K` receiving the algebraic
  numbers, every point of the torus lies in the Zariski closure of the scalar
  multiples of the gadget values.

The collection of binary gadget values between the two sides is the case
`s = 0`, `t = 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open scoped Classical BigOperators

universe u

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

theorem torusCharacter_add {I G : Type*} [Fintype I] [CommGroup G] (e f : I → ℤ)
    (A : I → G) : torusCharacter (e + f) A = torusCharacter e A * torusCharacter f A := by
  change (∏ i, A i ^ (e i + f i)) = (∏ i, A i ^ e i) * (∏ i, A i ^ f i)
  simp only [zpow_add, Finset.prod_mul_distrib]

theorem torusCharacter_smul {I G : Type*} [Fintype I] [CommGroup G] (k : ℤ) (e : I → ℤ)
    (A : I → G) : torusCharacter (k • e) A = torusCharacter e A ^ k := by
  change (∏ i, A i ^ (k * e i)) = (∏ i, A i ^ e i) ^ k
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, mul_comm]

private theorem torusCharacter_const {I G : Type*} [Fintype I] [CommGroup G] (e : I → ℤ) (b : G) :
    torusCharacter e (fun _ => b) = b ^ (∑ i, e i) := by
  change (∏ i, b ^ e i) = b ^ (∑ i, e i)
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i S missing ih =>
      rw [Finset.prod_insert missing, Finset.sum_insert missing, zpow_add, ih]

private theorem torusCharacter_map {I G H : Type*} [Fintype I] [CommGroup G] [CommGroup H]
    (φ : G →* H) (e : I → ℤ) (A : I → G) :
    torusCharacter e (fun i => φ (A i)) = φ (torusCharacter e A) := by
  change (∏ i, φ (A i) ^ e i) = φ (∏ i, A i ^ e i)
  simp only [map_prod, map_zpow]

/-- The lattice of relations of the binary gadget values from shore `s` to
shore `t`: integer vectors with coordinate sum zero whose character is a root
of unity on every zero-free gadget value. -/
def isingRelationLattice (s t : Fin 2) : Submodule ℤ (Dom s × Dom t → ℤ) where
  carrier := {γ | (∑ i, γ i) = 0 ∧
    ∀ A : D.ActualCrossUnitBinary s t, IsOfFinOrder (torusCharacter γ (D.actualCrossUnitTable A))}
  add_mem' := by
    rintro γ δ ⟨hγ, tγ⟩ ⟨hδ, tδ⟩
    refine ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, hγ, hδ, add_zero], fun A => ?_⟩
    rw [torusCharacter_add]
    exact (tγ A).mul (tδ A)
  zero_mem' := by
    refine ⟨by simp, fun A => ?_⟩
    rw [show torusCharacter (0 : Dom s × Dom t → ℤ) (D.actualCrossUnitTable A) = 1 by
      change (∏ i, _ ^ (0 : ℤ)) = 1; simp]
    exact IsOfFinOrder.one
  smul_mem' := by
    rintro k γ ⟨hγ, tγ⟩
    refine ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hγ, mul_zero], fun A => ?_⟩
    rw [torusCharacter_smul]
    exact (tγ A).zpow

/-- The Ising torus over a field `K`: the tables without zero entry on which
every relation holds. -/
def isingTorus (s t : Fin 2) (K : Type*) [Field K] : Subgroup (Dom s × Dom t → Kˣ) :=
  latticeTorus (isingRelationLattice D s t) Kˣ

theorem isingRelationLattice_saturated (s t : Fin 2) :
    IsSaturatedLattice (isingRelationLattice D s t) := by
  rintro k γ hk ⟨hsum, htors⟩
  refine ⟨?_, fun A => ?_⟩
  · have h : k * (∑ i, γ i) = 0 := by
      rw [Finset.mul_sum]
      simpa only [Pi.smul_apply, smul_eq_mul] using hsum
    exact (mul_eq_zero.mp h).resolve_left hk
  · have h := htors A
    rw [torusCharacter_smul] at h
    obtain ⟨m, hm, pow⟩ := isOfFinOrder_iff_zpow_eq_one.mp h
    exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨k * m, mul_ne_zero hk hm, by rw [zpow_mul, pow]⟩

/-- **Algebraic torus; constants.** There are `n` and integer exponent vectors `ε` such
that, over every field `K`, the monomial map `z ↦ (∏_k z_k ^ ε_{xy,k})_{xy}`
is an injective homomorphism from `(Kˣ)^n` onto the Ising torus; and every
constant table with a nonzero value lies in the torus. -/
theorem isingTorus_monomialParametrisation (s t : Fin 2) :
    ∃ (n : ℕ) (ε : Dom s × Dom t → Fin n → ℤ), ∀ (K : Type u) [Field K],
      Function.Injective (monomialMap ε Kˣ) ∧ (monomialMap ε Kˣ).range = isingTorus D s t K ∧
      monomialMap ε Kˣ 1 = 1 ∧
      ∀ a : Kˣ, (fun _ : Dom s × Dom t => a) ∈ isingTorus D s t K := by
  obtain ⟨n, ε, param⟩ := exists_monomialParametrisation.{u} (isingRelationLattice D s t)
    (isingRelationLattice_saturated D s t)
  refine ⟨n, ε, fun K _ => ⟨(param Kˣ).1, (param Kˣ).2, map_one _, fun a γ hγ => ?_⟩⟩
  rw [torusCharacter_const, hγ.1, zpow_zero]

/-- An algebraic table satisfying the saturated relations of the zero-free
gadget values lies in the Ising torus. -/
theorem mem_isingTorus_of_respectsActualCrossRelations {s t : Fin 2} {N : Dom s × Dom t → Qbarˣ}
    (h : D.RespectsActualCrossRelations N) : N ∈ isingTorus D s t Qbar :=
  fun γ hγ => h γ hγ.2

/-- When one shore has more than one colour, the algebraic points of the Ising
torus are the tables satisfying the saturated relations of the zero-free
gadget values. -/
theorem respectsActualCrossRelations_of_mem_isingTorus {shore s t : Fin 2}
    (large : 1 < Fintype.card (Dom shore)) {N : Dom s × Dom t → Qbarˣ}
    (h : N ∈ isingTorus D s t Qbar) : D.RespectsActualCrossRelations N :=
  fun γ torsion => h γ ⟨D.actualTorsionCharacter_exponentSum_eq_zero large γ torsion, torsion⟩

/-- The scalar multiples, in a field `K` receiving the algebraic numbers by
`σ`, of the binary gadget values from shore `s` to shore `t`. -/
def gadgetCone {K : Type*} [Field K] (σ : Qbar →+* K) (s t : Fin 2) : Set (Dom s × Dom t → K) :=
  Set.range fun p : K × ActualBipartiteBinary s t => fun xy =>
    p.1 * σ (F.intoQbar (D.actualBinaryValue p.2 xy.1.val xy.2.val))

theorem gadgetCone_mul {K : Type*} [Field K] (σ : Qbar →+* K) {s t : Fin 2}
    {A B : Dom s × Dom t → K} (hA : A ∈ gadgetCone D σ s t) (hB : B ∈ gadgetCone D σ s t) :
    A * B ∈ gadgetCone D σ s t := by
  rcases hA with ⟨⟨a, G⟩, rfl⟩
  rcases hB with ⟨⟨b, H⟩, rfl⟩
  refine ⟨⟨a * b, G.parallel H⟩, funext fun xy => ?_⟩
  change (a * b) * σ (F.intoQbar (D.actualBinaryValue (G.parallel H) xy.1.val xy.2.val)) = _
  rw [D.actualBinaryValue_parallel, map_mul, map_mul]
  simp only [Pi.mul_apply]
  ring

theorem one_mem_gadgetCone {K : Type*} [Field K] (σ : Qbar →+* K) (s t : Fin 2) :
    (1 : Dom s × Dom t → K) ∈ gadgetCone D σ s t := by
  by_cases live : Nonempty (Dom s)
  · have hm : (Fintype.card (Dom s) : K) ≠ 0 := by
      have pos : 0 < Fintype.card (Dom s) := Fintype.card_pos_iff.mpr live
      have h : σ (Fintype.card (Dom s) : Qbar) ≠ 0 :=
        (map_ne_zero σ).mpr (Nat.cast_ne_zero.mpr pos.ne')
      simpa only [map_natCast] using h
    refine ⟨⟨(Fintype.card (Dom s) : K)⁻¹, isolatedCrossScalar s t s⟩, funext fun xy => ?_⟩
    change (Fintype.card (Dom s) : K)⁻¹ *
      σ (F.intoQbar (D.actualBinaryValue (isolatedCrossScalar s t s) xy.1.val xy.2.val)) = 1
    rw [D.actualBinaryValue_isolatedCrossScalar, map_natCast, map_natCast, inv_mul_cancel₀ hm]
  · refine ⟨⟨0, isolatedCrossScalar s t s⟩, funext fun xy => ?_⟩
    exact (live ⟨xy.1⟩).elim

/-- **Points of the torus lie in the Zariski closure of the gadget values.**
Over a field `K` with an embedding `σ` of the algebraic numbers, a polynomial
in the entries that vanishes at every scalar multiple of every binary gadget
value also vanishes at every point of the Ising torus over `K`. -/
theorem isingTorus_mem_polynomialClosure {K : Type*} [Field K] (σ : Qbar →+* K) {s t : Fin 2}
    {P : Dom s × Dom t → Kˣ} (hP : P ∈ isingTorus D s t K) :
    (fun i => (P i : K)) ∈ polynomialClosure (gadgetCone D σ s t) := by
  let _ : NumberField F.K := F.numberField
  let ι : F.K →+* K := σ.comp F.intoQbar
  let lift : Qbarˣ →* Kˣ := Units.map σ.toMonoidHom
  have liftInj : Function.Injective lift := by
    intro x y h
    exact Units.ext (σ.injective (congrArg (fun u : Kˣ => (u : K)) h))
  let mapped (A : D.ActualCrossUnitBinary s t) : Dom s × Dom t → Kˣ :=
    fun i => lift (D.actualCrossUnitTable A i)
  let two : Kˣ := lift (Units.mk0 (2 : Qbar) two_ne_zero)
  have twoInfinite : ¬ IsOfFinOrder two := by
    intro finite
    have back : IsOfFinOrder (Units.mk0 (2 : Qbar) two_ne_zero) := liftInj.isOfFinOrder_iff.mp finite
    obtain ⟨m, hm, pow⟩ := back.exists_pow_eq_one
    have h := congrArg (fun x : Qbarˣ => (x : Qbar)) pow
    change (2 : Qbar) ^ m = 1 at h
    have h' : ((2 ^ m : ℕ) : Qbar) = ((1 : ℕ) : Qbar) := by push_cast; exact h
    rw [Nat.cast_inj] at h'
    exact (Nat.one_lt_pow hm.ne' (by norm_num : 1 < 2)).ne' h'
  let S : Set (Dom s × Dom t → Kˣ) := Set.range mapped ∪ {fun _ => two}
  have relation (e : Dom s × Dom t → ℤ) :
      (∀ B ∈ S, IsOfFinOrder (torusCharacter e B)) → e ∈ isingRelationLattice D s t := by
    intro all
    refine ⟨?_, fun A => ?_⟩
    · have h := all (fun _ => two) (Or.inr rfl)
      rw [torusCharacter_const] at h
      obtain ⟨m, hm, pow⟩ := isOfFinOrder_iff_zpow_eq_one.mp h
      rw [← zpow_mul] at pow
      have zero := (injective_zpow_iff_not_isOfFinOrder.mpr twoInfinite)
        (pow.trans (zpow_zero two).symm)
      exact (mul_eq_zero.mp zero).resolve_right hm
    · have h := all (mapped A) (Or.inl ⟨A, rfl⟩)
      rw [torusCharacter_map] at h
      exact liftInj.isOfFinOrder_iff.mp h
  obtain ⟨N, positive, kills⟩ := UnitEquation.exists_uniform_rootOfUnity_exponent F.K
  have annihilates (e : Dom s × Dom t → ℤ) (all : ∀ B ∈ S, IsOfFinOrder (torusCharacter e B))
      (B : Dom s × Dom t → Kˣ) (hB : B ∈ S) : torusCharacter e B ^ N = 1 := by
    have member := relation e all
    rcases hB with ⟨A, rfl⟩ | hB
    · let table (i : Dom s × Dom t) : F.Kˣ :=
        Units.mk0 (D.actualBinaryValue A.val i.1.val i.2.val) (A.property i.1 i.2)
      let fieldLift : F.Kˣ →* Qbarˣ := Units.map F.intoQbar.toMonoidHom
      have fieldInj : Function.Injective fieldLift := by
        intro x y h
        exact Units.ext (F.intoQbar.injective (congrArg (fun u : Qbarˣ => (u : Qbar)) h))
      have read : D.actualCrossUnitTable A = fun i => fieldLift (table i) := by
        funext i
        exact Units.ext rfl
      have tableTorsion : IsOfFinOrder (torusCharacter e table) := by
        have h := member.2 A
        rw [read, torusCharacter_map] at h
        exact fieldInj.isOfFinOrder_iff.mp h
      have power : torusCharacter e table ^ N = 1 :=
        Units.ext (kills _ (Units.isOfFinOrder_val.mpr tableTorsion))
      change torusCharacter e (fun i => lift (D.actualCrossUnitTable A i)) ^ N = 1
      rw [torusCharacter_map, read, torusCharacter_map, ← map_pow, ← map_pow, power, map_one,
        map_one]
    · rw [Set.mem_singleton_iff.mp hB, torusCharacter_const, member.1, zpow_zero, one_pow]
  obtain ⟨T, density⟩ := exists_finitePowerClosure_iff_saturatedRelations_of_uniform S N positive
    annihilates
  have dense := (density P).mp (fun e all => hP e (relation e all))
  let admissible : Submonoid (Dom s × Dom t → Kˣ) :=
    { carrier := {B | (fun i => (B i : K)) ∈ gadgetCone D σ s t}
      one_mem' := one_mem_gadgetCone D σ s t
      mul_mem' := fun {a b} ha hb => gadgetCone_mul D σ ha hb }
  have generators : ∀ B ∈ S, B ∈ admissible := by
    rintro B (⟨A, rfl⟩ | hB)
    · refine ⟨⟨1, A.val⟩, funext fun i => ?_⟩
      change 1 * σ (F.intoQbar (D.actualBinaryValue A.val i.1.val i.2.val)) =
        σ (F.intoQbar (D.actualBinaryValue A.val i.1.val i.2.val))
      exact one_mul _
    · rw [Set.mem_singleton_iff.mp hB]
      obtain ⟨⟨a, G⟩, read⟩ := one_mem_gadgetCone D σ s t
      refine ⟨⟨(two : K) * a, G⟩, funext fun i => ?_⟩
      have h := congrFun read i
      change a * σ (F.intoQbar (D.actualBinaryValue G i.1.val i.2.val)) = 1 at h
      change ((two : K) * a) * σ (F.intoQbar (D.actualBinaryValue G i.1.val i.2.val)) = (two : K)
      rw [mul_assoc, h, mul_one]
  have allowed : Submonoid.closure (Set.range fun B : T => B.val.val ^ N) ≤ admissible := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨B, rfl⟩
    exact pow_mem (generators B.val.val B.val.property) N
  apply polynomialClosure_mono _ dense
  rintro _ ⟨B, hB, rfl⟩
  exact allowed hB

end SymPlGH.Paper
