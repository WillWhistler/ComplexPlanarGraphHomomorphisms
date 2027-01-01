module

public import SymPlGH.Core.AffineTorusPowerRelations
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField

/-!
# Laurent tests at positive points of an exact affine closure

A fixed number field bounds the torsion values of each character on
all actual unit points. The powered relation persists through the
ambient complex closure, even when the source includes points with
zero coordinates. At a positive point the character is a positive
real root of unity and hence equals one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators

variable {I G H : Type*} [Fintype I] [CommGroup G] [CommGroup H]

/-- Torus characters commute with group homomorphisms. -/
theorem torusCharacter_map (e : I → ℤ) (f : G →* H) (A : I → G) :
    torusCharacter e (fun i => f (A i)) = f (torusCharacter e A) := by
  change (∏ i, f (A i) ^ e i) = f (∏ i, A i ^ e i)
  simp only [map_prod, map_zpow]

/-- Pulling a table back along any map groups an exponent vector
by its fibres. The map can have repeated or missing labels. -/
theorem torusCharacter_comp {J : Type*} [Fintype J] [DecidableEq I]
    (f : J → I) (e : J → ℤ) (A : I → G) :
    torusCharacter e (A ∘ f) =
      torusCharacter (fun i => ∑ j ∈ Finset.univ with f j = i, e j) A := by
  have power (z : G) (s : Finset J) :
      z ^ (∑ j ∈ s, e j) = ∏ j ∈ s, z ^ e j := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s fresh ih =>
      rw [Finset.sum_insert fresh,Finset.prod_insert fresh,zpow_add,ih]
  change (∏ j, A (f j) ^ e j) = ∏ i, A i ^ (∑ j ∈ Finset.univ with f j = i, e j)
  rw [← Finset.prod_fiberwise Finset.univ f (fun j => A (f j) ^ e j)]
  apply Finset.prod_congr rfl
  intro i _
  rw [power]
  apply Finset.prod_congr rfl
  intro j mem
  rw [(Finset.mem_filter.mp mem).2]

/-- Finite order is sufficient on every source unit point; the
positive closure point then satisfies the exact unit relation. -/
theorem torusCharacter_eq_one_of_positiveClosure
    {K : Type*} [Field K] [NumberField K] (embed : K →+* ℂ)
    (S : Set (I → K)) (e : I → ℤ)
    (torsion : ∀ u : I → Kˣ, (fun i => (u i : K)) ∈ S → IsOfFinOrder (torusCharacter e u))
    (A : I → ℂˣ) (positive : ∀ i, 0 < (A i : ℂ).re)
    (real : ∀ i, ((A i : ℂ).re : ℂ) = (A i : ℂ))
    (member : (fun i => (A i : ℂ)) ∈ polynomialClosure
      ((fun u : I → K => fun i => embed (u i)) '' S)) :
    torusCharacter e A = 1 := by
  obtain ⟨n,npos,kills⟩ := UnitEquation.exists_uniform_rootOfUnity_exponent K
  have annihilates (v : I → ℂˣ)
      (mem : (fun i => (v i : ℂ)) ∈ (fun u : I → K => fun i => embed (u i)) '' S) :
      torusCharacter e v ^ n = 1 := by
    obtain ⟨u,hu,read⟩ := mem
    have live (i : I) : u i ≠ 0 := by
      intro zero
      have eq := congrFun read i
      change embed (u i) = (v i : ℂ) at eq
      exact Units.ne_zero (v i) (by simpa only [zero,map_zero] using eq.symm)
    let a (i : I) := Units.mk0 (u i) (live i)
    let f := Units.map embed.toMonoidHom
    have equal : v = fun i => f (a i) := by
      funext i
      apply Units.ext
      exact (congrFun read i).symm
    have tot : IsOfFinOrder (torusCharacter e a) := torsion a hu
    have power : torusCharacter e a ^ n = 1 := by
      apply Units.ext
      exact kills _ (Units.isOfFinOrder_val.mpr tot)
    rw [equal,torusCharacter_map,← map_pow,power,map_one]
  have power := torusCharacter_pow_eq_one_of_mem_polynomialClosure _ e n annihilates A member
  let a (i : I) : ℝˣ := Units.mk0 (A i : ℂ).re (positive i).ne'
  let f := Units.map Complex.ofRealHom.toMonoidHom
  have equal : A = fun i => f (a i) := by
    funext i
    apply Units.ext
    exact (real i).symm
  rw [equal,torusCharacter_map,← map_pow,← map_one f] at power
  rw [equal,torusCharacter_map,← map_one f]
  have inj : Function.Injective f := Units.map_injective Complex.ofReal_injective
  apply congrArg f
  apply Units.ext
  have isPositive : 0 < (torusCharacter e a : ℝˣ).val := by
    change 0 < (Units.coeHom ℝ) (∏ i, a i ^ e i)
    rw [map_prod]
    apply Finset.prod_pos
    intro i _
    rw [Units.coeHom_apply,Units.val_zpow_eq_zpow_val]
    exact zpow_pos (positive i) _
  apply (pow_left_inj₀ isPositive.le zero_le_one npos.ne').mp
  have exactPower := congrArg Units.val (inj power)
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow] using exactPower

end SymPlGH
