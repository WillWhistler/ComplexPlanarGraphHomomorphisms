module

public import SymPlGH.Core.SaturatedTorusCoordinates
public import SymPlGH.Problem.Actual.ActualCrossCaps
public import SymPlGH.Problem.Actual.ActualCrossPositiveShape
public import SymPlGH.Problem.ClassUniformLaurentGrid

/-!
# An exact Ising chart for the saturated cross family

Apply the public nonnegative classification at distinct rational
primes. The two paid caps remove the outer amplitudes. Prime
valuations promote the resulting equalities to Laurent exponent
identities in a single chart for the whole family.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant PlanarHom
open SymPlGH.Core SymPlGH.Bridge SymPlGH
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- Read a Laurent exponent vector in a chosen unit tuple. -/
def evalLaurentExponents {J G : Type*} [Fintype J] [CommGroup G] (z : J → G) :
    (J → Multiplicative ℤ) →* G where
  toFun e := ∏ j, z j ^ (Multiplicative.toAdd (e j))
  map_one' := by simp
  map_mul' a b := by
    change (∏ j, z j ^ (Multiplicative.toAdd (a j) + Multiplicative.toAdd (b j))) =
      (∏ j, z j ^ Multiplicative.toAdd (a j)) * ∏ j, z j ^ Multiplicative.toAdd (b j)
    simp only [zpow_add, Finset.prod_mul_distrib]

private def rationalPrimePoint (J : Type) [Fintype J] (j : J) : Qbarˣ :=
  Units.map (algebraMap ℚ Qbar).toMonoidHom (rationalPrimeUnit J j)

private theorem primePoint_read (J : Type) [Fintype J] (e : J → Multiplicative ℤ) :
    qbarComplexEmbedding (evalLaurentExponents (rationalPrimePoint J) e : Qbarˣ) =
      (realPrimeCharacter J e : ℝ) := by
  have mapRead : evalLaurentExponents (rationalPrimePoint J) e =
      Units.map (algebraMap ℚ Qbar).toMonoidHom (finiteRationalPrimeCharacter J e) := by
    symm
    simp only [finiteRationalPrimeCharacter, evalLaurentExponents, MonoidHom.coe_mk,
      OneHom.coe_mk, map_prod, map_zpow, rationalPrimePoint]
  rw [mapRead, realPrimeCharacter_eq]
  change qbarComplexEmbedding (((finiteRationalPrimeCharacter J e : ℚˣ) : ℚ) : Qbar) = _
  simp

/-- For a reduced zero-free core with positive side sizes that is not Turing hard, the tables
    respecting the actual cross relations are exactly the Laurent grids: after splitting each side
    as a block index times a cube `Boolean.Cube k`, every entry is a Laurent monomial in parameters
    `z` times, for each cube coordinate where the two sides differ, a further Laurent monomial in
    `z`. -/
theorem exists_actualCrossLaurentGrid
    (leftPositive : 0 < l) (rightPositive : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (parameters m n k : ℕ)
      (left : Fin l ≃ Fin m × Boolean.Cube k) (right : Fin r ≃ Fin n × Boolean.Cube k)
      (base : Fin parameters → Multiplicative ℤ)
      (β : Fin k → Fin parameters → Multiplicative ℤ),
      ∀ A : Dom 0 × Dom 1 → Qbarˣ,
        D.RespectsActualCrossRelations A ↔
          ∃ z : Fin parameters → Qbarˣ, ∀ i j,
            A (leftDomainEquiv l r i,rightDomainEquiv l r j) =
              evalLaurentExponents z base *
                ∏ h : Fin k, if (left i).2 h = (right j).2 h then 1 else evalLaurentExponents z (β h) := by
  let leftDomain := leftDomainEquiv l r
  let rightDomain := rightDomainEquiv l r
  let : Nonempty (Dom 0) := ⟨leftDomain ⟨0,leftPositive⟩⟩
  let : Nonempty (Dom 1) := ⟨rightDomain ⟨0,rightPositive⟩⟩
  let S := Set.range (D.actualCrossUnitTable (s := 0) (t := 1))
  obtain ⟨g, μ, parameterize⟩ := exists_monomialChart_of_saturatedTorusRelations S
  let exponent (p : Dom 0 × Dom 1) (i : Fin g) := Multiplicative.ofAdd (μ p i)
  have parameterization (A : Dom 0 × Dom 1 → Qbarˣ) :
      D.RespectsActualCrossRelations A ↔
        ∃ z : Fin g → Qbarˣ, ∀ p, A p = evalLaurentExponents z (exponent p) := by
    refine Iff.trans ?_ (parameterize Qbarˣ A)
    constructor
    · intro respects e h
      exact respects e (fun G => (mem_saturatedTorusLattice S e).mp h _ (Set.mem_range_self G))
    · intro respects e h
      apply respects e
      exact (mem_saturatedTorusLattice S e).mpr (by rintro _ ⟨G,rfl⟩; exact h G)
  let A₀ (p : Dom 0 × Dom 1) := evalLaurentExponents (rationalPrimePoint (Fin g)) (exponent p)
  have relations : D.RespectsActualCrossRelations A₀ := (parameterization A₀).mpr ⟨_, fun _ => rfl⟩
  let N (x : Dom 0) (y : Dom 1) := realPrimeCharacter (Fin g) (exponent (x,y))
  have positive (x : Dom 0) (y : Dom 1) : 0 < N x y :=
    Rat.cast_pos.mpr (finiteRationalPrimeCharacter_pos _ _)
  have read (x : Dom 0) (y : Dom 1) : qbarComplexEmbedding (A₀ (x,y) : Qbar) = (N x y : ℂ) :=
    primePoint_read _ _
  obtain ⟨m,n,k,a,b,ρ,aPos,bPos,rhoPos,left,right,shape⟩ :=
    D.positiveShape_of_actualCrossRelations leftPositive rightPositive notHard A₀ relations
      (fun i j => N (leftDomain i) (rightDomain j)) (fun _ _ => positive _ _) (fun _ _ => read _ _)
  obtain ⟨rows,columns⟩ :=
    D.positiveCaps_constant_of_actualCrossRelations reduced zeroFree notHard A₀ relations N positive read
  let x₀ := (left ⟨0,leftPositive⟩).1
  let y₀ := (right ⟨0,rightPositive⟩).1
  let numberLeft := left.symm.trans leftDomain
  let numberRight := right.symm.trans rightDomain
  let E (x : Fin m × Boolean.Cube k) (y : Fin n × Boolean.Cube k) :=
    exponent (numberLeft x, numberRight y)
  have sample (u : Fin m) (v : Fin n) (s t : Boolean.Cube k) :
      realPrimeCharacter (Fin g) (E (u,s) (v,t)) =
        a u * b v * Boolean.tensor ρ s t := by
    simpa only [N,E,numberLeft,numberRight,Equiv.trans_apply,Equiv.apply_symm_apply] using
      shape (left.symm (u,s)) (right.symm (v,t))
  have row (u : Fin m) :
      (∑ v : Fin n × Boolean.Cube k, realPrimeCharacter (Fin g) (E (u,fun _ => false) v)) =
        ∑ v : Fin n × Boolean.Cube k, realPrimeCharacter (Fin g) (E (x₀,fun _ => false) v) :=
    (numberRight.sum_comp (N (numberLeft (u,fun _ => false)))).trans
      ((rows _ _).trans (numberRight.sum_comp (N (numberLeft (x₀,fun _ => false)))).symm)
  have column (v : Fin n) :
      (∑ u : Fin m × Boolean.Cube k, realPrimeCharacter (Fin g) (E u (v,fun _ => false))) =
        ∑ u : Fin m × Boolean.Cube k, realPrimeCharacter (Fin g) (E u (y₀,fun _ => false)) :=
    (numberLeft.sum_comp (fun x => N x (numberRight (v,fun _ => false)))).trans
      ((columns _ _).trans (numberLeft.sum_comp (fun x => N x (numberRight (y₀,fun _ => false)))).symm)
  obtain ⟨base,β,_,grid⟩ := exists_pureLaurentGrid_of_constantPrimeSample
    E x₀ y₀ a b ρ aPos bPos rhoPos sample row column
  have gridRead (z : Fin g → Qbarˣ) (i : Fin l) (j : Fin r) :
      evalLaurentExponents z (exponent (leftDomain i,rightDomain j)) =
        evalLaurentExponents z base *
          ∏ h : Fin k, if (left i).2 h = (right j).2 h then 1 else evalLaurentExponents z (β h) := by
    have factor := grid (left i).1 (right j).1 (left i).2 (right j).2
    change E (left i) (right j) = _ at factor
    have h := congrArg (evalLaurentExponents z) factor
    simpa only [E,numberLeft,numberRight,Equiv.trans_apply,Equiv.symm_apply_apply,
      map_mul,map_prod,apply_ite,map_one] using h
  refine ⟨g,m,n,k,left,right,base,β,fun A => ⟨?_,?_⟩⟩
  · intro relation
    obtain ⟨z, form⟩ := (parameterization A).mp relation
    exact ⟨z,fun i j => (form _).trans (gridRead z i j)⟩
  · rintro ⟨z,form⟩
    apply (parameterization A).mpr
    refine ⟨z,fun p => ?_⟩
    obtain ⟨i,hi⟩ := leftDomain.surjective p.1
    obtain ⟨j,hj⟩ := rightDomain.surjective p.2
    rw [show p = (leftDomain i,rightDomain j) from Prod.ext hi.symm hj.symm]
    exact (form i j).trans (gridRead z i j).symm

end SymPlGH.TwoSorted.TwinPhaseCompletionData
