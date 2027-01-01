module

public import SymPlGH.Paper.IsingTorus.Torus
public import SymPlGH.Core.AffineTorusPowerRelations

/-!
# Quotients of points of one irreducible family of limits

Let `D` be a phased block and `(s,t)` an ordered pair of shores. Over a field
`K` receiving the algebraic numbers by `σ`, the limits of binary gadget values
are the points of the Zariski closure of `gadgetCone D σ s t`, the scalar
multiples of the gadget values. An irreducible family of limits is an
irreducible subset of that closure.

* `div_mem_isingTorus_of_isIrreducible`: two points without zero entry of one
  irreducible family of limits have their entrywise quotient in the Ising torus
  over `K` (Lemma 21.2, last assertion).

The proof is the one of the paper: one exponent `N` kills every root of unity
of the field of the block, so every relation of the lattice satisfies
`Π^γ ^ N = 1` on the gadget values without zero entry, then on all limits
without zero entry; on an irreducible family the character, taking finitely
many values, is constant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

private theorem torusCharacter_constTable {I G : Type*} [Fintype I] [CommGroup G] (e : I → ℤ)
    (b : G) : torusCharacter e (fun _ => b) = b ^ (∑ i, e i) := by
  change (∏ i, b ^ e i) = b ^ (∑ i, e i)
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i S missing ih =>
      rw [Finset.prod_insert missing, Finset.sum_insert missing, zpow_add, ih]

private theorem torusCharacter_mapTable {I G H : Type*} [Fintype I] [CommGroup G] [CommGroup H]
    (φ : G →* H) (e : I → ℤ) (A : I → G) :
    torusCharacter e (fun i => φ (A i)) = φ (torusCharacter e A) := by
  change (∏ i, φ (A i) ^ e i) = φ (∏ i, A i ^ e i)
  simp only [map_prod, map_zpow]

/-- One exponent `N` such that, for every relation `γ` of the Ising lattice,
the character `Π ↦ Π^γ` raised to `N` is one at every scalar multiple of a
binary gadget value that has no zero entry. -/
theorem exists_uniform_gadgetCone_exponent {K : Type*} [Field K] (σ : Qbar →+* K)
    (s t : Fin 2) :
    ∃ N : ℕ, 0 < N ∧ ∀ γ ∈ isingRelationLattice D s t,
      ∀ u : Dom s × Dom t → Kˣ, (fun i => (u i : K)) ∈ gadgetCone D σ s t →
        torusCharacter γ u ^ N = 1 := by
  let _ : NumberField F.K := F.numberField
  obtain ⟨N, positive, kills⟩ := UnitEquation.exists_uniform_rootOfUnity_exponent F.K
  refine ⟨N, positive, fun γ hγ u member => ?_⟩
  obtain ⟨⟨b, G⟩, exactValue⟩ := member
  have read (i : Dom s × Dom t) : (u i : K) =
      b * σ (F.intoQbar (D.actualBinaryValue G i.1.val i.2.val)) := (congrFun exactValue i).symm
  by_cases bZero : b = 0
  · have trivialTable : u = 1 := by
      funext i
      exact False.elim (Units.ne_zero (u i) (by simpa only [bZero, zero_mul] using read i))
    rw [trivialTable, map_one, one_pow]
  have support (x : Dom s) (y : Dom t) : D.actualBinaryValue G x.val y.val ≠ 0 := by
    intro hz
    exact Units.ne_zero (u (x,y)) (by simpa only [hz, map_zero, mul_zero] using read (x,y))
  let a : D.ActualCrossUnitBinary s t := ⟨G, support⟩
  let table (i : Dom s × Dom t) : F.Kˣ :=
    Units.mk0 (D.actualBinaryValue G i.1.val i.2.val) (support i.1 i.2)
  let fieldLift : F.Kˣ →* Qbarˣ := Units.map F.intoQbar.toMonoidHom
  let lift : Qbarˣ →* Kˣ := Units.map σ.toMonoidHom
  have fieldInj : Function.Injective fieldLift := by
    intro x y h
    exact Units.ext (F.intoQbar.injective (congrArg (fun v : Qbarˣ => (v : Qbar)) h))
  have tableRead : D.actualCrossUnitTable a = fun i => fieldLift (table i) := by
    funext i
    exact Units.ext rfl
  have tableTorsion : IsOfFinOrder (torusCharacter γ table) := by
    have h := hγ.2 a
    rw [tableRead, torusCharacter_mapTable] at h
    exact fieldInj.isOfFinOrder_iff.mp h
  have power : torusCharacter γ table ^ N = 1 :=
    Units.ext (kills _ (Units.isOfFinOrder_val.mpr tableTorsion))
  let scalar : Kˣ := Units.mk0 b bZero
  have uRead : u = (fun _ => scalar) * fun i => lift (fieldLift (table i)) := by
    funext i
    apply Units.ext
    exact read i
  rw [uRead, map_mul, torusCharacter_constTable, hγ.1, zpow_zero, one_mul,
    torusCharacter_mapTable lift, torusCharacter_mapTable fieldLift, ← map_pow, ← map_pow, power,
    map_one, map_one]

/-- **Lemma 21.2, last assertion.** Over a field `K` receiving the algebraic
numbers by `σ`, let `Γ` be an irreducible family of limits of binary gadget
values from shore `s` to shore `t`: an irreducible subset, for the Zariski
topology, of the Zariski closure of the scalar multiples of the gadget values.
If two points `A` and `A'` of `Γ` have no zero entry, their entrywise quotient
lies in the Ising torus over `K`. -/
theorem div_mem_isingTorus_of_isIrreducible {K : Type*} [Field K] (σ : Qbar →+* K)
    {s t : Fin 2} (Γ : Set (Dom s × Dom t → K))
    (limits : Γ ⊆ polynomialClosure (gadgetCone D σ s t))
    (irreducible : @IsIrreducible _ (affinePolynomialTopology (Dom s × Dom t) K) Γ)
    (A A' : Dom s × Dom t → Kˣ) (hA : (fun i => (A i : K)) ∈ Γ)
    (hA' : (fun i => (A' i : K)) ∈ Γ) :
    A / A' ∈ isingTorus D s t K := by
  obtain ⟨N, positive, uniform⟩ := exists_uniform_gadgetCone_exponent D σ s t
  intro γ hγ
  have onFamily (u : Dom s × Dom t → Kˣ) (hu : (fun i => (u i : K)) ∈ Γ) :
      torusCharacter γ u ^ N = 1 :=
    torusCharacter_pow_eq_one_of_mem_polynomialClosure (gadgetCone D σ s t) γ N
      (uniform γ hγ) u (limits hu)
  have same := torusCharacter_eq_of_affineIrreducible Γ irreducible γ positive onFamily A A' hA hA'
  rw [map_div, same, div_self']

end SymPlGH.Paper
