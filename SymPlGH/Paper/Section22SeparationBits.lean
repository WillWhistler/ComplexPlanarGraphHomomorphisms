module

public import SymPlGH.Paper.Section22GramPhases
public import SymPlGH.Paper.IsingFamiliesPrimeSamples
public import SymPlGH.Paper.BitVectors.Frame

/-!
# Theorem 22.8 with the bit vectors of Lemma 21.3

Theorem 22.8 of the paper as printed: the bit vectors `s(x)`, `s'(y)` and the number `m` are
those of Lemma 21.3 (any data with the conclusions of that lemma), `z₀` is any sample of
Lemma 22.4, and the indices `a(x)`, `a'(y)` are any numbering of the Gram classes at `z₀` by
`[m]`.

* `IsingProductBits`, `PrimeSampleBits`: the conclusions of Lemma 21.3 for given bijections of
  the twin classes with `[m] × 𝔽₂^e`.
* `cubeCoordinateProduct_rigid`: an Ising product with couplings different from `0, ±1`
  determines its bit vectors.
* `bitsFrame`: the frame at a seed with the given bit vectors.
* `separation_bits`: Theorem 22.8 for the given data.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open SymPlGH.Structure.Cross (complexTable unitPhase cubeWord card_shoreFibre isTorsion_of_unit
  gridFactor_cubeWord dressedCrossTable_read card_leftDomain card_rightDomain)
open scoped Matrix BigOperators ComplexConjugate

namespace SeparationBits

section Rigid

/-- One factor of an Ising product split off. -/
theorem cubeCoordinateProduct_split {K : Type} [CommMonoid K] {d : ℕ} (κ : Fin d → K)
    (a v : Cube d) (i : Fin d) :
    cubeCoordinateProduct κ a v = (if a i = v i then 1 else κ i) *
      ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (if a j = v j then 1 else κ j) := by
  unfold cubeCoordinateProduct
  exact Fintype.prod_eq_mul_prod_compl i _

theorem rest_update {K : Type} [CommMonoid K] {d : ℕ} (κ : Fin d → K) (a v : Cube d) (i : Fin d)
    (b : Bool) :
    ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (if a j = Function.update v i b j then 1 else κ j) =
      ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (if a j = v j then 1 else κ j) := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  rw [Function.update_of_ne hji]

theorem rest_update_left {K : Type} [CommMonoid K] {d : ℕ} (κ : Fin d → K) (a v : Cube d)
    (i : Fin d) (b : Bool) :
    ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (if Function.update a i b j = v j then 1 else κ j) =
      ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (if a j = v j then 1 else κ j) := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  rw [Function.update_of_ne hji]

theorem rest_ne_zero {K : Type} [Field K] {d : ℕ} (κ : Fin d → K) (live : ∀ j, κ j ≠ 0)
    (a v : Cube d) (i : Fin d) :
    ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (if a j = v j then 1 else κ j) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact one_ne_zero
  · exact live j

theorem cubeCoordinateProduct_swap {K : Type} [CommMonoid K] {d : ℕ} (κ : Fin d → K)
    (a v : Cube d) : cubeCoordinateProduct κ a v = cubeCoordinateProduct κ v a := by
  unfold cubeCoordinateProduct
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : a j = v j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- **Rigidity of an Ising product.** With couplings different from `0` and `±1`, the row of an
Ising product determines the bit vector. -/
theorem cubeCoordinateProduct_rigid {K : Type} [Field K] {d : ℕ} (κ : Fin d → K)
    (strict : ∀ j, κ j ^ 2 ≠ 1) {w w' : Cube d}
    (rows : ∀ v, cubeCoordinateProduct κ w v = cubeCoordinateProduct κ w' v) : w = w' := by
  funext i
  by_contra hne
  have flip : w' i = !w i := by cases hw : w i <;> cases hw' : w' i <;> simp_all
  let v2 := Function.update w i (!w i)
  have r1 := rows w
  have r2 := rows v2
  rw [cubeCoordinateProduct_split κ w w i, cubeCoordinateProduct_split κ w' w i] at r1
  rw [cubeCoordinateProduct_split κ w v2 i, cubeCoordinateProduct_split κ w' v2 i,
    rest_update, rest_update] at r2
  simp only [v2, Function.update_self, flip] at r1 r2
  have nb : ∀ b : Bool, (b = !b) = False := by decide
  have nb' : ∀ b : Bool, ((!b) = b) = False := by decide
  simp only [nb, nb', ite_false, ite_true, one_mul, Finset.prod_const_one, mul_one] at r1 r2
  apply strict i
  rw [r1, ← r2]
  ring

/-- Rows of a scaled Ising product over a family of columns that meets every bit vector. -/
theorem bits_eq_of_rows {K : Type} [Field K] {d : ℕ} {Y : Type*} (κ : Fin d → K)
    (live : ∀ j, κ j ≠ 0) (strict : ∀ j, κ j ^ 2 ≠ 1) {c : K} (hc : c ≠ 0) (col : Y → Cube d)
    (onto : Function.Surjective col) {w w' : Cube d}
    (rows : ∀ y, c * cubeCoordinateProduct κ w (col y) = c * cubeCoordinateProduct κ w' (col y)) :
    w = w' := by
  refine cubeCoordinateProduct_rigid κ strict fun v => ?_
  obtain ⟨y, rfl⟩ := onto v
  exact mul_left_cancel₀ hc (rows y)

end Rigid

section Bits

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r
local notation "GLeft(" N ")" => D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
local notation "GRight(" N ")" => exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N

/-- **Lemma 21.3, first assertion**, for given bijections `leftBits`, `rightBits` of the twin
classes of the two sides with `[m] × 𝔽₂^e`: every point of the Ising torus is
`c ∏_j η_j^{[s_j(x) ≠ s'_j(y)]}` with `c` and all `η_j` nonzero, where `s(x)`, `s'(y)` are the
bit-vector coordinates of the classes of `x` and `y`. -/
def IsingProductBits {e m : ℕ} (leftBits rightBits : Fin q ≃ Fin m × Cube e) : Prop :=
  ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N →
    ∃ (c : Qbarˣ) (η : Fin e → Qbarˣ), ∀ x y, (N (x, y) : Qbar) =
      (c : Qbar) * cubeCoordinateProduct (fun j => (η j : Qbar))
        (leftBits (D.quotientClass x.val)).2 (rightBits (D.quotientClass y.val)).2

/-- **Lemma 21.3, last assertion**, for given bijections of the twin classes and the monomial
parametrisation `exponent`: at every prime sample (the parametrisation at a tuple of distinct
primes) the point of the torus is `c ∏_j η_j^{[s_j(x) ≠ s'_j(y)]}` with `c` and all `η_j`
positive rational numbers, the `η_j` different from `1`. -/
def PrimeSampleBits {g e m : ℕ} (exponent : Fin l → Fin r → Fin g → ℤ)
    (leftBits rightBits : Fin q ≃ Fin m × Cube e) : Prop :=
  ∀ (p : Fin g → ℕ) (prime : ∀ t, (p t).Prime), Function.Injective p →
    ∃ (c : ℚ) (η : Fin e → ℚ), 0 < c ∧ (∀ j, 0 < η j ∧ η j ≠ 1) ∧
      ∀ x y, (laurentDresser exponent (IsingFamilies.primeTuple p prime) (x, y) : Qbar) =
        algebraMap ℚ Qbar c * cubeCoordinateProduct (fun j => algebraMap ℚ Qbar (η j))
          (leftBits (D.quotientClass x.val)).2 (rightBits (D.quotientClass y.val)).2


/-- A rational point of the torus in the given bit vectors, with positive scale and couplings
positive and different from `1`. -/
def RationalBits {e m : ℕ} (leftBits rightBits : Fin q ≃ Fin m × Cube e) : Prop :=
  ∃ (N : Dom 0 × Dom 1 → Qbarˣ) (c : ℚˣ) (η : Fin e → ℚˣ),
    D.RespectsActualCrossRelations N ∧ 0 < (c : ℚ) ∧ (∀ j, 0 < (η j : ℚ) ∧ (η j : ℚ) ≠ 1) ∧
    ∀ x y, (N (x, y) : Qbar) = algebraMap ℚ Qbar (c : ℚ) *
      cubeCoordinateProduct (fun j => algebraMap ℚ Qbar (η j : ℚ))
        (leftBits (D.quotientClass x.val)).2 (rightBits (D.quotientClass y.val)).2

section Frame

open scoped Classical

variable {D}
variable {e m : ℕ} {leftBits rightBits : Fin q ≃ Fin m × Cube e}

/-- The scale of the quotient of a frame in the given bit vectors. -/
def quotientScale (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame) :
    Qbarˣ :=
  (torus G.quotient G.quotientRelations).choose

/-- The couplings of the quotient of a frame in the given bit vectors. -/
def quotientParameter (torus : IsingProductBits D leftBits rightBits)
    (G : D.DressedCoreGridFrame) : Fin e → Qbarˣ :=
  (torus G.quotient G.quotientRelations).choose_spec.choose

theorem quotient_read (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (x : Dom 0) (y : Dom 1) :
    (G.quotient (x, y) : Qbar) = (quotientScale torus G : Qbar) *
      cubeCoordinateProduct (fun j => (quotientParameter torus G j : Qbar))
        (leftBits (D.quotientClass x.val)).2 (rightBits (D.quotientClass y.val)).2 :=
  (torus G.quotient G.quotientRelations).choose_spec.choose_spec x y

/-- Two left colours with the same row of the quotient have the same bit vector of the frame. -/
theorem frame_leftBit_eq (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore) {x x' : Dom 0}
    (rows : ∀ y, (G.quotient (x, y) : Qbar) = G.quotient (x', y)) :
    (G.leftClass (D.quotientClass x.val)).2 = (G.leftClass (D.quotientClass x'.val)).2 := by
  refine bits_eq_of_rows (fun h => (G.parameter h : Qbar)) (fun h => (G.parameter h).ne_zero)
    G.strict G.scale.ne_zero (fun y : Dom 1 => (G.rightClass (D.quotientClass y.val)).2) ?_
    fun y => ?_
  · intro v
    obtain ⟨y, hy⟩ :=
      G.rightCoordinate_surjective reduced ((G.leftClass (D.quotientClass x.val)).1, v)
    exact ⟨y, congrArg Prod.snd hy⟩
  · rw [← G.quotientGrid, ← G.quotientGrid]
    exact rows y

/-- Two right colours with the same column of the quotient have the same bit vector of the
frame. -/
theorem frame_rightBit_eq (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore) {y y' : Dom 1}
    (cols : ∀ x, (G.quotient (x, y) : Qbar) = G.quotient (x, y')) :
    (G.rightClass (D.quotientClass y.val)).2 = (G.rightClass (D.quotientClass y'.val)).2 := by
  refine bits_eq_of_rows (fun h => (G.parameter h : Qbar)) (fun h => (G.parameter h).ne_zero)
    G.strict G.scale.ne_zero (fun x : Dom 0 => (G.leftClass (D.quotientClass x.val)).2) ?_
    fun x => ?_
  · intro v
    obtain ⟨x, hx⟩ :=
      G.leftCoordinate_surjective reduced ((G.rightClass (D.quotientClass y.val)).1, v)
    exact ⟨x, congrArg Prod.snd hx⟩
  · rw [cubeCoordinateProduct_swap _ (G.rightClass (D.quotientClass y.val)).2,
      cubeCoordinateProduct_swap _ (G.rightClass (D.quotientClass y'.val)).2,
      ← G.quotientGrid, ← G.quotientGrid]
    exact cols x

theorem leftBits_onto (reduced : D.HasReducedCore) (a : Fin m) :
    Function.Surjective (fun x : Dom 0 => (leftBits (D.quotientClass x.val)).2) := by
  intro v
  obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0 (leftBits.symm (a, v))
  refine ⟨x, ?_⟩
  simp only at hx
  simp [hx]

theorem rightBits_onto (reduced : D.HasReducedCore) (a : Fin m) :
    Function.Surjective (fun y : Dom 1 => (rightBits (D.quotientClass y.val)).2) := by
  intro v
  obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1 (rightBits.symm (a, v))
  refine ⟨y, ?_⟩
  simp only at hy
  simp [hy]

/-- With strict couplings, two left colours with the same row of the quotient have the same given
bit vector. -/
theorem given_leftBit_eq (torus : IsingProductBits D leftBits rightBits)
    (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (strict : ∀ j, (quotientParameter torus G j : Qbar) ^ 2 ≠ 1) {x x' : Dom 0}
    (rows : ∀ y, (G.quotient (x, y) : Qbar) = G.quotient (x', y)) :
    (leftBits (D.quotientClass x.val)).2 = (leftBits (D.quotientClass x'.val)).2 := by
  refine bits_eq_of_rows (fun h => (quotientParameter torus G h : Qbar))
    (fun h => (quotientParameter torus G h).ne_zero) strict (quotientScale torus G).ne_zero
    (fun y : Dom 1 => (rightBits (D.quotientClass y.val)).2)
    (rightBits_onto reduced (leftBits (D.quotientClass x.val)).1) fun y => ?_
  rw [← quotient_read, ← quotient_read]
  exact rows y

/-- With strict couplings, two right colours with the same column of the quotient have the same
given bit vector. -/
theorem given_rightBit_eq (torus : IsingProductBits D leftBits rightBits)
    (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (strict : ∀ j, (quotientParameter torus G j : Qbar) ^ 2 ≠ 1) {y y' : Dom 1}
    (cols : ∀ x, (G.quotient (x, y) : Qbar) = G.quotient (x, y')) :
    (rightBits (D.quotientClass y.val)).2 = (rightBits (D.quotientClass y'.val)).2 := by
  refine bits_eq_of_rows (fun h => (quotientParameter torus G h : Qbar))
    (fun h => (quotientParameter torus G h).ne_zero) strict (quotientScale torus G).ne_zero
    (fun x : Dom 0 => (leftBits (D.quotientClass x.val)).2)
    (leftBits_onto reduced (rightBits (D.quotientClass y.val)).1) fun x => ?_
  rw [cubeCoordinateProduct_swap _ (rightBits (D.quotientClass y.val)).2,
    cubeCoordinateProduct_swap _ (rightBits (D.quotientClass y'.val)).2,
    ← quotient_read, ← quotient_read]
  exact cols x

/-- No coupling of the quotient in the given bit vectors is `-1`. -/
theorem quotientParameter_ne_neg_one [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0) (j : Fin e) :
    (quotientParameter torus G j : Qbar) ≠ -1 := by
  have topLive : ∀ x y,
      (qbarGramTopProjection GLeft(G.seed) * D.dressedCrossTable 1) x y ≠ 0 := by
    intro x y
    rw [← G.topLeft]
    exact Units.ne_zero _
  have intertwine : qbarGramTopProjection GLeft(G.seed) * D.dressedCrossTable 1 =
      D.dressedCrossTable 1 * qbarGramTopProjection GRight(G.seed) := by
    ext x y
    rw [← G.topLeft, G.topRight]
  have read : ∀ x y, (G.quotient (x, y) : Qbar) = D.dressedCrossTable 1 x y /
      (qbarGramTopProjection GLeft(G.seed) * D.dressedCrossTable 1) x y := by
    intro x y
    rw [G.quotientRead, G.topLeft]
  let a : Fin m := (leftBits (D.quotientClass (Classical.arbitrary (Dom 0)).val)).1
  exact (D.exists_dressedBaseGridClassEquivs_core G.seed G.seedRelations reduced zeroFree G.leftChart
    G.rightChart G.quotient G.quotientRelations topLive intertwine read _ _
    (leftBits_onto reduced a) (rightBits_onto reduced a) _ (quotientScale torus G).ne_zero _
    (quotient_read torus G)).1 j

/-- No coupling of the quotient in the given bit vectors is `1`. -/
theorem quotientParameter_ne_one [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (rational : RationalBits D leftBits rightBits) (j : Fin e) :
    (quotientParameter torus G j : Qbar) ≠ 1 := by
  intro one
  obtain ⟨N, c, η, legal, cpos, ηprop, Nread⟩ := rational
  let x0 : Dom 0 := Classical.arbitrary _
  let a0 := (leftBits (D.quotientClass x0.val)).1
  let σ := (leftBits (D.quotientClass x0.val)).2
  let σ' := Function.update σ j (!σ j)
  obtain ⟨x1, hx1⟩ := D.quotientClass_surjective reduced 0 (leftBits.symm (a0, σ'))
  have s1 : (leftBits (D.quotientClass x1.val)).2 = σ' := by
    simp only at hx1
    simp [hx1]
  have rows : ∀ y, (G.quotient (x0, y) : Qbar) = G.quotient (x1, y) := by
    intro y
    rw [quotient_read torus G, quotient_read torus G, s1]
    congr 1
    rw [cubeCoordinateProduct_split _ σ _ j, cubeCoordinateProduct_split _ σ' _ j, rest_update_left]
    simp only [one, ite_self]
  have bitsEq := frame_leftBit_eq G reduced rows
  obtain ⟨cN, κN, Ngrid⟩ := G.dressedGrid N legal
  have Nrows : ∀ y, (N (x0, y) : Qbar) = N (x1, y) := by
    intro y
    rw [Ngrid, Ngrid, bitsEq]
  obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1 (rightBits.symm (a0, σ))
  have sy : (rightBits (D.quotientClass y.val)).2 = σ := by
    simp only at hy
    simp [hy]
  have h := Nrows y
  rw [Nread, Nread, s1, sy, cubeCoordinateProduct_split _ σ σ j,
    cubeCoordinateProduct_split _ σ' σ j, rest_update_left] at h
  have nb' : ∀ b : Bool, ((!b) = b) = False := by decide
  simp only [σ', Function.update_self, nb', ite_false, ite_true, Finset.prod_const_one,
    mul_one] at h
  have cLive : algebraMap ℚ Qbar (c : ℚ) ≠ 0 := by
    rw [map_ne_zero]
    exact c.ne_zero
  have h3 : algebraMap ℚ Qbar (η j : ℚ) = 1 :=
    (mul_left_cancel₀ cLive (h.symm.trans (mul_one _).symm))
  apply (ηprop j).2
  exact (algebraMap ℚ Qbar).injective (h3.trans (map_one _).symm)

/-- The strict couplings of the quotient in the given bit vectors. -/
theorem quotientParameter_strict [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (rational : RationalBits D leftBits rightBits) (j : Fin e) :
    (quotientParameter torus G j : Qbar) ^ 2 ≠ 1 :=
  sq_ne_one_iff.mpr ⟨quotientParameter_ne_one torus G reduced rational j,
    quotientParameter_ne_neg_one torus G reduced zeroFree j⟩

/-- The component of the frame and the given bit vector number the left twin classes. -/
theorem leftMap_bijective (torus : IsingProductBits D leftBits rightBits)
    (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (strict : ∀ j, (quotientParameter torus G j : Qbar) ^ 2 ≠ 1) :
    Function.Bijective (fun t : Fin q => ((G.leftClass t).1, (leftBits t).2)) := by
  constructor
  · intro t t' h
    obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0 t
    obtain ⟨x', hx'⟩ := D.quotientClass_surjective reduced 0 t'
    simp only at hx hx'
    subst hx hx'
    simp only [Prod.mk.injEq] at h
    have rows : ∀ y, (G.quotient (x, y) : Qbar) = G.quotient (x', y) := by
      intro y
      rw [quotient_read torus G, quotient_read torus G, h.2]
    exact G.leftClass.injective (Prod.ext h.1 (frame_leftBit_eq G reduced rows))
  · rintro ⟨a, σ⟩
    let a' : Fin m := (leftBits (G.leftClass.symm (a, fun _ => false))).1
    obtain ⟨x1, hx1⟩ := D.quotientClass_surjective reduced 0 (leftBits.symm (a', σ))
    simp only at hx1
    obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0
      (G.leftClass.symm (a, (G.leftClass (D.quotientClass x1.val)).2))
    simp only at hx
    have hxt : G.leftClass (D.quotientClass x.val) =
        (a, (G.leftClass (D.quotientClass x1.val)).2) := by
      rw [hx, Equiv.apply_symm_apply]
    have rows : ∀ y, (G.quotient (x, y) : Qbar) = G.quotient (x1, y) := by
      intro y
      rw [G.quotientGrid, G.quotientGrid, hxt]
    have sb := given_leftBit_eq torus G reduced strict rows
    refine ⟨D.quotientClass x.val, ?_⟩
    simp only
    rw [hxt, sb, hx1, Equiv.apply_symm_apply]

/-- The component of the frame and the given bit vector number the right twin classes. -/
theorem rightMap_bijective (torus : IsingProductBits D leftBits rightBits)
    (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (strict : ∀ j, (quotientParameter torus G j : Qbar) ^ 2 ≠ 1) :
    Function.Bijective (fun t : Fin q => ((G.rightClass t).1, (rightBits t).2)) := by
  constructor
  · intro t t' h
    obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1 t
    obtain ⟨y', hy'⟩ := D.quotientClass_surjective reduced 1 t'
    simp only at hy hy'
    subst hy hy'
    simp only [Prod.mk.injEq] at h
    have cols : ∀ x, (G.quotient (x, y) : Qbar) = G.quotient (x, y') := by
      intro x
      rw [quotient_read torus G, quotient_read torus G, h.2]
    exact G.rightClass.injective (Prod.ext h.1 (frame_rightBit_eq G reduced cols))
  · rintro ⟨a, σ⟩
    let a' : Fin m := (rightBits (G.rightClass.symm (a, fun _ => false))).1
    obtain ⟨y1, hy1⟩ := D.quotientClass_surjective reduced 1 (rightBits.symm (a', σ))
    simp only at hy1
    obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1
      (G.rightClass.symm (a, (G.rightClass (D.quotientClass y1.val)).2))
    simp only at hy
    have hyt : G.rightClass (D.quotientClass y.val) =
        (a, (G.rightClass (D.quotientClass y1.val)).2) := by
      rw [hy, Equiv.apply_symm_apply]
    have cols : ∀ x, (G.quotient (x, y) : Qbar) = G.quotient (x, y1) := by
      intro x
      rw [G.quotientGrid, G.quotientGrid, hyt]
    have sb := given_rightBit_eq torus G reduced strict cols
    refine ⟨D.quotientClass y.val, ?_⟩
    simp only
    rw [hyt, sb, hy1, Equiv.apply_symm_apply]

/-- The number of components of the frame is the given number `m`. -/
theorem count_eq (torus : IsingProductBits D leftBits rightBits)
    (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (strict : ∀ j, (quotientParameter torus G j : Qbar) ^ 2 ≠ 1) : G.count = m := by
  have h1 := Fintype.card_congr (Equiv.ofBijective _ (leftMap_bijective torus G reduced strict))
  have h2 := Fintype.card_congr leftBits
  simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2
  have pos : 0 < Fintype.card (Cube e) := Fintype.card_pos
  exact Nat.eq_of_mul_eq_mul_right pos (h1.symm.trans h2)

/-- A chart with its components renumbered. -/
def reindexChart {X I J : Type} [Fintype X] {H : Matrix X X ℂ}
    (C : GramComponentPhaseChart H I) (σ : I ≃ J) : GramComponentPhaseChart H J where
  component := σ ∘ C.component
  onto := σ.surjective.comp C.onto
  phase := C.phase
  unitPhase := C.unitPhase
  phased := C.phased
  support x y := (C.support x y).trans σ.injective.eq_iff.symm
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap := C.rowCap

/-- **The frame with the given bit vectors.** For a frame `G` and bijections of the twin
classes with `[m] × 𝔽₂^e` with the conclusions of Lemma 21.3, the frame at the seed of `G`
whose class coordinates are the components of `G` and the given bit vectors. -/
def bitsFrame [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (rational : RationalBits D leftBits rightBits) : D.DressedCoreGridFrame :=
  have strict := quotientParameter_strict torus G reduced zeroFree rational
  have hc := count_eq torus G reduced strict
  { seed := G.seed
    seedRelations := G.seedRelations
    count := m
    dimension := e
    leftChart := reindexChart G.leftChart (finCongr hc)
    rightChart := reindexChart G.rightChart (finCongr hc)
    leftClass := (Equiv.ofBijective _ (leftMap_bijective torus G reduced strict)).trans
      (Equiv.prodCongr (finCongr hc) (Equiv.refl _))
    rightClass := (Equiv.ofBijective _ (rightMap_bijective torus G reduced strict)).trans
      (Equiv.prodCongr (finCongr hc) (Equiv.refl _))
    leftComponent := fun x => by
      change finCongr hc (G.leftClass (D.quotientClass x.val)).1 = finCongr hc (G.leftChart.component x)
      rw [G.leftComponent]
    rightComponent := fun y => by
      change finCongr hc (G.rightClass (D.quotientClass y.val)).1 =
        finCongr hc (G.rightChart.component y)
      rw [G.rightComponent]
    top := G.top
    topLeft := G.topLeft
    topRight := G.topRight
    quotient := G.quotient
    quotientRelations := G.quotientRelations
    quotientRead := G.quotientRead
    scale := quotientScale torus G
    parameter := quotientParameter torus G
    strict := strict
    quotientGrid := quotient_read torus G
    dressedGrid := torus
    rationalGrid := rational }

@[simp] theorem bitsFrame_seed [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (rational : RationalBits D leftBits rightBits) :
    (bitsFrame torus G reduced zeroFree rational).seed = G.seed := rfl

theorem bitsFrame_leftBit [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (rational : RationalBits D leftBits rightBits) (x : Dom 0) :
    ((bitsFrame torus G reduced zeroFree rational).leftCoordinate x).2 =
      (leftBits (D.quotientClass x.val)).2 := rfl

theorem bitsFrame_rightBit [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (torus : IsingProductBits D leftBits rightBits) (G : D.DressedCoreGridFrame)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (rational : RationalBits D leftBits rightBits) (y : Dom 1) :
    ((bitsFrame torus G reduced zeroFree rational).rightCoordinate y).2 =
      (rightBits (D.quotientClass y.val)).2 := rfl

/-- The rational point of Lemma 21.3 at the prime sample of the first primes. -/
theorem rationalBits_of_primeSamples {g : ℕ} {exponent : Fin l → Fin r → Fin g → ℤ}
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z)
    (primes : PrimeSampleBits D exponent leftBits rightBits) :
    RationalBits D leftBits rightBits := by
  let p : Fin g → ℕ := fun t => Nat.nth Nat.Prime t.val
  have prime : ∀ t, (p t).Prime := fun t => Nat.prime_nth_prime t.val
  have inj : Function.Injective p :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective
  obtain ⟨c, η, cpos, ηprop, read⟩ := primes p prime inj
  exact ⟨laurentDresser exponent (IsingFamilies.primeTuple p prime), Units.mk0 c cpos.ne',
    fun j => Units.mk0 (η j) (ηprop j).1.ne', (complete _).mpr ⟨_, rfl⟩, cpos, ηprop, read⟩

/-- **Lemma 21.3** for a given monomial parametrisation: bijections of the twin classes with
`[m] × 𝔽₂^e` with both conclusions of the lemma. -/
theorem exists_bits_of_parametrisation {g : ℕ} {exponent : Fin l → Fin r → Fin g → ℤ}
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) :
    ∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
      IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits := by
  obtain ⟨G⟩ := D.nonempty_coreGridFrame positiveLeft positiveRight reduced zeroFree invertible
    notHard
  let ex : Dom 0 × Dom 1 → Fin g → ℤ := fun x =>
    exponent ((leftDomainEquiv l r).symm x.1) ((rightDomainEquiv l r).symm x.2)
  have parametrisation : IsingFamilies.IsMonomialParametrisation D ex := fun N =>
    (complete N).trans (exists_congr fun z => Iff.rfl)
  exact ⟨G.dimension, G.count, G.leftClass, G.rightClass, G.dressedGrid, fun p prime inj =>
    IsingFamilies.GridFrame.primeSample_rationalGrid G reduced positiveLeft ex parametrisation p
      prime inj⟩

end Frame

end Bits

section Core

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open Classical in
/-- **The factorisation read on a frame.** For any frame `G` of the phased presentation `D` of
`c⁻¹ B` whose seed is the point `A` of the deformed block, the factorisation
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}` with the indices and the bit
vectors the class coordinates of `G`, the Gram supports and phases of `A`, and the probe
conclusions on both shores. -/
theorem factorisation_of_frame {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    {c : F.K} (hc : c ≠ 0) (hBlock : ∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y)
    (reduced : D.HasReducedCore) (coreNe : ∀ i j, D.core i j ≠ 0)
    (phaseOrder : ∀ x y, IsOfFinOrder (unitPhase (F.complexEmbedding (c⁻¹ * B x y))))
    (notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (G : D.DressedCoreGridFrame) (A : Matrix (Fin l) (Fin r) ℂ)
    (atSeed : A = D.numberedDressedMatrix G.seed) :
    ∃ (scale : ℂ) (θ : Fin l → ℂ) (θ' : Fin r → ℂ) (H : Matrix (Fin G.count) (Fin G.count) ℂ)
      (κ : Fin G.dimension → ℂ) (t t' : ℕ),
      scale ≠ 0 ∧ (∀ x, IsTorsion (θ x)) ∧ (∀ y, IsTorsion (θ' y)) ∧
      (∀ a b, IsTorsion (H a b)) ∧ H * Hᴴ = (G.count : ℂ) • (1 : Matrix _ _ ℂ) ∧
      (∀ j, κ j ≠ 0 ∧ κ j ≠ 1 ∧ κ j ≠ -1) ∧
      (∀ x y, complexTable F B x y = scale * θ x * θ' y *
        H (G.leftCoordinate (leftDomainEquiv l r x)).1 (G.rightCoordinate (rightDomainEquiv l r y)).1 *
        gridFactor κ (cubeWord (G.leftCoordinate (leftDomainEquiv l r x)).2)
          (cubeWord (G.rightCoordinate (rightDomainEquiv l r y)).2)) ∧
      0 < t ∧ 0 < t' ∧
      (∀ a s, Nat.card {x // (G.leftCoordinate (leftDomainEquiv l r x)).1 = a ∧
        cubeWord (G.leftCoordinate (leftDomainEquiv l r x)).2 = s} = t) ∧
      (∀ b u, Nat.card {y // (G.rightCoordinate (rightDomainEquiv l r y)).1 = b ∧
        cubeWord (G.rightCoordinate (rightDomainEquiv l r y)).2 = u} = t') ∧
      (∀ x x', (G.leftCoordinate (leftDomainEquiv l r x)).1 =
        (G.leftCoordinate (leftDomainEquiv l r x')).1 ↔ (A * Aᴴ) x x' ≠ 0) ∧
      (∀ y y', (G.rightCoordinate (rightDomainEquiv l r y)).1 =
        (G.rightCoordinate (rightDomainEquiv l r y')).1 ↔ (Aᴴ * A) y y' ≠ 0) ∧
      (∀ x x', unitPhase ((A * Aᴴ) x x') =
        if (G.leftCoordinate (leftDomainEquiv l r x)).1 =
          (G.leftCoordinate (leftDomainEquiv l r x')).1 then θ x * starRingEnd ℂ (θ x') else 0) ∧
      (∀ y y', unitPhase ((Aᴴ * A) y' y) =
        if (G.rightCoordinate (rightDomainEquiv l r y)).1 =
          (G.rightCoordinate (rightDomainEquiv l r y')).1 then
          θ' y * starRingEnd ℂ (θ' y') else 0) ∧
      (∀ n, FrameInputs (shoreProfile (fun x => (G.leftCoordinate (leftDomainEquiv l r x)).1)
        (fun x => cubeWord (G.leftCoordinate (leftDomainEquiv l r x)).2) θ n)) ∧
      (∀ n, FrameInputs (shoreProfile (fun y => (G.rightCoordinate (rightDomainEquiv l r y)).1)
        (fun y => cubeWord (G.rightCoordinate (rightDomainEquiv l r y)).2) θ' n)) := by
  let Lx : Fin l ≃ crossDomains l r 0 := leftDomainEquiv l r
  let Ry : Fin r ≃ crossDomains l r 1 := rightDomainEquiv l r
  have sourceOrder : ∀ x y, IsOfFinOrder (SymPlGH.Statement.qbarComplexPhase
      (D.dressedCrossTable 1 x y)) := by
    intro x y
    obtain ⟨i, rfl⟩ := Lx.surjective x
    obtain ⟨j, rfl⟩ := Ry.surjective y
    rw [dressedCrossTable_read, hBlock]
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (phaseOrder i j)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, qbarComplexEmbedding.injective ?_⟩
    rw [map_pow, SymPlGH.Statement.qbarComplexPhase_embed, map_one, ← hpow]
    rfl
  obtain ⟨Tn⟩ := G.nonempty_physicalGridTensor reduced coreNe notHardD sourceOrder
  obtain ⟨wL, coordL, wLpos, pairL, momL⟩ :=
    Tn.exists_uniformShoreGridMoments reduced coreNe notHardD false
  obtain ⟨wR, coordR, wRpos, pairR, momR⟩ :=
    Tn.exists_uniformShoreGridMoments reduced coreNe notHardD true
  let e := qbarComplexEmbedding
  let leftLabel : Fin l → Fin G.count := fun x => (G.leftCoordinate (Lx x)).1
  let rightLabel : Fin r → Fin G.count := fun y => (G.rightCoordinate (Ry y)).1
  let leftWord : Fin l → Word G.dimension := fun x => cubeWord (G.leftCoordinate (Lx x)).2
  let rightWord : Fin r → Word G.dimension := fun y => cubeWord (G.rightCoordinate (Ry y)).2
  have readL : ∀ x, (coordL (Lx x)).1 = leftLabel x ∧
      (coordL (Lx x)).2.2 = wordToCube (leftWord x) := by
    intro x
    have h := pairL (Lx x)
    refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
    exact ((SymPlGH.Structure.Cross.cubeWord_eq_iff _ _).mp rfl)
  have readR : ∀ y, (coordR (Ry y)).1 = rightLabel y ∧
      (coordR (Ry y)).2.2 = wordToCube (rightWord y) := by
    intro y
    have h := pairR (Ry y)
    refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
    exact ((SymPlGH.Structure.Cross.cubeWord_eq_iff _ _).mp rfl)
  have strict : ∀ ν, e (G.parameter ν : Qbar) ^ 2 ≠ 1 := by
    intro ν h
    apply G.strict ν
    apply e.injective
    rw [map_pow, h, map_one]
  have atSeed' : A = D.numberedDressedMatrix G.seed := atSeed
  have leftGram : ∀ x x', (A * Aᴴ) x x' =
      ((D.dressedCrossTable G.seed * exactCrossAdjoint (D.dressedCrossTable G.seed)).map e)
        (Lx x) (Lx x') := by
    intro x x'
    rw [atSeed', ← D.numberedDressedLeftGram_eq]
    rfl
  have rightGram : ∀ y y', (Aᴴ * A) y y' =
      ((exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed).map e)
        (Ry y) (Ry y') := by
    have numbered :
        ((exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed).map e).submatrix
          Ry Ry = (D.numberedDressedMatrix G.seed)ᴴ * D.numberedDressedMatrix G.seed := by
      rw [Matrix.map_mul, exactCrossAdjoint_complex]
      rw [← Matrix.submatrix_mul_equiv _ _ Ry Lx Ry, ← Matrix.conjTranspose_submatrix]
      rfl
    intro y y'
    rw [atSeed', ← numbered]
    rfl
  have conjInv (u : Qbarˣ) (hu : IsOfFinOrder u) :
      e ((u : Qbarˣ)⁻¹ : Qbar) = starRingEnd ℂ (e (u : Qbar)) := by
    have hu' : IsOfFinOrder (e (u : Qbar)) := by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu'
    have norm1 : ‖e (u : Qbar)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'
    rw [map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq, norm1]
    simp
  have phaseOf (w : Qbar) : unitPhase (e w) = e (SymPlGH.Statement.qbarComplexPhase w) := by
    rw [SymPlGH.Statement.qbarComplexPhase_embed]; rfl
  let θ : Fin l → ℂ := fun x => e (Tn.left (Lx x) : Qbar)
  let θ' : Fin r → ℂ := fun y => e (Tn.right (Ry y) : Qbar)
  refine ⟨F.complexEmbedding c * e (Tn.scale : Qbar), θ, θ',
    fun a b => e (Tn.hadamard a b : Qbar), fun ν => e (G.parameter ν : Qbar), wL, wR,
    mul_ne_zero ((map_ne_zero _).mpr hc) ((map_ne_zero _).mpr Tn.scale.ne_zero),
    fun x => isTorsion_of_unit (Tn.leftOrder _), fun y => isTorsion_of_unit (Tn.rightOrder _),
    fun a b => isTorsion_of_unit (Tn.hadamardOrder a b), ?_,
    fun ν => ⟨(map_ne_zero _).mpr (G.parameter ν).ne_zero,
      fun h => strict ν (by simp only at h; rw [h, one_pow]),
      fun h => strict ν (by simp only at h; rw [h]; norm_num)⟩, fun x y => ?_, wLpos, wRpos,
    fun a s => (Nat.card_eq_fintype_card).trans (card_shoreFibre Lx coordL leftLabel leftWord readL a s),
    fun a s => (Nat.card_eq_fintype_card).trans (card_shoreFibre Ry coordR rightLabel rightWord readR a s),
    fun x x' => ?_, fun y y' => ?_, fun x x' => ?_, fun y y' => ?_, fun n => ?_, fun n => ?_⟩
  · have := Tn.isHadamard.mul_conjTranspose
    rwa [Fintype.card_fin] at this
  · have read := congrArg e (Tn.read (Lx x) (Ry y))
    rw [dressedCrossTable_read, hBlock] at read
    change F.complexEmbedding (B x y) = _
    have split : F.complexEmbedding (B x y) =
        F.complexEmbedding c * F.complexEmbedding (c⁻¹ * B x y) := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [split]
    change F.complexEmbedding c * e (F.intoQbar (c⁻¹ * B x y)) = _
    rw [read]
    simp only [map_mul]
    rw [gridFactor_cubeWord]
    ring
  · change (G.leftClass (D.quotientClass (Lx x).val)).1 =
      (G.leftClass (D.quotientClass (Lx x').val)).1 ↔ _
    rw [G.leftComponent, G.leftComponent, leftGram]
    exact (G.leftChart.support _ _).symm
  · change (G.rightClass (D.quotientClass (Ry y).val)).1 =
      (G.rightClass (D.quotientClass (Ry y').val)).1 ↔ _
    rw [G.rightComponent, G.rightComponent, rightGram]
    exact (G.rightChart.support _ _).symm
  · rw [leftGram x x', Matrix.map_apply, phaseOf]
    have h := Tn.leftGram (Lx x) (Lx x')
    change SymPlGH.Statement.qbarComplexPhase
      ((D.dressedCrossTable G.seed * exactCrossAdjoint (D.dressedCrossTable G.seed))
        (Lx x) (Lx x')) = _ at h
    rw [h]
    by_cases hc : (G.leftCoordinate (Lx x)).1 = (G.leftCoordinate (Lx x')).1
    · rw [if_pos hc, if_pos hc]
      change e (((Tn.left (Lx x) / Tn.left (Lx x') : Qbarˣ)) : Qbar) =
        e (Tn.left (Lx x) : Qbar) * starRingEnd ℂ (e (Tn.left (Lx x') : Qbar))
      rw [div_eq_mul_inv, Units.val_mul, map_mul, Units.val_inv_eq_inv_val,
        conjInv _ (Tn.leftOrder _)]
    · rw [if_neg hc, if_neg hc, map_zero]
  · rw [rightGram y' y, Matrix.map_apply, phaseOf]
    have h := Tn.rightGram (Ry y') (Ry y)
    change SymPlGH.Statement.qbarComplexPhase
      ((exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed)
        (Ry y') (Ry y)) = _ at h
    rw [h]
    by_cases hc : (G.rightCoordinate (Ry y)).1 = (G.rightCoordinate (Ry y')).1
    · rw [if_pos hc.symm, if_pos hc]
      change e (((Tn.right (Ry y) / Tn.right (Ry y') : Qbarˣ)) : Qbar) =
        e (Tn.right (Ry y) : Qbar) * starRingEnd ℂ (e (Tn.right (Ry y') : Qbar))
      rw [div_eq_mul_inv, Units.val_mul, map_mul, Units.val_inv_eq_inv_val,
        conjInv _ (Tn.rightOrder _)]
    · rw [if_neg (Ne.symm hc), if_neg hc, map_zero]
  · obtain ⟨h, law⟩ := momL n
    refine frameInputs_of_law _ h fun a s => ?_
    have eq := fun s => SymPlGH.Structure.Cross.shoreProfile_eq_gridMoment Lx coordL leftLabel
      leftWord readL (Tn.shoreMomentGauge false) n a s
    change shoreProfile leftLabel leftWord (Tn.shoreMomentGauge false ∘ Lx) n a s =
      shoreProfile leftLabel leftWord (Tn.shoreMomentGauge false ∘ Lx) n a 0 * chi h s
    refine (eq s).trans ((law a _).trans ?_)
    rw [SymPlGH.Structure.Cross.character_wordToCube, ← SymPlGH.Structure.Cross.wordToCube_zero]
    congr 1
    exact (eq 0).symm
  · obtain ⟨h, law⟩ := momR n
    refine frameInputs_of_law _ h fun a s => ?_
    have eq := fun s => SymPlGH.Structure.Cross.shoreProfile_eq_gridMoment Ry coordR rightLabel
      rightWord readR (Tn.shoreMomentGauge true) n a s
    have conjProfile : ∀ s, shoreProfile rightLabel rightWord θ' n a s =
        conj (shoreProfile rightLabel rightWord (Tn.shoreMomentGauge true ∘ Ry) n a s) := by
      intro s
      unfold shoreProfile
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_pow]
      show e (Tn.right (Ry y) : Qbar) ^ n = (starRingEnd ℂ) (star (e (Tn.right (Ry y) : Qbar))) ^ n
      rw [Complex.star_def, Complex.conj_conj]
    change shoreProfile rightLabel rightWord θ' n a s =
      shoreProfile rightLabel rightWord θ' n a 0 * chi h s
    rw [conjProfile, conjProfile]
    refine (congrArg conj ((eq s).trans (law a _))).trans ?_
    rw [map_mul, Complex.conj_ofReal, SymPlGH.Structure.Cross.character_wordToCube,
      ← SymPlGH.Structure.Cross.wordToCube_zero]
    congr 1
    exact congrArg conj (eq 0).symm

end Core

section Relabel

/-- A second numbering of the fibres of a surjective labelling. -/
theorem exists_index_renumbering {X : Type*} {m : ℕ} (L a : X → Fin m) (onto : Function.Surjective L)
    (same : ∀ x x', a x = a x' ↔ L x = L x') : ∃ π : Fin m ≃ Fin m, ∀ x, a x = π (L x) := by
  choose sec hsec using onto
  have inj : Function.Injective (fun i => a (sec i)) := by
    intro i j h
    have := (same _ _).mp h
    rwa [hsec, hsec] at this
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), fun x => ?_⟩
  change a x = a (sec (L x))
  exact (same _ _).mpr (hsec (L x)).symm

/-- The probe conclusions are invariant under a renumbering of the indices. -/
theorem frameInputs_comp {m e : ℕ} {f : Fin m → Word e → ℂ} (H : FrameInputs f)
    (π : Fin m ≃ Fin m) : FrameInputs (fun i => f (π i)) where
  first a ha := H.first (π a) ha
  second := by
    obtain ⟨c, α, β, h⟩ := H.second
    exact ⟨c, α, β, fun s u => (Equiv.sum_comp π (fun a => f a s * conj (f a u))).trans (h s u)⟩
  cap := by
    obtain ⟨r, hr0, hr1, h⟩ := H.cap
    exact ⟨r, hr0, hr1, fun a a' => h (π a) (π a')⟩

theorem shoreProfile_relabel {l m e : ℕ} (L a : Fin l → Fin m) (word : Fin l → Word e)
    (phase : Fin l → ℂ) (π : Fin m ≃ Fin m) (h : ∀ x, a x = π (L x)) (n : ℕ) :
    shoreProfile a word phase n = fun i => shoreProfile L word phase n (π.symm i) := by
  funext i s
  unfold shoreProfile
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  rw [h x, Equiv.eq_symm_apply]

theorem gridFactor_cubeWord_eq {K : Type} [Field K] {d : ℕ} (κ : Fin d → K) (c c' : Cube d) :
    gridFactor κ (cubeWord c) (cubeWord c') = cubeCoordinateProduct κ c c' := by
  unfold cubeCoordinateProduct gridFactor
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : c i = c' i
  · rw [if_pos h, if_pos ((SymPlGH.Structure.Cross.cubeWord_apply_eq_iff c c' i).mpr h)]
  · rw [if_neg h, if_neg fun e => h ((SymPlGH.Structure.Cross.cubeWord_apply_eq_iff c c' i).mp e)]

theorem cubeWord_inj {d : ℕ} (c c' : Cube d) : cubeWord c = cubeWord c' ↔ c = c' := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
  exact (SymPlGH.Structure.Cross.cubeWord_apply_eq_iff c c' i).mp (congrFun h i)

end Relabel

section Scaling

private theorem unitPhase_mul_pos {s : ℝ} (hs : 0 < s) (a : ℂ) :
    unitPhase ((s : ℂ) * a) = unitPhase a := by
  unfold unitPhase
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  by_cases ha : a = 0
  · simp [ha]
  · have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
    push_cast
    field_simp

private theorem unitPhase_real_pos {t : ℝ} (ht : 0 < t) : unitPhase (t : ℂ) = 1 := by
  unfold unitPhase
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact div_self (by exact_mod_cast ht.ne')

private theorem transpose_conj_mul_apply {X Y : Type*} [Fintype X] (M : Matrix X Y ℂ) (y y' : Y) :
    (Mᵀ * M.map (starRingEnd ℂ)) y y' = (Mᴴ * M) y' y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem gram_self_real {X Y : Type*} [Fintype Y] (M : Matrix X Y ℂ) (x : X) :
    (M * Mᴴ) x x = ((∑ y, Complex.normSq (M x y) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj]
  push_cast; rfl

private theorem gram_self_real' {X Y : Type*} [Fintype X] (M : Matrix X Y ℂ) (y : Y) :
    (Mᴴ * M) y y = ((∑ x, Complex.normSq (M x y) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, mul_comm _ (M _ y),
    Complex.mul_conj]
  push_cast; rfl

private theorem gram_self_pos {X Y : Type*} [Fintype Y] (M : Matrix X Y ℂ) (x : X) {y : Y}
    (h : M x y ≠ 0) : 0 < ∑ y, Complex.normSq (M x y) :=
  lt_of_lt_of_le (Complex.normSq_pos.mpr h)
    (Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (M x y)) (Finset.mem_univ y))

private theorem gram_self_pos' {X Y : Type*} [Fintype X] (M : Matrix X Y ℂ) (y : Y) {x : X}
    (h : M x y ≠ 0) : 0 < ∑ x, Complex.normSq (M x y) :=
  lt_of_lt_of_le (Complex.normSq_pos.mpr h)
    (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (M x y)) (Finset.mem_univ x))

private theorem gram_smul_ {m n : Type*} [Fintype n] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M) * (k • M)ᴴ = ((‖k‖ ^ 2 : ℝ) : ℂ) • (M * Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj']
  push_cast
  rfl

private theorem gram_smul_' {m n : Type*} [Fintype m] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M)ᴴ * (k • M) = ((‖k‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    mul_comm, Complex.mul_conj']
  push_cast
  rfl

end Scaling

section Main

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open Classical in
/-- **Separation (Theorem 22.8)** with the bit vectors of Lemma 21.3, with the probe
conclusions on both sides. The phased presentation `D` of `c⁻¹ B` has a monomial
parametrisation `exponent` of its Ising torus, and `B(z)` is the block deformed along it. Let
`leftBits`, `rightBits` be any bijections of the twin classes with `[m] × 𝔽₂^e` with the
conclusions of Lemma 21.3 (`IsingProductBits`, `PrimeSampleBits`), with the bit vectors
`s(x)`, `s'(y)`; let `X` be any data of Lemma 22.4 for `B(z)`, with the sample `z₀`; and let
`a`, `a'` be any numberings by `[m]` of the Gram classes of `B(z₀)` and of `B(z₀)*`. Then
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}` with `λ ≠ 0`, roots of unity
`θ`, `θ'`, a Hadamard matrix `H` of order `m` with root-of-unity entries, couplings different
from `0, ±1`, and each pair (index, bit vector) carried by `t > 0` colours on the left and
`t' > 0` on the right; the phases are the Gram phases at `z₀`; and the moments of the phases
satisfy the probe conclusions at every degree on both sides. -/
theorem separation_bits_probes (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K) (g : ℕ)
      (exponent : Fin l → Fin r → Fin g → ℤ),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
        ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      (∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits) ∧
      (∀ avoid : MvPolynomial (Fin g) ℂ, avoid ≠ 0 →
        Nonempty (FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid)) ∧
      ∀ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits → PrimeSampleBits D exponent leftBits rightBits →
        ∀ (avoid : MvPolynomial (Fin g) ℂ)
          (X : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid),
        (∃ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') ∧
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y')) ∧
        ∀ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') →
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') →
          ∃ (scale : ℂ) (θ : Fin l → ℂ) (θ' : Fin r → ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
            (κ : Fin e → ℂ) (t t' : ℕ),
            scale ≠ 0 ∧ (∀ x, IsTorsion (θ x)) ∧ (∀ y, IsTorsion (θ' y)) ∧
            (∀ i j, IsTorsion (H i j)) ∧ H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
            (∀ j, κ j ≠ 0 ∧ κ j ≠ 1 ∧ κ j ≠ -1) ∧
            (∀ x y, complexTable F B x y = scale * θ x * θ' y * H (a x) (a' y) *
              cubeCoordinateProduct κ
                (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2
                (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) ∧
            0 < t ∧ 0 < t' ∧
            (∀ i (σ : Cube e), Fintype.card {x // a x = i ∧
              (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2 = σ} = t) ∧
            (∀ i (σ : Cube e), Fintype.card {y // a' y = i ∧
              (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2 = σ} = t') ∧
            (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
                (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
              if a x = a x' then θ x * starRingEnd ℂ (θ x') else 0) ∧
            (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
                (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
              if a' y = a' y' then θ' y * starRingEnd ℂ (θ' y') else 0) ∧
            (∀ n, FrameInputs (shoreProfile a
              (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ n)) ∧
            (∀ n, FrameInputs (shoreProfile a'
              (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2)
                θ' n)) := by
  have lpos := lifted.1
  have rpos := lifted.2.1
  obtain ⟨q, D, c, hc, hOrig, hBlock, reduced, coreNe, inv, phaseOrder⟩ :=
    SymPlGH.Structure.Cross.exists_twinPhaseData lifted
  have notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation := by
    rw [hOrig]
    exact SymPlGH.Structure.Cross.not_hard_scaled c⁻¹ (inv_ne_zero hc) notHard
  obtain ⟨g, m₀, n₀, d, left, right, base, parameter, complete⟩ :=
    D.exists_actualCrossLaurentExponents lpos rpos reduced coreNe notHardD
  let exponent := pureGridLaurentExponent left right base parameter
  let _ : Nonempty (Fin l) := ⟨⟨0, lpos⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0, rpos⟩⟩
  let Lx : Fin l ≃ crossDomains l r 0 := leftDomainEquiv l r
  let Ry : Fin r ≃ crossDomains l r 1 := rightDomainEquiv l r
  have : Nonempty (crossDomains l r 0) := ⟨Lx ⟨0, lpos⟩⟩
  have : Nonempty (crossDomains l r 1) := ⟨Ry ⟨0, rpos⟩⟩
  let k := F.complexEmbedding c
  have hk : k ≠ 0 := (map_ne_zero _).mpr hc
  refine ⟨q, D, c, g, exponent, hc, hBlock, complete,
    exists_bits_of_parametrisation lpos rpos reduced coreNe inv notHardD complete,
    fun avoid avoidLive => ?_, ?_⟩
  · have legal (z : Fin g → Qbarˣ) : D.RespectsActualCrossRelations (laurentDresser exponent z) :=
      (complete _).mpr ⟨z, rfl⟩
    obtain ⟨X⟩ := nonempty_fixedTopProjections D exponent legal reduced coreNe inv notHardD
      avoid avoidLive
    have family : (fun z => k • D.dressedLaurentFamily exponent z) =
        deformedBlock (complexTable F B) exponent := by
      funext z
      rw [dressedLaurentFamily_eq_smul D hBlock, smul_smul, mul_inv_cancel₀ hk, one_smul]
    exact ⟨family ▸ X.smul hk⟩
  intro e m leftBits rightBits torus primes avoid X'
  have rational := rationalBits_of_primeSamples complete primes
  have family : (fun z => k⁻¹ • deformedBlock (complexTable F B) exponent z) =
      D.dressedLaurentFamily exponent := by
    funext z
    rw [dressedLaurentFamily_eq_smul D hBlock]
  let X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid :=
    family ▸ X'.smul (inv_ne_zero hk)
  have sample : X.z₀ = X'.z₀ := (FixedTopProjections.transport_z₀ family _).trans rfl
  let M := deformedBlock (complexTable F B) exponent X'.z₀
  let A := D.dressedLaurentFamily exponent X.z₀
  have scaled : A = k⁻¹ • M := by
    change D.dressedLaurentFamily exponent X.z₀ = _
    rw [sample]
    exact dressedLaurentFamily_eq_smul D hBlock exponent X'.z₀
  have kpos : (0 : ℝ) < ‖k⁻¹‖ ^ 2 := pow_pos (norm_pos_iff.mpr (inv_ne_zero hk)) 2
  have sLive : ((‖k⁻¹‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr kpos.ne'
  -- the Gram supports of `M` from those of `A`
  have supportL : ∀ x x', (A * Aᴴ) x x' ≠ 0 ↔ (M * Mᴴ) x x' ≠ 0 := by
    intro x x'
    rw [scaled, gram_smul_, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
    exact and_iff_right sLive
  have supportR : ∀ y y', (Aᴴ * A) y y' ≠ 0 ↔ (Mᴴ * Mᴴᴴ) y y' ≠ 0 := by
    intro y y'
    rw [scaled, gram_smul_', Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff,
      Matrix.conjTranspose_conjTranspose]
    exact and_iff_right sLive
  by_cases small : l ≤ 1 ∧ r ≤ 1
  · obtain rfl : l = 1 := by omega
    obtain rfl : r = 1 := by omega
    have qle : Fintype.card (Fin q) ≤ 1 := by
      have := Fintype.card_le_of_surjective _ (D.quotientClass_surjective reduced 0)
      rwa [card_leftDomain] at this
    have qpos : 0 < Fintype.card (Fin q) :=
      Fintype.card_pos_iff.mpr ⟨D.quotientClass (Lx 0).val⟩
    have size := Fintype.card_congr leftBits
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at size
    rw [Fintype.card_fin] at qle qpos
    have hm : m = 1 := by
      have : m * 2 ^ e = 1 := by omega
      exact Nat.eq_one_of_mul_eq_one_right this
    have he : e = 0 := by
      have h2 : 2 ^ e = 1 := by subst hm; omega
      exact (Nat.pow_eq_one.mp h2).resolve_left (by norm_num)
    subst hm he
    refine ⟨⟨fun _ => 0, fun _ => 0, fun x x' => ?_, fun y y' => ?_⟩, fun a a' ha ha' => ?_⟩
    · rw [Subsingleton.elim x' x]
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    · rw [Subsingleton.elim y' y]
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    have entryNe (x : Fin 1) (y : Fin 1) : M x y ≠ 0 := by
      simp only [M, deformedBlock, Matrix.of_apply]
      refine mul_ne_zero (lifted.2.2.1 x y) (Finset.prod_ne_zero_iff.mpr fun t _ => ?_)
      exact zpow_ne_zero _ (X'.live X'.z₀ X'.mem t)
    have one_torsion : IsTorsion (1 : ℂ) := ⟨1, one_pos, one_pow 1⟩
    have card1 : ∀ (P : Fin 1 → Prop) [DecidablePred P], P 0 → Fintype.card {x // P x} = 1 := by
      intro P _ h
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, h⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    refine ⟨complexTable F B 0 0, fun _ => 1, fun _ => 1, Matrix.of fun _ _ => 1, fun j => Fin.elim0 j, 1, 1,
      lifted.2.2.1 0 0, fun _ => one_torsion, fun _ => one_torsion, fun _ _ => one_torsion, ?_,
      fun j => Fin.elim0 j, fun x y => ?_, one_pos, one_pos,
      fun i σ => card1 _ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun i σ => card1 _ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun x x' => ?_, fun y y' => ?_, fun n => ?_, fun n => ?_⟩
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply, Matrix.of_apply]
    · rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      simp [cubeCoordinateProduct]
    · rw [Subsingleton.elim x' x, if_pos rfl, one_mul, map_one, gram_self_real M x]
      exact unitPhase_real_pos (gram_self_pos M x (entryNe x 0))
    · rw [Subsingleton.elim y' y, if_pos rfl, one_mul, map_one, transpose_conj_mul_apply,
        gram_self_real' M y]
      exact unitPhase_real_pos (gram_self_pos' M y (entryNe 0 y))
    · exact frameInputs_of_law _ (fun _ => false) fun _ s => by
        rw [Subsingleton.elim s 0, chi_zero, mul_one]
    · exact frameInputs_of_law _ (fun _ => false) fun _ s => by
        rw [Subsingleton.elim s 0, chi_zero, mul_one]
  obtain ⟨shore, large⟩ : ∃ shore : Fin 2, 1 < Fintype.card (crossDomains l r shore) := by
    rcases not_and_or.mp small with hl | hr
    · exact ⟨0, by rw [card_leftDomain]; omega⟩
    · exact ⟨1, by rw [card_rightDomain]; omega⟩
  obtain ⟨G₀, w, hseed, hw⟩ := exists_sampleCoreGridFrame D large left right base parameter
    complete reduced coreNe inv notHardD X
  let G := bitsFrame torus G₀ reduced coreNe rational
  have countG : G.count = m := rfl
  have dimG : G.dimension = e := rfl
  have atSeed : A = D.numberedDressedMatrix G.seed := by
    change D.dressedLaurentFamily exponent X.z₀ = D.numberedDressedMatrix G₀.seed
    rw [hseed, ← D.dressedLaurentFamily_exact, hw]
  obtain ⟨scale, θ, θ', H, κ, t, t', hs, hθ, hθ', hH, hHad, hκ, hentry, ht, ht', cardL, cardR,
    gramL, gramR, phL, phR, frL, frR⟩ :=
    factorisation_of_frame D hc hBlock reduced coreNe phaseOrder notHardD G A atSeed
  change Matrix (Fin m) (Fin m) ℂ at H
  change Fin e → ℂ at κ
  let L : Fin l → Fin m := fun x => (G.leftCoordinate (Lx x)).1
  let L' : Fin r → Fin m := fun y => (G.rightCoordinate (Ry y)).1
  have supL : ∀ x x', SameGramClass M x x' ↔ L x = L x' :=
    sameGramClass_iff_of_support M L (fun u v => ((gramL u v).trans (supportL u v)).symm)
  have supR : ∀ y y', SameGramClass Mᴴ y y' ↔ L' y = L' y' :=
    sameGramClass_iff_of_support Mᴴ L' (fun u v => ((gramR u v).trans (supportR u v)).symm)
  refine ⟨⟨L, L', fun x x' => (supL x x').symm, fun y y' => (supR y y').symm⟩,
    fun a a' ha ha' => ?_⟩
  have sameL : ∀ x x', a x = a x' ↔ L x = L x' := fun x x' => (ha x x').trans (supL x x')
  have sameR : ∀ y y', a' y = a' y' ↔ L' y = L' y' := fun y y' => (ha' y y').trans (supR y y')
  have ontoL : Function.Surjective L := by
    intro i
    have := cardL i 0
    have pos : 0 < Nat.card {x // L x = i ∧
        cubeWord (G.leftCoordinate (leftDomainEquiv l r x)).2 = 0} := this ▸ ht
    obtain ⟨⟨x, hx, -⟩⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨x, hx⟩
  have ontoR : Function.Surjective L' := by
    intro i
    have := cardR i 0
    have pos : 0 < Nat.card {y // L' y = i ∧
        cubeWord (G.rightCoordinate (rightDomainEquiv l r y)).2 = 0} := this ▸ ht'
    obtain ⟨⟨y, hy, -⟩⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨y, hy⟩
  obtain ⟨π, hπ⟩ := exists_index_renumbering L a ontoL sameL
  obtain ⟨π', hπ'⟩ := exists_index_renumbering L' a' ontoR sameR
  have backL : ∀ x, π.symm (a x) = L x := fun x => by rw [hπ x, Equiv.symm_apply_apply]
  have backR : ∀ y, π'.symm (a' y) = L' y := fun y => by rw [hπ' y, Equiv.symm_apply_apply]
  refine ⟨scale, θ, θ', H.submatrix π.symm π'.symm, κ, t, t', hs, hθ, hθ',
    fun i j => hH _ _, ?_, hκ, fun x y => ?_, ht, ht', fun i σ => ?_, fun i σ => ?_,
    fun x x' => ?_, fun y y' => ?_, fun n => ?_, fun n => ?_⟩
  · have h1 : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := hHad
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h1]
    ext i j
    simp [Matrix.one_apply]
  · have h1 : complexTable F B x y = scale * θ x * θ' y * H (L x) (L' y) *
        gridFactor κ (cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2)
          (cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) := hentry x y
    rw [h1, Matrix.submatrix_apply, backL, backR, gridFactor_cubeWord_eq]
  · have h1 : Nat.card {x // L x = π.symm i ∧
        cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2 = cubeWord σ} = t :=
      cardL (π.symm i) (cubeWord σ)
    rw [Fintype.card_eq_nat_card, ← h1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr
      (by rw [hπ x, Equiv.eq_symm_apply]) (cubeWord_inj _ _).symm)
  · have h1 : Nat.card {y // L' y = π'.symm i ∧
        cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2 = cubeWord σ} = t' :=
      cardR (π'.symm i) (cubeWord σ)
    rw [Fintype.card_eq_nat_card, ← h1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => and_congr
      (by rw [hπ' y, Equiv.eq_symm_apply]) (cubeWord_inj _ _).symm)
  · have h := phL x x'
    rw [scaled, gram_smul_, Matrix.smul_apply, smul_eq_mul, unitPhase_mul_pos kpos] at h
    rw [h]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((sameL x x').mpr h1) h2
    · exact absurd ((sameL x x').mp h2) h1
    · rfl
  · have h := phR y y'
    rw [scaled, gram_smul_', Matrix.smul_apply, smul_eq_mul, unitPhase_mul_pos kpos] at h
    rw [transpose_conj_mul_apply, h]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((sameR y y').mpr h1) h2
    · exact absurd ((sameR y y').mp h2) h1
    · rfl
  · rw [shoreProfile_relabel L a _ θ π hπ n]
    exact frameInputs_comp (frL n) π.symm
  · rw [shoreProfile_relabel L' a' _ θ' π' hπ' n]
    exact frameInputs_comp (frR n) π'.symm

open Classical in
/-- **Separation (Theorem 22.8)**, as printed. Let `B` be a lifted block (no zero entry, twins
differing by roots of unity, twin classes of one size on each side, invertible quotient by
twins, entry phases roots of unity up to one scalar) whose bipartite problem is not `#P`-hard.
Its phased presentation `D` of `c⁻¹ B` has a monomial parametrisation `exponent` of its Ising
torus, and `B(z)` is the block deformed along it; data of Lemma 21.3 for this parametrisation
and of Lemma 22.4 for `B(z)` exist. Take the bit vectors `s(x)`, `s'(y)` and the number `m` of
Lemma 21.3: any bijections `leftBits`, `rightBits` of the twin classes with `[m] × 𝔽₂^e` with
the conclusions of that lemma (`IsingProductBits`, `PrimeSampleBits`); and any sample `z₀` of
Lemma 22.4 (`X`). Then the Gram classes at `z₀` can be numbered by `[m]` on each side, and for
any such numbers `a(x)`, `a'(y)`,
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}`, where `λ` is a nonzero
number, `θ`, `θ'` are roots of unity, `H` is a Hadamard matrix of order `m` with root-of-unity
entries, each `κ_j` is different from `0, ±1`, and each pair (index, bit vector) is carried by
`t > 0` colours on the left and `t' > 0` on the right. The phases are the Gram phases at `z₀`:
on their supports `B(z₀) B(z₀)*` has the phase `[a(x) = a(x')] θ_x conj θ_x'` and
`B(z₀)ᵀ conj B(z₀)` has the phase `[a'(y) = a'(y')] θ'_y conj θ'_y'`. -/
theorem separation_bits_core (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K) (g : ℕ)
      (exponent : Fin l → Fin r → Fin g → ℤ),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
        ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      (∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits) ∧
      (∀ avoid : MvPolynomial (Fin g) ℂ, avoid ≠ 0 →
        Nonempty (FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid)) ∧
      ∀ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits → PrimeSampleBits D exponent leftBits rightBits →
        ∀ (avoid : MvPolynomial (Fin g) ℂ)
          (X : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid),
        (∃ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') ∧
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y')) ∧
        ∀ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') →
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') →
          ∃ (scale : ℂ) (θ : Fin l → ℂ) (θ' : Fin r → ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
            (κ : Fin e → ℂ) (t t' : ℕ),
            scale ≠ 0 ∧ (∀ x, IsTorsion (θ x)) ∧ (∀ y, IsTorsion (θ' y)) ∧
            (∀ i j, IsTorsion (H i j)) ∧ H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
            (∀ j, κ j ≠ 0 ∧ κ j ≠ 1 ∧ κ j ≠ -1) ∧
            (∀ x y, complexTable F B x y = scale * θ x * θ' y * H (a x) (a' y) *
              cubeCoordinateProduct κ
                (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2
                (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) ∧
            0 < t ∧ 0 < t' ∧
            (∀ i (σ : Cube e), Fintype.card {x // a x = i ∧
              (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2 = σ} = t) ∧
            (∀ i (σ : Cube e), Fintype.card {y // a' y = i ∧
              (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2 = σ} = t') ∧
            (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
                (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
              if a x = a x' then θ x * starRingEnd ℂ (θ x') else 0) ∧
            (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
                (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
              if a' y = a' y' then θ' y * starRingEnd ℂ (θ' y') else 0) := by
  obtain ⟨q, D, c, g, exponent, hc, hBlock, complete, bits, samples, rest⟩ :=
    separation_bits_probes lifted notHard
  refine ⟨q, D, c, g, exponent, hc, hBlock, complete, bits, samples, ?_⟩
  intro e m leftBits rightBits torus primes avoid X
  refine ⟨(rest e m leftBits rightBits torus primes avoid X).1, fun a a' ha ha' => ?_⟩
  obtain ⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, frL,
    frR⟩ := (rest e m leftBits rightBits torus primes avoid X).2 a a' ha ha'
  exact ⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Main

end SeparationBits

end SymPlGH.Paper
