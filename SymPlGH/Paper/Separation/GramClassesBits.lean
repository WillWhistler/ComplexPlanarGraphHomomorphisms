module

public import SymPlGH.Paper.BitVectors.SampleGrid
public import SymPlGH.Paper.Separation.GramClassIndex

/-!
# Lemma 22.7: Gram classes and bit vectors

The bit vectors of Lemma 21.3 are those of any component grid frame (`DressedCoreGridFrame`):
every point of the torus is an Ising product in them, and the quotient of the frame is one
whose parameters have squares different from `1`. The partition of the twin classes by bit
vectors does not depend on the frame: two classes carry the same bit vector exactly when
every point of the torus has equal rows (columns) at them (`leftBit_eq_iff_rows`,
`rightBit_eq_iff_columns`, `leftBit_eq_iff_of_frames`, `rightBit_eq_iff_of_frames`).

* `gramClasses_bitVectors`: Lemma 22.7. At the sample `z₀` of Lemma 22.4, and for the bit
  vectors of any frame, each Gram class contains one twin class for each bit vector and no
  more, and there are `m` Gram classes on each side, `m` the number of twin classes with a
  given bit vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

section Cube

theorem cubeCoordinateProduct_comm {K : Type} [CommMonoid K] {d : ℕ} (η : Fin d → K)
    (s u : Cube d) : cubeCoordinateProduct η s u = cubeCoordinateProduct η u s := by
  unfold cubeCoordinateProduct
  exact Finset.prod_congr rfl fun j _ => by simp only [eq_comm]

/-- In an Ising product whose parameters have squares different from `1`, two rows are equal
only for equal bit vectors. -/
theorem cube_eq_of_cubeCoordinateProduct_eq {K : Type} [Field K] {d : ℕ} (η : Fin d → K)
    (strict : ∀ h, η h ^ 2 ≠ 1) {s s' : Cube d}
    (rows : ∀ u, cubeCoordinateProduct η s u = cubeCoordinateProduct η s' u) : s = s' := by
  by_contra differ
  obtain ⟨h, hh⟩ := Function.ne_iff.mp differ
  let u := Function.update s h (!s h)
  have flipBool : s' h = !s h := by
    revert hh
    cases s h <;> cases s' h <;> simp
  have atS := rows s
  have atU := rows u
  have one : cubeCoordinateProduct η s s = 1 := by simp [cubeCoordinateProduct]
  have flipS : cubeCoordinateProduct η s u = η h := by
    unfold cubeCoordinateProduct
    rw [Finset.prod_eq_single h]
    · simp [u]
    · intro j _ ne
      simp [u, Function.update_of_ne ne]
    · intro absent
      exact absurd (Finset.mem_univ h) absent
  have split : cubeCoordinateProduct η s' s = η h * cubeCoordinateProduct η s' u := by
    unfold cubeCoordinateProduct
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ h),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ h)
        (fun j => if s' j = u j then 1 else η j)]
    have rest : ∏ j ∈ Finset.univ \ {h}, (if s' j = s j then 1 else η j) =
        ∏ j ∈ Finset.univ \ {h}, (if s' j = u j then 1 else η j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have ne : j ≠ h := by simpa using hj
      simp [u, Function.update_of_ne ne]
    rw [rest]
    simp [u, flipBool]
  rw [one] at atS
  rw [flipS] at atU
  have : η h ^ 2 = 1 := by
    rw [atS, split, ← atU]
    ring
  exact strict h this

end Cube

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- Two left colours carry the same bit vector of a frame exactly when every point of the torus
has equal rows at them. -/
theorem leftBit_eq_iff_rows (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (x x' : Dom 0) :
    (G.leftClass (D.quotientClass x.val)).2 = (G.leftClass (D.quotientClass x'.val)).2 ↔
      ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N →
        ∀ y : Dom 1, (N (x, y) : Qbar) = N (x', y) := by
  constructor
  · intro same N relations y
    obtain ⟨scale, parameter, grid⟩ := G.dressedGrid N relations
    rw [grid, grid, same]
  · intro rows
    apply cube_eq_of_cubeCoordinateProduct_eq (fun h => (G.parameter h : Qbar)) G.strict
    intro u
    let k := G.rightClass.symm ((G.leftClass (D.quotientClass x.val)).1, u)
    obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1 k
    have hy' : D.quotientClass y.val = k := hy
    have atY := rows G.quotient G.quotientRelations y
    rw [G.quotientGrid, G.quotientGrid, hy'] at atY
    simp only [k, Equiv.apply_symm_apply] at atY
    exact mul_left_cancel₀ G.scale.ne_zero atY

/-- Two right colours carry the same bit vector of a frame exactly when every point of the
torus has equal columns at them. -/
theorem rightBit_eq_iff_columns (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (y y' : Dom 1) :
    (G.rightClass (D.quotientClass y.val)).2 = (G.rightClass (D.quotientClass y'.val)).2 ↔
      ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N →
        ∀ x : Dom 0, (N (x, y) : Qbar) = N (x, y') := by
  constructor
  · intro same N relations x
    obtain ⟨scale, parameter, grid⟩ := G.dressedGrid N relations
    rw [grid, grid, same]
  · intro columns
    apply cube_eq_of_cubeCoordinateProduct_eq (fun h => (G.parameter h : Qbar)) G.strict
    intro u
    let k := G.leftClass.symm ((G.rightClass (D.quotientClass y.val)).1, u)
    obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0 k
    have hx' : D.quotientClass x.val = k := hx
    have atX := columns G.quotient G.quotientRelations x
    rw [G.quotientGrid, G.quotientGrid, hx'] at atX
    simp only [k, Equiv.apply_symm_apply] at atX
    rw [cubeCoordinateProduct_comm _ u, cubeCoordinateProduct_comm _ u] at atX
    exact mul_left_cancel₀ G.scale.ne_zero atX

/-- The partition of the twin classes of the left side by bit vectors is the same for any two
frames. -/
theorem leftBit_eq_iff_of_frames (G G' : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (k k' : Fin q) :
    (G.leftClass k).2 = (G.leftClass k').2 ↔ (G'.leftClass k).2 = (G'.leftClass k').2 := by
  obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0 k
  obtain ⟨x', hx'⟩ := D.quotientClass_surjective reduced 0 k'
  have read : D.quotientClass x.val = k := hx
  have read' : D.quotientClass x'.val = k' := hx'
  rw [← read, ← read', leftBit_eq_iff_rows D G reduced, leftBit_eq_iff_rows D G' reduced]

/-- The partition of the twin classes of the right side by bit vectors is the same for any two
frames. -/
theorem rightBit_eq_iff_of_frames (G G' : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (k k' : Fin q) :
    (G.rightClass k).2 = (G.rightClass k').2 ↔ (G'.rightClass k).2 = (G'.rightClass k').2 := by
  obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1 k
  obtain ⟨y', hy'⟩ := D.quotientClass_surjective reduced 1 k'
  have read : D.quotientClass y.val = k := hy
  have read' : D.quotientClass y'.val = k' := hy'
  rw [← read, ← read', rightBit_eq_iff_columns D G reduced, rightBit_eq_iff_columns D G' reduced]

local notation "GLeft(" N ")" => D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
local notation "GRight(" N ")" => exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N

set_option backward.isDefEq.respectTransparency false in
/-- **Lemma 22.7 (Gram classes and bit vectors).** Let the reduced zero-free block with
invertible quotient not be `#P`-hard, `z ↦ Π(z)` the monomial parametrisation of its torus
(in the grid form of Lemma 21.3), `B(z)` the block deformed along it, and `z₀` the sample of
Lemma 22.4 for `B(z)`. For the bit vectors `s(x)`, `s'(y)` of any frame of Lemma 21.3, each
Gram class of `B(z₀)` on the left contains, for each bit vector, a colour with that bit vector
(`∃ x'`), and two colours of one Gram class with the same bit vector are twins: so each Gram
class contains one twin class for each bit vector, and no more. Likewise on the right with
`B(z₀)*`. And there are `m` Gram classes on each side, `m` the number of twin classes with a
given bit vector in the frame: they are numbered bijectively by `Fin m`. -/
theorem gramClasses_bitVectors [Nonempty (Fin l)] [Nonempty (Fin r)] {g m n d : ℕ}
    (left : Fin l ≃ Fin m × Cube d) (right : Fin r ≃ Fin n × Cube d)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin d → Fin g → Multiplicative ℤ)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser (pureGridLaurentExponent left right base parameter) z)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial (Fin g) ℂ}
    (X : FixedTopProjections
      (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter)) avoid)
    (G : D.DressedCoreGridFrame) :
    (∀ (x : Fin l) (s : Cube G.dimension), ∃ x' : Fin l,
      SameGramClass (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀)
        x x' ∧
      (G.leftClass (D.quotientClass (leftDomainEquiv l r x').val)).2 = s) ∧
    (∀ x x' : Fin l,
      SameGramClass (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀)
        x x' →
      (G.leftClass (D.quotientClass (leftDomainEquiv l r x).val)).2 =
        (G.leftClass (D.quotientClass (leftDomainEquiv l r x').val)).2 →
      D.quotientClass (leftDomainEquiv l r x).val = D.quotientClass (leftDomainEquiv l r x').val) ∧
    (∀ (y : Fin r) (s : Cube G.dimension), ∃ y' : Fin r,
      SameGramClass
        (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀)ᴴ y y' ∧
      (G.rightClass (D.quotientClass (rightDomainEquiv l r y').val)).2 = s) ∧
    (∀ y y' : Fin r,
      SameGramClass
        (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀)ᴴ y y' →
      (G.rightClass (D.quotientClass (rightDomainEquiv l r y).val)).2 =
        (G.rightClass (D.quotientClass (rightDomainEquiv l r y').val)).2 →
      D.quotientClass (rightDomainEquiv l r y).val =
        D.quotientClass (rightDomainEquiv l r y').val) ∧
    (∃ index : Fin l → Fin G.count, Function.Surjective index ∧ ∀ x x' : Fin l,
      SameGramClass (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀)
        x x' ↔ index x = index x') ∧
    (∃ index : Fin r → Fin G.count, Function.Surjective index ∧ ∀ y y' : Fin r,
      SameGramClass
        (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀)ᴴ y y' ↔
        index y = index y') := by
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  let emb := qbarComplexEmbedding
  let _ : Nonempty (Dom 0) := ⟨e (Classical.choice inferInstance)⟩
  let _ : Nonempty (Dom 1) := ⟨f (Classical.choice inferInstance)⟩
  obtain ⟨G', w, hseed, hw⟩ :=
    exists_sampleGridFrame D left right base parameter complete reduced zeroFree invertible notHard X
  set M := D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀ with hM
  have atSeed : M = D.numberedDressedMatrix G'.seed := by
    rw [hM, hseed, ← D.dressedLaurentFamily_exact, hw]
  have leftGram (i i' : Fin l) : (M * Mᴴ) i i' = ((GLeft(G'.seed)).map emb) (e i) (e i') := by
    rw [atSeed, ← D.numberedDressedLeftGram_eq]
    rfl
  have rightGram (j j' : Fin r) : (Mᴴ * M) j j' = ((GRight(G'.seed)).map emb) (f j) (f j') := by
    have numbered :
        ((GRight(G'.seed)).map emb).submatrix f f =
          (D.numberedDressedMatrix G'.seed)ᴴ * D.numberedDressedMatrix G'.seed := by
      rw [Matrix.map_mul, exactCrossAdjoint_complex]
      rw [← Matrix.submatrix_mul_equiv _ _ f e f, ← Matrix.conjTranspose_submatrix]
      rfl
    rw [atSeed, ← numbered]
    rfl
  have leftSame (i i' : Fin l) : SameGramClass M i i' ↔
      (G'.leftClass (D.quotientClass (e i).val)).1 = (G'.leftClass (D.quotientClass (e i').val)).1 := by
    refine sameGramClass_iff_of_support M (fun i => (G'.leftClass (D.quotientClass (e i).val)).1)
      (fun a b => ?_) i i'
    rw [leftGram]
    rw [G'.leftComponent, G'.leftComponent]
    exact G'.leftChart.support _ _
  have rightSame (j j' : Fin r) : SameGramClass Mᴴ j j' ↔
      (G'.rightClass (D.quotientClass (f j).val)).1 =
        (G'.rightClass (D.quotientClass (f j').val)).1 := by
    refine sameGramClass_iff_of_support Mᴴ (fun j => (G'.rightClass (D.quotientClass (f j).val)).1)
      (fun a b => ?_) j j'
    rw [Matrix.conjTranspose_conjTranspose, rightGram]
    rw [G'.rightComponent, G'.rightComponent]
    exact G'.rightChart.support _ _
  have leftOf (k : Fin q) : ∃ i : Fin l, D.quotientClass (e i).val = k := by
    obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0 k
    exact ⟨e.symm x, by rw [Equiv.apply_symm_apply]; exact hx⟩
  have rightOf (k : Fin q) : ∃ j : Fin r, D.quotientClass (f j).val = k := by
    obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1 k
    exact ⟨f.symm y, by rw [Equiv.apply_symm_apply]; exact hy⟩
  have leftOnto (s : Cube G.dimension) : ∃ i : Fin l, (G.leftClass (D.quotientClass (e i).val)).2 = s := by
    obtain ⟨i, hi⟩ := leftOf (G.leftClass.symm ((G.leftClass (D.quotientClass (e (Classical.choice inferInstance)).val)).1, s))
    exact ⟨i, by rw [hi, Equiv.apply_symm_apply]⟩
  have rightOnto (s : Cube G.dimension) : ∃ j : Fin r, (G.rightClass (D.quotientClass (f j).val)).2 = s := by
    obtain ⟨j, hj⟩ := rightOf (G.rightClass.symm ((G.rightClass (D.quotientClass (f (Classical.choice inferInstance)).val)).1, s))
    exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩
  -- the twin classes are the pairs of a component at `z₀` and a bit vector of `G`
  let Φ (k : Fin q) : Fin G'.count × Cube G.dimension := ((G'.leftClass k).1, (G.leftClass k).2)
  have Φbij : Function.Bijective Φ := by
    constructor
    · intro k k' same
      have g1 : (G'.leftClass k).1 = (G'.leftClass k').1 := congrArg (fun p => p.1) same
      have g2 := (leftBit_eq_iff_of_frames D G G' reduced k k').mp (congrArg (fun p => p.2) same)
      exact G'.leftClass.injective (Prod.ext g1 g2)
    · rintro ⟨c, s⟩
      obtain ⟨i₀, hi₀⟩ := leftOnto s
      let k := G'.leftClass.symm (c, (G'.leftClass (D.quotientClass (e i₀).val)).2)
      refine ⟨k, Prod.ext (by simp [Φ, k]) ?_⟩
      change (G.leftClass k).2 = s
      rw [← hi₀]
      exact (leftBit_eq_iff_of_frames D G G' reduced _ _).mpr (by simp [k])
  have countEq : G'.count = G.count := by
    have one := Fintype.card_congr (Equiv.ofBijective Φ Φbij)
    have two := Fintype.card_congr G.leftClass
    simp only [Fintype.card_prod, Fintype.card_fin] at one two
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩) (one.symm.trans two)
  let rename := finCongr countEq
  refine ⟨fun i s => ?_, fun i i' same bits => ?_, fun j s => ?_, fun j j' same bits => ?_, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := leftOnto s
    let k := G'.leftClass.symm ((G'.leftClass (D.quotientClass (e i).val)).1,
      (G'.leftClass (D.quotientClass (e i₀).val)).2)
    obtain ⟨i', hi'⟩ := leftOf k
    refine ⟨i', (leftSame i i').mpr (by rw [hi']; simp [k]), ?_⟩
    change (G.leftClass (D.quotientClass (e i').val)).2 = s
    rw [hi', ← hi₀]
    exact (leftBit_eq_iff_of_frames D G G' reduced _ _).mpr (by simp [k])
  · exact G'.leftClass.injective (Prod.ext ((leftSame i i').mp same)
      ((leftBit_eq_iff_of_frames D G G' reduced _ _).mp bits))
  · obtain ⟨j₀, hj₀⟩ := rightOnto s
    let k := G'.rightClass.symm ((G'.rightClass (D.quotientClass (f j).val)).1,
      (G'.rightClass (D.quotientClass (f j₀).val)).2)
    obtain ⟨j', hj'⟩ := rightOf k
    refine ⟨j', (rightSame j j').mpr (by rw [hj']; simp [k]), ?_⟩
    change (G.rightClass (D.quotientClass (f j').val)).2 = s
    rw [hj', ← hj₀]
    exact (rightBit_eq_iff_of_frames D G G' reduced _ _).mpr (by simp [k])
  · exact G'.rightClass.injective (Prod.ext ((rightSame j j').mp same)
      ((rightBit_eq_iff_of_frames D G G' reduced _ _).mp bits))
  · refine ⟨fun i => rename (G'.leftClass (D.quotientClass (e i).val)).1, fun c => ?_,
      fun i i' => (leftSame i i').trans rename.injective.eq_iff.symm⟩
    obtain ⟨i, hi⟩ := leftOf (G'.leftClass.symm (rename.symm c, fun _ => false))
    exact ⟨i, by simp only [hi, Equiv.apply_symm_apply]⟩
  · refine ⟨fun j => rename (G'.rightClass (D.quotientClass (f j).val)).1, fun c => ?_,
      fun j j' => (rightSame j j').trans rename.injective.eq_iff.symm⟩
    obtain ⟨j, hj⟩ := rightOf (G'.rightClass.symm (rename.symm c, fun _ => false))
    exact ⟨j, by simp only [hj, Equiv.apply_symm_apply]⟩

end SymPlGH.Paper
