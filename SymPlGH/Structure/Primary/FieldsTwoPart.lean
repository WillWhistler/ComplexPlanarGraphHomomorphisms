module

public import SymPlGH.Structure.Primary.MomentLaws
public import SymPlGH.Problem.Odd.OddSectionFiniteFourCycle

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two-power part of a moment from finite rays of its four-cycle chains

See Section 10. Fix the two-power label `x` of a moment `w` and read its
`oddPeriod`-th power `g(a) = w(a,x)^oddPeriod` on the odd coordinate, a two-power
root of unity on the support and zero off it. Section 10 shows that the operator `L`
of Lemma 10.3 (here `weightedHadamardKernel` of the character chart with weight
`g`) has finite rays in all its plane networks; the networks used here are the
series chains of the four-cycle `L ∘ L̄` (`characterFourCycle`), which are legal
in the sense of Lemma 10.3 (every inner vertex meets one `L` and one `L̄` on each
side). `twoPrimaryPhase_eq_of_finite_fourCycle_on_coset` turns
finitely many rays of these chains into constancy of `g` on its odd support
coset, which is the `twoPart` law of `MomentLaws`.

* `FourCycleRays χ g`: the series powers of the four-cycle of `g` have finitely
  many rays.
* `phase_eq_of_fourCycleRays`: on an odd group, a root-or-zero table with coset
  support whose `o`-th power has finite four-cycle rays has constant `o`-th power
  on its support.
* `TwoPartRays`: the four-cycle hypothesis at every normalized moment, every
  two-power label and both shores.
* `twoPart_of_rays`: the `twoPart` field of `MomentLaws` from `TwoPartRays` and the
  support laws of Lemma 10.2.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH
open scoped Classical Matrix BigOperators

/-- The series powers of the four-cycle `L ∘ L̄` of a weight on a character chart have
finitely many rays (for Lemma 10.5). -/
def FourCycleRays {J : Type} [CommGroup J] [Fintype J] (χ : J → J →* ℂˣ) (g : J → ℂ) : Prop :=
  (projectiveRay ℂ '' Set.range (fun k : ℕ => characterFourCycle χ g ^ (k + 1))).Finite

/-- Lemma 10.5 on one section: a table whose nonzero values are roots of
order dividing `o 2^t` (`o` odd), with empty or coset support in an odd group, has
constant `o`-th power on its support once the four-cycle of its `o`-th power has
finitely many rays. -/
theorem phase_eq_of_fourCycleRays {J : Type} [CommGroup J] [Fintype J]
    (χ : J → J →* ℂˣ) (hadamard : (characterColumns χ).IsHadamard)
    (odd : Odd (Fintype.card J)) (f : J → ℂ) {o t : ℕ} (oOdd : Odd o)
    (roots : ∀ a, f a = 0 ∨ f a ^ (o * 2 ^ t) = 1)
    (coset : (∀ a, f a = 0) ∨ ∃ a₀ : J, ∃ H : Subgroup J, ∀ a, f a ≠ 0 ↔ a₀⁻¹ * a ∈ H)
    (rays : FourCycleRays χ (fun a => f a ^ o)) :
    ∀ a b, f a ≠ 0 → f b ≠ 0 → f a ^ o = f b ^ o := by
  rcases coset with zero | ⟨a₀, H, hH⟩
  · exact fun a _ ha => absurd (zero a) ha
  let S : Finset J := Finset.univ.filter fun a => f a ≠ 0
  have memS (a : J) : a ∈ S ↔ f a ≠ 0 := by simp [S]
  let _ : Fintype H := Fintype.ofFinite H
  have oddH : Odd (Fintype.card H) := by
    have dvd : Nat.card H ∣ Nat.card J := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at dvd
    exact odd.of_dvd_nat dvd
  have constant := twoPrimaryPhase_eq_of_finite_fourCycle_on_coset χ hadamard S a₀ H oddH
    (fun a => (memS a).trans (hH a)) t (fun a => f a ^ o)
    (fun a ha => by
      have live := (memS a).mp ha
      rw [← pow_mul]
      exact (roots a).resolve_left live)
    (fun a ha => by
      have zero : f a = 0 := by
        by_contra live
        exact ha ((memS a).mpr live)
      rw [zero, zero_pow oOdd.pos.ne'])
    rays
  exact fun a b ha hb => constant a b ((memS a).mpr ha) ((memS b).mpr hb)

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G] [Fintype G]
  (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))

/-- The character chart of the row group: column `j` is the character with index
`oddRows.symm j`. -/
def rowChart (j : G) : G →* ℂˣ := oddColumns (oddRows.symm j)

/-- The character chart of the dual group: column `j` evaluates at the point with
index `oddColumns.symm j`. -/
def columnChart (j : G →* ℂˣ) : (G →* ℂˣ) →* ℂˣ where
  toFun x := x (oddRows (oddColumns.symm j))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The hypothesis of Lemma 10.5 read from Lemma 10.3: at every normalized moment,
every two-power label and on both shores, the four-cycle of the `oddPeriod`-th power
of the moment on the odd coordinate has finitely many series rays. -/
def TwoPartRays (oddPeriod : ℕ) : Prop :=
  (∀ (d : ℕ) (x : Fin n), FourCycleRays (rowChart oddRows oddColumns)
      (fun a => F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a, x))) ^ oddPeriod)) ∧
  ∀ (d : ℕ) (x : Fin n),
    let _ : Fintype (G →* ℂˣ) := Fintype.ofEquiv _ oddColumns
    FourCycleRays (columnChart oddRows oddColumns)
      (fun a => F.complexEmbedding (D.normalizedMomentAt true d (column.symm (oddColumns.symm a, x))) ^ oddPeriod)

/-- The row chart character columns form a Hadamard matrix. -/
theorem rowChart_hadamard {A : Matrix (Fin m) (Fin m) F.K}
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ)) :
    (characterColumns (rowChart oddRows oddColumns)).IsHadamard := by
  have align : (Matrix.of fun i j => F.complexEmbedding (A i j)).submatrix oddRows.symm oddRows.symm =
      characterColumns (rowChart oddRows oddColumns) := by
    ext x j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, read, Equiv.apply_symm_apply]
    rfl
  rw [← align]
  exact (Matrix.isHadamard_submatrix_equiv_iff _ _).mpr outerHadamard

/-- The column chart character columns form a Hadamard matrix. -/
theorem columnChart_hadamard [Fintype (G →* ℂˣ)] {A : Matrix (Fin m) (Fin m) F.K}
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ)) :
    (characterColumns (columnChart oddRows oddColumns)).IsHadamard := by
  have align : (Matrix.of fun i j => F.complexEmbedding (A i j)).submatrix oddColumns.symm oddColumns.symm =
      (characterColumns (columnChart oddRows oddColumns))ᵀ := by
    ext j x
    simp only [Matrix.submatrix_apply, Matrix.of_apply, read, Equiv.apply_symm_apply,
      Matrix.transpose_apply]
    rfl
  have transposed : ((characterColumns (columnChart oddRows oddColumns))ᵀ).IsHadamard :=
    align ▸ (Matrix.isHadamard_submatrix_equiv_iff _ _).mpr outerHadamard
  simpa only [Matrix.transpose_transpose] using transposed.transpose

/-- **The `twoPart` law of Lemma 10.5** from the four-cycle rays and the coset
laws of Lemma 10.2. -/
theorem twoPart_of_rays {A : Matrix (Fin m) (Fin m) F.K} {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod)
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (odd : Odd (Nat.card G))
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (leftCoset : ∀ d b, CosetSupport oddRows (fun a => D.normalizedMomentAt false d (row.symm (a, b))))
    (rightCoset : ∀ d b, CosetSupport oddColumns (fun a => D.normalizedMomentAt true d (column.symm (a, b))))
    (rays : TwoPartRays D row column oddRows oddColumns oddPeriod) :
    ∀ (side : Bool) (d : ℕ) (b : Fin n) (a a' : Fin m),
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ≠ 0 →
      D.normalizedMomentAt side d ((if side then column else row).symm (a', b)) ≠ 0 →
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ^ oddPeriod =
        D.normalizedMomentAt side d ((if side then column else row).symm (a', b)) ^ oddPeriod := by
  let ι := F.complexEmbedding
  have embedRoots (side : Bool) (d : ℕ) (i : Fin q) :
      ι (D.normalizedMomentAt side d i) = 0 ∨ ι (D.normalizedMomentAt side d i) ^ (oddPeriod * 2 ^ t) = 1 :=
    (roots side d i).imp (fun h => by rw [h, map_zero]) (fun h => by rw [← map_pow, h, map_one])
  have back {u v : F.K} (h : ι u ^ oddPeriod = ι v ^ oddPeriod) : u ^ oddPeriod = v ^ oddPeriod :=
    ι.injective (by rw [map_pow, map_pow, h])
  have liveι {u : F.K} (h : u ≠ 0) : ι u ≠ 0 := (map_ne_zero ι).mpr h
  intro side d b a a' ha ha'
  cases side
  · have oddJ : Odd (Fintype.card G) := by rwa [← Nat.card_eq_fintype_card]
    let f (z : G) := ι (D.normalizedMomentAt false d (row.symm (oddRows.symm z, b)))
    have coset := (leftCoset d b).embed ι
    have step := phase_eq_of_fourCycleRays (rowChart oddRows oddColumns)
      (rowChart_hadamard oddRows oddColumns outerHadamard read) oddJ f oddPeriodOdd
      (fun z => embedRoots false d _) coset (rays.1 d b) (oddRows a) (oddRows a')
      (by simpa [f] using liveι ha) (by simpa [f] using liveι ha')
    simp only [f, Equiv.symm_apply_apply] at step
    exact back step
  · let _ : Fintype (G →* ℂˣ) := Fintype.ofEquiv _ oddColumns
    have oddJ : Odd (Fintype.card (G →* ℂˣ)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr oddColumns, Nat.card_congr oddRows]
      exact odd
    let f (z : G →* ℂˣ) := ι (D.normalizedMomentAt true d (column.symm (oddColumns.symm z, b)))
    have coset := (rightCoset d b).embed ι
    have step := phase_eq_of_fourCycleRays (columnChart oddRows oddColumns)
      (by convert columnChart_hadamard oddRows oddColumns outerHadamard read) oddJ f oddPeriodOdd
      (fun z => embedRoots true d _) coset (rays.2 d b) (oddColumns a) (oddColumns a')
      (by simpa [f] using liveι ha) (by simpa [f] using liveι ha')
    simp only [f, Equiv.symm_apply_apply] at step
    exact back step

end SymPlGH.Structure.Primary
