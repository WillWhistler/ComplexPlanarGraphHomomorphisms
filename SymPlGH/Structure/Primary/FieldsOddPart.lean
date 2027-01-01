module

public import SymPlGH.Structure.Primary.FieldSectionRays
public import SymPlGH.Problem.Odd.OddFieldLocalBlock
public import SymPlGH.Problem.RightSectionOddPhase
public import SymPlGH.Problem.Odd.OddFieldPrimePower

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd part of a moment

See Section 10. A nonconstant odd part of a column moment on its section at an odd
label gives, through the odd-field pipeline applied to the section palette, a
normalized even block whose finite anchored frames contradict its odd-prime square covariance
(`oddPart_column`). The finite rays of the section come from the field networks of
`finite_sectionRays`; the flatness of the support kernel comes from the same binary rays.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators Matrix

section Column

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (C : Fin n → Fin n → F.K) (column : Fin q ≃ Fin m × Fin n) (sector : Fin m)

/-- The section fields are the normalized right moments. -/
theorem sectionField_get (k : Fin (sectionPresentation D C column sector).rightFields.length) (j : Fin n) :
    (sectionPresentation D C column sector).rightFields.get k j =
      D.normalizedRightMoment (Fin.cast (by simp [sectionPresentation]) k) (column.symm (sector, j)) :=
  congrFun (Primary.get_of_eq_ofFn (fun k : Fin D.period => fun y => D.normalizedRightMoment k (column.symm (sector, y)))
    (sectionPresentation D C column sector).rightFields rfl k) j

/-- The mark of the moment of degree `d` in the section. -/
def sectionMark (d : ℕ) : Fin (sectionPresentation D C column sector).rightFields.length :=
  Fin.cast (by simp [sectionPresentation]) (D.degreeResidue d)

/-- The section mark of a degree reads the normalized moment at that degree. -/
theorem sectionMark_get (d : ℕ) (j : Fin n) :
    (sectionPresentation D C column sector).rightFields.get (sectionMark D C column sector d) j =
      D.normalizedMomentAt true d (column.symm (sector, j)) := by
  rw [sectionField_get]
  rfl

/-- A repeated section mark reads the normalized moment. -/
theorem sectionWord_read (d e : ℕ) (j : Fin n) :
    gradedProductTable (sectionPresentation D C column sector).rightFields
      (List.replicate e (sectionMark D C column sector d)) j =
      D.normalizedMomentAt true d (column.symm (sector, j)) ^ e := by
  rw [gradedProductTable_apply, List.map_replicate, List.prod_replicate, sectionMark_get]

/-- A section word repeated a multiple of `o` times has neutral grade. -/
theorem sectionWord_neutral {o : ℕ} (d e : ℕ) (he : o ∣ e) :
    ((List.replicate e (sectionMark D C column sector d)).map
      (sectionPalette D C column sector o).right_grade).sum ≡ 0 [MOD (sectionPalette D C column sector o).rightOrder] := by
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  exact (Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left o D.gradeOrder).trans (he.trans (dvd_mul_right e _))))

/-- Entries with torsion ratios have equal moduli where they are nonzero. -/
theorem flat_of_torsion {I : Type} (f : I → ℂ) (torsion : HasTorsionRatios f) (a b : I) (ha : f a ≠ 0)
    (hb : f b ≠ 0) : ‖f a‖ = ‖f b‖ := by
  obtain ⟨k, kpos, hk⟩ := (isOfFinOrder_iff_pow_eq_one).mp (torsion a b ha hb)
  have unit : ‖f a / f b‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hk kpos.ne'
  rw [norm_div] at unit
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hb)).mp unit

/-- **The odd part of a column moment is constant on its section at every odd label**
(Lemma 10.6). -/
theorem oddPart_column {A : Fin m → Fin m → F.K} {row : Fin q ≃ Fin m × Fin n} {oddPeriod t : ℕ}
    (oddPeriodOdd : Odd oddPeriod)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ oddPeriod = 1) (Croot : ∀ x y, C x y ^ (2 ^ t : ℕ) = 1)
    (hadamard : (Matrix.of fun x y => F.complexEmbedding (C x y)).IsHadamard)
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (divides : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite)
    (d : ℕ) (i j : Fin n)
    (hi : D.normalizedMomentAt true d (column.symm (sector, i)) ≠ 0)
    (hj : D.normalizedMomentAt true d (column.symm (sector, j)) ≠ 0) :
    D.normalizedMomentAt true d (column.symm (sector, i)) ^ (2 ^ t : ℕ) =
      D.normalizedMomentAt true d (column.symm (sector, j)) ^ (2 ^ t : ℕ) := by
  by_contra different
  let ι : (sectionPresentation D C column sector).field.K →+* ℂ := F.complexEmbedding
  let f (x : Fin n) := D.normalizedMomentAt true d (column.symm (sector, x))
  let R := sectionPalette D C column sector (2 ^ t)
  have hn : 0 < n := Fin.pos i
  have finiteR := finite_sectionRays D A C row column sector oddPeriodOdd split Aroot Croot outerHadamard
    divides hn finite
  obtain ⟨exponent, p, expPos, divides2, prime, pOdd, scale, _, phases, nonconstant⟩ :=
    exists_oddPrime_normalizedPower_of_phaseVariation f i hi t oddPeriod oddPeriodOdd
      (fun x => roots true d _) ⟨i, j, hi, hj, different⟩
  have dyadicPos : 0 < (2 ^ t : ℕ) := by positivity
  let period := oddPeriod * 2 ^ t * 2
  have wide : 2 ≤ period := by
    have : 1 ≤ oddPeriod * 2 ^ t := Nat.mul_pos oddPeriodOdd.pos dyadicPos
    omega
  have dyadicPeriod : (2 ^ t : ℕ) ∣ period := ⟨oddPeriod * 2, by ring⟩
  have orderPeriod : R.leftOrder ∣ period := (Nat.gcd_dvd_left _ _).trans dyadicPeriod
  have periodic : ∀ x y, ι ((sectionPresentation D C column sector).block x y) ^ period = 1 := by
    intro x y
    obtain ⟨c, hc⟩ := dyadicPeriod
    rw [hc, pow_mul, ← map_pow]
    change ι (C x y ^ (2 ^ t : ℕ)) ^ c = 1
    rw [Croot, map_one, one_pow]
  have key : ∀ (k : Fin (sectionPresentation D C column sector).rightFields.length) y,
      (sectionPresentation D C column sector).rightFields.get k y = 0 ∨
        (sectionPresentation D C column sector).rightFields.get k y ^ (oddPeriod * 2 ^ t) = 1 := by
    intro k y
    have hk : k.val < D.period := by
      have := k.is_lt
      simpa [sectionPresentation] using this
    have e : (sectionPresentation D C column sector).rightFields.get k y =
        D.normalizedMomentAt true k.val (column.symm (sector, y)) := by
      refine (sectionField_get D C column sector k y).trans ?_
      change _ = D.normalizedRightMoment (D.degreeResidue k.val) _
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt hk).symm
    rw [e]
    exact roots true k.val _
  have rootOrZero : ∀ k y, (sectionPresentation D C column sector).rightFields.get k y = 0 ∨
      (sectionPresentation D C column sector).rightFields.get k y ^ period = 1 := by
    intro k y
    rcases key k y with z | o
    · exact .inl z
    · right
      calc (sectionPresentation D C column sector).rightFields.get k y ^ period
          = ((sectionPresentation D C column sector).rightFields.get k y ^ (oddPeriod * 2 ^ t)) ^ 2 :=
            pow_mul _ _ _
        _ = 1 := by rw [o, one_pow]
  -- the weight of the odd-prime power and its support
  let v (x : Fin n) : ℂ := ι ((scale : F.K) * f x ^ exponent)
  let T : Finset (Fin n) := Finset.univ.filter fun x => f x ≠ 0
  have memT (x : Fin n) : x ∈ T ↔ f x ≠ 0 := by simp [T]
  have active : T.Nonempty := ⟨i, (memT i).mpr hi⟩
  have outside : ∀ x ∉ T, v x = 0 := by
    intro x hx
    have zero : f x = 0 := by
      by_contra live
      exact hx ((memT x).mpr live)
    simp only [v, zero, zero_pow expPos.ne', mul_zero, map_zero]
  have weightRoot : ∀ x : T, v x.val ^ p = 1 := by
    intro x
    simp only [v, ← map_pow, phases _ ((memT x.val).mp x.property), map_one]
  have variation : ∃ x y : T, v x.val ≠ v y.val := by
    obtain ⟨x, y, hx, hy, diff⟩ := nonconstant
    refine ⟨⟨x, (memT x).mpr hx⟩, ⟨y, (memT y).mpr hy⟩, fun equal => diff ?_⟩
    exact mul_left_cancel₀ scale.ne_zero (ι.injective equal)
  let scale' : ℂ := (ι (scale : F.K))⁻¹
  have scaleLive : scale' ≠ 0 := inv_ne_zero ((map_ne_zero ι).mpr scale.ne_zero)
  have source : ∀ x, ι (gradedProductTable (sectionPresentation D C column sector).rightFields
      (List.replicate exponent (sectionMark D C column sector d)) x) = scale' * v x := by
    intro x
    rw [sectionWord_read]
    simp only [v, scale', map_mul]
    rw [← mul_assoc, inv_mul_cancel₀ ((map_ne_zero ι).mpr scale.ne_zero), one_mul]
  -- flatness of the support kernel from the binary rays
  let w2 (x : Fin n) : ℂ := if x ∈ T then 1 else 0
  have source2 : ∀ x, ι (gradedProductTable (sectionPresentation D C column sector).rightFields
      (List.replicate (oddPeriod * 2 ^ t) (sectionMark D C column sector d)) x) = 1 * w2 x := by
    intro x
    rw [sectionWord_read, one_mul]
    rcases roots true d (column.symm (sector, x)) with zero | one
    · have : x ∉ T := fun h => (memT x).mp h zero
      simp only [w2, this, ite_false]
      change ι (f x ^ _) = 0
      rw [show f x = 0 from zero, zero_pow (Nat.mul_pos oddPeriodOdd.pos dyadicPos).ne', map_zero]
    · have live : f x ≠ 0 := by
        intro zero
        change f x ^ _ = 1 at one
        rw [zero, zero_pow (Nat.mul_pos oddPeriodOdd.pos dyadicPos).ne'] at one
        exact zero_ne_one one
      simp only [w2, (memT x).mpr live, ite_true]
      change ι (f x ^ _) = 1
      rw [show f x ^ (oddPeriod * 2 ^ t) = 1 from one, map_one]
  have tests := weightedKernel_and_cycleSquare_torsionRatios R ι period wide orderPeriod orderPeriod periodic
    (List.replicate (oddPeriod * 2 ^ t) (sectionMark D C column sector d))
    (sectionWord_neutral D C column sector d _ (dvd_mul_left _ _)) rootOrZero w2 1 one_ne_zero source2 finiteR
  have flat : let H : Matrix (Fin n) (Fin n) ℂ := fun x y => ι ((sectionPresentation D C column sector).block y x)
      let L := weightedHadamardKernel H (fun x => if x ∈ T then 1 else 0)
      ∀ a b c e, L a b ≠ 0 → L c e ≠ 0 → ‖L a b‖ = ‖L c e‖ := by
    intro H L a b c e hab hce
    have read (x y : Fin n) : L x y = ∑ j, w2 j * (ι ((sectionPresentation D C column sector).block x j) *
        star (ι ((sectionPresentation D C column sector).block y j))) := by
      exact weightedHadamardKernel_apply _ _ x y
    rw [read] at hab hce ⊢
    rw [read]
    exact flat_of_torsion _ tests.1 (a, b) (c, e) hab hce
  -- the even normalized block and its frames
  have hadC : Matrix.IsHadamard
      (fun x y => ι ((sectionPresentation D C column sector).block y x) : Matrix (Fin n) (Fin n) ℂ) :=
    hadamard.transpose
  have coreRoots : ∀ x y, ι ((sectionPresentation D C column sector).block x y) ^ (2 ^ t : ℕ) = 1 := by
    intro x y
    change ι (C x y) ^ (2 ^ t : ℕ) = 1
    rw [← map_pow, Croot, map_one]
  have degreePos : 0 < 2 ^ t * p := Nat.mul_pos dyadicPos prime.pos
  have grade : R.leftOrder ∣ 2 ^ t * p := (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
  have raw := exists_anchoredLocalBlocks_of_chargedOddField_withActions R ι t p prime pOdd hadC coreRoots
    period wide orderPeriod orderPeriod periodic (List.replicate exponent (sectionMark D C column sector d))
    (sectionWord_neutral D C column sector d exponent divides2) rootOrZero v scale' scaleLive source T active
    outside weightRoot variation flat (2 ^ t * p) grade (dvd_mul_right _ _) finiteR
  obtain ⟨_, _, B, M, _, positiveB, evenB, _, had, diagonal, rootsM, actions, frame⟩ := raw
  have : Fact p.Prime := ⟨prime⟩
  exact false_of_finiteRawType_oddFieldBlock_reindex F M (by simpa only [Fintype.card_coe] using positiveB)
    (by simpa only [Fintype.card_coe] using evenB) pOdd (2 ^ t * p) degreePos rootsM diagonal had actions
    (fun word => frame word finiteR)

end Column

end SymPlGH.Structure.Primary
