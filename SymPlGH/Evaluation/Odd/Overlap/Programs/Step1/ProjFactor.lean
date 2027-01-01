module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.Kernels

/-!
# Projected products factor over the blocks

Theorem 15.22.

For corners `c_i` over the positions of a word, the product of the corner projections
`⊗_i r_{c_i}`, `r_c = V_c V_c^*` (`Compress.projEntry`), applied to a product state is the product over
the blocks of the projected block spinors, with the Koszul sign of the word (`sum_projEntry_product`):
the projections are even, so the sign is unchanged on their support.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Corner Factor Compress
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {E : ExactFieldPresentation} {S S' : SiteAlphabet} {D : CornerData E S S'} {σ : E.K →+* E.K}

variable (D σ) in
/-- The projection of a corner on natural indices: `r_c(s, s') = ∑_a V_c(s, a) conj V_c(s', a)`. -/
def Kn (c : Fin S'.types) (s s' : ℕ) : E.K :=
  ∑ a ∈ Finset.range (S'.spin c), Vn D c s a * σ (Vn D c s' a)

/-- The nonzero entries of a corner kernel join indices of equal parity. -/
theorem parity_of_Kn (laws : CornerLaws D σ) (c : Fin S'.types) (s s' : ℕ) (hs : s < S.spin (D.base c))
    (hs' : s' < S.spin (D.base c)) (h : Kn D σ c s s' ≠ 0) :
    S.parity (D.base c) s = S.parity (D.base c) s' := by
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : Vn D c s a ≠ 0 := left_ne_zero_of_mul hne
  have h2 : Vn D c s' a ≠ 0 := fun z => right_ne_zero_of_mul hne (by rw [z, map_zero])
  have ha' := Finset.mem_range.mp ha
  rw [ResCorners.Vn_of_lt D c s a hs ha'] at h1
  rw [ResCorners.Vn_of_lt D c s' a hs' ha'] at h2
  rw [show s = (⟨s, hs⟩ : Fin _).val from rfl, laws.homog c _ _ h1,
    show s' = (⟨s', hs'⟩ : Fin _).val from rfl, laws.homog c _ _ h2]

/-- The projected entry at two assignments, through the corner kernels. -/
theorem projEntry_eq {word : List (Fin S.types)} (cz : ℕ → Fin S'.types) (x x' : Assignment word) :
    projEntry (D := D) (conj := σ) cz x x' = ∏ i : Fin word.length, Kn D σ (cz i) (letterAt x i) (letterAt x' i) :=
  rfl

/-- Assignments with a nonzero projected entry have equal parities at every position. -/
theorem parityAt_eq_of_projEntry (laws : CornerLaws D σ) {word : List (Fin S.types)} (cz : ℕ → Fin S'.types)
    (hbase : ∀ (p : ℕ) (hp : p < word.length), D.base (cz p) = word[p]) (x x' : Assignment word)
    (h : projEntry (D := D) (conj := σ) cz x x' ≠ 0) (p : ℕ) : parityAt x p = parityAt x' p := by
  by_cases hp : p < word.length
  · have hfac : Kn D σ (cz p) (letterAt x p) (letterAt x' p) ≠ 0 := by
      intro z
      apply h
      rw [projEntry_eq]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨p, hp⟩) z
    have hb := hbase p hp
    have hl : letterAt x p < S.spin (D.base (cz p)) := by
      rw [hb]; simp [letterAt, hp]
    have hl' : letterAt x' p < S.spin (D.base (cz p)) := by
      rw [hb]; simp [letterAt, hp]
    have := parity_of_Kn laws (cz p) _ _ hl hl' hfac
    rw [hb] at this
    simpa [parityAt, letterAt, hp] using this
  · simp [parityAt, hp]

/-- **The projected product factors over the blocks.** -/
theorem sum_projEntry_product (laws : CornerLaws D σ) (spinors : SpinorList E S) {word : List (Fin S.types)}
    (bl : List (Block spinors.size)) (cover : BlocksCover spinors word bl) (cz : ℕ → Fin S'.types)
    (hbase : ∀ (p : ℕ) (hp : p < word.length), D.base (cz p) = word[p]) (x : Assignment word) :
    ∑ x' : Assignment word, projEntry (D := D) (conj := σ) cz x x' * productValue spinors bl x' =
      signOf E (koszulExponent x (positions bl)) *
        (bl.map fun β => kerApply (spinors.sites β.1) (fun j => Kn D σ (cz (β.2.getD j 0)))
          (spinors.coeff β.1) (β.2.map (letterAt x))).prod := by
  have step1 : ∀ x' : Assignment word, projEntry (D := D) (conj := σ) cz x x' * productValue spinors bl x' =
      signOf E (koszulExponent x (positions bl)) * (projEntry (D := D) (conj := σ) cz x x' *
        (bl.map fun β => spinors.coeff β.1 (β.2.map (letterAt x'))).prod) := by
    intro x'
    by_cases hK : projEntry (D := D) (conj := σ) cz x x' = 0
    · simp [hK]
    · have hpar : parityAt x = parityAt x' := funext (parityAt_eq_of_projEntry laws cz hbase x x' hK)
      unfold productValue
      rw [koszulExponent_eq_kz, koszulExponent_eq_kz, hpar]
      ring
  simp only [step1, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have step2 : ∀ x' : Assignment word, projEntry (D := D) (conj := σ) cz x x' *
      (bl.map fun β => spinors.coeff β.1 (β.2.map (letterAt x'))).prod =
      (bl.map fun β => (∏ j ∈ Finset.range (spinors.sites β.1).length,
        Kn D σ (cz (β.2.getD j 0)) ((β.2.map (letterAt x)).getD j 0) ((β.2.map (letterAt x')).getD j 0)) *
          spinors.coeff β.1 (β.2.map (letterAt x'))).prod := by
    intro x'
    rw [projEntry_eq, prod_positions spinors bl cover (fun p => Kn D σ (cz p) (letterAt x p) (letterAt x' p)),
      ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun β hβ => ?_
    congr 1
    rw [list_prod_map_eq_range]
    have hlenβ : β.2.length = (spinors.sites β.1).length := by
      simpa using congrArg List.length (cover.1.2 β hβ)
    rw [hlenβ]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j < β.2.length := by rw [hlenβ]; exact Finset.mem_range.mp hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
      Option.map_some, Option.getD_some]
  simp only [step2]
  rw [Factor.sum_prod_blocks spinors bl cover
    (fun β ℓ => (∏ j ∈ Finset.range (spinors.sites β.1).length,
      Kn D σ (cz (β.2.getD j 0)) ((β.2.map (letterAt x)).getD j 0) (ℓ.getD j 0)) *
        spinors.coeff β.1 ℓ)]
  rfl

end Step1

end SymPlGH.Evaluation.Odd.Overlap
