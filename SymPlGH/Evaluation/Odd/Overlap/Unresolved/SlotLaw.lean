module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotSubAlphabet
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AssemblyDesign

/-!
# The law of a refinement after a change of basis of the factor spaces

See Section 15.

Changing the basis of every factor space by matrices `bb` that carry homogeneous vectors to
homogeneous vectors (new parities `P`) gives a new refinement (`changeRef`: the identification read
in the new bases) and new block spinors (`changeSp`). The transport of the new refinement is the
change of basis of the old transport (`transport_change`), and the law of the old refinement with
its Koszul signs gives the law of the new one (`law_change`): the change of basis of a product
state is the product of the changes of basis of its blocks, and on every nonzero term the parities
agree, so the Koszul signs agree. The identification of a site split is an isometry, even, with
algebraic entries (`SiteSplit.refinement_isometry`, `refinement_even`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace SlotChange

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open Structure
open scoped BigOperators ComplexOrder

/-! ## Index tuples and valid lists -/

/-- A spin index is determined by its list of entries. -/
theorem idxList_inj {S : SiteAlphabet} :
    ∀ {w : List (Fin S.types)} {a b : SpinIdx S w}, idxList a = idxList b → a = b
  | [], _, _, _ => rfl
  | _ :: _, a, b, h => by
    simp only [idxList, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (idxList_inj h.2)

/-- The index list of a spin index is a valid assignment. -/
theorem idxList_mem {S : SiteAlphabet} :
    ∀ {w : List (Fin S.types)} (a : SpinIdx S w), idxList a ∈ Factor.validLists w
  | [], _ => by simp [Factor.validLists, blockMarginal.validLists, idxList]
  | t :: w, a => by
    have hv : Factor.validLists (t :: w) =
        (Finset.range (S.spin t) ×ˢ Factor.validLists w).image fun p => p.1 :: p.2 := rfl
    rw [hv]
    exact Finset.mem_image.mpr ⟨(a.1.val, idxList a.2), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr a.1.isLt, idxList_mem a.2⟩, rfl⟩

/-- A sum over valid lists of a word is a sum over its spin indices. -/
theorem sum_valid_eq {S : SiteAlphabet} {K : Type} [AddCommMonoid K] :
    ∀ (w : List (Fin S.types)) (F : List ℕ → K),
      ∑ ℓ ∈ Factor.validLists w, F ℓ = ∑ a : SpinIdx S w, F (idxList a)
  | [], F => by rw [sum_validLists_nil]; simp [idxList]
  | t :: w, F => by
    rw [sum_validLists_cons,
      ← Fin.sum_univ_eq_sum_range (fun c => ∑ y ∈ Factor.validLists w, F (c :: y))]
    change _ = ∑ a : Fin (S.spin t) × SpinIdx S w, F (a.1.val :: idxList a.2)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => sum_valid_eq w _

/-- The sum of the letter parities of a spin index is its total parity. -/
theorem sum_letterParities_idx {S : SiteAlphabet} :
    ∀ {w : List (Fin S.types)} (a : SpinIdx S w), (letterParities S w (idxList a)).sum = tot a
  | [], _ => rfl
  | t :: w, a => by
    have ih := sum_letterParities_idx (w := w) a.2
    simp only [letterParities, idxList, List.zipWith_cons_cons, List.sum_cons, tot] at ih ⊢
    rw [ih]

/-! ## The refinement of a site split -/

section Split

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t}

/-- The isomorphism of the refinement at a spin index is the conjugate entry of `W`. -/
theorem refinement_iso_idx (Z : SiteSplit C F) (t : Fin S.types) (a : Fin (S.spin t))
    (b : SpinIdx Z.S' (List.ofFn (Z.factor t))) :
    Z.refinement.iso t a (idxList b) = star (Z.W t a b) := by
  change (∑ b' : SpinIdx Z.S' (List.ofFn (Z.factor t)),
    if idxList b' = idxList b then star (Z.W t a b') else 0) = _
  rw [Finset.sum_eq_single b (fun b' _ hb' => by
      simp only [show ¬ idxList b' = idxList b from fun h => hb' (idxList_inj h), ↓reduceIte])
    (fun h => absurd (Finset.mem_univ b) h)]
  simp

/-- The isomorphism of the refinement vanishes at lists that are not valid. -/
theorem refinement_iso_zero (Z : SiteSplit C F) (t : Fin S.types) (a : Fin (S.spin t))
    (y : List ℕ) (hy : y ∉ Factor.validLists (List.ofFn (Z.factor t))) :
    Z.refinement.iso t a y = 0 :=
  Finset.sum_eq_zero fun b _ => by
    simp only [show ¬ idxList b = y from fun h => hy (by rw [← h]; exact idxList_mem b),
      ↓reduceIte]

/-- The isomorphisms of the refinement have algebraic entries. -/
theorem refinement_iso_alg (Z : SiteSplit C F) (t : Fin S.types) (a : Fin (S.spin t))
    (y : List ℕ) : IsAlgebraic ℚ (Z.refinement.iso t a y) :=
  alg_finsetSum _ _ fun b _ => by
    split_ifs
    · exact alg_star (Z.algebraic t a b)
    · exact isAlgebraic_zero

/-- **The identification of a site split is an isometry.** -/
theorem refinement_isometry (Z : SiteSplit C F) : Z.refinement.Isometry (starRingEnd ℂ) := by
  intro t a b
  change ∑ y ∈ Factor.validLists (List.ofFn (Z.factor t)),
    starRingEnd ℂ (Z.refinement.iso t a y) * Z.refinement.iso t b y = _
  rw [sum_valid_eq]
  simp only [refinement_iso_idx, starRingEnd_apply, star_star]
  have h := congrArg (fun M => M a b) (Z.unitary t).2
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  exact h

/-- **The identification of a site split is even.** -/
theorem refinement_even (Z : SiteSplit C F) : Z.refinement.Even := by
  intro t a y hy
  by_cases hv : y ∈ Factor.validLists (List.ofFn (Z.factor t))
  · obtain ⟨b, rfl⟩ := exists_idxList_of_mem hv
    rw [refinement_iso_idx] at hy
    have hW : Z.W t a b ≠ 0 := fun h => hy (by rw [h, star_zero])
    rw [Z.even t a b hW]
    exact (sum_letterParities_idx b).symm
  · exact absurd (refinement_iso_zero Z t a y hv) hy

end Split

/-! ## The changed refinement and spinors -/

/-- The site alphabet with the same spin spaces and new parities. -/
abbrev reparity (S' : SiteAlphabet) (P : Fin S'.types → ℕ → ZMod 2) : SiteAlphabet :=
  ⟨S'.types, S'.spin, P⟩

section Change

variable {S S' : SiteAlphabet} (P : Fin S'.types → ℕ → ZMod 2) (bb : Fin S'.types → ℕ → ℕ → ℂ)

/-- The identification read in the new bases of the factor spaces. -/
def changeRef (R : Refinement S S' ℂ) : Refinement S (reparity S' P) ℂ where
  width := R.width
  factor := R.factor
  iso t a y := lbc bb (R.factors t) (R.iso t a) y

/-- The block spinors in the new bases. -/
def changeSp (sp : CSpinors S') : CSpinors (reparity S' P) where
  size := sp.size
  sites := sp.sites
  coeff k ℓ := lbc bb (sp.sites k) (sp.coeff k) ℓ

/-- **The transport in the new bases is the change of basis of the transport.** -/
theorem transport_change (R : Refinement S S' ℂ) :
    ∀ (u : List (Fin S.types)) (ℓ ys : List ℕ), ys.length = R.width * u.length →
      (changeRef P bb R).transport u ℓ ys = lbc bb (R.factorWord u) (R.transport u ℓ) ys
  | [], [], ys, h => by
    have : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    rfl
  | [], _ :: _, ys, _ => (lbc_zero bb _ ys).symm
  | _ :: _, [], ys, _ => (lbc_zero bb _ ys).symm
  | t :: u, a :: as, ys, h => by
    have hw : R.factorWord (t :: u) = R.factors t ++ R.factorWord u := by
      simp [Refinement.factorWord, List.flatMap_cons]
    have hlen : (R.factors t).length = R.width := R.length_factors t
    rw [hw, lbc_append, hlen]
    change (if h : a < S.spin t then lbc bb (R.factors t) (R.iso t ⟨a, h⟩) (ys.take R.width)
        else 0) * (changeRef P bb R).transport u as (ys.drop R.width) = _
    rw [transport_change R u as (ys.drop R.width) (by
      rw [List.length_drop, h, List.length_cons, Nat.mul_succ]; omega)]
    have hin : ∀ z₁ ∈ Factor.validLists (R.factors t),
        lbc bb (R.factorWord u) (fun z₂ => R.transport (t :: u) (a :: as) (z₁ ++ z₂))
            (ys.drop R.width) =
          (if h : a < S.spin t then R.iso t ⟨a, h⟩ z₁ else 0) *
            lbc bb (R.factorWord u) (R.transport u as) (ys.drop R.width) := by
      intro z₁ hz₁
      have hl : z₁.length = R.width := by
        rw [← hlen]; exact ((Factor.mem_validLists _ z₁).mp hz₁).1
      rw [← lbc_mul_left]
      apply lbc_congr
      intro z₂ _
      simp only [Refinement.transport]
      rw [List.take_left' hl, List.drop_left' hl]
    rw [lbc_congr bb _ hin, lbc_mul_right]
    congr 1
    by_cases ha : a < S.spin t
    · simp only [ha, ↓reduceDIte]
    · simp only [ha, ↓reduceDIte]
      exact (lbc_zero bb _ _).symm

/-- **The law in the new bases.** -/
theorem law_change (L : ExactFieldPresentation) (hpar : ∀ f a b, bb f a b ≠ 0 → S'.parity f a = P f b)
    (R : Refinement S S' ℂ) (u : List (Fin S.types)) (cE : List ℕ → ℂ) (sp : CSpinors S')
    (bl : List (Block sp.size)) (cover : CBlocksCover sp (R.factorWord u) bl) (s : ℂ)
    (hlaw : ∀ x : Assignment (R.factorWord u),
      ∑ ℓ ∈ indexLists S u, cE ℓ * R.transport u ℓ (List.ofFn fun i => (x i).val) =
        s * cProductValue sp bl x)
    (x : Assignment (S := reparity S' P) ((changeRef P bb R).factorWord u)) :
    ∑ ℓ ∈ indexLists S u, cE ℓ * (changeRef P bb R).transport u ℓ (List.ofFn fun i => (x i).val) =
      s * cProductValue (changeSp P bb sp) bl x := by
  classical
  set w : List (Fin S'.types) := R.factorWord u with hwdef
  have xS : Assignment (S := S') w = Assignment (S := reparity S' P) w := rfl
  let x' : Assignment (S := S') w := x
  have hys : (List.ofFn fun i => (x i).val) = lettersOf x' := rfl
  have hlen : (lettersOf x').length = R.width * u.length := by
    simp [lettersOf, w, R.length_factorWord]
  rw [hys]
  rw [Finset.sum_congr rfl fun ℓ _ => by rw [transport_change P bb R u ℓ _ hlen]]
  have h1 : ∑ ℓ ∈ indexLists S u, cE ℓ * lbc bb w (R.transport u ℓ) (lettersOf x') =
      lbc bb w (fun zs => ∑ ℓ ∈ indexLists S u, cE ℓ * R.transport u ℓ zs) (lettersOf x') := by
    rw [lbc_finsetSum]
    exact Finset.sum_congr rfl fun ℓ _ => (lbc_mul_left bb w _ _ _).symm
  rw [h1, lbc_eq_sum, ← sum_assignment_eq w]
  simp only [show ∀ y : Assignment (S := S') w,
      (∑ ℓ ∈ indexLists S u, cE ℓ * R.transport u ℓ (lettersOf y)) = s * cProductValue sp bl y
    from fun y => hlaw y]
  -- the Koszul signs agree on nonzero terms
  have hsign : ∀ y : Assignment (S := S') w, kern bb w (lettersOf y) (lettersOf x') ≠ 0 →
      koszulExponent (S := S') y (positions bl) =
        koszulExponent (S := reparity S' P) x (positions bl) := by
    intro y hk
    rw [← range_map_letterAt y, ← range_map_letterAt x',
      kern_fits bb y x' _ _ (range_map_getElem? w)] at hk
    have hpa : parityAt (S := S') y = parityAt (S := reparity S' P) x := by
      funext p
      unfold parityAt
      by_cases hp : p < w.length
      · simp only [hp, show p < ((changeRef P bb R).factorWord u).length from hp, ↓reduceDIte]
        have hkp : kernAt bb y x' p ≠ 0 := fun h0 => hk (List.prod_eq_zero
          (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, h0⟩))
        simp only [kernAt, hp, ↓reduceDIte] at hkp
        exact hpar _ _ _ fun h0 => hkp ((congrArg star h0).trans (star_zero ℂ))
      · simp only [hp, show ¬ p < ((changeRef P bb R).factorWord u).length from hp, ↓reduceDIte]
    unfold koszulExponent
    rw [hpa]
  have hterm : ∀ y : Assignment (S := S') w,
      kern bb w (lettersOf y) (lettersOf x') * (s * cProductValue sp bl y) =
        s * sgn ℂ (koszulExponent (S := reparity S' P) x (positions bl)) *
          (bl.map fun β => kern bb (sp.sites β.1) (β.2.map (letterAt y))
              (β.2.map (letterAt x')) * sp.coeff β.1 (β.2.map (letterAt y))).prod := by
    intro y
    by_cases hk : kern bb w (lettersOf y) (lettersOf x') = 0
    · rw [hk, zero_mul, List.prod_map_mul, ← kern_cover bb sp bl cover y x', hk]
      ring
    · rw [List.prod_map_mul, ← kern_cover bb sp bl cover y x']
      unfold cProductValue
      rw [hsign y hk]
      ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum]
  let dummy : SpinorList L S' := ⟨sp.size, sp.sites, fun _ _ => 0⟩
  have hcov : BlocksCover dummy w bl := ⟨⟨cover.1, cover.2.1⟩, cover.2.2⟩
  rw [Factor.sum_prod_blocks dummy bl hcov (fun β ℓ =>
    kern bb (sp.sites β.1) ℓ (β.2.map (letterAt x')) * sp.coeff β.1 ℓ)]
  unfold cProductValue
  rw [mul_assoc]
  congr 2
  congr 1
  apply List.map_congr_left
  intro β _
  exact (lbc_eq_sum bb _ _ _).symm

end Change

end SlotChange

end SymPlGH.Evaluation.Odd.Overlap
