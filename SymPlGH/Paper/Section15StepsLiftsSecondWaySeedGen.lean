module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed

/-!
# Lemma 15.48 ((10d)): the transparent vector of the second way over a variable `K`

The declarations of `Section15StepsLiftsSecondWaySeed` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shore
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

section Seed
variable {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

theorem returning_herm_ofGen (hpc : IsPlace M sort pc) (T : List Bool) :
    (returning K sort pc T)ᴴ = returning K sort pc T := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold returning returnProj
  rw [conjTranspose_mul, (hl _).2, (hr _ _).2, adjLeft_adjRight_comm]

theorem returning_idem_ofGen (hpc : IsPlace M sort pc) (T : List Bool) :
    returning K sort pc T * returning K sort pc T =
      returning K sort pc T := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold returning returnProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adjRight _ _ _ pc), ← adjLeft_adjRight_comm, Matrix.mul_assoc,
    (hr _ _).1, ← Matrix.mul_assoc, (hl _).1]

end Seed

theorem emptyInsAdj_adjRightGen (η : G → ℂ) :
    (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjRight (shoreFamily M) sort (K.strCarrier []) η =
      listRight (shoreFamily M) sort η * (emptyIns (M := M) (sort := sort) (q := q))ᴴ := by
  rw [adjRight_nil]
  ext z ⟨z', u'⟩
  simp only [emptyIns, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {L R' : Type} [Fintype L] [DecidableEq L] [Fintype R'] [DecidableEq R']

/-- **A map on `L ⊗ (𝒩 ⊗ ∅)` that carries the right action is fixed by its values on `x ⊗ 𝟙`.** -/
theorem eq_of_rightAct_unitGen (F₁ F₂ : Matrix R' (L × (G × strType q [])) ℂ) (Q : (G → ℂ) → Matrix R' R' ℂ)
    (h₁ : ∀ η, F₁ * ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier []) η) =
      Q η * F₁)
    (h₂ : ∀ η, F₂ * ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier []) η) =
      Q η * F₂)
    (h : F₁ * ((1 : Matrix L L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
        (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0) =
      F₂ * ((1 : Matrix L L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
        (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0)) : F₁ = F₂ := by
  set ι := Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0
  set E := (1 : Matrix L L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)
  have key : ∀ (F : Matrix R' (L × (G × strType q [])) ℂ),
      (∀ η, F * ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier []) η) =
        Q η * F) → ∀ g, F * E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) * ι =
          Q (Pi.single g 1) * (F * E * ι) := by
    intro F hF g
    have e1 : E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) =
        ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier []) (Pi.single g 1)) * E := by
      simp only [E, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      exact congrArg _ (nilIns_listRight (K := K) (Pi.single g 1))
    rw [Matrix.mul_assoc F E, e1, ← Matrix.mul_assoc, hF]
    simp only [Matrix.mul_assoc]
  have hcol : ∀ g, F₁ * E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) * ι =
      F₂ * E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) * ι := by
    intro g; rw [key F₁ h₁, key F₂ h₂, h]
  ext r ⟨x, ⟨g, u⟩⟩
  have e := congrFun (congrFun (hcol g) r) x
  simp only [E, ι, emptyIns, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x_1 x_2 => F₂ r (x, x_2, default) * _)] at e
  simp only [← Finset.mul_sum, listRight_rowSum, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  obtain rfl : u = default := Subsingleton.elim _ _
  exact e

section Lifts

variable {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **(60b) at a place**: `(C^* ⊗ 1) c_{X,∅⁺} (1 ⊗ C) = (1 ⊗ 1 ⊗ ψ)(1 ⊗ R_{X,∅} ⊗ 1)(φ ⊗ 1 ⊗ 1)`. -/
theorem liftStringPass_eq_of_placeGen (hpc : IsPlace M sort pc) (Pw : PlaceLiftGen (K := K) (pc := pc) Xo cX) :
    ((padConc K sort [])ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX [] *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc K sort []) =
      padA2 (Mt := Gm) (Ut := G × strType q []) Pw.Λ.ψ * padA3 (Ht := Gh) (Pw.R []) *
        padA4 (Ut := G × strType q []) (Ht := Gh) Pw.Λ.φ := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc := (hl _).1
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  exact liftStringPass_eqGen (K := K) (M := M) (sort := sort) Pw hP []

end Lifts

end Shore
section Second
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {d : FineCodeData M.X charts.right charts.left} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}

/-- **The unit of the host is transparent for the passage of a letter through the host** (7d), read on the string of
one letter and cut by the place. -/
theorem cutLetter_host_transparentGen (hpc : IsPlace M sort pc) (b : Bool)
    (h7 : Transparent (finePassOfGen (FP []) b) (hostUnitGen M K sort pc)) :
    Transparent (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
      (hostUnitGen M K sort pc) := by
  have hret : returning K sort pc (padded []) *ᵥ hostUnitGen M K sort pc = hostUnitGen M K sort pc := by
    unfold hostUnitGen
    rw [Matrix.mulVec_mulVec, returning_idem_ofGen hpc]
  intro a c
  unfold cutStringThroughGen
  rw [passageBlock_mul_kron_one, ← Matrix.mulVec_mulVec, hret]
  have e2 : passageBlock (stringThroughGen M K d sort pc FP [] [(b, false)]) a c =
      passageBlock (letterPass d (paddedFinePassGen M K d sort pc FP []) (b, false)) a.1 c.1 *
        passageBlock (stringPass d (paddedFinePassGen M K d sort pc FP []) []) a.2 c.2 := rfl
  have e3 : passageBlock (stringPass d (paddedFinePassGen M K d sort pc FP []) []) a.2 c.2 = 1 := by
    ext u v
    simp [passageBlock, stringPass, Matrix.one_apply]
  have e4 : letterPass d (paddedFinePassGen M K d sort pc FP []) (b, false) = finePassOfGen (FP []) b := by
    simp [letterPass]
  rw [e2, e3, Matrix.mul_one, e4, h7 a.1 c.1]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  have hu : a2 = c2 := Subsingleton.elim _ _
  subst hu
  by_cases h : a1 = c1
  · subst h
    simp
  · simp only [h, ite_false]
    exact (ite_eq_right_iff.mpr fun e => absurd (congrArg Prod.fst e) h).symm

end Second
end SymPlGH.Paper.Section15Steps
