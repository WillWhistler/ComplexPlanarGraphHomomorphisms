module

public import SymPlGH.Paper.Separation.QuotientDeterminant
public import SymPlGH.Paper.BitVectors.SampleGrid
public import SymPlGH.Paper.Section21TorusParamFull

/-!
# Lemmas 22.4, 22.5 and 22.7 as printed

Let `B` be a block without magnitudes (reduced, without zero entry, with invertible quotient)
whose bipartite problem is not `#P`-hard, and `B(z)` the block deformed along a monomial family
`z ↦ Θ(z)` of points of its torus (`dressedLaurentFamily`).

* `SymPlGH.exists_finiteLaurentGram_neighbourhood_full`: Lemma 22.4 (the top projections are
  locally constant), with the quotient of `B(z)` invertible on the open set, for every monomial
  family of points of the Ising torus.
* `SymPlGH.finiteLaurentCompression_smul_of_scalarGram_box_full`: Lemma 22.5 (the line).
* `SymPlGH.exists_isingTorus_parametrisation`: a parametrisation of the Ising torus by monomials.
* `SymPlGH.TwoSorted.TwinPhaseCompletionData.exists_dressedBaseGridClassEquivs_full`: Lemma 22.7
  (Gram classes and bit vectors) at the sample `z₀` of Lemma 22.4, for every parametrisation of
  the Ising torus by monomials and the bit vectors and the number `m` of Lemma 21.3.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Core SymPlGH.Bridge SymPlGH.Paper
open scoped Classical Matrix

variable {T : Type} [Fintype T]
variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- **Lemma 22.4 (the top projections are locally constant)**, as printed. Suppose that the
bipartite problem of `B` is not `#P`-hard, and let `z ↦ B(z)` be the block deformed along a
monomial family `z ↦ 𝒯(z)` of points of its Ising torus `𝒯` (`legal`; for instance a
parametrisation of `𝒯` by monomials). There are a connected open set `𝒰` of tuples of nonzero
complex numbers and a sample `z₀ ∈ 𝒰` (`FixedTopProjections`) such that on `𝒰` the quotient of
`B(z)` is invertible and every entry of `B(z)B(z)^*` and of `B(z)^*B(z)` is either zero everywhere
or nowhere, with a phase that is constant; and the two top projections are fixed matrices `P`,
`P'` at all samples of `𝒰`. -/
theorem exists_finiteLaurentGram_neighbourhood_full [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, laurentDresser exponent z ∈ isingTorus D 0 1 Qbar)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ X : FixedTopProjections (D.dressedLaurentFamily exponent)
        (quotientDeterminant D reduced exponent),
      ∀ z ∈ X.U, IsUnit (deformedQuotient D reduced exponent z) := by
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (crossDomains l r shore)
  · obtain ⟨shore, large⟩ := large
    exact exists_fixedTopProjections_quotient_isUnit D exponent
      (fun z => (respects_iff_mem_isingTorus D large _).mpr (legal z)) reduced zeroFree invertible
      notHard
  · have := subsingleton_left_of_small large
    have := subsingleton_right_of_small large
    exact exists_fixedTopProjections_quotient_isUnit_of_subsingleton D exponent reduced zeroFree
      invertible notHard

/-- **Lemma 22.4 (the top projections are locally constant).** The printed statement: `exists_finiteLaurentGram_neighbourhood_full`. -/
alias exists_finiteLaurentGram_neighbourhood := exists_finiteLaurentGram_neighbourhood_full

/-- **Lemma 22.5 (the line)**, as printed. Suppose that the bipartite problem of `B` is not
`#P`-hard, let `B(z)` be the block deformed along a monomial family of points of its Ising torus,
and let the open set `𝒰`, the sample `z₀` and the projections `P`, `P'` be as in Lemma 22.4 (any
data `X : FixedTopProjections`). For every `z` (with nonzero coordinates),
`P B(z) = B(z) P' = c(z) P B(z₀)` with a Laurent polynomial `c`, `c(z₀) = 1`. -/
theorem finiteLaurentCompression_smul_of_scalarGram_box_full [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, laurentDresser exponent z ∈ isingTorus D 0 1 Qbar)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    ∃ c : (T → ℂ) → ℂ, IsLaurentPolynomial c ∧ c X.z₀ = 1 ∧
      ∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        X.left * D.dressedLaurentFamily exponent z = D.dressedLaurentFamily exponent z * X.right ∧
        X.left * D.dressedLaurentFamily exponent z =
          c z • (X.left * D.dressedLaurentFamily exponent X.z₀) := by
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (crossDomains l r shore)
  · obtain ⟨shore, large⟩ := large
    exact fixedTopProjections_line D exponent
      (fun z => (respects_iff_mem_isingTorus D large _).mpr (legal z)) reduced zeroFree invertible
      notHard X
  · have := subsingleton_left_of_small large
    have := subsingleton_right_of_small large
    obtain ⟨hL, hR⟩ := fixedTopProjections_eq_one_of_subsingleton D zeroFree exponent X
    let i₀ : Fin l := Classical.arbitrary _
    let j₀ : Fin r := Classical.arbitrary _
    have k0 : (∏ t, X.z₀ t ^ exponent i₀ j₀ t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (X.live _ X.mem t)
    refine ⟨fun z => (∏ t, X.z₀ t ^ exponent i₀ j₀ t)⁻¹ * ∏ t, z t ^ exponent i₀ j₀ t,
      ⟨1, fun _ => (∏ t, X.z₀ t ^ exponent i₀ j₀ t)⁻¹, fun _ => exponent i₀ j₀, fun z => by simp⟩,
      inv_mul_cancel₀ k0, fun z _ => ⟨?_, ?_⟩⟩
    · rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    · rw [hL, Matrix.one_mul, Matrix.one_mul, dressedLaurentFamily_of_subsingleton D exponent i₀ j₀ z,
        dressedLaurentFamily_of_subsingleton D exponent i₀ j₀ X.z₀, smul_smul, mul_assoc,
        mul_comm (∏ t, z t ^ exponent i₀ j₀ t), ← mul_assoc, inv_mul_cancel₀ k0, one_mul]

/-- **Lemma 22.5 (the line).** The printed statement: `finiteLaurentCompression_smul_of_scalarGram_box_full`. -/
alias finiteLaurentCompression_smul_of_scalarGram_box := finiteLaurentCompression_smul_of_scalarGram_box_full

/-- The Ising torus has a parametrisation by monomials (Lemma 21.2), read on the numbered
colours. -/
theorem exists_isingTorus_parametrisation :
    ∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      ∀ N : crossDomains l r 0 × crossDomains l r 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z := by
  obtain ⟨n, ε, param⟩ := isingTorus_monomialParametrisation.{0} D 0 1
  refine ⟨n, fun i j => ε (leftDomainEquiv l r i, rightDomainEquiv l r j), fun N => ?_⟩
  have read (z : Fin n → Qbarˣ) : laurentDresser (fun i j => ε (leftDomainEquiv l r i,
      rightDomainEquiv l r j)) z = monomialMap ε Qbarˣ z := by
    funext x
    simp [laurentDresser, monomialMap_apply]
  rw [← (param Qbar).2.1, MonoidHom.mem_range]
  simp only [read]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

end SymPlGH

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {T : Type} [Fintype T]
variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r
local notation "GLeft(" N ")" => D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
local notation "GRight(" N ")" => exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N

private def reindexComponentsAtSample {X I J : Type} [Fintype X] {H : Matrix X X ℂ}
    (C : GramComponentPhaseChart H I) (e : I ≃ J) : GramComponentPhaseChart H J where
  component := e ∘ C.component
  onto := e.surjective.comp C.onto
  phase := C.phase
  unitPhase := C.unitPhase
  phased := C.phased
  support x y := (C.support x y).trans e.injective.eq_iff.symm
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap := C.rowCap


set_option backward.isDefEq.respectTransparency false in
/-- Lemma 22.7 at the sample `z₀` of Lemma 22.4, for any parametrisation `exponent` of the torus
by monomials (`legalE`: its values are points of the torus; `completeE`: every point of the torus
is a value), given a pure-grid parametrisation (`complete`) that supplies the bit vectors: a
component grid whose seed is the point `Θ(z₀)` of the torus. -/
theorem exists_sampleGridFrame_of_parametrisation
    [Nonempty (Fin l)] [Nonempty (Fin r)]
    {g m n d : ℕ}
    (left : Fin l ≃ Fin m × Cube d) (right : Fin r ≃ Fin n × Cube d)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin d → Fin g → Multiplicative ℤ)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser (pureGridLaurentExponent left right base parameter) z)
    (exponent : Fin l → Fin r → T → ℤ)
    (legalE : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (completeE : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N →
      ∃ z : T → Qbarˣ, laurentDresser exponent z = N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ}
    (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    ∃ (G : D.DressedCoreGridFrame) (z : T → Qbarˣ),
      G.seed = laurentDresser exponent z ∧
      (fun t => qbarComplexEmbedding (z t : Qbar)) = X.z₀ := by
  let x₀ := leftDomainEquiv l r (Classical.choice (inferInstance : Nonempty (Fin l)))
  let y₀ := rightDomainEquiv l r (Classical.choice (inferInstance : Nonempty (Fin r)))
  let _ : Nonempty (Dom 0) := ⟨x₀⟩
  let _ : Nonempty (Dom 1) := ⟨y₀⟩
  let gridExponent := pureGridLaurentExponent left right base parameter
  have legal (z : Fin g → Qbarˣ) : D.RespectsActualCrossRelations (laurentDresser gridExponent z) :=
    (complete _).mpr ⟨z,rfl⟩
  obtain ⟨seed,top,target,generic,saturated,topRead,quotientRead,intertwine,reads⟩ :=
    exists_sampleTopQuotient D exponent legalE reduced zeroFree invertible notHard X
  let N := laurentDresser exponent seed
  let H := GLeft(N)
  let G := GRight(N)
  let B := D.dressedCrossTable 1
  change ∀ p : Dom 0 × Dom 1, (top p : Qbar) = (qbarGramTopProjection H * B) p.1 p.2 at topRead
  have baseLive (x : Dom 0) (y : Dom 1) : (qbarGramTopProjection H * B) x y ≠ 0 :=
    (topRead (x,y)) ▸ (top (x,y)).ne_zero
  have topR (x : Dom 0) (y : Dom 1) : (top (x,y) : Qbar) = (B * qbarGramTopProjection G) x y :=
    (topRead (x,y)).trans (congrFun (congrFun intertwine x) y)
  have ratio (x : Dom 0) (y : Dom 1) :
      (target (x,y) : Qbar) = B x y / (qbarGramTopProjection H * B) x y :=
    (quotientRead (x,y)).trans (congrArg (B x y / ·) (topRead (x,y)))
  obtain ⟨LC,_,_,L,_,_,_,_,_,_⟩ := D.exists_dressedGramPhysicalChart_core N (legalE seed) reduced zeroFree notHard false
  obtain ⟨RC,_,_,R,_,_,_,_,_,_⟩ := D.exists_dressedGramPhysicalChart_core N (legalE seed) reduced zeroFree notHard true
  change GramComponentPhaseChart (H.map qbarComplexEmbedding) (Fin LC.count) at L
  change GramComponentPhaseChart (G.map qbarComplexEmbedding) (Fin RC.count) at R
  let leftSite (x : Dom 0) := (left ((leftDomainEquiv l r).symm x)).2
  let rightSite (y : Dom 1) := (right ((rightDomainEquiv l r).symm y)).2
  have leftOnto : Function.Surjective leftSite := by
    intro s
    let a := (left ((leftDomainEquiv l r).symm x₀)).1
    exact ⟨leftDomainEquiv l r (left.symm (a,s)),by simp [leftSite]⟩
  have rightOnto : Function.Surjective rightSite := by
    intro t
    let b := (right ((rightDomainEquiv l r).symm y₀)).1
    exact ⟨rightDomainEquiv l r (right.symm (b,t)),by simp [rightSite]⟩
  obtain ⟨z₀,targetPoint⟩ := (complete target).mp saturated
  let κ (i : Fin d) := (evalLaurentExponents z₀ (parameter i) : Qbar)
  let scale : Qbarˣ := evalLaurentExponents z₀ base
  have shape (x : Dom 0) (y : Dom 1) :
      (target (x,y) : Qbar) = (scale : Qbar) * cubeCoordinateProduct κ (leftSite x) (rightSite y) := by
    rw [targetPoint,laurentDresser_pureGrid_val]
  obtain ⟨notMinusOne,leftClass,rightClass,leftRead,rightRead⟩ :=
    D.exists_dressedBaseGridClassEquivs_core N (legalE seed) reduced zeroFree L R target saturated baseLive
      intertwine ratio leftSite rightSite leftOnto rightOnto _ scale.ne_zero κ shape
  have readsComponent (x : Dom 0) : (leftClass (D.quotientClass x.val)).1 = L.component x :=
    congrArg Prod.fst (leftRead x)
  have axes := D.activeLaurentAxes_iff_baseProjectedGrid left right base parameter
    H L z₀ legal baseLive (fun x y => (ratio x y).symm.trans
      (congrArg (fun C : Dom 0 × Dom 1 → Qbarˣ => (C (x,y) : Qbar)) targetPoint))
    (fun w => by
      obtain ⟨z, hz⟩ := completeE _ (legal w)
      rw [← hz]
      exact (reads z).2) reduced leftClass readsComponent
  let e := Fintype.card (ActiveIsingAxes κ)
  have countEq : RC.count = LC.count := by
    have size := Fintype.card_congr (rightClass.symm.trans leftClass)
    simp only [Fintype.card_prod,Fintype.card_fin] at size
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩) size
  let rename := finCongr countEq
  let R' := reindexComponentsAtSample R rename
  let rightClass' := rightClass.trans (Equiv.prodCongr rename (Equiv.refl (Cube e)))
  have rightSiteRead (y : Dom 1) :
      (rightClass' (D.quotientClass y.val)).2 = isingActiveSite κ (rightSite y) :=
    congrArg Prod.snd (rightRead y)
  have leftSiteRead (x : Dom 0) :
      (leftClass (D.quotientClass x.val)).2 = isingActiveSite κ (leftSite x) :=
    congrArg Prod.snd (leftRead x)
  have gridRead (z : Fin g → Qbarˣ) (x : Dom 0) (y : Dom 1) :
      (laurentDresser gridExponent z (x,y) : Qbar) =
        (evalLaurentExponents z base : Qbar) *
          cubeCoordinateProduct
            (fun i => (evalLaurentExponents z (parameter (activeIsingAxis κ i).val) : Qbar))
            (leftClass (D.quotientClass x.val)).2 (rightClass' (D.quotientClass y.val)).2 := by
    rw [leftSiteRead,rightSiteRead,show gridExponent = _ from rfl,laurentDresser_pureGrid_val]
    congr 1
    apply cubeCoordinateProduct_eq_keepActive κ
    intro i trivial
    have coefficient : parameter i = 1 := by
      by_contra nontrivial
      exact (axes i).mp nontrivial trivial
    rw [coefficient,map_one,Units.val_one]
  let liftPrime := Units.map (algebraMap ℚ Qbar).toMonoidHom
  let zPrime (t : Fin g) := liftPrime (rationalPrimeUnit (Fin g) t)
  have prime (v : Fin g → Multiplicative ℤ) :
      (evalLaurentExponents zPrime v : Qbar) =
        algebraMap ℚ Qbar (finiteRationalPrimeCharacter (Fin g) v : ℚ) := by
    have equal : evalLaurentExponents zPrime v = liftPrime (finiteRationalPrimeCharacter (Fin g) v) := by
      change (∏ t, liftPrime (rationalPrimeUnit (Fin g) t) ^ Multiplicative.toAdd (v t)) =
        liftPrime (∏ t, rationalPrimeUnit (Fin g) t ^ Multiplicative.toAdd (v t))
      simp only [map_prod,map_zpow]
    exact congrArg (fun u : Qbarˣ => (u : Qbar)) equal
  let primeScale := finiteRationalPrimeCharacter (Fin g) base
  let primeParameter (i : Fin e) := finiteRationalPrimeCharacter (Fin g) (parameter (activeIsingAxis κ i).val)
  have strictPrime (i : Fin e) : (primeParameter i : ℚ) ≠ 1 := by
    intro one
    have eq : primeParameter i = 1 := Units.ext (one.trans (Units.val_one : ((1 : ℚˣ) : ℚ) = 1).symm)
    have trivial : parameter (activeIsingAxis κ i).val = 1 := by
      apply finiteRationalPrimeCharacter_injective (Fin g)
      rw [map_one]
      exact eq
    exact ((axes _).mpr (activeIsingAxis κ i).property) trivial
  let G' : D.DressedCoreGridFrame :=
    { seed := N
      seedRelations := legalE seed
      count := LC.count
      dimension := e
      leftChart := L
      rightChart := R'
      leftClass := leftClass
      rightClass := rightClass'
      leftComponent := readsComponent
      rightComponent := fun y => congrArg (rename ∘ Prod.fst) (rightRead y)
      top := top
      topLeft := fun x y => topRead (x,y)
      topRight := topR
      quotient := target
      quotientRelations := saturated
      quotientRead := fun x y => quotientRead (x,y)
      scale := scale
      parameter := fun i => evalLaurentExponents z₀ (parameter (activeIsingAxis κ i).val)
      strict := fun i => sq_ne_one_iff.mpr ⟨(activeIsingAxis κ i).property,notMinusOne _⟩
      quotientGrid := by
        intro x y
        rw [shape x y,cubeCoordinateProduct_eq_active κ,leftSiteRead,rightSiteRead]
        rfl
      dressedGrid := by
        intro C relations
        obtain ⟨z,rfl⟩ := (complete C).mp relations
        exact ⟨evalLaurentExponents z base,
          fun i => evalLaurentExponents z (parameter (activeIsingAxis κ i).val),gridRead z⟩
      rationalGrid := by
        refine ⟨laurentDresser gridExponent zPrime,primeScale,primeParameter,legal zPrime,
          finiteRationalPrimeCharacter_pos (Fin g) base,
          fun i => ⟨finiteRationalPrimeCharacter_pos (Fin g) _,strictPrime i⟩,fun x y => ?_⟩
        rw [gridRead zPrime x y, prime base]
        congr 1
        exact congrArg (fun a => cubeCoordinateProduct a
          (leftClass (D.quotientClass x.val)).2 (rightClass' (D.quotientClass y.val)).2)
          (funext (fun i => prime _)) }
  exact ⟨G',seed,rfl,generic⟩

end SymPlGH.Paper

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open SymPlGH.Core SymPlGH.Bridge SymPlGH.Paper
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

open SeparationBits in
/-- **Lemma 22.7 (Gram classes and bit vectors)**, as printed. Suppose that the bipartite problem
of `B` is not `#P`-hard, and let `z ↦ 𝒯(z)` be any parametrisation of the Ising torus `𝒯` of `B`
by monomials (`param`: `N ∈ 𝒯` exactly when `N = 𝒯(z)`). The data of Lemma 22.4 exist for it (with
the quotient of `B(z)` invertible on `𝒰`). Let `s`, `s'` be the bit vectors and `m` the number of
Lemma 21.3 (any bijections `leftBits`, `rightBits` of the twin classes with `[m] × 𝔽₂^e` with the
conclusions of that lemma), and `z₀` the sample of any data `X` of Lemma 22.4. Each Gram class at
`z₀` (the class of a colour `x`) contains one twin class for each bit vector `σ`, and no more: there
is exactly one twin class `u` with bit vector `σ` all of whose colours lie in the Gram class of `x`;
likewise on the right; so there are `m` Gram classes on each side (they are numbered onto `[m]`). -/
theorem exists_dressedBaseGridClassEquivs_full {g : ℕ}
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (exponent : Fin l → Fin r → Fin g → ℤ)
    (param : ∀ N : Dom 0 × Dom 1 → Qbarˣ,
      N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    (∃ X : FixedTopProjections (D.dressedLaurentFamily exponent) (quotientDeterminant D reduced exponent),
        ∀ z ∈ X.U, IsUnit (deformedQuotient D reduced exponent z)) ∧
      ∀ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits → PrimeSampleBits D exponent leftBits rightBits →
        ∀ {avoid : MvPolynomial (Fin g) ℂ}
          (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid),
          (∀ (x : Fin l) (σ : Cube e), ∃! u : Fin q,
            (∀ x' : Fin l, D.quotientClass (leftDomainEquiv l r x').val = u →
              SameGramClass (D.dressedLaurentFamily exponent X.z₀) x x') ∧ (leftBits u).2 = σ) ∧
          (∀ (y : Fin r) (σ : Cube e), ∃! u : Fin q,
            (∀ y' : Fin r, D.quotientClass (rightDomainEquiv l r y').val = u →
              SameGramClass (D.dressedLaurentFamily exponent X.z₀)ᴴ y y') ∧ (rightBits u).2 = σ) ∧
          (∃ a : Fin l → Fin m, Function.Surjective a ∧
            ∀ x x', a x = a x' ↔ SameGramClass (D.dressedLaurentFamily exponent X.z₀) x x') ∧
          (∃ a' : Fin r → Fin m, Function.Surjective a' ∧
            ∀ y y', a' y = a' y' ↔ SameGramClass (D.dressedLaurentFamily exponent X.z₀)ᴴ y y') := by
  have : Nonempty (Fin l) := ⟨⟨0, positiveLeft⟩⟩
  have : Nonempty (Fin r) := ⟨⟨0, positiveRight⟩⟩
  refine ⟨exists_finiteLaurentGram_neighbourhood_full D exponent (fun z => (param _).mpr ⟨z, rfl⟩)
    reduced zeroFree invertible notHard, ?_⟩
  intro e m leftBits rightBits torus primes avoid X
  let Lx := leftDomainEquiv l r
  let Ry := rightDomainEquiv l r
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)
  · obtain ⟨shore, large⟩ := large
    have complete := complete_of_torusParametrisation D large param
    have : Nonempty (Dom 0) := ⟨Lx ⟨0, positiveLeft⟩⟩
    have : Nonempty (Dom 1) := ⟨Ry ⟨0, positiveRight⟩⟩
    obtain ⟨g', m', n', k, left, right, base, parameter, gridComplete⟩ :=
      D.exists_actualCrossLaurentExponents positiveLeft positiveRight reduced zeroFree notHard
    obtain ⟨G, w, hseed, hw⟩ := exists_sampleGridFrame_of_parametrisation D left right base parameter
      gridComplete exponent (fun z => (complete _).mpr ⟨z, rfl⟩)
      (fun N h => by obtain ⟨z, hz⟩ := (complete N).mp h; exact ⟨z, hz.symm⟩)
      reduced zeroFree invertible notHard X
    have rational := rationalBits_of_primeSamples complete primes
    have strict := quotientParameter_strict torus G reduced zeroFree rational
    have bijL := leftMap_bijective torus G reduced strict
    have bijR := rightMap_bijective torus G reduced strict
    have hc := count_eq torus G reduced strict
    let A := D.dressedLaurentFamily exponent X.z₀
    have atSeed : A = D.numberedDressedMatrix G.seed := by
      change D.dressedLaurentFamily exponent X.z₀ = _
      rw [hseed, ← D.dressedLaurentFamily_exact, hw]
    let L : Fin l → Fin G.count := fun x => (G.leftClass (D.quotientClass (Lx x).val)).1
    let L' : Fin r → Fin G.count := fun y => (G.rightClass (D.quotientClass (Ry y).val)).1
    have gramL : ∀ x x', (A * Aᴴ) x x' ≠ 0 ↔ L x = L x' := by
      intro x x'
      have h : (A * Aᴴ) x x' = ((D.dressedCrossTable G.seed *
          exactCrossAdjoint (D.dressedCrossTable G.seed)).map qbarComplexEmbedding) (Lx x) (Lx x') := by
        rw [atSeed, ← D.numberedDressedLeftGram_eq]
        rfl
      rw [h, G.leftChart.support, ← G.leftComponent, ← G.leftComponent]
    have gramR : ∀ y y', (Aᴴ * Aᴴᴴ) y y' ≠ 0 ↔ L' y = L' y' := by
      have numbered :
          ((exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed).map
            qbarComplexEmbedding).submatrix Ry Ry =
            (D.numberedDressedMatrix G.seed)ᴴ * D.numberedDressedMatrix G.seed := by
        rw [Matrix.map_mul, exactCrossAdjoint_complex]
        rw [← Matrix.submatrix_mul_equiv _ _ Ry Lx Ry, ← Matrix.conjTranspose_submatrix]
        rfl
      intro y y'
      have h : (Aᴴ * Aᴴᴴ) y y' = ((exactCrossAdjoint (D.dressedCrossTable G.seed) *
          D.dressedCrossTable G.seed).map qbarComplexEmbedding) (Ry y) (Ry y') := by
        rw [Matrix.conjTranspose_conjTranspose, atSeed, ← numbered]
        rfl
      rw [h, G.rightChart.support, ← G.rightComponent, ← G.rightComponent]
    have sameL := sameGramClass_iff_of_support A L gramL
    have sameR := sameGramClass_iff_of_support Aᴴ L' gramR
    refine ⟨fun x σ => ?_, fun y σ => ?_, ⟨fun x => finCongr hc (L x), fun i => ?_,
      fun x x' => (finCongr hc).injective.eq_iff.trans (sameL x x').symm⟩,
      ⟨fun y => finCongr hc (L' y), fun i => ?_,
      fun y y' => (finCongr hc).injective.eq_iff.trans (sameR y y').symm⟩⟩
    · obtain ⟨u, hu⟩ := bijL.2 (L x, σ)
      simp only [Prod.mk.injEq] at hu
      refine ⟨u, ⟨fun x' hx' => (sameL x x').mpr ?_, hu.2⟩, fun u' hu' => ?_⟩
      · change L x = (G.leftClass (D.quotientClass (Lx x').val)).1
        rw [hx', hu.1]
      · obtain ⟨x', hx'⟩ := D.quotientClass_surjective reduced 0 u'
        simp only at hx'
        have same := (sameL x (Lx.symm x')).mp (hu'.1 _ (by rw [Equiv.apply_symm_apply, hx']))
        apply bijL.1
        simp only [Prod.mk.injEq]
        refine ⟨?_, hu'.2.trans hu.2.symm⟩
        rw [hu.1, same]
        change _ = (G.leftClass (D.quotientClass (Lx (Lx.symm x')).val)).1
        rw [Equiv.apply_symm_apply, hx']
    · obtain ⟨u, hu⟩ := bijR.2 (L' y, σ)
      simp only [Prod.mk.injEq] at hu
      refine ⟨u, ⟨fun y' hy' => (sameR y y').mpr ?_, hu.2⟩, fun u' hu' => ?_⟩
      · change L' y = (G.rightClass (D.quotientClass (Ry y').val)).1
        rw [hy', hu.1]
      · obtain ⟨y', hy'⟩ := D.quotientClass_surjective reduced 1 u'
        simp only at hy'
        have same := (sameR y (Ry.symm y')).mp (hu'.1 _ (by rw [Equiv.apply_symm_apply, hy']))
        apply bijR.1
        simp only [Prod.mk.injEq]
        refine ⟨?_, hu'.2.trans hu.2.symm⟩
        rw [hu.1, same]
        change _ = (G.rightClass (D.quotientClass (Ry (Ry.symm y')).val)).1
        rw [Equiv.apply_symm_apply, hy']
    · obtain ⟨x, hx⟩ := G.leftCoordinate_surjective reduced ((finCongr hc).symm i, fun _ => false)
      refine ⟨Lx.symm x, ?_⟩
      change finCongr hc (G.leftClass (D.quotientClass (Lx (Lx.symm x)).val)).1 = i
      rw [Equiv.apply_symm_apply]
      change finCongr hc (G.leftCoordinate x).1 = i
      rw [hx, Equiv.apply_symm_apply]
    · obtain ⟨y, hy⟩ := G.rightCoordinate_surjective reduced ((finCongr hc).symm i, fun _ => false)
      refine ⟨Ry.symm y, ?_⟩
      change finCongr hc (G.rightClass (D.quotientClass (Ry (Ry.symm y)).val)).1 = i
      rw [Equiv.apply_symm_apply]
      change finCongr hc (G.rightCoordinate y).1 = i
      rw [hy, Equiv.apply_symm_apply]
  · have := subsingleton_left_of_small large
    have := subsingleton_right_of_small large
    have hq := card_classes_of_small D large positiveLeft reduced
    obtain ⟨rfl, rfl⟩ := bits_trivial_of_one hq leftBits
    have : Subsingleton (Fin q) := Fintype.card_le_one_iff_subsingleton.mp (by simp [hq])
    refine ⟨fun x σ => ⟨D.quotientClass (Lx x).val, ⟨fun x' _ => ?_, Subsingleton.elim _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩,
      fun y σ => ⟨D.quotientClass (Ry y).val, ⟨fun y' _ => ?_, Subsingleton.elim _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩,
      ⟨fun _ => 0, fun i => ⟨⟨0, positiveLeft⟩, Subsingleton.elim _ _⟩, fun x x' => ?_⟩,
      ⟨fun _ => 0, fun i => ⟨⟨0, positiveRight⟩, Subsingleton.elim _ _⟩, fun y y' => ?_⟩⟩
    · rw [Subsingleton.elim x' x]
      exact Relation.ReflTransGen.refl
    · rw [Subsingleton.elim y' y]
      exact Relation.ReflTransGen.refl
    · rw [Subsingleton.elim x' x]
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    · rw [Subsingleton.elim y' y]
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩

/-- **Lemma 22.7 (Gram classes and bit vectors).** The printed statement: `exists_dressedBaseGridClassEquivs_full`. -/
alias exists_dressedBaseGridClassEquivs := exists_dressedBaseGridClassEquivs_full

/-- A parametrisation of the torus by monomials exists (of pure-grid form), so Lemma 22.7 is not
vacuous. -/
theorem exists_torusParametrisation_pureGrid
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      (∀ z : Fin g → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z)) ∧
      ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N →
        ∃ z : Fin g → Qbarˣ, laurentDresser exponent z = N := by
  obtain ⟨g, m, n, k, left, right, base, parameter, complete⟩ :=
    D.exists_actualCrossLaurentExponents positiveLeft positiveRight reduced zeroFree notHard
  exact ⟨g, pureGridLaurentExponent left right base parameter,
    fun z => (complete _).mpr ⟨z, rfl⟩,
    fun N h => by obtain ⟨z, hz⟩ := (complete N).mp h; exact ⟨z, hz.symm⟩⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
