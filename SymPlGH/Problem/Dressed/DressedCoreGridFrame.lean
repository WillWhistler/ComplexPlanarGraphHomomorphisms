module

public import SymPlGH.Problem.Actual.ActualCrossLaurentQuotient
public import SymPlGH.Problem.Dressed.DressedBaseGridTransversal

/-!
# A physical core grid and its full saturated cross family

The two Gram partitions meet the same active grid transversely.
Every saturated dressing reads only the active coordinates of
these class numberings. The original block has a zero-free
projected quotient on this grid.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r
local notation "GLeft(" N ")" => D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
local notation "GRight(" N ")" => exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N

/-- Exact component coordinates at one seed and the saturated
grid in the original proportional classes. -/
structure DressedCoreGridFrame where
  seed : Dom 0 × Dom 1 → Qbarˣ
  seedRelations : D.RespectsActualCrossRelations seed
  count : ℕ
  dimension : ℕ
  leftChart : GramComponentPhaseChart (GLeft(seed).map qbarComplexEmbedding) (Fin count)
  rightChart : GramComponentPhaseChart (GRight(seed).map qbarComplexEmbedding) (Fin count)
  leftClass : Fin q ≃ Fin count × Cube dimension
  rightClass : Fin q ≃ Fin count × Cube dimension
  leftComponent : ∀ x : Dom 0, (leftClass (D.quotientClass x.val)).1 = leftChart.component x
  rightComponent : ∀ y : Dom 1, (rightClass (D.quotientClass y.val)).1 = rightChart.component y
  top : Dom 0 × Dom 1 → Qbarˣ
  topLeft : ∀ x y, (top (x,y) : Qbar) =
    (qbarGramTopProjection GLeft(seed) * D.dressedCrossTable 1) x y
  topRight : ∀ x y, (top (x,y) : Qbar) =
    (D.dressedCrossTable 1 * qbarGramTopProjection GRight(seed)) x y
  quotient : Dom 0 × Dom 1 → Qbarˣ
  quotientRelations : D.RespectsActualCrossRelations quotient
  quotientRead : ∀ x y, (quotient (x,y) : Qbar) = D.dressedCrossTable 1 x y / (top (x,y) : Qbar)
  scale : Qbarˣ
  parameter : Fin dimension → Qbarˣ
  strict : ∀ h, ((parameter h : Qbar) ^ 2) ≠ 1
  quotientGrid : ∀ x y, (quotient (x,y) : Qbar) =
    (scale : Qbar) * cubeCoordinateProduct (fun h => (parameter h : Qbar))
      (leftClass (D.quotientClass x.val)).2 (rightClass (D.quotientClass y.val)).2
  dressedGrid : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N →
    ∃ (scale : Qbarˣ) (parameter : Fin dimension → Qbarˣ),
      ∀ x y, (N (x,y) : Qbar) = (scale : Qbar) * cubeCoordinateProduct (fun h => (parameter h : Qbar))
        (leftClass (D.quotientClass x.val)).2 (rightClass (D.quotientClass y.val)).2
  rationalGrid : ∃ (N : Dom 0 × Dom 1 → Qbarˣ)
      (scale : ℚˣ) (parameter : Fin dimension → ℚˣ),
    D.RespectsActualCrossRelations N ∧ 0 < (scale : ℚ) ∧
    (∀ i, 0 < (parameter i : ℚ) ∧ (parameter i : ℚ) ≠ 1) ∧
    ∀ x y, (N (x,y) : Qbar) =
      algebraMap ℚ Qbar (scale : ℚ) *
        cubeCoordinateProduct (fun h => algebraMap ℚ Qbar (parameter h : ℚ))
          (leftClass (D.quotientClass x.val)).2 (rightClass (D.quotientClass y.val)).2

private def reindexComponents {X I J : Type} [Fintype X] {H : Matrix X X ℂ}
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
/-- A Laurent dresser yields a dressed core grid frame. -/
theorem exists_dressedCoreGridFrame_of_laurent
    [Nonempty (Fin l)] [Nonempty (Fin r)] {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    {g m n d : ℕ}
    (left : Fin l ≃ Fin m × Cube d) (right : Fin r ≃ Fin n × Cube d)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin d → Fin g → Multiplicative ℤ)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser (pureGridLaurentExponent left right base parameter) z)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (avoid : MvPolynomial (Fin g) ℂ) (avoidLive : avoid ≠ 0) :
    ∃ (G : D.DressedCoreGridFrame) (z : Fin g → Qbarˣ),
      G.seed = laurentDresser (pureGridLaurentExponent left right base parameter) z ∧
      MvPolynomial.eval (fun t => qbarComplexEmbedding (z t : Qbar)) avoid ≠ 0 := by
  let x₀ := leftDomainEquiv l r (Classical.choice (inferInstance : Nonempty (Fin l)))
  let y₀ := rightDomainEquiv l r (Classical.choice (inferInstance : Nonempty (Fin r)))
  let _ : Nonempty (Dom 0) := ⟨x₀⟩
  let _ : Nonempty (Dom 1) := ⟨y₀⟩
  let exponent := pureGridLaurentExponent left right base parameter
  have legal (z : Fin g → Qbarˣ) : D.RespectsActualCrossRelations (laurentDresser exponent z) :=
    (complete _).mpr ⟨z,rfl⟩
  obtain ⟨seed,top,target,generic,saturated,topRead,quotientRead,intertwine,reads⟩ :=
    D.exists_dressedLaurentBaseQuotient large exponent legal reduced zeroFree invertible notHard avoid avoidLive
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
  obtain ⟨LC,_,_,L,_,_,_,_,_,_⟩ := D.exists_dressedGramPhysicalChart_core N (legal seed) reduced zeroFree notHard false
  obtain ⟨RC,_,_,R,_,_,_,_,_,_⟩ := D.exists_dressedGramPhysicalChart_core N (legal seed) reduced zeroFree notHard true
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
    D.exists_dressedBaseGridClassEquivs_core N (legal seed) reduced zeroFree L R target saturated baseLive
      intertwine ratio leftSite rightSite leftOnto rightOnto _ scale.ne_zero κ shape
  have readsComponent (x : Dom 0) : (leftClass (D.quotientClass x.val)).1 = L.component x :=
    congrArg Prod.fst (leftRead x)
  have axes := D.activeLaurentAxes_iff_baseProjectedGrid left right base parameter
    H L z₀ legal baseLive (fun x y => (ratio x y).symm.trans
      (congrArg (fun C : Dom 0 × Dom 1 → Qbarˣ => (C (x,y) : Qbar)) targetPoint))
    (fun z => (reads z).2) reduced leftClass readsComponent
  let e := Fintype.card (ActiveIsingAxes κ)
  have countEq : RC.count = LC.count := by
    have size := Fintype.card_congr (rightClass.symm.trans leftClass)
    simp only [Fintype.card_prod,Fintype.card_fin] at size
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩) size
  let rename := finCongr countEq
  let R' := reindexComponents R rename
  let rightClass' := rightClass.trans (Equiv.prodCongr rename (Equiv.refl (Cube e)))
  have rightSiteRead (y : Dom 1) :
      (rightClass' (D.quotientClass y.val)).2 = isingActiveSite κ (rightSite y) :=
    congrArg Prod.snd (rightRead y)
  have leftSiteRead (x : Dom 0) :
      (leftClass (D.quotientClass x.val)).2 = isingActiveSite κ (leftSite x) :=
    congrArg Prod.snd (leftRead x)
  have gridRead (z : Fin g → Qbarˣ) (x : Dom 0) (y : Dom 1) :
      (laurentDresser exponent z (x,y) : Qbar) =
        (evalLaurentExponents z base : Qbar) *
          cubeCoordinateProduct
            (fun i => (evalLaurentExponents z (parameter (activeIsingAxis κ i).val) : Qbar))
            (leftClass (D.quotientClass x.val)).2 (rightClass' (D.quotientClass y.val)).2 := by
    rw [leftSiteRead,rightSiteRead,show exponent = _ from rfl,laurentDresser_pureGrid_val]
    congr 1
    apply cubeCoordinateProduct_eq_keepActive κ
    intro i trivial
    have coefficient : parameter i = 1 := by
      by_contra nontrivial
      exact (axes i).mp nontrivial trivial
    first | rw [coefficient,map_one,Units.val_one] | (rw [coefficient]; dsimp only; rw [map_one, Units.val_one])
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
      seedRelations := legal seed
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
        refine ⟨laurentDresser exponent zPrime,primeScale,primeParameter,legal zPrime,
          finiteRationalPrimeCharacter_pos (Fin g) base,
          fun i => ⟨finiteRationalPrimeCharacter_pos (Fin g) _,strictPrime i⟩,fun x y => ?_⟩
        rw [gridRead zPrime x y, prime base]
        congr 1
        exact congrArg (fun a => cubeCoordinateProduct a
          (leftClass (D.quotientClass x.val)).2 (rightClass' (D.quotientClass y.val)).2)
          (funext (fun i => prime _)) }
  exact ⟨G',seed,rfl,generic⟩

/-- A nonhard reduced block with an invertible quotient has a
physical component grid and exact tensor reads for every saturated
cross dressing. -/
theorem nonempty_dressedCoreGridFrame
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    Nonempty D.DressedCoreGridFrame := by
  let _ : Nonempty (Fin l) := ⟨⟨0,positiveLeft⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0,positiveRight⟩⟩
  obtain ⟨_,_,_,_,left,right,base,parameter,complete⟩ :=
    D.exists_actualCrossLaurentExponents positiveLeft positiveRight reduced zeroFree notHard
  obtain ⟨G,_,_,_⟩ := D.exists_dressedCoreGridFrame_of_laurent large left right base parameter complete
    reduced zeroFree invertible notHard 1 one_ne_zero
  exact ⟨G⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
