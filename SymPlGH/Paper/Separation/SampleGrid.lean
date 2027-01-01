module

public import SymPlGH.Paper.Separation.FixedProjections
public import SymPlGH.Problem.Dressed.DressedCoreGridFrame

/-!
# The component grid at the sample of the fixed top projections

Section 22. Lemma 22.4 (`nonempty_fixedTopProjections`) fixes a connected
open set `U` and a sample `z₀ ∈ U` at which the two top projections are those
of every sample of `U`. The proofs of Lemmas 22.5, 22.6 and 22.7 are carried out here
at that sample:

* `exists_sampleAnchor`: the Gram charts of the deformed block at `z₀` have a
  zero-free top part of the undeformed block, and the top projections at `z₀`
  carry every deformed block to a multiple of it (Lemma 22.5 at `z₀`).
* `exists_sampleBaseQuotient`: the quotient of the block by its top part lies
  in the torus (Lemma 22.6 with the projections at `z₀`).
* `exists_sampleCoreGridFrame`: a component grid whose seed is the point of
  the torus at `z₀`; its class coordinates are the Gram classes of the
  deformed block at `z₀` (Lemma 22.7 at `z₀`).
-/

@[expose] public section

noncomputable section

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

set_option backward.isDefEq.respectTransparency false in
/-- At the sample `z₀` of the lemma on locally constant top projections, the
Gram charts of the deformed block give a zero-free top part of the undeformed
block, and the top projections at `z₀` intertwine every deformed block and
carry it to a multiple of that top part. -/
theorem exists_sampleAnchor [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    let A := D.dressedLaurentFamily exponent
    ∃ (seed : T → Qbarˣ) (a : ℕ)
      (left : GramComponentPhaseChart
        (D.numberedDressedMatrix (laurentDresser exponent seed) *
          (D.numberedDressedMatrix (laurentDresser exponent seed))ᴴ) (Fin a))
      (right : GramComponentPhaseChart
        ((D.numberedDressedMatrix (laurentDresser exponent seed))ᴴ *
          D.numberedDressedMatrix (laurentDresser exponent seed)) (Fin a)),
      (fun t => qbarComplexEmbedding (seed t : Qbar)) = X.z₀ ∧
      (∀ i j, (left.componentTopProjection * A 1) i j ≠ 0) ∧
      ∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        left.componentTopProjection * A z = A z * right.componentTopProjection ∧
        ∃ c : ℂ, left.componentTopProjection * A z = c • (left.componentTopProjection * A 1) := by
  intro A
  obtain ⟨w, hw⟩ := exists_qbarPoint_of_isGaussianRationalPoint X.sample (X.live _ X.mem)
  obtain ⟨c, -, -, line⟩ :=
    fixedTopProjections_line D exponent legal reduced zeroFree invertible notHard X
  obtain ⟨a, b, L, R, -, -, anchor, nonzero⟩ :=
    exists_dressedLaurentCharts D exponent legal reduced zeroFree invertible notHard w
  have chartTop {m : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] {H : Matrix Y Y ℂ}
      (C : GramComponentPhaseChart H (Fin m)) : IsTopEigenprojection H C.componentTopProjection := by
    rw [← chartTopMatrix_eq]
    exact isTopEigenprojection_chartTopMatrix C
  have count := gramComponentCount_eq (A (fun t => qbarComplexEmbedding (w t : Qbar))) L R
  have equal : a = b := by simpa only [Fintype.card_fin] using count
  subst b
  have leftTop := X.leftTop _ X.mem X.sample
  have rightTop := X.rightTop _ X.mem X.sample
  rw [← hw] at leftTop rightTop
  have leftEq : L.componentTopProjection = X.left := (chartTop L).unique leftTop
  have rightEq : R.componentTopProjection = X.right := (chartTop R).unique rightTop
  have atOne := (line 1 (fun _ => one_ne_zero)).2
  rw [← leftEq, ← hw] at atOne
  have cOne : c 1 ≠ 0 := by
    intro zero
    apply nonzero
    rw [atOne, zero, zero_smul]
  have anchorOne : ∀ i j, (L.componentTopProjection * A 1) i j ≠ 0 := by
    intro i j
    rw [atOne, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero cOne (anchor i j)
  have continuation (z : T → ℂ) (live : ∀ t, z t ≠ 0) :
      L.componentTopProjection * A z = A z * R.componentTopProjection ∧
        ∃ c' : ℂ, L.componentTopProjection * A z = c' • (L.componentTopProjection * A 1) := by
    obtain ⟨intertwine, scalar⟩ := line z live
    rw [← leftEq, ← rightEq] at intertwine
    rw [← leftEq, ← hw] at scalar
    refine ⟨intertwine, c z / c 1, ?_⟩
    rw [scalar, atOne, smul_smul, div_mul_cancel₀ _ cOne]
  have exactRead : A (fun t => qbarComplexEmbedding (w t : Qbar)) =
      D.numberedDressedMatrix (laurentDresser exponent w) :=
    D.dressedLaurentFamily_exact exponent w
  let L' := congrArg (fun M : Matrix (Fin l) (Fin r) ℂ => M * Mᴴ) exactRead ▸ L
  let R' := congrArg (fun M : Matrix (Fin l) (Fin r) ℂ => Mᴴ * M) exactRead ▸ R
  have sameL : L'.componentTopProjection = L.componentTopProjection :=
    L.componentTopProjection_transport _
  have sameR : R'.componentTopProjection = R.componentTopProjection :=
    R.componentTopProjection_transport _
  refine ⟨w, a, L', R', hw, ?_, ?_⟩
  · rw [sameL]
    exact anchorOne
  · intro z live
    rw [sameL, sameR]
    exact continuation z live

private theorem numbered_qbar_top_projection'
    {X X' I J : Type} [Fintype X] [Fintype X']
    (H : Matrix X X Qbar) (e : X' ≃ X)
    (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    {G : Matrix X' X' ℂ} (C' : GramComponentPhaseChart G J)
    (numbered : (H.map qbarComplexEmbedding).submatrix e e = G) :
    ((qbarGramTopProjection H).map qbarComplexEmbedding).submatrix e e =
      C'.componentTopProjection := by
  let reindexed : GramComponentPhaseChart G I := numbered ▸ C.reindex e
  have read : reindexed.componentTopProjection = C.componentTopProjection.submatrix e e :=
    C.reindex_topProjection e numbered
  rw [← C.componentTopProjection_eq_qbar H, ← read]
  exact reindexed.componentTopProjection_eq_of_support_phase C' (fun _ _ => Iff.rfl)
    (fun _ _ _ => rfl)

set_option backward.isDefEq.respectTransparency false in
/-- **The quotient by the top part lies in the torus**, with the top projections
`P`, `P'` at the sample `z₀` of the lemma on locally constant top projections:
`P B` has no zero entry, `P B = B P'`, the quotient `B / P B` is a point of the
torus, and `P` carries every deformed block to a multiple of `P B`. -/
theorem exists_sampleBaseQuotient
    [Nonempty (Fin l)] [Nonempty (Fin r)]
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    ∃ (seed : T → Qbarˣ) (base target : Dom 0 × Dom 1 → Qbarˣ),
      let N := laurentDresser exponent seed
      let P := qbarGramTopProjection (D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N))
      let Q := qbarGramTopProjection (exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N)
      (fun t => qbarComplexEmbedding (seed t : Qbar)) = X.z₀ ∧
      D.RespectsActualCrossRelations target ∧
      (∀ p, (base p : Qbar) = (P * D.dressedCrossTable 1) p.1 p.2) ∧
      (∀ p, (target p : Qbar) = D.dressedCrossTable 1 p.1 p.2 / (base p : Qbar)) ∧
      (P * D.dressedCrossTable 1 = D.dressedCrossTable 1 * Q) ∧
      ∀ z : T → Qbarˣ,
        P * D.dressedCrossTable (laurentDresser exponent z) =
          D.dressedCrossTable (laurentDresser exponent z) * Q ∧
        ∃ a : Qbar, P * D.dressedCrossTable (laurentDresser exponent z) =
          a • (P * D.dressedCrossTable 1) := by
  let _ : Nonempty (Dom 0) := ⟨leftDomainEquiv l r (Classical.choice inferInstance)⟩
  let _ : Nonempty (Dom 1) := ⟨rightDomainEquiv l r (Classical.choice inferInstance)⟩
  obtain ⟨seed,a,left,right,generic,nzAtOne,continuation⟩ :=
    exists_sampleAnchor D exponent legal reduced zeroFree invertible notHard X
  let N := laurentDresser exponent seed
  let H := D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
  let P := qbarGramTopProjection H
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  let A := (D.dressedCrossTable N).map qbarComplexEmbedding
  let G := exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N
  let Q := qbarGramTopProjection G
  obtain ⟨C,_,_,physical,_,_,_,_,_,_⟩ :=
    D.exists_dressedGramPhysicalChart_core N (legal seed) reduced zeroFree notHard false
  change GramComponentPhaseChart (H.map qbarComplexEmbedding) (Fin C.count) at physical
  obtain ⟨C',_,_,physicalRight,_,_,_,_,_,_⟩ :=
    D.exists_dressedGramPhysicalChart_core N (legal seed) reduced zeroFree notHard true
  change GramComponentPhaseChart (G.map qbarComplexEmbedding) (Fin C'.count) at physicalRight
  have rightGram :
      (G.map qbarComplexEmbedding).submatrix f f =
        (D.numberedDressedMatrix N)ᴴ * D.numberedDressedMatrix N := by
    rw [show G = exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N from rfl,
      Matrix.map_mul,exactCrossAdjoint_complex]
    rw [← Matrix.submatrix_mul_equiv _ _ f e f,← Matrix.conjTranspose_submatrix]
    rfl
  have leftRead : (P.map qbarComplexEmbedding).submatrix e e = left.componentTopProjection :=
    numbered_qbar_top_projection' H e physical left (D.numberedDressedLeftGram_eq N)
  have rightRead : (Q.map qbarComplexEmbedding).submatrix f f = right.componentTopProjection :=
    numbered_qbar_top_projection' G f physicalRight right rightGram
  have readLeft (Y : Matrix (Dom 0) (Dom 1) Qbar) :
      ((P * Y).map qbarComplexEmbedding).submatrix e f =
        left.componentTopProjection * (Y.map qbarComplexEmbedding).submatrix e f := by
    rw [Matrix.map_mul,← Matrix.submatrix_mul_equiv _ _ e e f,leftRead]
  have readRight (Y : Matrix (Dom 0) (Dom 1) Qbar) :
      ((Y * Q).map qbarComplexEmbedding).submatrix e f =
        (Y.map qbarComplexEmbedding).submatrix e f * right.componentTopProjection := by
    rw [Matrix.map_mul,← Matrix.submatrix_mul_equiv _ _ e f f,rightRead]
  have intertwine (Y : Matrix (Dom 0) (Dom 1) Qbar) {z : T → ℂ}
      (read : (Y.map qbarComplexEmbedding).submatrix e f = D.dressedLaurentFamily exponent z)
      (zLive : ∀ t, z t ≠ 0) : P * Y = Y * Q := by
    have image : ((P * Y).map qbarComplexEmbedding).submatrix e f =
        ((Y * Q).map qbarComplexEmbedding).submatrix e f := by
      rw [readLeft,readRight,read]
      exact (continuation z zLive).1
    ext x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := f.surjective y
    exact qbarComplexEmbedding.injective (congrFun (congrFun image i) j)
  let R₁ := P * D.dressedCrossTable 1
  have baseRead (i : Fin l) (j : Fin r) : qbarComplexEmbedding (R₁ (e i) (f j)) =
      (left.componentTopProjection * D.dressedLaurentFamily exponent 1) i j := by
    change ((R₁.map qbarComplexEmbedding).submatrix e f) i j = _
    rw [show R₁ = P * D.dressedCrossTable 1 from rfl,readLeft,D.dressedLaurentFamily_one exponent]
    rfl
  have live (p : Dom 0 × Dom 1) : R₁ p.1 p.2 ≠ 0 := by
    obtain ⟨x,y⟩ := p
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := f.surjective y
    exact (map_ne_zero qbarComplexEmbedding).mp ((baseRead i j).trans_ne (nzAtOne i j))
  let base (p : Dom 0 × Dom 1) := Units.mk0 (R₁ p.1 p.2) (live p)
  have exactProjection (sample : T → Qbarˣ) : ∃ a : Qbar,
      P * D.dressedCrossTable (laurentDresser exponent sample) = a • R₁ := by
    let z (t : T) := qbarComplexEmbedding (sample t : Qbar)
    have zLive (t : T) : z t ≠ 0 := (map_ne_zero qbarComplexEmbedding).mpr (sample t).ne_zero
    obtain ⟨a₀,scalar⟩ := (continuation z zLive).2
    let E := P * D.dressedCrossTable (laurentDresser exponent sample)
    have image (i : Fin l) (j : Fin r) :
        qbarComplexEmbedding (E (e i) (f j)) = a₀ * qbarComplexEmbedding (R₁ (e i) (f j)) := by
      change ((E.map qbarComplexEmbedding).submatrix e f) i j = _
      rw [show E = P * D.dressedCrossTable (laurentDresser exponent sample) from rfl,readLeft,baseRead]
      have eq : ((D.dressedCrossTable (laurentDresser exponent sample)).map qbarComplexEmbedding).submatrix e f =
          D.dressedLaurentFamily exponent z := (D.dressedLaurentFamily_exact exponent sample).symm
      calc
        _ = (left.componentTopProjection * D.dressedLaurentFamily exponent z) i j :=
          congrArg (fun Y : Matrix (Fin l) (Fin r) ℂ => (left.componentTopProjection * Y) i j) eq
        _ = _ := congrFun (congrFun scalar i) j
    let x : Fin l := Classical.choice inferInstance
    let y : Fin r := Classical.choice inferInstance
    let a := E (e x) (f y) / R₁ (e x) (f y)
    have aRead : qbarComplexEmbedding a = a₀ := by
      change qbarComplexEmbedding (E (e x) (f y) / R₁ (e x) (f y)) = _
      rw [map_div₀,image,mul_div_cancel_right₀]
      exact (map_ne_zero qbarComplexEmbedding).mpr (live (e x,f y))
    refine ⟨a,?_⟩
    ext u v
    obtain ⟨i,rfl⟩ := e.surjective u
    obtain ⟨j,rfl⟩ := f.surjective v
    apply qbarComplexEmbedding.injective
    change qbarComplexEmbedding (E (e i) (f j)) = qbarComplexEmbedding (a * R₁ (e i) (f j))
    rw [map_mul,image,aRead]
  obtain ⟨a₀,scalar⟩ := exactProjection seed
  have projective :
      ∀ p : Dom 0 × Dom 1, (physical.componentTopProjection * A) p.1 p.2 =
        qbarComplexEmbedding a₀ * qbarComplexEmbedding (base p : Qbar) := by
    intro p
    have image := congrArg (Matrix.map · qbarComplexEmbedding) scalar
    rw [Matrix.map_mul, ← physical.componentTopProjection_eq_qbar H] at image
    have entry := congrFun (congrFun image p.1) p.2
    change (physical.componentTopProjection * A) p.1 p.2 =
      qbarComplexEmbedding (a₀ * R₁ p.1 p.2) at entry
    rw [map_mul] at entry
    exact entry
  obtain ⟨target,relations,quotient⟩ := D.exists_baseSaturatedQuotient_of_projectiveTop large
    N (legal seed) zeroFree notHard physical base ⟨_,projective⟩
  refine ⟨seed,base,target,generic,relations,fun _ => rfl,quotient,?_,?_⟩
  · apply intertwine (D.dressedCrossTable 1) (z := 1)
    · exact (D.dressedLaurentFamily_one exponent).symm
    · intro t
      exact one_ne_zero
  · intro sample
    refine ⟨intertwine (D.dressedCrossTable (laurentDresser exponent sample))
      (D.dressedLaurentFamily_exact exponent sample).symm
      (fun t => (map_ne_zero qbarComplexEmbedding).mpr (sample t).ne_zero),exactProjection sample⟩

/-- A chart with its components renumbered. -/
private def reindexComponents' {X I J : Type} [Fintype X] {H : Matrix X X ℂ}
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
/-- **Gram classes and bit vectors** at the sample `z₀` of the lemma on locally
constant top projections: a component grid whose seed is the point of the torus
at `z₀`, so that its class coordinates are the Gram classes of the deformed
block at `z₀` together with the bit vectors. -/
theorem exists_sampleCoreGridFrame
    [Nonempty (Fin l)] [Nonempty (Fin r)] {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    {g m n d : ℕ}
    (left : Fin l ≃ Fin m × Cube d) (right : Fin r ≃ Fin n × Cube d)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin d → Fin g → Multiplicative ℤ)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser (pureGridLaurentExponent left right base parameter) z)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial (Fin g) ℂ}
    (X : FixedTopProjections (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter)) avoid) :
    ∃ (G : D.DressedCoreGridFrame) (z : Fin g → Qbarˣ),
      G.seed = laurentDresser (pureGridLaurentExponent left right base parameter) z ∧
      (fun t => qbarComplexEmbedding (z t : Qbar)) = X.z₀ := by
  let x₀ := leftDomainEquiv l r (Classical.choice (inferInstance : Nonempty (Fin l)))
  let y₀ := rightDomainEquiv l r (Classical.choice (inferInstance : Nonempty (Fin r)))
  let _ : Nonempty (Dom 0) := ⟨x₀⟩
  let _ : Nonempty (Dom 1) := ⟨y₀⟩
  let exponent := pureGridLaurentExponent left right base parameter
  have legal (z : Fin g → Qbarˣ) : D.RespectsActualCrossRelations (laurentDresser exponent z) :=
    (complete _).mpr ⟨z,rfl⟩
  obtain ⟨seed,top,target,generic,saturated,topRead,quotientRead,intertwine,reads⟩ :=
    exists_sampleBaseQuotient D large exponent legal reduced zeroFree invertible notHard X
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
  let R' := reindexComponents' R rename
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

end SymPlGH.Paper
