module

public import SymPlGH.Problem.Actual.ActualCrossLaurentAnchor
public import SymPlGH.Problem.BaseSaturatedGramQuotient
public import SymPlGH.Core.GramComponentProjectorPhase

/-!
# Exact saturated quotient at the original block

The projectors at a fixed algebraic Laurent sample have exact
entries. The Laurent identity relates its nonzero projection
to the projection of the original block. This transfers the
saturated relation to the original quotient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
variable {T : Type} [Fintype T]
local notation "Dom" => crossDomains l r

private theorem numbered_qbar_top_projection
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
/-- For a reduced, zero-free, invertible core that is not Turing hard, with legal Laurent dressings
    and a nonzero polynomial to avoid, there is a seed avoiding it such that the top Gram
    projections `P` and `Q` of the seeded dressed table intertwine every dressed table, `P` maps
    every dressed table to a multiple of `P` times the undressed table, and the undressed table is
    the entrywise product of this base and a target table that respects the cross relations. -/
theorem exists_dressedLaurentBaseQuotient
    [Nonempty (Fin l)] [Nonempty (Fin r)]
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (avoid : MvPolynomial T ℂ) (avoidLive : avoid ≠ 0) :
    ∃ (seed : T → Qbarˣ) (base target : Dom 0 × Dom 1 → Qbarˣ),
      let N := laurentDresser exponent seed
      let P := qbarGramTopProjection (D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N))
      let Q := qbarGramTopProjection (exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N)
      MvPolynomial.eval (fun t => qbarComplexEmbedding (seed t : Qbar)) avoid ≠ 0 ∧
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
    D.exists_dressedLaurentAnchor exponent legal reduced zeroFree invertible notHard avoid avoidLive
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
    numbered_qbar_top_projection H e physical left (D.numberedDressedLeftGram_eq N)
  have rightRead : (Q.map qbarComplexEmbedding).submatrix f f = right.componentTopProjection :=
    numbered_qbar_top_projection G f physicalRight right rightGram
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

end SymPlGH.TwoSorted.TwinPhaseCompletionData
