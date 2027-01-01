module

public import SymPlGH.Problem.Dressed.DressedLaurentSamples
public import SymPlGH.Problem.LaurentAnchorFromCharts
public import SymPlGH.Problem.ImaginaryUnitField

/-!
# Fixed-field realization of a paid Laurent dressing

A single conjugate-closed exact field contains the original block
and the imaginary unit. Every nonzero point in this field gives
the stated algebraic dressing, so its paid Gram charts supply
the hypotheses of the Laurent continuation theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
variable {T : Type} [Fintype T]
local notation "Dom" => crossDomains l r

/-- The monomial dressing in the intrinsic physical shore domains. -/
def laurentDresser (exponent : Fin l → Fin r → T → ℤ) (z : T → Qbarˣ) :
    Dom 0 × Dom 1 → Qbarˣ := fun x =>
  ∏ t, z t ^ exponent ((leftDomainEquiv l r).symm x.1) ((rightDomainEquiv l r).symm x.2) t

/-- The complex Laurent table, with the original interaction as
the coefficient table. -/
def dressedLaurentFamily (exponent : Fin l → Fin r → T → ℤ) (z : T → ℂ) :
    Matrix (Fin l) (Fin r) ℂ :=
  Matrix.of (finiteLaurentRowTable (D.numberedDressedMatrix 1) exponent z)

/-- The dressed Laurent family at `1` is the numbered dressed matrix with dresser `1`. -/
theorem dressedLaurentFamily_one (exponent : Fin l → Fin r → T → ℤ) :
    D.dressedLaurentFamily exponent 1 = D.numberedDressedMatrix 1 := by
  ext i j
  simp [dressedLaurentFamily,finiteLaurentRowTable]

/-- The dressed Laurent family evaluated at the complex embedding of units `z` is the numbered
    dressed matrix of the Laurent dresser of `z`. -/
theorem dressedLaurentFamily_exact (exponent : Fin l → Fin r → T → ℤ) (z : T → Qbarˣ) :
    D.dressedLaurentFamily exponent (fun t => qbarComplexEmbedding (z t : Qbar)) =
      D.numberedDressedMatrix (laurentDresser exponent z) := by
  ext i j
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  change qbarComplexEmbedding (F.intoQbar (D.nativeTable (e i).val (f j).val) * ↑(1 : Qbarˣ)) *
      (∏ t, qbarComplexEmbedding (z t : Qbar) ^ exponent i j t) =
    qbarComplexEmbedding (F.intoQbar (D.nativeTable (e i).val (f j).val) *
      (laurentDresser exponent z (e i,f j) : Qbar))
  have product : ((∏ t, z t ^ exponent i j t : Qbarˣ) : Qbar) =
      ∏ t, ((z t ^ exponent i j t : Qbarˣ) : Qbar) :=
    map_prod (Units.coeHom Qbar) _ _
  simp only [Units.val_one,mul_one,map_mul,laurentDresser,e,f,Equiv.symm_apply_apply,
    product,Units.val_zpow_eq_zpow_val,map_prod,map_zpow₀]

set_option backward.isDefEq.respectTransparency false in
/-- The physical chart family determines one zero-free base
projection and the same projective value at every Laurent point. -/
theorem exists_dressedLaurentAnchor
    [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (avoid : MvPolynomial T ℂ) (avoidLive : avoid ≠ 0) :
    let A := D.dressedLaurentFamily exponent
    ∃ (seed : T → Qbarˣ) (a : ℕ)
      (left : GramComponentPhaseChart
        (D.numberedDressedMatrix (laurentDresser exponent seed) *
          (D.numberedDressedMatrix (laurentDresser exponent seed))ᴴ) (Fin a))
      (right : GramComponentPhaseChart
        ((D.numberedDressedMatrix (laurentDresser exponent seed))ᴴ *
          D.numberedDressedMatrix (laurentDresser exponent seed)) (Fin a)),
      MvPolynomial.eval (fun t => qbarComplexEmbedding (seed t : Qbar)) avoid ≠ 0 ∧
      (∀ i j, (left.componentTopProjection * A 1) i j ≠ 0) ∧
      ∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        left.componentTopProjection * A z = A z * right.componentTopProjection ∧
        ∃ c : ℂ, left.componentTopProjection * A z = c • (left.componentTopProjection * A 1) := by
  let _ : Nonempty (Dom 0) := ⟨leftDomainEquiv l r (Classical.choice inferInstance)⟩
  let _ : Nonempty (Dom 1) := ⟨rightDomainEquiv l r (Classical.choice inferInstance)⟩
  obtain ⟨E,φ,conj,imaginary,fieldRead,starRead,imagRead,_⟩ :=
    F.exists_conjugateFieldWithImaginaryUnit ∅
  let base (i : Fin l) (j : Fin r) := φ (D.nativeTable (Fin.castAdd r i) (Fin.natAdd l j))
  let A := D.dressedLaurentFamily exponent
  have baseRead (i : Fin l) (j : Fin r) :
      E.complexEmbedding (base i j) = D.numberedDressedMatrix 1 i j := by
    change qbarComplexEmbedding (E.intoQbar (φ (D.nativeTable (Fin.castAdd r i) (Fin.natAdd l j)))) =
      qbarComplexEmbedding (F.intoQbar (D.nativeTable (Fin.castAdd r i) (Fin.natAdd l j)) * ↑(1 : Qbarˣ))
    rw [fieldRead,Units.val_one,mul_one]
  have family :
      (fun z => Matrix.of (finiteLaurentRowTable (fun i j => E.complexEmbedding (base i j)) exponent z)) =
        A := by
    have entries : (fun i j => E.complexEmbedding (base i j)) = D.numberedDressedMatrix 1 :=
      funext (fun i => funext (baseRead i))
    rw [entries]
    rfl
  let unitPoint (z : T → E.K) (live : ∀ t, z t ≠ 0) (t : T) :=
    Units.mk0 (E.intoQbar (z t)) ((map_ne_zero E.intoQbar).mpr (live t))
  have sampleRead (z : T → E.K) (live : ∀ t, z t ≠ 0) :
      A (E.complexEmbedding ∘ z) = D.numberedDressedMatrix (laurentDresser exponent (unitPoint z live)) :=
    D.dressedLaurentFamily_exact exponent (unitPoint z live)
  have gluing := exists_finiteLaurent_projectedAnchor_of_phaseCharts E E.complexEmbedding
    conj starRead imaginary imagRead base exponent avoid avoidLive
  rw [family] at gluing
  have readOne : A 1 = D.numberedDressedMatrix 1 := D.dressedLaurentFamily_one exponent
  obtain ⟨z,a,L,R,zLive,generic,anchor,projection⟩ := gluing (by
    intro z live _
    dsimp only
    rw [sampleRead z live, readOne]
    exact D.exists_numberedDressedCharts (laurentDresser exponent (unitPoint z live))
      (legal _) reduced zeroFree invertible notHard)
  let seed := unitPoint z zLive
  have exactRead : A (E.complexEmbedding ∘ z) = D.numberedDressedMatrix (laurentDresser exponent seed) :=
    sampleRead z zLive
  change GramComponentPhaseChart (A (E.complexEmbedding ∘ z) * (A (E.complexEmbedding ∘ z))ᴴ) (Fin a) at L
  change GramComponentPhaseChart ((A (E.complexEmbedding ∘ z))ᴴ * A (E.complexEmbedding ∘ z)) (Fin a) at R
  let L' := congrArg (fun A : Matrix (Fin l) (Fin r) ℂ => A * Aᴴ) exactRead ▸ L
  let R' := congrArg (fun A : Matrix (Fin l) (Fin r) ℂ => Aᴴ * A) exactRead ▸ R
  have sameL : L'.componentTopProjection = L.componentTopProjection :=
    L.componentTopProjection_transport _
  have sameR : R'.componentTopProjection = R.componentTopProjection :=
    R.componentTopProjection_transport _
  refine ⟨seed,a,L',R',generic,?_,?_⟩
  · rw [sameL]
    exact anchor
  · rw [sameL,sameR]
    exact projection

end SymPlGH.TwoSorted.TwinPhaseCompletionData
