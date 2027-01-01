module

public import SymPlGH.Evaluation.Ordinary.CodeRotate
public import SymPlGH.Evaluation.Ordinary.CodeAdjoint
public import SymPlGH.Evaluation.Ordinary.ProjPassesCalc
public import SymPlGH.Evaluation.Ordinary.ProbeOddLines

/-!
# Rotations and adjoints of maps passed by a projection

Lemmas 17.7 and 17.9. For an idempotent hermitian projection `E`
of the pair, natural for the passage past every word (the aggregate probe, `pinchChannel`), the maps
`E` passes are closed under adjoints (`ProjPasses.adjoint`) and under the half-turn rotation of a
map of the pair (`projPasses_pairRotate`). So the aggregate probe passes the range projection of the
dual presentation of the odd strand, the rotation of the range of the presentation
(`dualRange_pinchPasses`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Parity PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {D : TriangleData n} {PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- Naturality of the crossing for a projection `E` in matrix form. -/
theorem cpairM_naturalLeft_E {W : Word Unit}
    (nat : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W) :
    cpairM D PK W * (E ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) =
      ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ E) * cpairM D PK W := by
  ext ⟨z, x'⟩ ⟨x₀, z₀⟩
  calc (cpairM D PK W * (E ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ))) (z, x') (x₀, z₀)
      = ∑ k : Fin n × Fin n, cpair D PK W (z, x') (k, z₀) * E k x₀ := by
        conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single z₀]
        · simp [cpairM, Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
        · simp
    _ = ∑ k : Fin n × Fin n, E x' k * cpair D PK W (z, k) (x₀, z₀) := nat z x' x₀ z₀
    _ = _ := by
        symm
        conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single z]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [cpairM, Matrix.kroneckerMap_apply]
        · intro b _ hb
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · simp

/-- **The adjoint of a map passed by a hermitian projection natural past its words is passed.** -/
theorem ProjPasses.adjoint {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (unitary : ∀ ℓ ℓ' : Unit, (codeCross D PK ℓ ℓ')ᴴ * codeCross D PK ℓ ℓ' = 1)
    (herm : Eᴴ = E)
    (natX : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E X)
    (natY : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E Y)
    (hg : ProjPasses D PK E g) : ProjPasses D PK E gᴴ := by
  rw [projPasses_iff] at hg ⊢
  have isoY : (cpairM D PK Y)ᴴ * cpairM D PK Y = 1 :=
    crossing_isometry (codeAlphabet D PK) (codeCross D PK) unitary pair Y
  have coX : cpairM D PK X * (cpairM D PK X)ᴴ = 1 :=
    crossing_coisometry (codeAlphabet D PK) (codeCross D PK) unitary pair X
  have nX := cpairM_naturalLeft_E natX
  have nY := cpairM_naturalLeft_E natY
  have hadj := congrArg Matrix.conjTranspose hg
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    herm, Matrix.mul_assoc] at hadj
  have c1 : (E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ) =
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ) *
        (E ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have c2 : ((1 : Matrix (cI D PK X) (cI D PK X) ℂ) ⊗ₖ E) *
      (gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) =
      (gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        ((1 : Matrix (cI D PK Y) (cI D PK Y) ℂ) ⊗ₖ E) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  calc cpairM D PK X * ((E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ))
      = cpairM D PK X * (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ) *
          ((E ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) * (cpairM D PK Y)ᴴ) * cpairM D PK Y) := by
        rw [c1, Matrix.mul_assoc _ _ (cpairM D PK Y), Matrix.mul_assoc _ (cpairM D PK Y)ᴴ, isoY,
          Matrix.mul_one]
    _ = cpairM D PK X * ((E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)) *
          ((cpairM D PK X)ᴴ * (gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) * cpairM D PK Y) := by
        rw [hadj]
    _ = ((1 : Matrix (cI D PK X) (cI D PK X) ℂ) ⊗ₖ E) * ((cpairM D PK X * (cpairM D PK X)ᴴ) *
          ((gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * cpairM D PK Y)) := by
        rw [← Matrix.mul_assoc (cpairM D PK X), ← Matrix.mul_assoc (cpairM D PK X), nX]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [coX, Matrix.one_mul, ← Matrix.mul_assoc, c2, Matrix.mul_assoc, ← nY]

/-- **A projection natural past every word passes the rotation of every map of the pair it passes.** -/
theorem projPasses_pairRotate
    (hgen : ∀ {Y Z : Word Unit} {g : Matrix (cI D PK Z) (cI D PK Y) ℂ},
      g ∈ (codeAlphabet D PK).homSpan Y Z → ProjPasses D PK E g)
    (idem : E * E = E)
    (natE : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E pair)
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hM : ProjPasses D PK E (X := pair) (Y := pair) M) :
    ProjPasses D PK E (X := pair) (Y := pair) (pairRotate M) := by
  have h1 : ProjPasses D PK E (X := pair) (Y := .tensor pair .empty)
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ :=
    hgen ((codeAlphabet D PK).read_mem (.adjoint (.unitR pair)))
  have h2 : ProjPasses D PK E (X := .tensor pair .empty) (Y := .tensor pair (.tensor pair pair))
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (capTilde (n := n))ᴴ) :=
    hgen ((codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem pair)
      ((codeAlphabet D PK).adjoint_mem (structural_mem D PK (capTilde_mem D))))
  have h3 : ProjPasses D PK E (X := .tensor pair (.tensor pair pair)) (Y := .tensor (.tensor pair pair) pair)
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ :=
    hgen ((codeAlphabet D PK).read_mem (.adjoint (.assoc pair pair pair)))
  have h4 := (hM.tensor_left pair idem natE).tensor_right pair
  have h5 : ProjPasses D PK E (X := .tensor (.tensor pair pair) pair) (Y := .tensor .empty pair)
      (capTilde (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) :=
    hgen ((codeAlphabet D PK).tensor_mem (structural_mem D PK (capTilde_mem D))
      ((codeAlphabet D PK).one_mem pair))
  have h6 : ProjPasses D PK E (X := .tensor .empty pair) (Y := pair)
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit)) :=
    hgen ((codeAlphabet D PK).read_mem (.unitL pair))
  have total := ((((h1.comp h2).comp h3).comp h4).comp h5).comp h6
  convert total using 1
  exact pairRotate_unbend M

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The aggregate probe passes the range projection of the dual presentation of the odd strand.** -/
theorem dualRange_pinchPasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := pair) (Y := pair)
      (oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) *
        (oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀))ᴴ) := by
  have h := projPasses_pairRotate (fun hg => pinch_hgen L hdiag scale frt hg) (pinch_idem L frt)
    (pinch_natE L hdiag scale frt pair) (range_pinchPasses L hdiag scale frt hr₀ hrh₀ hW₀)
  have e : oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) *
      (oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀))ᴴ =
      pairRotate (probeRefChart L hdiag r₀ * (probeRefChart L hdiag r₀)ᴴ) := by
    rw [oddDualIso_range]; rfl
  rw [e]
  exact h

end SymPlGH.Evaluation.Ordinary
