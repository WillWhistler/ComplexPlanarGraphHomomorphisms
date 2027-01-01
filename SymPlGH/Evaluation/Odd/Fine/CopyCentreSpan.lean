module

public import SymPlGH.Evaluation.Odd.Fine.CopyCentreUnits
public import SymPlGH.Evaluation.Odd.Fine.CopyCableUnit
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A projection containing an orthogonal family of its rank is spanned by it (Lemma 15.17)

See Lemma 15.17.

If an orthogonal projection `P` fixes pairwise orthogonal nonzero vectors `v_a`, `a ∈ Fin n`, and its trace is `n`,
then `P = ∑ v_a v_aᴴ / ‖v_a‖²` (`proj_eq_sum_of_trace`): the difference `P - P'` from the projection onto their span is
a projection of trace `0`, hence `0`. So every vector fixed by `P` is a combination of the `v_a`
(`span_of_trace`). For the centre projection of a vacuum with the block units fixed by it and the closure count equal to
their number this is the input `hzero` of `LoopSystem.ofLoopAlgebra`: the vacuum part of the loop range lies in the
span of the units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped ComplexOrder

section Projection

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A projection fixing an orthogonal family of its rank is the projection onto its span.** -/
theorem proj_eq_sum_of_trace {P : Matrix Y Y ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P) {n : ℕ}
    (v : Fin n → Matrix Y Unit ℂ) (hfix : ∀ a, P * v a = v a)
    (horth : ∀ a b, a ≠ b → (v a)ᴴ * v b = 0) (hne : ∀ a, v a ≠ 0) (htr : P.trace = n) :
    P = ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (v a * (v a)ᴴ) := by
  set P' := ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (v a * (v a)ᴴ) with hP'
  have hn (a : Fin n) : (colNormSq (v a) : ℂ) ≠ 0 := by exact_mod_cast (colNormSq_pos (hne a)).ne'
  have hvv (a b : Fin n) : (v a)ᴴ * v b = if a = b then (colNormSq (v a) : ℂ) • 1 else 0 := by
    split_ifs with h
    · subst h
      ext i j; cases i; cases j
      rw [colNormSq_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · exact horth a b h
  have hP'v (b : Fin n) : P' * v b = v b := by
    rw [hP', Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hvv]
    rw [Finset.sum_eq_single b]
    · rw [if_pos rfl, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ (hn b), one_smul]
    · intro a _ hab; rw [if_neg hab, Matrix.mul_zero, smul_zero]
    · simp
  have hst (a : Fin n) : star ((colNormSq (v a) : ℂ))⁻¹ = ((colNormSq (v a) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hP'h : P'ᴴ = P' := by
    rw [hP', conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hst]
  have hPP' : P * P' = P' := by
    rw [hP', Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hfix]
  have hP'P : P' * P = P' := by
    have h := congrArg conjTranspose hPP'
    rwa [conjTranspose_mul, hPh, hP'h] at h
  have hP'2 : P' * P' = P' := by
    conv_lhs => rw [hP']
    rw [Matrix.sum_mul]
    conv_rhs => rw [hP']
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (v a)ᴴ * P' = (v a)ᴴ := by
      have h := congrArg conjTranspose (hP'v a)
      rwa [conjTranspose_mul, hP'h] at h
    rw [Matrix.smul_mul, Matrix.mul_assoc, e]
  have htr' : P'.trace = n := by
    rw [hP', trace_sum]
    simp only [trace_smul, Matrix.trace_mul_comm (v _), smul_eq_mul]
    have h1 : ∀ a, ((colNormSq (v a) : ℂ))⁻¹ * ((v a)ᴴ * v a).trace = 1 := fun a => by
      rw [Matrix.trace, Fintype.univ_punit, Finset.sum_singleton, Matrix.diag_apply, colNormSq_eq,
        inv_mul_cancel₀ (hn a)]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  set Q := P - P'
  have hQh : Qᴴ = Q := by rw [conjTranspose_sub, hPh, hP'h]
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hP2, hPP', hP'P, hP'2]
    abel
  have hQ0 : Q = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hQh, hQ2, trace_sub, htr, htr', sub_self]
  exact (sub_eq_zero.mp hQ0)

/-- **The vectors fixed by a projection of the rank of an orthogonal fixed family are its combinations.** -/
theorem span_of_trace {P : Matrix Y Y ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P) {n : ℕ}
    (v : Fin n → Matrix Y Unit ℂ) (hfix : ∀ a, P * v a = v a)
    (horth : ∀ a b, a ≠ b → (v a)ᴴ * v b = 0) (hne : ∀ a, v a ≠ 0) (htr : P.trace = n)
    (y : Matrix Y Unit ℂ) (hy : P * y = y) : ∃ t : Fin n → ℂ, y = ∑ a, t a • v a := by
  refine ⟨fun a => ((colNormSq (v a) : ℂ))⁻¹ * ((v a)ᴴ * y) () (), ?_⟩
  conv_lhs => rw [← hy, proj_eq_sum_of_trace hPh hP2 v hfix horth hne htr]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ext i u; cases u
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
  ring

end Projection

section Cut

open CategoryTheory MonoidalCategory MulOpposite SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {R : PositiveRead (BalObj.monoidalDagger A)} {Ks : CutStrands R} {Cr : CutCrossingsCore Ks}

/-- **The copies of the centre are central in the vacuum** (Lemma 15.17): the left
multiplication by the value `p` of a state natural for both strand detectors and fixed by the loop projection commutes
with the left multiplication by every vacuum vector. -/
theorem CutVacuumCentre.leftAction_copy_central (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws)
    (ψ : 𝟙_ (BalObj A) ⟶ Ks.hostObj) (hψ : ∀ p, (Cr.Xs p).Natural ψ)
    (hfix : mat (BalObj.hom W.whole.loopProjH) * (mat (BalObj.hom ψ) * refOne F) = mat (BalObj.hom ψ) * refOne F)
    {b : Matrix Ks.hostObj.bo.bim.ι Unit ℂ} (hb : mat (BalObj.hom W.V.e) * b = b) :
    frobeniusLeftAction (cutFlatMul Ks) (mat (BalObj.hom ψ) * refOne F) * frobeniusLeftAction (cutFlatMul Ks) b =
      frobeniusLeftAction (cutFlatMul Ks) b * frobeniusLeftAction (cutFlatMul Ks) (mat (BalObj.hom ψ) * refOne F) := by
  have lw : SpecialDaggerFrobeniusMatrix (cutFlatMul Ks) (cutFlatUnit Ks) 1 := hostFlat_laws Ks.host laws
  have hc := W.hostFlat_comm_states {mat (BalObj.hom ψ) * refOne F} (fun a ha => by rw [ha]; exact hfix)
    (fun a ha => ⟨ψ, hψ, ha.symm⟩) (Set.mem_singleton _) hb
  rw [← leftAction_leftAction lw, ← leftAction_leftAction lw, hc]

/-- **The vacuum part of the loop range lies in the span of the copies** (Lemma 15.17; the input
`hzero`): if the flat centre projection `Z` of the vacuum is a projection fixing every vacuum vector fixed by the loop
projection, and it fixes pairwise orthogonal nonzero vectors `v_a` (the copies), `a ∈ Fin n`, with `Tr Z = n` (the
closure count), every vacuum vector fixed by the loop projection is a combination of the copies. -/
theorem CutVacuumCentre.loopVacuum_span (W : CutVacuumCentre Cr) (Z : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ)
    (hZh : Zᴴ = Z) (hZ2 : Z * Z = Z)
    (hZΛ : ∀ w : Matrix Ks.hostObj.bo.bim.ι Unit ℂ, mat (BalObj.hom W.V.e) * w = w →
      mat (BalObj.hom W.whole.loopProjH) * w = w → Z * w = w)
    {n : ℕ} (v : Fin n → Matrix Ks.hostObj.bo.bim.ι Unit ℂ) (hfix : ∀ a, Z * v a = v a)
    (horth : ∀ a b, a ≠ b → (v a)ᴴ * v b = 0) (hne : ∀ a, v a ≠ 0) (htr : Z.trace = n)
    {w : Matrix Ks.hostObj.bo.bim.ι Unit ℂ} (hw : mat (BalObj.hom W.V.e) * w = w)
    (hΛ : mat (BalObj.hom W.whole.loopProjH) * w = w) : ∃ t : Fin n → ℂ, w = ∑ a, t a • v a :=
  span_of_trace hZh hZ2 v hfix horth hne htr w (hZΛ w hw hΛ)

end Cut

end SymPlGH.Evaluation.Odd.Fine
