module

public import SymPlGH.Paper.Section14StepsCrossingLabels
public import SymPlGH.Paper.Section14StepsClassChannelAt

/-!
# A crossing commutes with the passages of the labels: the square classes and the right colour
(Lemma 14.42)

For a wire `𝔻` of the family passing the right colour wire by `S`, the relation (14.ybfactor) through a wire type `X`
holds with `S^X = S`, case by case:

* **a displacement wire `𝕄` of the left side** (`crossing_right_leftDisplacement`): its base vector `e₀` is
  transparent to the right colour (B1) and to `𝔻`: the induced passage `ĉ` fixes `𝟙𝟙^*` where it does not annihilate
  it (`chat_ones`), commutes with the projection onto `𝕄`, and that projection sends `𝟙𝟙^*` to a multiple of the base
  vector (`dispProj_ones`), so the compression of `ĉ` fixes `e₀` (`compress_baseVector`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCrossingRight

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt SymPlGH.Paper.StepsBaseVector
  SymPlGH.Paper.StepsCrossingLabels SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
open scoped Kronecker ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The matrix `𝟙𝟙^*`. -/
def onesMatrix (ι : Type) : Matrix ι ι ℂ := Matrix.of fun _ _ => 1

/-- **The induced passage fixes `𝟙𝟙^*` where it does not annihilate it.** -/
theorem chat_ones {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (J' J : Λ) : chat (passageBlock c) J' J (onesMatrix ι) = if J' = J then onesMatrix ι else 0 := by
  have hrow : ∀ J'' (j : ι), ∑ k, passageBlock c J'' J' k j = if J'' = J' then 1 else 0 := by
    intro J'' j
    have h := congrFun (hones J'' J') j
    have herm := (hb.hermitian J'' J').eq
    have e : ∀ k, passageBlock c J'' J' k j = star (passageBlock c J'' J' j k) := fun k => by
      conv_lhs => rw [← herm]
      rfl
    simp only [e, ← star_sum]
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    rw [h]
    split_ifs <;> simp
  ext i j
  simp only [chat, onesMatrix, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, mul_one]
  have hcol : ∀ J'' , ∑ k, passageBlock c J'' J i k = if J'' = J then 1 else 0 := by
    intro J''
    have h := congrFun (hones J'' J) i
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    rw [h]
    split_ifs <;> simp
  simp only [← Finset.sum_mul, hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hrow]
  by_cases h : J' = J
  · subst h; simp
  · simp [h, Ne.symm h]

section Disp

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d} [Nonempty ι] (M : DisplacementWire A)

theorem dispBasis_e₀ : StepsDisplacementFrame.dispBasis M *ᵥ e₀ = StepsFiveWire.vec (basis M 0) := by
  funext p
  simp [StepsDisplacementFrame.dispBasis, Matrix.mulVec, dotProduct, e₀, Pi.single_apply, StepsFiveWire.vec]

theorem dispBasis_adj_ones :
    (StepsDisplacementFrame.dispBasis M)ᴴ *ᵥ StepsFiveWire.vec (onesMatrix ι) = ((Fintype.card ι : ℂ) * (sqd d)⁻¹) • e₀ := by
  funext g
  have h := basis_mulVec_one M g
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, StepsDisplacementFrame.dispBasis, Matrix.of_apply,
    StepsFiveWire.vec, onesMatrix, mul_one, Fintype.sum_prod_type]
  have e : ∀ i, ∑ j, star (basis M g i j) = star ((basis M g *ᵥ fun _ => (1 : ℂ)) i) := fun i => by
    simp [Matrix.mulVec, dotProduct, star_sum]
  simp only [e, h]
  by_cases hg : g = 0
  · subst hg
    simp [e₀, conj_sqd, Finset.sum_const, Finset.card_univ]
  · simp [hg, e₀, Pi.single_apply]

theorem dispProj_ones :
    StepsDisplacementFrame.dispProj M *ᵥ StepsFiveWire.vec (onesMatrix ι) = ((Fintype.card ι : ℂ) * (sqd d)⁻¹) • StepsFiveWire.vec (basis M 0) := by
  rw [StepsDisplacementFrame.dispProj, ← Matrix.mulVec_mulVec, dispBasis_adj_ones, Matrix.mulVec_smul, dispBasis_e₀]

/-- **The base vector is transparent to `𝔻`**: the compression of `ĉ` to `𝕄` fixes `e₀` on the diagonal and
annihilates it off the diagonal. -/
theorem compress_baseVector {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (mem : ∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) (z x : Λ) :
    passageBlock (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) z x *ᵥ e₀ =
      if z = x then e₀ else 0 := by
  set B := StepsDisplacementFrame.dispBasis M
  set I := passageBlock (inducedPass (passageBlock c)) z x
  have herm : Iᴴ = I := ((induced_blocks hb).hermitian z x).eq
  have hcomm : StepsDisplacementFrame.dispProj M * I = I * StepsDisplacementFrame.dispProj M :=
    proj_comm_of_preserves herm (induced_preserves M mem z x)
  have hn : ((Fintype.card ι : ℂ) * (sqd d)⁻¹) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (inv_ne_zero (sqd_ne_zero A i))
  have hβ : StepsFiveWire.vec (basis M 0) = ((Fintype.card ι : ℂ) * (sqd d)⁻¹)⁻¹ • (StepsDisplacementFrame.dispProj M *ᵥ StepsFiveWire.vec (onesMatrix ι)) := by
    rw [dispProj_ones, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hIβ : I *ᵥ StepsFiveWire.vec (basis M 0) = if z = x then StepsFiveWire.vec (basis M 0) else 0 := by
    rw [hβ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec,
      show I *ᵥ StepsFiveWire.vec (onesMatrix ι) = StepsFiveWire.vec (chat (passageBlock c) z x (onesMatrix ι)) from induced_mulVec _ z x _,
      chat_ones hb hones]
    split_ifs
    · rfl
    · have : StepsFiveWire.vec (0 : Matrix ι ι ℂ) = 0 := rfl
      rw [this, Matrix.mulVec_zero, smul_zero]
  rw [passageBlock_dispCompress, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dispBasis_e₀, hIβ]
  split_ifs
  · rw [← dispBasis_e₀, Matrix.mulVec_mulVec, StepsDisplacementFrame.dispBasis_iso, Matrix.one_mulVec]
  · exact Matrix.mulVec_zero _

theorem e₀_ne_zero : (e₀ : Fin r → ℂ) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [e₀] at this

/-- **Lemma 14.42, the square classes and the right colour, `X` a displacement wire of the left side**:
with the passage of `𝔻` through `𝕄` the compression of `ĉ` and a passage `g` of the right colour through `𝕄` to
which the base vector is transparent (B1), the carried passage of `S` is `S` itself, and the relation holds with
`S^X = S`. -/
theorem crossing_right_leftDisplacement [Nonempty Λ] {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (mem : ∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)))
    {g : Matrix (Fin r × B) (B × Fin r) ℂ} (hg : CheckerboardBlockProjections g)
    (tg : ∀ b' b, passageBlock g b' b *ᵥ e₀ = if b' = b then e₀ else 0)
    {S : Matrix (B × Λ) (Λ × B) ℂ} (hS : IsLabelPassage S)
    (finite : CarriedFinite (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) g S) :
    carriedPassage (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) g S = S ∧
      TypedReferenceNatural
        (successiveCablePassage (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) g)
        (successiveCablePassage g (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)))
        S S :=
  crossing_of_transparent (compress_induced_blocks M hb mem) hg hS finite e₀_ne_zero
    (compress_baseVector M hb hones mem) tg

/-- The same, with the passage of the right colour through `𝕄` the array of the compressions of `κ` formed with the
exponents `u, u'` (`𝕄` carried into itself by `κ`). -/
theorem crossing_right_leftDisplacement_kap [Nonempty Λ] {c : Matrix (ι × Λ) (Λ × ι) ℂ}
    (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (mem : ∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)))
    {C : Matrix ι ι ℂ} {u u' : ℤ} (hu : (StepsRuns.pw C u).IsHadamard) (hu' : (StepsRuns.pw C u').IsHadamard)
    (hmem : ∀ yh y g, StepsOtherColour.kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)))
    {g : Matrix (Fin r × ι) (ι × Fin r) ℂ} (hg : CheckerboardBlockProjections g)
    (hgb : ∀ yh y, passageBlock g yh y = StepsOtherPassage.compression M C u u' yh y)
    {S : Matrix (ι × Λ) (Λ × ι) ℂ} (hS : IsLabelPassage S)
    (finite : CarriedFinite (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) g S) :
    carriedPassage (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) g S = S ∧
      TypedReferenceNatural
        (successiveCablePassage (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) g)
        (successiveCablePassage g (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)))
        S S :=
  crossing_right_leftDisplacement M hb hones mem hg
    (fun yh y => by rw [hgb]; exact StepsOtherPassage.transparent_of_mem M hu hu' hmem yh y) hS finite

end Disp

end SymPlGH.Paper.StepsCrossingRight
