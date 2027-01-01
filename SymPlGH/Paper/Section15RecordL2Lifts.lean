module

public import SymPlGH.Paper.Section15GradeZeroObjectsRecord

/-!
# Rule (L2) at the record: the lifts of the maps of `𝔉₀`, normalised, and the objects of grade zero they carry

Step 15.p.9.cuts carries the part of grade zero of every string into a string of copies of the generating wire by an
injective map `g` of `𝔉₀` (Lemma 15.44, proof of (iii)); its Gram is a positive multiple `g^* g = r 1`, and the map
that is isometric is `g / √r`, whose lift (L2) is an injective map of bimodules. At the record a lift `F` of `g` is a
bimodule map with `F^* P_U F = r P_X`, `P_U` the projection of the target and `P_X` that of the source; the lift of
`g / √r` is `s⁻¹ F` for a root `s` of `r` in the record field, `conj s · s = r`.

* `l2Normalize`: the lift `s⁻¹ F` of the normalised map; `obimod_l2Normalize`: it is a bimodule map;
  `l2Normalize_compress`: **it compresses `P_U` to `P_X`**, `(s⁻¹ F)^* P_U (s⁻¹ F) = P_X`;
  `unitValC_l2Normalize`: its value is that of `F` divided by `√r` when `s` is read in `ℂ` as `√r`.
* `conj_mul_self_of_sqrt`: a root `s` of `r` read in `ℂ` as `√ρ`, with `r` read as the positive real `ρ`, satisfies
  `conj s · s = r` (the normalising factor of (L2)).
* `GradeZeroLift.of_gram`, `GradeZeroLift.of_gram_sqrt`: **the source of a lift `F` with Gram `r P_X` over a lift of
  the family is in the family**: `P_X` is `f^* P_U f` for `f = s⁻¹ F` (the constructor `carry`).
* `GradeZeroLift.of_gram_word`, `GradeZeroLift.of_gram_word_sqrt`: the same into a word `U` of generating letters
  (the hosts and the two-letter parts), as in step 15.p.9.cuts: every (O1) object whose part is carried into a word
  of the generating letters by a lift with Gram `r P_X` is in the family; `GradeZeroLift.of_gram_word_cut`: every
  (O2) cut `q` below such a part is in the family (`q ⊗ 1`).
* `exists_wordEmb_of_gram`: the injective bimodule map of the step, `f^* P_U f = P_X`, from a lift with Gram `r P_X`.

Paper: rule (L2); step 15.p.9.cuts; Lemma 15.44(iii); the objects of grade zero (O1), (O2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### The lift of the normalised map -/

section Normalise

/-- **The lift of the normalised map `g / √r`** (L2): the lift `F` of `g` divided by a root `s` of `r`. -/
def l2Normalize (s : L.K) {w w' : List (Fin R.letters)} (F : R.OMap w w') : R.OMap w w' := s⁻¹ • F

/-- The lift of the normalised map is a bimodule map. -/
theorem obimod_l2Normalize (s : L.K) {w w' : List (Fin R.letters)} {F : R.OMap w w'} (hF : R.OBimod laws F) :
    R.OBimod laws (l2Normalize s F) :=
  obimod_smul s⁻¹ hF

/-- **The lift of the normalised map compresses the target to the source** (L2): if `F^* P' F = (conj s · s) P`,
then `(s⁻¹ F)^* P' (s⁻¹ F) = P`. -/
theorem l2Normalize_compress {s : L.K} (hs : s ≠ 0) {w w' : List (Fin R.letters)} {F : R.OMap w w'}
    {P : R.OMap w w} {P' : R.OMap w' w'}
    (h : ocomp laws (oadj laws F) (ocomp laws P' F) = (R.conj s * s) • P) :
    ocomp laws (oadj laws (l2Normalize s F)) (ocomp laws P' (l2Normalize s F)) = P := by
  have hc : R.conj s ≠ 0 := (map_ne_zero (R.conj)).mpr hs
  unfold l2Normalize
  rw [oadj_smul, ocomp_smul_right, ocomp_smul_left, ocomp_smul_right, h, smul_smul, smul_smul, map_inv₀]
  have e : (R.conj s)⁻¹ * s⁻¹ * (R.conj s * s) = 1 := by field_simp
  rw [e, one_smul]

/-- **The value of the lift of the normalised map** is the value of the lift `F` divided by `√ρ`, for a root `s` read
in `ℂ` as `√ρ`. -/
theorem unitValC_l2Normalize {s : L.K} {ρ : ℝ} (hsρ : L.complexEmbedding s = (Real.sqrt ρ : ℂ))
    {w w' : List (Fin R.letters)} (F : R.OMap w w') :
    R.unitValC laws (l2Normalize s F) = ((Real.sqrt ρ : ℂ))⁻¹ • R.unitValC laws F := by
  unfold l2Normalize
  rw [unitValC_smul_eq, map_inv₀, hsρ]

/-- **The normalising factor of (L2)**: a root `s` read in `ℂ` as `√ρ`, of an element `r` read in `ℂ` as the positive
real `ρ`, satisfies `conj s · s = r`. -/
theorem conj_mul_self_of_sqrt (laws : R.Laws) {s r : L.K} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsρ : L.complexEmbedding s = (Real.sqrt ρ : ℂ)) (hr : L.complexEmbedding r = (ρ : ℂ)) :
    R.conj s * s = r := by
  apply L.complexEmbedding.injective
  rw [map_mul, laws.conj_embedding, hsρ, hr, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hρ]

theorem ne_zero_of_sqrt {s : L.K} {ρ : ℝ} (hρ : 0 < ρ) (hsρ : L.complexEmbedding s = (Real.sqrt ρ : ℂ)) :
    s ≠ 0 := by
  intro h
  rw [h, map_zero] at hsρ
  have h0 : Real.sqrt ρ = 0 := by exact_mod_cast hsρ.symm
  exact (Real.sqrt_pos.mpr hρ).ne' h0

end Normalise

/-! ### The objects carried by the lifts -/

section Carried

variable {W : R.WholeLifts laws} {T : LiftTests R laws}

namespace GradeZeroLift

/-- **The source of a lift with Gram `r P` over a lift of the family is in the family** (L2; step 15.p.9.cuts): `P`
is `f^* P' f` for the lift `f = s⁻¹ F` of the normalised map. -/
theorem of_gram {w w' : List (Fin R.letters)} {P : R.OMap w w} {P' : R.OMap w' w'} (hP' : GradeZeroLift W T w' P')
    {F : R.OMap w w'} (hF : R.OBimod laws F) {s : L.K} (hs : s ≠ 0)
    (h : ocomp laws (oadj laws F) (ocomp laws P' F) = (R.conj s * s) • P) : GradeZeroLift W T w P := by
  have H := hP'.carry (l2Normalize s F) (obimod_l2Normalize s hF)
  rwa [l2Normalize_compress hs h] at H

/-- **The source of a lift with Gram `r P` over a lift of the family is in the family**, for a positive real scale `ρ`
read from `r` and a root of it in the record field. -/
theorem of_gram_sqrt {w w' : List (Fin R.letters)} {P : R.OMap w w} {P' : R.OMap w' w'}
    (hP' : GradeZeroLift W T w' P') {F : R.OMap w w'} (hF : R.OBimod laws F) {s r : L.K} {ρ : ℝ} (hρ : 0 < ρ)
    (hsρ : L.complexEmbedding s = (Real.sqrt ρ : ℂ)) (hr : L.complexEmbedding r = (ρ : ℂ))
    (h : ocomp laws (oadj laws F) (ocomp laws P' F) = r • P) : GradeZeroLift W T w P :=
  of_gram hP' hF (ne_zero_of_sqrt hρ hsρ) (by rw [conj_mul_self_of_sqrt laws hρ.le hsρ hr]; exact h)

/-- **(O1) at the lifts** (step 15.p.9.cuts): the part `P` of a string, carried into a word `U` of generating letters
by a lift `F` with Gram `r P`, is in the family. -/
theorem of_gram_word {w : List (Fin R.letters)} {P : R.OMap w w} (U : List (W.T ⊕ T.ι))
    {F : R.OMap w (mixWWord W T U)} (hF : R.OBimod laws F) {s : L.K} (hs : s ≠ 0)
    (h : ocomp laws (oadj laws F) (ocomp laws (mixProjWord W T U) F) = (R.conj s * s) • P) :
    GradeZeroLift W T w P :=
  of_gram (GradeZeroLift.word U) hF hs h

/-- **(O1) at the lifts**, for a positive real scale with a root in the record field. -/
theorem of_gram_word_sqrt {w : List (Fin R.letters)} {P : R.OMap w w} (U : List (W.T ⊕ T.ι))
    {F : R.OMap w (mixWWord W T U)} (hF : R.OBimod laws F) {s r : L.K} {ρ : ℝ} (hρ : 0 < ρ)
    (hsρ : L.complexEmbedding s = (Real.sqrt ρ : ℂ)) (hr : L.complexEmbedding r = (ρ : ℂ))
    (h : ocomp laws (oadj laws F) (ocomp laws (mixProjWord W T U) F) = r • P) : GradeZeroLift W T w P :=
  of_gram_sqrt (GradeZeroLift.word U) hF hρ hsρ hr h

/-- **(O2) at the lifts** (step 15.p.9.cuts): a self-adjoint idempotent bimodule map `q` below a part `P` carried into
a word of generating letters by a lift with Gram `r P` is in the family (`q ⊗ 1`). -/
theorem of_gram_word_cut {w : List (Fin R.letters)} {P q : R.OMap w w} (U : List (W.T ⊕ T.ι))
    {F : R.OMap w (mixWWord W T U)} (hF : R.OBimod laws F) {s : L.K} (hs : s ≠ 0)
    (h : ocomp laws (oadj laws F) (ocomp laws (mixProjWord W T U) F) = (R.conj s * s) • P)
    (hq : R.OBimod laws q) (hqa : oadj laws q = q) (hqq : ocomp laws q q = q) (hqP : ocomp laws q P = q) :
    GradeZeroLift W T w q :=
  (of_gram_word U hF hs h).cut_below hq hqa hqq hqP

end GradeZeroLift

/-- **The injective bimodule map of step 15.p.9.cuts from a lift with Gram `r P`**: the lift `f = s⁻¹ F` of the
normalised map is a bimodule map with `f^* P_U f = P`. -/
theorem exists_wordEmb_of_gram {w : List (Fin R.letters)} {P : R.OMap w w} (U : List (W.T ⊕ T.ι))
    {F : R.OMap w (mixWWord W T U)} (hF : R.OBimod laws F) {s : L.K} (hs : s ≠ 0)
    (h : ocomp laws (oadj laws F) (ocomp laws (mixProjWord W T U) F) = (R.conj s * s) • P) :
    ∃ f : R.OMap w (mixWWord W T U), R.OBimod laws f ∧
      ocomp laws (oadj laws f) (ocomp laws (mixProjWord W T U) f) = P ∧ f = s⁻¹ • F :=
  ⟨l2Normalize s F, obimod_l2Normalize s hF, l2Normalize_compress hs h, rfl⟩

end Carried

end SymPlGH.Paper.Section15Steps
