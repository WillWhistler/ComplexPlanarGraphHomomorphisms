module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Codes.FrobPointsRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened projections of the places are right linear (Lemma 13.19, opened points)

Lemma 13.19 (opened points: the merges intertwine both actions; a reader which is a natural dagger
action of a code splits a strand into orthogonal bimodule projections `Θ_i`; the passage of a line through the
frame), Lemma 13.23.

For any code `s` of the family, with projection `P`, not necessarily COPY:

* the adjoint crossing of the line of `s` over a word is the successive passage of the passages of the letters through
  the line, cut to the codes of the letter and of the line (`FrobCodeFamily.lineCrossOver_cons_conjTranspose_supp`,
  `FrobCodeFamily.cross_conjTranspose_supp`);
* an action of `s` on a carrier whose slices are natural for the passage of every code through the carrier and through
  the line of `s` is natural for the cable of the carrier over every word and the adjoint crossing of the line over the
  word (`FrobCodeFamily.cable_sliceNatural_lineCrossOver`), and in the coordinates of a resolution for the passage of
  the regular frame through the carrier (`FrameResolution.carrierPass_sliceNatural`);
* the images of the coordinates of the code at a place pass the frame through the line of the code
  (`FrameResolution.placeImages_pass`);
* the opened projection of a place is the action reader of these images and of the adjoint slices
  (`FrameResolution.openedProj_eq_placeReader`), and it commutes with the right action of the frame through the
  inverse passage of the carrier (`FrameResolution.openedProj_natural`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Matrix Kronecker

section Passages

variable {Y Z U : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]

/-- **Naturality for a line cut on its passed input**: a family natural for a line passage is natural for the line cut
on the passed leg by a matrix `P` with `Σ_x'' P_(x'', x) ρ_(x'') = ρ_x`. -/
theorem passReaderNatural_cutLine {pass : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {ρ : Z → Matrix Y Y ℂ} (P : Matrix Z Z ℂ) (hP : ∀ x, ∑ x'', P x'' x • ρ x'' = ρ x)
    (nat : PassReaderNatural pass line ρ) :
    PassReaderNatural pass (line * ((1 : Matrix U U ℂ) ⊗ₖ P)) ρ := by
  intro a c x
  have hb : ∀ b x', passageBlock (line * ((1 : Matrix U U ℂ) ⊗ₖ P)) b c x' x =
      ∑ x'', P x'' x * passageBlock line b c x' x'' := by
    intro b x'
    simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul]
    simp [mul_comm]
  simp only [hb, Finset.sum_smul]
  calc passageBlock pass a c * ρ x = ∑ x'', P x'' x • (passageBlock pass a c * ρ x'') := by
        rw [← hP x, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Matrix.mul_smul _ _ _
    _ = ∑ x'', P x'' x • ∑ b, ∑ x', passageBlock line b c x' x'' • (ρ x' * passageBlock pass a b) := by
        simp only [nat a c]
    _ = _ := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]

end Passages

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {s : σ}

/-- The crossing cut to the two codes keeps the code of the letter on its output. -/
theorem cross_mul_proj_supp (a : σ) (c : (F.code a).H) (s₃ y : (F.code s).H) (b : (F.code a).H) :
    ∑ a₃, (F.code a).P c a₃ * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) =
      (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b) := by
  have hG : ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) *
      (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) = F.T s a * ((F.code s).P ⊗ₖ (F.code a).P) := by
    rw [F.T_support, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (F.code a).idem, Matrix.one_mul]
  have e := congrFun (congrFun hG (c, s₃)) (y, b)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  exact e

/-- The crossing cut to the two codes keeps the code of the line on its output. -/
theorem cross_mul_proj_line_supp (a : σ) (c : (F.code a).H) (s₄ y : (F.code s).H) (b : (F.code a).H) :
    ∑ s₃, (F.code s).P s₄ s₃ * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b) =
      (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₄) (y, b) := by
  have hG : ((1 : Matrix (F.code a).H (F.code a).H ℂ) ⊗ₖ (F.code s).P) *
      (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) = F.T s a * ((F.code s).P ⊗ₖ (F.code a).P) := by
    rw [F.T_support, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (F.code s).idem, Matrix.one_mul]
  have e := congrFun (congrFun hG (c, s₄)) (y, b)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simpa [kroneckerMap_apply, Matrix.one_apply] using e

/-- **The crossing of a line over a word, one letter at a time**, for the line of any code. -/
theorem lineCrossOver_cons_apply_supp (a : σ) (w : List σ) (c : (F.code a).H) (t : F.word w)
    (x y : (F.code s).H) (b : (F.code a).H) (t' : F.word w) :
    F.lineCrossOver s (a :: w) ((c, t), x) (y, (b, t')) =
      ∑ s₃, F.lineCrossOver s w (t, x) (s₃, t') * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b) := by
  have e : ∀ s₄, ∑ j : (F.code s).H × F.word w,
      F.lineCrossOver s w (t, x) j * F.wordProj (s :: w) j (s₄, t') = F.lineCrossOver s w (t, x) (s₄, t') :=
    fun s₄ => congrFun (congrFun (F.mul_wordProj (mat_isDiagram (F.crossOver s w)))
      ((wordSnoc (fun t => (F.code t).H) w s).symm (t, x))) (s₄, t')
  have hw : ∀ (s₃ s₄ : (F.code s).H) (t₃ : F.word w),
      F.wordProj (s :: w) (s₃, t₃) (s₄, t') = (F.code s).P s₃ s₄ * F.wordProj w t₃ t' := fun _ _ _ => rfl
  rw [lineCrossOver_cons_apply]
  calc ∑ a₃, ∑ s₃, ∑ t₃, (F.code a).P c a₃ * F.lineCrossOver s w (t, x) (s₃, t₃) *
        ((F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) * F.wordProj w t₃ t')
      = ∑ s₃, ∑ t₃, F.lineCrossOver s w (t, x) (s₃, t₃) * F.wordProj w t₃ t' *
          (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₃ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₃ _ => ?_
        rw [← cross_mul_proj_supp a c s₃ y b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s₃, ∑ t₃, ∑ s₄, F.lineCrossOver s w (t, x) (s₃, t₃) * ((F.code s).P s₃ s₄ * F.wordProj w t₃ t') *
          (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₄) (y, b) := by
        refine Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun t₃ _ => ?_
        rw [← cross_mul_proj_line_supp a c s₃ y b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s₄, ∑ s₃, ∑ t₃, F.lineCrossOver s w (t, x) (s₃, t₃) * ((F.code s).P s₃ s₄ * F.wordProj w t₃ t') *
          (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₄) (y, b) :=
        (Finset.sum_congr rfl fun s₃ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ s₄, (∑ j : (F.code s).H × F.word w,
          F.lineCrossOver s w (t, x) j * F.wordProj (s :: w) j (s₄, t')) *
          (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₄) (y, b) := by
        refine Finset.sum_congr rfl fun s₄ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₃ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t₃ _ => by rw [hw]
    _ = _ := by simp only [e]

/-- **The adjoint crossing of a line over a word is the successive passage of its adjoint crossings with the
letters**, for the line of any code. -/
theorem lineCrossOver_cons_conjTranspose_supp (a : σ) (w : List σ) :
    (F.lineCrossOver s (a :: w))ᴴ =
      successiveCablePassage (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P))ᴴ (F.lineCrossOver s w)ᴴ := by
  ext ⟨y, b, t'⟩ ⟨⟨c, t⟩, x⟩
  rw [conjTranspose_apply, lineCrossOver_cons_apply_supp]
  show star (∑ s₃, F.lineCrossOver s w (t, x) (s₃, t') * (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (c, s₃) (y, b)) =
    (passageBlock (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P))ᴴ b c * passageBlock (F.lineCrossOver s w)ᴴ t' t) y x
  simp only [passageBlock, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The adjoint crossing of the line of a code with a letter is the passage of the letter through the line, cut to the
two codes. -/
theorem cross_conjTranspose_supp (a : σ) :
    (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P))ᴴ = F.T a s * ((F.code a).P ⊗ₖ (F.code s).P) := by
  have h1 : (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P))ᴴ = (F.T s a)ᴴ * ((F.code a).P ⊗ₖ (F.code s).P) := by
    have e := congrArg Matrix.conjTranspose (F.T_support s a)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, (F.code s).adj,
      (F.code a).adj] at e
    rw [conjTranspose_mul, conjTranspose_kronecker, (F.code s).adj, (F.code a).adj]
    exact e
  rw [h1, F.opposite s a]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **An action natural slice by slice is natural for the cable over every word cut to the codes and the adjoint
crossing of the line over the word**, for any code whose slices read their input on the code. -/
theorem cable_sliceNatural_lineCrossOver (V : F.Carrier Y) (ρ : (F.code s).H → Matrix Y Y ℂ)
    (hP : ∀ x, ∑ x'', (F.code s).P x'' x • ρ x'' = ρ x)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) ρ) :
    ∀ w : List σ, PassReaderNatural (V.cable w * (F.wordProj w ⊗ₖ (1 : Matrix Y Y ℂ))) (F.lineCrossOver s w)ᴴ ρ
  | [] => by
    intro a c x
    have hb : ∀ a c, passageBlock (V.cable [] * (F.wordProj [] ⊗ₖ (1 : Matrix Y Y ℂ))) a c = 1 := by
      intro a c
      ext y z
      show (V.cable [] * ((1 : Matrix (F.word []) (F.word []) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ))) (y, a) (c, z) = _
      rw [Matrix.one_kronecker_one, Matrix.mul_one, V.cable_nil]
      rfl
    have hl : ∀ b x', passageBlock (F.lineCrossOver s [])ᴴ b c x' x = (F.code s).P x' x := by
      intro b x'
      show star (F.lineCrossOver s [] ((), x) (x', ())) = _
      show star (F.wordProj [s] (x, ()) (x', ())) = _
      rw [F.wordProj_single]
      show star ((F.code s).P x x') = _
      rw [← conjTranspose_apply, (F.code s).adj]
    simp only [hb, hl, Matrix.one_mul, Matrix.mul_one]
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (F.word []) = 1 from rfl, one_smul, hP x]
  | a :: w => by
    have e1 : V.cable (a :: w) * (F.wordProj (a :: w) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        successiveCablePassage (V.pass a * ((F.code a).P ⊗ₖ (1 : Matrix Y Y ℂ)))
          (V.cable w * (F.wordProj w ⊗ₖ (1 : Matrix Y Y ℂ))) :=
      successiveCablePassage_mul_kronecker (V.pass a) (V.cable w) (F.code a).P (F.wordProj w)
    have e2 : (F.lineCrossOver s (a :: w))ᴴ =
        successiveCablePassage (F.T a s * ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) *
          ((1 : Matrix (F.code a).H (F.code a).H ℂ) ⊗ₖ (F.code s).P)) (F.lineCrossOver s w)ᴴ := by
      rw [lineCrossOver_cons_conjTranspose_supp, cross_conjTranspose_supp, Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e1, e2]
    exact successiveCablePassage_readerNatural
      (passReaderNatural_cutLine (F.code s).P hP
        (passReaderNatural_restrict (F.code a).P (F.code a).idem (F.laws a s).support (nat a)))
      (cable_sliceNatural_lineCrossOver V ρ hP nat w)

namespace Coords.FrameResolution

variable {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

/-- **An action natural slice by slice is natural for the passages of the regular frame** through the carrier and
through the line of the code, in the coordinates of a resolution, for any code. -/
theorem carrierPass_sliceNatural (V : F.Carrier Y) (ρ : (F.code s).H → Matrix Y Y ℂ)
    (hP : ∀ x, ∑ x'', (F.code s).P x'' x • ρ x'' = ρ x)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) ρ) :
    PassReaderNatural (R.carrierPass V) (R.lineCompress s) ρ := by
  set Pw : Matrix C.frameCode.H C.frameCode.H ℂ := F.wordProj C.frameWord with hPwdef
  have hPw : Pw * C.frameCode.P = C.frameCode.P := F.wordProj_mul (mat_isDiagram (F.injProj C.frameWord))
  have hwP : C.frameCode.P * Pw = C.frameCode.P := F.mul_wordProj (mat_isDiagram (F.injProj C.frameWord))
  have hι : Pw * R.ι = R.ι := by
    rw [← R.P_mul_ι, ← Matrix.mul_assoc, hPw]
  have hcomm : C.framePass V * (Pw ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * (C.framePass V * (Pw ⊗ₖ (1 : Matrix Y Y ℂ))) := by
    rw [R.range, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPw, Matrix.one_mul, ← Matrix.mul_assoc,
      ← C.framePass_regular V, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hwP, Matrix.one_mul]
  have hpass : R.carrierPass V = ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * (C.framePass V * (Pw ⊗ₖ (1 : Matrix Y Y ℂ))) *
      (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    show passCompress R.ι (C.framePass V) = _
    rw [passCompress, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) (C.framePass V),
      Matrix.mul_assoc (((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * C.framePass V), ← Matrix.mul_kronecker_mul, hι,
      Matrix.one_mul]
  rw [hpass]
  exact compressed_passReaderNatural _ _ R.ι ρ R.iso hcomm
    (cable_sliceNatural_lineCrossOver V ρ hP nat C.frameWord)

/-- **The image of a coordinate of a code at a place** (Lemma 13.19, `γ_x(e_h)`), as a vector of the regular frame. -/
def placeImage (s : σ) (x : C.X s) (h : (F.code s).H) : Fin k → ℂ :=
  R.copyImage s (Fintype.equivFin (C.X s) x) h

/-- **The right multiplication by the image of a coordinate at a place is its slot reader.** -/
theorem rightMulM_placeImage (s : σ) (x : C.X s) (h : (F.code s).H) :
    rightMulM R.toSlotFrame.mul (R.placeImage s x h) = R.z s h x := by
  rw [placeImage, R.rightMulM_copyImage, Equiv.symm_apply_apply]

/-- **The images of the coordinates of a code at a place pass the regular frame through the line of the code**
(Lemmas 13.19 and 13.23): `m (γ_x ⊗ 1) = m (1 ⊗ γ_x) c_Dᴴ`, for any code. -/
theorem placeImages_pass (s : σ) (x : C.X s) :
    ImagesPass R.toSlotFrame.mul (R.placeImage s x) (R.lineCompress s) := by
  set i := Fintype.equivFin (C.X s) x
  set G := C.gmat s ((Fintype.equivFin (C.X s)).symm i) with hGdef
  have hPG : C.frameCode.P * G = G := C.P_mul_gmat s _
  have hm : R.toSlotFrame.mul = R.ιᴴ * C.frameCode.m * (R.ι ⊗ₖ R.ι) := rfl
  have hl : (R.lineCompress s)ᴴ = (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) * C.lineCableMat s *
      ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
    simp only [lineCompress, passCompress, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e1 : (R.ι ⊗ₖ R.ι) * ((R.ιᴴ * G) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (G ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.range, hPG, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have e2 : (R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (R.ιᴴ * G)) *
      (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) = C.frameCode.P ⊗ₖ G := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc R.ι, R.range, hPG,
      Matrix.mul_one]
  have e3 : C.frameCode.m * (C.frameCode.P ⊗ₖ G) =
      C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) := by
    rw [show C.frameCode.P ⊗ₖ G = (C.frameCode.P ⊗ₖ C.frameCode.P) *
        ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPG], ← Matrix.mul_assoc, C.frameCode.mul_input]
  have hX := C.m_mul_gmat_kronecker_one s ((Fintype.equivFin (C.X s)).symm i)
  show R.toSlotFrame.mul * (Matrix.of (fun t (h : (F.code s).H) => R.copyImage s i h t) ⊗ₖ
      (1 : Matrix (Fin k) (Fin k) ℂ)) = R.toSlotFrame.mul * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      Matrix.of (fun t (h : (F.code s).H) => R.copyImage s i h t)) * (R.lineCompress s)ᴴ
  rw [R.copyImage_matrix, hm, hl]
  calc R.ιᴴ * C.frameCode.m * (R.ι ⊗ₖ R.ι) * ((R.ιᴴ * G) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
      = R.ιᴴ * (C.frameCode.m * (G ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ))) *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
        rw [Matrix.mul_assoc (R.ιᴴ * C.frameCode.m), e1]
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) * C.lineCableMat s) *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by rw [hX]
    _ = R.ιᴴ * (C.frameCode.m * ((R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (R.ιᴴ * G)) *
          (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)))) * C.lineCableMat s *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
        rw [e2, e3]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hGdef]
        simp only [Matrix.mul_assoc]

variable {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ}

/-- **The opened projection of a place is the action reader of the images of the coordinates at the place and of the
adjoint slices**: `Θ_x = Σ_c R(γ_x(e_c)) ⊗ ρ_cᴴ`. -/
theorem openedProj_eq_placeReader (hρ : (F.code s).PlaceAction ρ) (x : C.X s) :
    R.openedProj s ρ x =
      actionReader R.toSlotFrame.mul (R.placeImage s x) fun c => (placeSlice ρ c)ᴴ := by
  unfold openedProj actionReader
  simp only [R.rightMulM_placeImage, hρ.dagger, kronecker_sum_place, R.conjTranspose_z, sum_kronecker_place]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul]

end Coords.FrameResolution

end FrobCodeFamily

/-- **The coaction of the adjoint slices of a natural family passes the reference** (the entrywise adjoint of
`PassReaderNatural` through the inverse passages; no self-adjointness of the family). -/
theorem PassReaderNatural.coaction_conjTranspose_apply {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y]
    [DecidableEq Y] [Fintype X] {ρ : X → Matrix Y Y ℂ} {pass : Matrix (Y × G) (G × Y) ℂ}
    {line : Matrix (X × G) (G × X) ℂ} (nat : PassReaderNatural pass line ρ) (u : G) (x : X) (y y' : Y) (w : G) :
    ∑ y₁, (ρ x)ᴴ y y₁ * passᴴ (u, y₁) (y', w) =
      ∑ w₂, ∑ x₁, ∑ y₂, lineᴴ (u, x) (x₁, w₂) * passᴴ (w₂, y) (y₂, w) * (ρ x₁)ᴴ y₂ y' := by
  have n := congrFun (congrFun (nat w u x) y') y
  have n' := congrArg star n
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock,
    star_sum, star_mul', Finset.mul_sum] at n'
  simp only [Matrix.conjTranspose_apply]
  rw [show (∑ y₁, star (ρ x y₁ y) * star (pass (y', w) (u, y₁))) =
      ∑ y₁, star (pass (y', w) (u, y₁)) * star (ρ x y₁ y) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, n']
  refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun y₂ _ => by ring

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y] {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ}

/-- **The opened projection of a place is right linear** (Lemmas 13.19 and 13.23): for an action of any code on the
strand of a carrier, natural slice by slice for the passage of every code through the carrier and through the line of
the code, the opened projection commutes with the right action of the regular frame through the inverse passage of
the carrier. -/
theorem openedProj_natural (hρ : (F.code s).PlaceAction ρ) (V : F.Carrier Y)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (x : C.X s) :
    R.openedProj s ρ x * rightActThrough R.toSlotFrame.mul (R.carrierPass V)ᴴ =
      rightActThrough R.toSlotFrame.mul (R.carrierPass V)ᴴ *
        (R.openedProj s ρ x ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  have natF := R.carrierPass_sliceNatural V (placeSlice ρ) hρ.sum_P_smul nat
  have hp := R.placeImages_pass s x
  rw [R.openedProj_eq_placeReader hρ x]
  set m := R.toSlotFrame.mul
  set h := R.placeImage s x
  set line := R.lineCompress s
  set pass := R.carrierPass V
  refine actionReader_right_of_star m R.toSlotFrame.mul_assoc h (fun c => (placeSlice ρ c)ᴴ) _
    fun t y y' w => ?_
  calc ∑ c, ∑ u, ∑ y₁, rightMulM m (h c) t u * (placeSlice ρ c)ᴴ y y₁ * passᴴ (u, y₁) (y', w)
      = ∑ c, ∑ u, rightMulM m (h c) t u *
          ∑ w₂, ∑ x₁, ∑ y₂, lineᴴ (u, c) (x₁, w₂) * passᴴ (w₂, y) (y₂, w) * (placeSlice ρ x₁)ᴴ y₂ y' := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
        rw [← PassReaderNatural.coaction_conjTranspose_apply natF u c y y' w, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w₂, ∑ x₁, ∑ y₂, (∑ u, ∑ c, rightMulM m (h c) t u * lineᴴ (u, c) (x₁, w₂)) *
          (passᴴ (w₂, y) (y₂, w) * (placeSlice ρ x₁)ᴴ y₂ y') := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.1),
          fun q => (q.2.2.2.2, q.2.2.2.1, q.1, q.2.1, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
        rw [← hp.leftMul_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
