module

public import SymPlGH.Paper.Section15RefineTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps of openings carried along a chain into an arbitrary reference (Lemma 15.17(b))

Let `R` be a slot resolution of a family of codes `F` and `Cn` a column chain from its reference into an arbitrary
special dagger Frobenius reference `m'` on `Fin k'`. Open carriers of `F` at a corner `V` of the old reference, and
let `D₁`, `D₂` be opened carriers at a corner `V'` of the new reference, given by their passages, on the coordinates
of the old carriers. A map of openings at `V` is extended to the whole old reference, realized along the chain and cut
by `V'` (`refineMat`).

* `ExtUnder`: `V'` lies under the image of the corner `V`;
* `ExtCutNatural`: the realization, cut by `V'`, commutes with the opened right actions of the new reference through
  the passages of the two new carriers;
* `extRefineBim`: the refined map of openings, with matrix `refineMat` (`mat_extRefineBim`); it is functorial, linear
  and compatible with adjoints, and the cut naturality is kept by composites, identities, sums, scalars and adjoints;
* `extRefineBim_carrierHom`: the opening of a natural map of carriers refines to the opening of the same matrix.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Refine

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Cn : RefChain R m' η') {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

variable (V V') in
/-- **The corner `V'` lies under the image of the corner `V`**: the left multiplication by the image of `V Vᴴ`
under the chain fixes the projection of `V'`. -/
def ExtUnder : Prop :=
  frobeniusLeftAction m' (Cn.K * (V * Vᴴ * R.unitCol)) * (V' * V'ᴴ) = V' * V'ᴴ

variable (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hV' : CornerData (regularAlg m' Cn.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg m' Cn.laws)

include hV' hp' in
/-- Under the image of the corner, the right multiplication by the image of `V Vᴴ` fixes `V'`. -/
theorem extUnder_right (hU : ExtUnder Cn V V') : frobRight m' (Cn.K * (V * Vᴴ * R.unitCol)) * V' = V' := by
  have h := (frobRight_mul_proj_of_left Cn.laws hV' hp' hU).1
  calc frobRight m' (Cn.K * (V * Vᴴ * R.unitCol)) * V'
      = frobRight m' (Cn.K * (V * Vᴴ * R.unitCol)) * (V' * V'ᴴ) * V' := by
        rw [Matrix.mul_assoc _ (V' * V'ᴴ), Matrix.mul_assoc V', hV'.iso, Matrix.mul_one]
    _ = V' := by rw [h, Matrix.mul_assoc, hV'.iso, Matrix.mul_one]

include hV' hp' in
/-- **Under the image of the corner, the refined identity is the identity.** -/
theorem extRefineMat_one (hU : ExtUnder Cn V V') :
    refineMat Cn V V' (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ) = 1 :=
  refineMat_one Cn hV' (extUnder_right Cn hV' hp' hU)

variable (V') in
/-- **The cut naturality of a realized map** through two passages of the new reference: the realization of `f`, cut by
the corner `V'`, commutes with the opened right actions of the new reference. -/
def ExtCutNatural (cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ) (cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ)
    (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) : Prop :=
  ∀ t : regularAlg m' Cn.laws, Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) =
    openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) * (Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)))

include hp' in
/-- The realization of a map commutes with the corner projection. -/
theorem ext_realize_comm_proj (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Cn.realizeMat f :=
  leftLin_comm_regular Cn.laws (Cn.leftLin_realizeMat f) hp'

variable {std' : ∀ a : Matrix (Fin k') Unit ℂ, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace}

include hV' in
/-- The corner projection, beside the identity, is idempotent. -/
theorem ext_proj_idem :
    ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [cornerKron_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V'ᴴ, hV'.iso, Matrix.one_mul]

include hp' in
/-- The opened right action through the passage of a new carrier commutes with the corner projection. -/
theorem ext_proj_comm_openedRight (D : OpenedCarrierData Cn.laws std' hV' hp') (T : Matrix (Fin k') (Fin k') ℂ) :
    ((V' * V'ᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m' η' D.c T =
      openedRight m' η' D.c T * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) :=
  openedRight_comm_corner Cn.laws D.cu D.cu' D.passMul hp' T

include hp' in
/-- **Naturality along the chain implies the cut naturality.** -/
theorem extCutNatural_of_natural {D₁ D₂ : OpenedCarrierData Cn.laws std' hV' hp'}
    {f : Matrix (Fin k × D₂.Y) (Fin k × D₁.Y) ℂ} (hn : Cn.Natural D₁.c D₂.c f) : ExtCutNatural Cn V' D₁.c D₂.c f := by
  intro t
  rw [Matrix.mul_assoc, ext_proj_comm_openedRight Cn hV' hp' D₁, ← Matrix.mul_assoc, hn t, Matrix.mul_assoc]

include hV' hp' in
/-- **The refined map commutes with the compressed right actions of the new reference** under the cut
naturality. -/
theorem extRefineMat_right_cut {D₁ D₂ : OpenedCarrierData Cn.laws std' hV' hp'}
    (g : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ) (hn : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V g))
    (t : regularAlg m' Cn.laws) :
    refineMat Cn V V' g * ((V'ᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * openedRight m' η' D₁.c (t : Matrix (Fin k') (Fin k') ℂ) *
        (V' ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) =
      ((V'ᴴ ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * openedRight m' η' D₂.c (t : Matrix (Fin k') (Fin k') ℂ) *
        (V' ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) * refineMat Cn V V' g := by
  have iso' : V' * V'ᴴ * V' = V' := by rw [Matrix.mul_assoc, hV'.iso, Matrix.mul_one]
  have hc := ext_realize_comm_proj Cn hp' (cornerExtend V g)
  have hnt := hn t
  unfold refineMat
  set Gm := Cn.realizeMat (cornerExtend V g)
  set oY := openedRight m' η' D₁.c (t : Matrix (Fin k') (Fin k') ℂ)
  set oZ := openedRight m' η' D₂.c (t : Matrix (Fin k') (Fin k') ℂ)
  set PY := (V' * V'ᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)
  set PZ := (V' * V'ᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)
  set A := V'ᴴ ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)
  set AY := V'ᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)
  set B := V' ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)
  set BZ := V' ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)
  have g1 : B * AY = PY := cornerKron_mul _ _
  have g4 : BZ * A = PZ := cornerKron_mul _ _
  have hB : PY * B = B := by rw [cornerKron_mul, iso']
  calc A * Gm * B * (AY * oY * B) = A * (Gm * PY * oY) * B := by
        rw [← g1]; simp only [Matrix.mul_assoc]
    _ = A * (oZ * (Gm * PY)) * B := by rw [hnt]
    _ = A * oZ * (Gm * (PY * B)) := by simp only [Matrix.mul_assoc]
    _ = A * oZ * (PZ * Gm * B) := by rw [← hc, Matrix.mul_assoc Gm PY B]
    _ = A * oZ * BZ * (A * Gm * B) := by rw [← g4]; simp only [Matrix.mul_assoc]

include hV' hp' in
/-- **The cut naturality is kept by composites.** -/
theorem extCutNatural_mul {D₁ D₂ D₃ : OpenedCarrierData Cn.laws std' hV' hp'}
    {f : Matrix (Fin k × D₂.Y) (Fin k × D₁.Y) ℂ} {g : Matrix (Fin k × D₃.Y) (Fin k × D₂.Y) ℂ}
    (hf : LeftLin (F.compMulOf sort R.ι) f) (hg : LeftLin (F.compMulOf sort R.ι) g)
    (hnf : ExtCutNatural Cn V' D₁.c D₂.c f) (hng : ExtCutNatural Cn V' D₂.c D₃.c g) :
    ExtCutNatural Cn V' D₁.c D₃.c (g * f) := by
  intro t
  rw [Cn.realizeMat_mul hf hg]
  have cZ := ext_proj_comm_openedRight Cn hV' hp' D₂ (t : Matrix (Fin k') (Fin k') ℂ)
  have e : Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) =
      ((V' * V'ᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) := by
    rw [← Matrix.mul_assoc, ← ext_realize_comm_proj Cn hp' f, Matrix.mul_assoc, ext_proj_idem Cn hV']
  have hnft := hnf t
  have hngt := hng t
  set Gf := Cn.realizeMat f
  set Gg := Cn.realizeMat g
  set PY := (V' * V'ᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)
  set PZ := (V' * V'ᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)
  set oY := openedRight m' η' D₁.c (t : Matrix (Fin k') (Fin k') ℂ)
  set oZ := openedRight m' η' D₂.c (t : Matrix (Fin k') (Fin k') ℂ)
  set oW := openedRight m' η' D₃.c (t : Matrix (Fin k') (Fin k') ℂ)
  calc Gg * Gf * PY * oY = Gg * (Gf * PY * oY) := by simp only [Matrix.mul_assoc]
    _ = Gg * (oZ * (Gf * PY)) := by rw [hnft]
    _ = Gg * (oZ * PZ * (Gf * PY)) := by rw [Matrix.mul_assoc oZ PZ, ← e]
    _ = Gg * PZ * oZ * (Gf * PY) := by rw [← cZ]; simp only [Matrix.mul_assoc]
    _ = oW * (Gg * PZ) * (Gf * PY) := by rw [hngt]
    _ = oW * (Gg * Gf * PY) := by rw [Matrix.mul_assoc, Matrix.mul_assoc Gg PZ, ← e]; simp only [Matrix.mul_assoc]

include hV' hp' in
/-- **Under the image of the corner, the identity is cut natural.** -/
theorem extCutNatural_one (hU : ExtUnder Cn V V') (D : OpenedCarrierData Cn.laws std' hV' hp') :
    ExtCutNatural Cn V' D.c D.c (cornerExtend V (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) := by
  intro t
  have h := (frobRight_mul_proj_of_left Cn.laws hV' hp' hU).1
  have e : Cn.realizeMat (cornerExtend V (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) *
      ((V' * V'ᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = (V' * V'ᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
    rw [cornerExtend_one, realizeMat_kron_one, cornerKron_mul, h]
  rw [e, ext_proj_comm_openedRight Cn hV' hp' D]

include hV' hp' in
/-- **The cut naturality is kept by adjoints.** -/
theorem extCutNatural_conjTranspose {D₁ D₂ : OpenedCarrierData Cn.laws std' hV' hp'}
    {f : Matrix (Fin k × D₂.Y) (Fin k × D₁.Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f)
    (hnf : ExtCutNatural Cn V' D₁.c D₂.c f) : ExtCutNatural Cn V' D₂.c D₁.c fᴴ := by
  intro t
  have hst : ((Star.star t : regularAlg m' Cn.laws) : Matrix (Fin k') (Fin k') ℂ) =
      (t : Matrix (Fin k') (Fin k') ℂ)ᴴ := rfl
  have h := congrArg conjTranspose (hnf (Star.star t))
  have hc := congrArg conjTranspose (ext_realize_comm_proj Cn hp' f)
  simp only [conjTranspose_mul, hst, openedRight_conjTranspose Cn.laws Cn.std t.2,
    conjTranspose_conjTranspose, proj_adj] at h hc
  rw [Cn.realizeMat_conjTranspose hf]
  rw [hc] at h
  exact h.symm

/-- **The cut naturality is kept by sums.** -/
theorem extCutNatural_add {cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ} {cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ}
    {f g : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : ExtCutNatural Cn V' cY cZ f) (hg : ExtCutNatural Cn V' cY cZ g) :
    ExtCutNatural Cn V' cY cZ (f + g) := by
  intro t
  rw [Cn.realizeMat_add, Matrix.add_mul, Matrix.add_mul, hf t, hg t, ← Matrix.mul_add, ← Matrix.add_mul]

/-- **The cut naturality is kept by scalar multiples.** -/
theorem extCutNatural_smul {cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ} {cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ}
    (a : ℂ) {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : ExtCutNatural Cn V' cY cZ f) :
    ExtCutNatural Cn V' cY cZ (a • f) := by
  intro t
  rw [Cn.realizeMat_smul, Matrix.smul_mul, Matrix.smul_mul, hf t, Matrix.mul_smul]

/-- **The zero map is cut natural.** -/
theorem extCutNatural_zero (cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ) (cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ) :
    ExtCutNatural Cn V' cY cZ (0 : Matrix (Fin k × Z) (Fin k × Y) ℂ) := by
  intro t
  have h := Cn.realizeMat_smul (0 : ℂ) (0 : Matrix (Fin k × Z) (Fin k × Y) ℂ)
  rw [zero_smul, zero_smul] at h
  rw [h, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]

/-- The refined map is additive. -/
theorem extRefineMat_add (g h : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    refineMat Cn V V' (g + h) = refineMat Cn V V' g + refineMat Cn V V' h := by
  unfold refineMat cornerExtend
  rw [Matrix.mul_add, Matrix.add_mul, Cn.realizeMat_add, Matrix.mul_add, Matrix.add_mul]

/-- The refined map is homogeneous. -/
theorem extRefineMat_smul (a : ℂ) (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    refineMat Cn V V' (a • g) = a • refineMat Cn V V' g := by
  unfold refineMat cornerExtend
  rw [Matrix.mul_smul, Matrix.smul_mul, Cn.realizeMat_smul, Matrix.mul_smul, Matrix.smul_mul]

end Refine

section Openings

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Cn : RefChain R m' η') {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hV' : CornerData (regularAlg m' Cn.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg m' Cn.laws)
  {std' : ∀ a : Matrix (Fin k') Unit ℂ, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace}
  {D₁ D₂ D₃ : OpenedCarrierData Cn.laws std' hV' hp'}
  {P : F.Carrier D₁.Y} {Q : F.Carrier D₂.Y} {S : F.Carrier D₃.Y}
  {passP : CPass R V P} {passQ : CPass R V Q} {passS : CPass R V S}

/-- **A map of openings at the corner `V` carried to the corner `V'` of the new reference** (Lemma 15.17(b)): when
the realization of its extension is cut natural, the refined matrix is a map of the openings of the new carriers. -/
def extRefineBim (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hn : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat φ))) : D₁.letter ⟶ D₂.letter :=
  BimCat.ofMat (refineMat Cn V V' (fmat φ))
    (fun x => by
      rw [OpenedCarrierData.letter_left, OpenedCarrierData.letter_left]
      exact refineMat_left Cn hV' _ (Supported.pre x).2)
    (fun y => by
      rw [OpenedCarrierData.letter_right, OpenedCarrierData.letter_right]
      simp only [OpenedCarrierData.rightW, OpenedCarrierData.W_adj]
      exact extRefineMat_right_cut Cn hV' hp' _ hn (Supported.pre (unop y)))

theorem mat_extRefineBim (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hn) :
    BimCat.mat (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) φ hn) = refineMat Cn V V' (fmat φ) :=
  rfl

/-- Equal maps of openings have equal refined maps. -/
theorem extRefineBim_congr {φ ψ : FO R hV hp P passP ⟶ FO R hV hp Q passQ} (e : φ = ψ) (hφ hψ) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) φ hφ =
      extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) ψ hψ := by
  subst e; rfl

include hV' hp' in
/-- **The cut naturality of composites.** -/
theorem extCutNatural_comp (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (ψ : FO R hV hp Q passQ ⟶ FO R hV hp S passS)
    (hφ : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat φ)))
    (hψ : ExtCutNatural Cn V' D₂.c D₃.c (cornerExtend V (fmat ψ))) :
    ExtCutNatural Cn V' D₁.c D₃.c (cornerExtend V (fmat (φ ≫ ψ))) := by
  rw [fmat_comp, cornerExtend_mul R.specialDaggerFrobenius hV]
  exact extCutNatural_mul Cn hV' hp' (leftLin_cornerExtend_bimHom hV hp φ) (leftLin_cornerExtend_bimHom hV hp ψ) hφ hψ

/-- **The refined map of a composite is the composite of the refined maps.** -/
theorem extRefineBim_comp (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (ψ : FO R hV hp Q passQ ⟶ FO R hV hp S passS) (hφ hψ hφψ) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₃) (φ ≫ ψ) hφψ =
      extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) φ hφ ≫
        extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₃) ψ hψ := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, mat_extRefineBim, mat_extRefineBim, mat_extRefineBim, fmat_comp]
  exact refineMat_mul Cn hV hV' hp' (cornerLeftComm_of_bimHom hV hp ψ) (cornerLeftComm_of_bimHom hV hp φ)

include hV' hp' in
/-- **Under the image of the corner, the identity is cut natural.** -/
theorem extCutNatural_id (hU : ExtUnder Cn V V') :
    ExtCutNatural Cn V' D₁.c D₁.c (cornerExtend V (fmat (𝟙 (FO R hV hp P passP)))) :=
  extCutNatural_one Cn hV' hp' hU D₁

/-- **Under the image of the corner, the refined identity is the identity.** -/
theorem extRefineBim_id (hU : ExtUnder Cn V V') (hn) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁) (𝟙 (FO R hV hp P passP)) hn = 𝟙 _ := by
  apply BimCat.mat_injective
  rw [mat_extRefineBim, fmat_id, BimCat.mat_id]
  exact extRefineMat_one Cn hV' hp' hU

include hV' hp' in
/-- **The cut naturality of adjoints.** -/
theorem extCutNatural_adj (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hφ : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat φ))) :
    ExtCutNatural Cn V' D₂.c D₁.c (cornerExtend V (fmat (BimCat.adj φ))) := by
  rw [fmat_adj, cornerExtend_conjTranspose]
  exact extCutNatural_conjTranspose Cn hV' hp' (leftLin_cornerExtend_bimHom hV hp φ) hφ

/-- **The refined map of an adjoint is the adjoint of the refined map.** -/
theorem extRefineBim_adj (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hφ hφ') :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₁) (BimCat.adj φ) hφ' =
      BimCat.adj (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) φ hφ) := by
  apply BimCat.mat_injective
  rw [mat_extRefineBim, fmat_adj, BimCat.mat_adj, mat_extRefineBim]
  exact refineMat_conjTranspose Cn hV (cornerLeftComm_of_bimHom hV hp φ)

/-- **The cut naturality of sums.** -/
theorem extCutNatural_add' (φ ψ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hφ : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat φ)))
    (hψ : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat ψ))) :
    ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat (φ + ψ))) := by
  have e : cornerExtend V (fmat (φ + ψ)) = cornerExtend V (fmat φ) + cornerExtend V (fmat ψ) := by
    rw [fmat_add]; unfold cornerExtend; rw [Matrix.mul_add, Matrix.add_mul]
  rw [e]
  exact extCutNatural_add Cn hφ hψ

/-- **The cut naturality of scalar multiples.** -/
theorem extCutNatural_smul' (a : ℂ) (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hφ : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat φ))) :
    ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat (a • φ))) := by
  have e : cornerExtend V (fmat (a • φ)) = a • cornerExtend V (fmat φ) := by
    rw [fmat_smul]; unfold cornerExtend; rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact extCutNatural_smul Cn a hφ

/-- **The zero map of openings is cut natural.** -/
theorem extCutNatural_zero' :
    ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat (0 : FO R hV hp P passP ⟶ FO R hV hp Q passQ))) := by
  have e : cornerExtend V (fmat (0 : FO R hV hp P passP ⟶ FO R hV hp Q passQ)) = 0 := by
    change cornerExtend V 0 = 0
    unfold cornerExtend; rw [Matrix.mul_zero, Matrix.zero_mul]
  rw [e]
  exact extCutNatural_zero Cn _ _

/-- **The refined map of a sum is the sum of the refined maps.** -/
theorem extRefineBim_add (φ ψ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hφ hψ hφψ) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) (φ + ψ) hφψ =
      extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) φ hφ +
        extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) ψ hψ := by
  apply BimCat.mat_injective
  rw [mat_extRefineBim, fmat_add, extRefineMat_add]
  rfl

/-- **The refined map of a scalar multiple is the scalar multiple of the refined map.** -/
theorem extRefineBim_smul (a : ℂ) (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hφ hcφ) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) (a • φ) hcφ = a • extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) φ hφ := by
  apply BimCat.mat_injective
  rw [mat_extRefineBim, fmat_smul, extRefineMat_smul]
  rfl

/-- **The refined zero map is zero.** -/
theorem extRefineBim_zero (h0) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) (0 : FO R hV hp P passP ⟶ FO R hV hp Q passQ) h0 = 0 := by
  apply BimCat.mat_injective
  have h := extRefineMat_smul Cn (V := V) (V' := V') (0 : ℂ) (0 : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ)
  rw [zero_smul, zero_smul] at h
  exact h

include hV' hp' in
/-- **A refined matrix equal to the matrix of a map of the new openings is cut natural.** -/
theorem extCutNatural_of_refineMat_eq (g : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ) (ψ' : D₁.letter ⟶ D₂.letter)
    (h : refineMat Cn V V' g = BimCat.mat ψ') : ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V g) := by
  intro t
  set M : Matrix (Fin r' × D₂.Y) (Fin r' × D₁.Y) ℂ := BimCat.mat ψ' with hM
  have key : M * ((V'ᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * openedRight m' η' D₁.c
      (t : Matrix (Fin k') (Fin k') ℂ) * (V' ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) =
      ((V'ᴴ ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * openedRight m' η' D₂.c (t : Matrix (Fin k') (Fin k') ℂ) *
        (V' ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) * M := by
    have e := ψ'.right_comm (op ⟨cornerHom hV' t, t, rfl⟩)
    rw [← OpenedCarrierData.rightW_eq_right D₁ t.2, ← OpenedCarrierData.rightW_eq_right D₂ t.2] at e
    exact e
  rw [← h] at key
  unfold refineMat at key
  have hc := ext_realize_comm_proj Cn hp' (cornerExtend V g)
  have cY := ext_proj_comm_openedRight Cn hV' hp' D₁ (t : Matrix (Fin k') (Fin k') ℂ)
  have cZ := ext_proj_comm_openedRight Cn hV' hp' D₂ (t : Matrix (Fin k') (Fin k') ℂ)
  have iY := ext_proj_idem Cn hV' (Y := D₁.Y)
  have hkey := congrArg (fun M => (V' ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * M * (V'ᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) key
  simp only at hkey
  set Gm := Cn.realizeMat (cornerExtend V g)
  set oY := openedRight m' η' D₁.c (t : Matrix (Fin k') (Fin k') ℂ)
  set oZ := openedRight m' η' D₂.c (t : Matrix (Fin k') (Fin k') ℂ)
  set PY := (V' * V'ᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)
  set PZ := (V' * V'ᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)
  have bY : ∀ M : Matrix (Fin k' × D₁.Y) (Fin k' × D₁.Y) ℂ,
      (V' ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * ((V'ᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * M) = PY * M := fun M => by
    rw [← Matrix.mul_assoc, cornerKron_mul]
  have bZ : ∀ M : Matrix (Fin k' × D₂.Y) (Fin k' × D₁.Y) ℂ,
      (V' ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * ((V'ᴴ ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * M) = PZ * M := fun M => by
    rw [← Matrix.mul_assoc, cornerKron_mul]
  have bY' : (V' ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (V'ᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = PY := cornerKron_mul _ _
  simp only [Matrix.mul_assoc, bY, bZ, bY'] at hkey
  have hG : PZ * (Gm * PY) = Gm * PY := by rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, iY]
  have l : PZ * (Gm * (PY * (oY * PY))) = Gm * PY * oY := by
    have e1 : PY * (oY * PY) = PY * oY := by rw [← cY, ← Matrix.mul_assoc, iY]
    rw [e1, ← Matrix.mul_assoc Gm, ← Matrix.mul_assoc PZ, hG]
  have rr : PZ * (oZ * (PZ * (Gm * PY))) = oZ * (Gm * PY) := by
    rw [hG, ← Matrix.mul_assoc, cZ, Matrix.mul_assoc, hG]
  rw [l, rr] at hkey
  exact hkey

include hV hV' hp' in
/-- **Under the image of the corner, the opening of a natural map of carriers refines to the opening of the same
matrix.** -/
theorem extRefineMat_one_kron (hU : ExtUnder Cn V V') {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (f : Matrix Z Y ℂ) :
    refineMat Cn V V' ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) = (1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ f := by
  have hR := extUnder_right Cn hV' hp' hU
  have hl1 : LeftLin (F.compMulOf sort R.ι) ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← cornerExtend_one]
    exact leftLin_cornerExtend R.specialDaggerFrobenius hV
      (cornerLeftComm_one (m := F.compMulOf sort R.ι) R.specialDaggerFrobenius)
  unfold refineMat
  rw [cornerExtend_one_kron, Cn.realizeMat_mul hl1 (leftLin_one_kronecker _ f), Cn.realizeMat_one_kronecker,
    realizeMat_kron_one, Matrix.mul_assoc, Matrix.mul_assoc, cornerKron_mul, hR, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hV'.iso, Matrix.one_mul]

include hV' hp' passP passQ in
/-- **The opening of a natural map of carriers is cut natural** for passages natural for the same matrix, under the
image of the corner. -/
theorem extCutNatural_carrierHom (hU : ExtUnder Cn V V') {f : Matrix D₂.Y D₁.Y ℂ} (hf : Carrier.Hom P Q f)
    (hf' : OpenedCarrierData.PassNatural D₁ D₂ f) :
    ExtCutNatural Cn V' D₁.c D₂.c (cornerExtend V (fmat (carrierHom R hV hp hf passP passQ))) :=
  extCutNatural_of_refineMat_eq Cn hV' hp' _ (OpenedCarrierData.openedHom f hf')
    (extRefineMat_one_kron Cn hV hV' hp' hU f)

/-- **The openings of natural maps of carriers refine to the openings of the same matrices** (under the image of the
corner). -/
theorem extRefineBim_carrierHom (hU : ExtUnder Cn V V') {f : Matrix D₂.Y D₁.Y ℂ} (hf : Carrier.Hom P Q f)
    (hf' : OpenedCarrierData.PassNatural D₁ D₂ f) (hn) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₂) (carrierHom R hV hp hf passP passQ) hn =
      OpenedCarrierData.openedHom f hf' := by
  apply BimCat.mat_injective
  rw [mat_extRefineBim]
  exact extRefineMat_one_kron Cn hV hV' hp' hU f

/-- **Under the image of the corner, a scalar multiple of the identity refines to the same scalar multiple.** -/
theorem extRefineBim_smul_id (hU : ExtUnder Cn V V') (a : ℂ) (hn) :
    extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁) (a • 𝟙 (FO R hV hp P passP)) hn = a • 𝟙 _ := by
  apply BimCat.mat_injective
  rw [mat_extRefineBim, fmat_smul, fmat_id, extRefineMat_smul, extRefineMat_one Cn hV' hp' hU]
  rfl

end Openings

end SymPlGH.Paper.Section15
