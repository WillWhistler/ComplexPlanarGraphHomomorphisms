module

public import SymPlGH.Evaluation.Odd.Fine.CornerActNatural
public import SymPlGH.Evaluation.Odd.Structure.OuterWireAct
public import SymPlGH.Evaluation.Odd.Fine.CornerIncl

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right action of `N` on the corner is the opened corner action (Lemma 15.16)

Lemma 15.16 (`A := pNp = p calA`, after rescaling; `act'(y ⊗ d) := j_L(d) y` is actual, since `j_L(d)` is the
composite of the mask, the source, the left neutral action of `h_R^(1/2) J_L d` on the left carrier, the conjugate
source and the mask).

With `U` the masked source, `J` the fine incidence (the class indicator of the fine classes scaled by the
class scale `s`, an isometry `D_L → A_L`), `copy^*` the pointwise product and `act'` the corner action:

* `MaskedHadamardClassNumbering.classDiagonal_mul_source`: the class projections commute with `U U^*`
  (Lemma 15.16: `U^* Δ_l U` is the rank-one projection `j_L(e_l)ᵀ`);
* `copy_maskedSource_fine`: `copy^* (U ⊗ J) = s U act'`: the pointwise product of `A_L` on `V`
  restricted to `U Y_S ⊗ J D_L` is `s` times the corner action;
* `copy_fine_fine`, `fine_onesCol`: `copy^* (J ⊗ J) = s J copy^*` and `J 1 = s 1`: `J/s` is the unital
  algebra map of the class indicators, so `J` is multiplicative and unital up to `s`;
* `Fine.carrierHom_tensor_openedTensorHom`: such matrix identities open to identities of the opened maps
  (Lemma 13.19, through the naturality of the tensor comparison).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- Entries of the fine incidence matrix. -/
theorem fineIncidence_apply (C : MaskedHadamardClassNumbering H S) (x : Fin q) (l : S) :
    fineIncidence C x l =
      if (C.row x).2 = l then hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) else 0 := by
  simp only [fineIncidence, Matrix.submatrix_apply, hadamardClassIncidence, Matrix.of_apply,
    Equiv.refl_apply]

/-- **The class projections commute with the range projection of the masked source** (Lemma 15.16). -/
theorem MaskedHadamardClassNumbering.classDiagonal_mul_source {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (l : S) :
    C.classDiagonal l * (C.maskedSource * C.maskedSourceᴴ) =
      (C.maskedSource * C.maskedSourceᴴ) * C.classDiagonal l := by
  have hiso := C.maskedSource_isometry hadamard
  have hline := F.fineSourceCorner_eq_line hadamard l
  simp only at hline
  set v := F.referenceSourceBasis.submatrix id (fun _ : Unit => l) with hv
  have hvv : vᴴ * v = 1 := by
    ext u u'
    have h := congrFun (congrFun F.referenceSourceBasis_unitary.1 l) l
    simp only [Matrix.one_apply_eq] at h
    simp only [Matrix.mul_apply, hv, conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply,
      Subsingleton.elim u u', ite_true]
    rw [← h, Matrix.mul_apply]
    simp only [conjTranspose_apply]
  have hF : (C.maskedSourceᴴ * C.classDiagonal l * C.maskedSource) *
      (C.maskedSourceᴴ * C.classDiagonal l * C.maskedSource) =
      C.maskedSourceᴴ * C.classDiagonal l * C.maskedSource := by
    have e : C.maskedSourceᴴ * C.classDiagonal l * C.maskedSource = C.fineSourceCorner l := rfl
    rw [e, hline, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hvv, Matrix.one_mul]
  exact corner_commute _ hiso _ (C.classDiagonal_conjTranspose l) (C.classDiagonal_idem l) hF

/-- The pointwise product of `U` and `J`, entrywise: `copy^* (U ⊗ J) (x, (y, l)) = s (Δ_l U)(x, y)`. -/
theorem copy_maskedSource_fine_apply (C : MaskedHadamardClassNumbering H S) (x : Fin q) (y l : S) :
    ((coordinateCopy (C := Fin q))ᴴ * (C.maskedSource ⊗ₖ fineIncidence C)) x (y, l) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
        (C.classDiagonal l * C.maskedSource) x y := by
  rw [coordinateCopy_adjoint_mul_apply, kroneckerMap_apply, fineIncidence_apply]
  simp only [MaskedHadamardClassNumbering.classDiagonal, Matrix.diagonal_mul]
  split_ifs <;> ring

/-- **The pointwise product of `A_L` on the corner is `s` times the corner action** (Lemma 15.16):
`copy^* (U ⊗ J) = s U act'`. -/
theorem copy_maskedSource_fine {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard) :
    (coordinateCopy (C := Fin q))ᴴ * (C.maskedSource ⊗ₖ fineIncidence C) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) •
        (C.maskedSource * familyAct F.referenceSourceEndInclusion) := by
  have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨C.referenceClass⟩
  have hs := hadamardClassScale_ne_zero' (Fin (Fintype.card (Fin q) / S.card))
  have hiso := C.maskedSource_isometry hadamard
  rw [familyAct_eq_copy F hadamard, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul,
    Matrix.mul_assoc C.maskedSourceᴴ, ← Matrix.mul_assoc C.maskedSource]
  have e : ∀ l : S, C.classDiagonal l * C.maskedSource =
      (C.maskedSource * C.maskedSourceᴴ) * (C.classDiagonal l * C.maskedSource) := by
    intro l
    rw [← Matrix.mul_assoc, ← C.classDiagonal_mul_source F hadamard l, Matrix.mul_assoc,
      Matrix.mul_assoc, hiso, Matrix.mul_one]
  symm
  ext x yl
  obtain ⟨y, l⟩ := yl
  rw [Matrix.mul_apply, copy_maskedSource_fine_apply, e l, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [copy_maskedSource_fine_apply]
  ring

/-- **The fine incidence is multiplicative up to the class scale**: `copy^* (J ⊗ J) = s J copy^*`. -/
theorem copy_fine_fine (C : MaskedHadamardClassNumbering H S) :
    (coordinateCopy (C := Fin q))ᴴ * (fineIncidence C ⊗ₖ fineIncidence C) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) •
        (fineIncidence C * (coordinateCopy (C := S))ᴴ) := by
  ext x ⟨l, l'⟩
  rw [coordinateCopy_adjoint_mul_apply, kroneckerMap_apply, Matrix.smul_apply, Matrix.mul_apply,
    Finset.sum_eq_single l]
  · simp only [conjTranspose_apply, coordinateCopy, fineIncidence_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases h1 : (C.row x).2 = l
    · by_cases h2 : l' = l
      · subst h2
        simp [h1]
      · have h4 : ¬ l = l' := fun h => h2 h.symm
        simp [h1, h2, h4]
    · simp [h1]
  · intro t _ ht
    simp only [conjTranspose_apply, coordinateCopy, Prod.mk.injEq]
    simp [Ne.symm ht]
  · simp

/-- **The fine incidence is unital up to the class scale**: `J 1 = s 1`. -/
theorem fine_onesCol (C : MaskedHadamardClassNumbering H S) :
    fineIncidence C * Fine.onesCol S =
      hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) • Fine.onesCol (Fin q) := by
  ext x u
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [fineIncidence_apply, Fine.onesCol, Matrix.of_apply, mul_one, smul_eq_mul]
  rw [Finset.sum_ite_eq]
  simp

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {X Y X' Y' Z Z' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype X']
  [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z] [Fintype Z']
  [DecidableEq Z']

/-- The opening of a scaled natural map is the scaled opening. -/
theorem carrierHom_smul {P : F.Carrier X} {Q : F.Carrier Y} {f : Matrix Y X ℂ} (hf : Carrier.Hom P Q f)
    (c : ℂ) (hcf : Carrier.Hom P Q (c • f)) (pP : CPass R V P) (pQ : CPass R V Q) :
    carrierHom R hV hp hcf pP pQ = c • carrierHom R hV hp hf pP pQ := by
  apply BimCat.mat_injective
  rw [BimCat.mat_smul, mat_carrierHom, mat_carrierHom]
  exact kronecker_smul c _ _

/-- **A matrix square of tensor carriers opens to a square of opened maps** (Lemma 13.19): if
`h (f ⊗ g) = c (e h')` for natural maps, then `(F(f) ⊗ F(g)) F(h) = c F(h') F(e)` on the openings, the
tensor maps read through the tensor comparison. -/
theorem carrierHom_tensor_openedTensorHom {P : F.Carrier X} {Q : F.Carrier Y} {P' : F.Carrier X'}
    {Q' : F.Carrier Y'} {Zc : F.Carrier Z} {Zc' : F.Carrier Z'} {f : Matrix X' X ℂ} {g : Matrix Y' Y ℂ}
    {h : Matrix Z' (X' × Y') ℂ} {h' : Matrix Z (X × Y) ℂ} {e : Matrix Z' Z ℂ}
    (hf : Carrier.Hom P P' f) (hg : Carrier.Hom Q Q' g) (hh : Carrier.Hom (P'.tensor Q') Zc' h)
    (hh' : Carrier.Hom (P.tensor Q) Zc h') (he : Carrier.Hom Zc Zc' e) (c : ℂ)
    (hmat : h * (f ⊗ₖ g) = c • (e * h')) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) (pP' : CPass R V P') (pQ' : CPass R V Q')
    (pP'Q' : CPass R V (P'.tensor Q')) (pZ : CPass R V Zc) (pZ' : CPass R V Zc') :
    (carrierHom R hV hp hf pP pP' ⊗ₘ carrierHom R hV hp hg pQ pQ') ≫
        openedTensorHom R hV hp hh pP' pQ' pP'Q' pZ' =
      c • (openedTensorHom R hV hp hh' pP pQ pPQ pZ ≫ carrierHom R hV hp he pZ pZ') := by
  unfold openedTensorHom
  rw [← reassoc_of% (carrierTensorIso_natural R hV hp hf hg pP pQ pPQ pP' pQ' pP'Q'), carrierHom_comp,
    Category.assoc, carrierHom_comp, ← Linear.comp_smul]
  congr 1
  apply BimCat.mat_injective
  rw [BimCat.mat_smul, mat_carrierHom, mat_carrierHom]
  change (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (h * (f ⊗ₖ g)) = c • ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (e * h'))
  rw [hmat]
  exact kronecker_smul c _ _

end SymPlGH.Evaluation.Odd.Fine
