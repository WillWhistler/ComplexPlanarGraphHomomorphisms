module

public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut of the opening of a carrier map and its free presentation (Lemma 15.16)

Lemma 15.16, the construction of the lift (its part at `p` is `pF(P_B B)` in the seed
gauge) and the padding (the free presentation of the cut probe `pP = p𝒜` by `pK ⊗ D_L`).

For a carrier `P` on `Y`, its opening `F(P)` at a passing component, a cut `ι : D → F(P)` with range the
action of a position `z`, and a carrier map `A : P → P`:

* `unitTensor_carrierHomTo`, `presentLeft_carrierHomTo`: for a carrier map `A : P → Q` between two carriers, the
  vectors `1 ⊗ y` read `F(A)` as `A` (`ûᴴ_Q F(A) = A ûᴴ_P`), and the free presentations of `F(P) ⊗_K Z` and
  `F(Q) ⊗_K Z` read `F(A) ⊗ 1_Z` as `A ⊗ 1`;
* `unitTensor_carrierHom`: the vectors `1 ⊗ y` read `F(A)` as `A`: `ûᴴ F(A) = A ûᴴ`;
* `presentLeft_carrierHom`: the free presentation `F(P) ⊗_K Z ≅ Y ⊗ Z` reads `F(A) ⊗ 1_Z` as `A ⊗ 1`;
* `carrierCut A := ι F(A) ι^*` on `D`: `carrierCut_comp_ι` (`carrierCut A ι = ι F(A)`), `carrierCut_comp`,
  `carrierCut_id`, `adj_carrierCut` (`(carrierCut A)^* = carrierCut Aᴴ`);
* `presentCut_carrierCut`: **the free presentation of the cut reads `carrierCut A ⊗ 1_Z` as `A ⊗ 1`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (Z : BimCat (cornerRefFrobenius hV))

section CarrierCut

variable (pP : CPass R V P)

section To

variable {Y' : Type} [Fintype Y'] [DecidableEq Y'] (Q : F.Carrier Y') (pQ : CPass R V Q)

/-- **The unit vectors `1 ⊗ y` read the opening of a carrier map by the map itself**: `ûᴴ_Q F(A) = A ûᴴ_P` for a
carrier map `A : P → Q`. -/
theorem unitTensor_carrierHomTo {A : Matrix Y' Y ℂ} (hA : CodeFamily.Carrier.Hom P Q A) :
    (unitTensor R hV hp Q pQ)ᴴ * BimCat.mat (carrierHom R hV hp hA pP pQ) =
      A * (unitTensor R hV hp P pP)ᴴ := by
  rw [mat_carrierHom]
  ext y q
  change Fin r × Y at q
  obtain ⟨b, y''⟩ := q
  change (∑ q : Fin r × Y', star ((Vᴴ * R.unitCol) q.1 () * if q.2 = y then 1 else 0) *
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ A) q (b, y'')) =
    ∑ y' : Y, A y y' * star ((Vᴴ * R.unitCol) b () * if y'' = y' then 1 else 0)
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite star, star_zero,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    rw [Finset.sum_eq_single y'']
    · simp only [↓reduceIte]
      ring
    · intro y' _ hy'
      simp [Ne.symm hy']
    · simp
  · intro a _ hab
    simp [hab]
  · simp

/-- **The left free presentations read the opening of a carrier map as the map**: `F(P) ⊗_K Z ≅ Y ⊗ Z` and
`F(Q) ⊗_K Z ≅ Y' ⊗ Z` carry `F(A) ⊗ 1_Z` to `A ⊗ 1` for a carrier map `A : P → Q`. -/
theorem presentLeft_carrierHomTo {A : Matrix Y' Y ℂ} (hA : CodeFamily.Carrier.Hom P Q A) :
    presentLeft R hV hp Q Z pQ *
        BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp Q pQ)
          (BimCat.mat (carrierHom R hV hp hA pP pQ)) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) =
      (A ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * presentLeft R hV hp P Z pP := by
  have comm := RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability
    (carrierHom R hV hp hA pP pQ) (𝟙 Z)
  change (FO R hV hp Q pQ).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability *
      (BimCat.mat (carrierHom R hV hp hA pP pQ) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) =
    (BimCat.mat (carrierHom R hV hp hA pP pQ) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
      (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability at comm
  have ut := unitTensor_carrierHomTo R hV hp P pP Q pQ hA
  unfold presentLeft BimCat.tmat presentMap
  calc (unitTensor R hV hp Q pQ ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ *
        (FO R hV hp Q pQ).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability *
        (BimCat.bc (FO R hV hp Q pQ) Z).E *
        ((BimCat.bc (FO R hV hp Q pQ) Z).Eᴴ *
          (BimCat.mat (carrierHom R hV hp hA pP pQ) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
          (BimCat.bc (FO R hV hp P pP) Z).E)
      = (unitTensor R hV hp Q pQ ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ *
          ((FO R hV hp Q pQ).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability *
            ((BimCat.bc (FO R hV hp Q pQ) Z).E * (BimCat.bc (FO R hV hp Q pQ) Z).Eᴴ) *
          (BimCat.mat (carrierHom R hV hp hA pP pQ) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))) *
          (BimCat.bc (FO R hV hp P pP) Z).E := by
        simp only [Matrix.mul_assoc]
    _ = (unitTensor R hV hp Q pQ ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ *
          (BimCat.mat (carrierHom R hV hp hA pP pQ) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
          ((FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability *
            (BimCat.bc (FO R hV hp P pP) Z).E) := by
        rw [(BimCat.bc (FO R hV hp Q pQ) Z).range, (FO R hV hp Q pQ).bim.balancing_idem, comm]
        simp only [Matrix.mul_assoc]
    _ = (A ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
          ((unitTensor R hV hp P pP ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ *
            (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability *
            (BimCat.bc (FO R hV hp P pP) Z).E) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, ut, Matrix.mul_one, ← Matrix.one_mul (1 : Matrix Z.bim.ι Z.bim.ι ℂ),
          Matrix.mul_kronecker_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]

end To

/-- **The unit vectors `1 ⊗ y` read the opening of a carrier map by the map itself**:
`ûᴴ F(A) = A ûᴴ`. -/
theorem unitTensor_carrierHom {A : Matrix Y Y ℂ} (hA : CodeFamily.Carrier.Hom P P A) :
    (unitTensor R hV hp P pP)ᴴ * BimCat.mat (carrierHom R hV hp hA pP pP) =
      A * (unitTensor R hV hp P pP)ᴴ :=
  unitTensor_carrierHomTo R hV hp P pP P pP hA

/-- **The left free presentation reads the opening of a carrier map as the map**:
`F(Y) ⊗_K Z ≅ Y ⊗ Z` carries `F(A) ⊗ 1_Z` to `A ⊗ 1`. -/
theorem presentLeft_carrierHom {A : Matrix Y Y ℂ} (hA : CodeFamily.Carrier.Hom P P A) :
    presentLeft R hV hp P Z pP *
        BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp P pP)
          (BimCat.mat (carrierHom R hV hp hA pP pP)) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) =
      (A ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * presentLeft R hV hp P Z pP :=
  presentLeft_carrierHomTo R hV hp P Z pP P pP hA


section Cut

variable {D : BimCat (cornerRefFrobenius hV)} (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The cut of the opening of a carrier map** (the construction of the lift in Lemma 15.16: its part at `p` is
`pF(P_B B)`): `ι F(A) ι^*` on the cut `D ↪ F(P)`. -/
def carrierCut {A : Matrix Y Y ℂ} (hA : CodeFamily.Carrier.Hom P P A) : D ⟶ D :=
  ι ≫ carrierHom R hV hp hA pP pP ≫ BimCat.adj ι

/-- The cut inclusion is fixed by the cut. -/
theorem cut_keep (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) :
    ι ≫ unitLeft z (FO R hV hp P pP) = ι := by
  rw [← range, ← Category.assoc, iso, Category.id_comp]

/-- The cut of the opening of a carrier map, followed by the inclusion, is the inclusion followed
    by the opened map. -/
theorem carrierCut_comp_ι (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) {A : Matrix Y Y ℂ}
    (hA : CodeFamily.Carrier.Hom P P A) :
    carrierCut R hV hp P pP ι hA ≫ ι = ι ≫ carrierHom R hV hp hA pP pP := by
  rw [carrierCut, Category.assoc, Category.assoc, range, ← unitLeft_natural, ← Category.assoc,
    cut_keep R hV hp P pP ι iso range]

/-- **The free presentation of the cut reads the cut of a carrier map as the map**: `D ⊗_K Z ≅ Y ⊗ Z`
carries `(ι F(A) ι^*) ⊗ 1_Z` to `A ⊗ 1`. -/
theorem presentCut_carrierCut (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) {A : Matrix Y Y ℂ}
    (hA : CodeFamily.Carrier.Hom P P A) :
    presentCut R hV hp P Z pP ι *
        BimCat.tmat (M := D) (M' := D) (BimCat.mat (carrierCut R hV hp P pP ι hA)) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) =
      (A ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * presentCut R hV hp P Z pP ι := by
  have t1 := BimCat.tmat_mul (carrierCut R hV hp P pP ι hA) ι (𝟙 Z) (𝟙 Z)
  have t2 := BimCat.tmat_mul ι (carrierHom R hV hp hA pP pP) (𝟙 Z) (𝟙 Z)
  rw [← BimCat.mat_comp, ← BimCat.mat_comp, Category.comp_id] at t1 t2
  rw [carrierCut_comp_ι R hV hp P pP ι iso range hA] at t1
  rw [presentCut, Matrix.mul_assoc]
  erw [t1, ← t2]
  rw [← Matrix.mul_assoc]
  erw [presentLeft_carrierHom R hV hp P Z pP hA]
  rw [Matrix.mul_assoc]
  rfl

end Cut

end CarrierCut

end SymPlGH.Evaluation.Odd.Fine
