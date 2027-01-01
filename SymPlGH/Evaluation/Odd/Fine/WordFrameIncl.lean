module

public import SymPlGH.Evaluation.Odd.Fine.PairMember
public import SymPlGH.Evaluation.Odd.Fine.PresentSeed
public import SymPlGH.Evaluation.Odd.Fine.PassageRestrict

/-!
# The frame coordinates of the readings of words (Lemma 15.16; Lemma 15.17 of the base change)

Lemma 15.16 (the padding: `pP = p calA` is free on the left with the presentation
`pK ⊗ D_L` and on the right with `D_L ⊗ pK` through the old passage; conjugating the padded relative crossing by the two
presentations gives the ordinary unitary), Section 15 (`x ⊗ k ↦ (1 ⊗ x) k`),
Lemma 15.17 (the realisation at the last pair of slots), Section 13 (the cable transports
the regular pattern).

The opening `F_K(P)` of a carrier is carried into the regular range of the frame by its corner coordinates `V ⊗ 1` and
that range into all tuples by `ι ⊗ 1` (`frameOpen`, an isometry); the reading of a word `u` in opened letters is first
carried to the opening of its carrier by `wordIso` (`wordFrameIncl u`, an isometry, `wordFrameIncl_isometry`).

* `framePassage_mul_ι`, `passInMat_adj_ι`: on the regular range the passage of the frame through a carrier is the
  compressed passage.
* `regMul_regSeedTensor_left`, `regMul_regSeedTensor_right`: the multiplication map of the openings on the seed vectors
  `p η ⊗ y`: on the left it carries the second factor across the carrier by the inverse compressed passage, on the
  right it inserts the vector.
* `tensorMap_present_left`, `tensorMap_present_right`: the balanced vectors of `F(P) ⊗ Z` are spanned by the vectors
  `(1 ⊗ y) ⊗ z`, so the comparison after `f ⊗ g` factors through the free presentation of the cut `f`.
* `frame_tensorHom_left`, `frame_tensorHom_right`: **the opened tensor comparison in frame coordinates, read through
  the free presentations of a cut**: for maps `f : D → F(P)` and `g : Z → F(Q)`, the frame coordinates of `(f ⊗ g) Φ`
  are `Πᴴ (1 ⊗ J_g) P_f`, `P_f` the left free presentation of the cut `f`, and those of `(g ⊗ f) Φ` are
  `(J_g ⊗ 1) P'_f`; `J_g` the frame coordinates of `g`.
* `wordFrameIncl_tensor_left`, `wordFrameIncl_tensor_right`: the same for the readings of product words.
* `mul_wordFrameIncl`, `fullMember_mul_wordFrameIncl`: **a regular member of the frame whose compression is the
  transport of a map `f` of readings intertwines the frame coordinates**, `M J_u = J_v f`; in particular the full member
  of an actual map does.
* `fullMember_mul_tensor`: the full member `N` of a transported map `jk c kjᴴ` satisfies `N J_{uv} kj = J_{vu} jk c`
  (Lemma 15.16, the padded passage at the full frame).
* `balMat`: the matrix of a map between balanced products in the coordinates of the products.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Mats

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The passage of the reference on the first factor, after a Kronecker product. -/
theorem passFirstMat_mul_kron {C₁ C₂ : Type} [Fintype C₁] [Fintype C₂] (c : Matrix (Z × X) (X × Z) ℂ)
    (A : Matrix (X × Z) C₁ ℂ) (B : Matrix (X × Y) C₂ ℂ) :
    passFirstMat c Y * (A ⊗ₖ B) = Matrix.of fun a b => (c * A) (a.1, a.2.1) b.1 * B a.2.2 b.2 := by
  ext ⟨z, s, m⟩ ⟨c₁, c₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, of_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_eq_single m]
  · simp only [passFirstMat, of_apply, kroneckerMap_apply, Matrix.one_apply_eq]
    ring
  · intro b _ hb
    simp only [passFirstMat, of_apply, kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
    ring
  · simp

end Mats

section FrameLift

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (P : F.Carrier Y)

/-- **The passage of the frame through a carrier, on the regular range, is the compressed passage**:
`c (ι ⊗ 1) = (1 ⊗ ι) c_ι` (Section 13: the cable transports the regular pattern). -/
theorem framePassage_mul_ι :
    F.framePassage P sort * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ R.ι) * F.compPass P sort R.ι := by
  have e : ((1 : Matrix Y Y ℂ) ⊗ₖ R.ι) * ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) = (1 : Matrix Y Y ℂ) ⊗ₖ (R.ι * R.ιᴴ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e' : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) = R.ι ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, R.iso, Matrix.mul_one, Matrix.one_mul]
  rw [CodeFamily.compPass, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← R.comm P, Matrix.mul_assoc, e']

/-- The passage moved in front of a word, on the regular range. -/
theorem passInMat_mul_ι :
    passInMat (F.framePassage P sort) Y' * (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))) * passInMat (F.compPass P sort R.ι) Y' := by
  rw [passInMat_eq, passInMat_eq, passInR_mul_kron, kron_mul_passInR, framePassage_mul_ι]

/-- **The inverse passage of the frame on the regular range is the inverse compressed passage.** -/
theorem passInMat_adj_ι :
    (passInMat (F.framePassage P sort) Y')ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))) =
      (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (passInMat (F.compPass P sort R.ι) Y')ᴴ := by
  have hc : passInMat (F.compPass P sort R.ι) Y' * (passInMat (F.compPass P sort R.ι) Y')ᴴ = 1 :=
    passInMat_mul_adj _ (R.compPass_unitary' P).2
  have hf : (passInMat (F.framePassage P sort) Y')ᴴ * passInMat (F.framePassage P sort) Y' = 1 :=
    passInMat_adj_mul _ (CodeFamily.cablePass_unitary _ fun i => P.magic (sort i)).2
  calc (passInMat (F.framePassage P sort) Y')ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)))
      = (passInMat (F.framePassage P sort) Y')ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))) *
          passInMat (F.compPass P sort R.ι) Y') * (passInMat (F.compPass P sort R.ι) Y')ᴴ := by
        simp only [Matrix.mul_assoc, hc, Matrix.mul_one]
    _ = _ := by rw [← passInMat_mul_ι, ← Matrix.mul_assoc, hf, Matrix.one_mul]

end FrameLift

section Seeds

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (P : F.Carrier Y) (Q : F.Carrier Y')

/-- **The seed vectors** `p η ⊗ y` of the component beside a carrier, in the coordinates of the reference. -/
def regSeedTensor (V : Matrix (Fin k) (Fin r) ℂ) (Y : Type) [DecidableEq Y] : Matrix (Fin k × Y) Y ℂ :=
  Matrix.of fun q y => (V * Vᴴ * R.unitCol) q.1 () * if q.2 = y then 1 else 0

/-- **The multiplication map of the openings of two carriers**, in the coordinates of the reference. -/
def regMul (pP : CPass R V P) (pQ : CPass R V Q) : Matrix (Fin k × (Y × Y')) ((Fin k × Y) × (Fin k × Y')) ℂ :=
  OpenedCarrierData.jMat (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)

/-- **The corner coordinates carry the unit vectors `1 ⊗ y` of the opening to the seed vectors.** -/
theorem W_unitTensor (pP : CPass R V P) :
    (V ⊗ₖ (1 : Matrix Y Y ℂ)) * (show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP) =
      regSeedTensor R V Y := by
  ext ⟨t, y''⟩ y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, unitTensor, Matrix.of_apply, regSeedTensor]
  rw [Matrix.mul_assoc V, Matrix.mul_apply]
  by_cases h : y'' = y
  · subst h
    simp only [ite_true, mul_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single y'']
    · simp
    · intro y3 _ hy3
      simp [Ne.symm hy3]
    · simp
  · simp only [h, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y3 _ => ?_
    by_cases h3 : y'' = y3
    · subst h3
      simp [h]
    · simp [h3]

include hV in
/-- **The seed passes the carrier literally**: `c (p η ⊗ y) = y ⊗ p η`. -/
theorem compPass_regSeedTensor (pP : CPass R V P) :
    F.compPass P sort R.ι * regSeedTensor R V Y =
      Matrix.of fun (q : Y × Fin k) (y : Y) => (if q.1 = y then 1 else 0) * (V * Vᴴ * R.unitCol) q.2 () := by
  ext q y
  have h := congrFun (compPass_seed R hV P pP y) q
  rw [Matrix.mulVec] at h
  rw [Matrix.mul_apply]
  exact h

include hp in
/-- Left multiplication by the seed, through the multiplication matrix of the reference. -/
theorem leftMultMat_seed {C : Type} [Fintype C] (X : Matrix (Fin k × Y') C ℂ) :
    leftMultMat (refRegAlgebra R.specialDaggerFrobenius) Y' *
        (Matrix.of fun (a : Fin k × (Fin k × Y')) (c : C) => (V * Vᴴ * R.unitCol) a.1 () * X a.2 c) =
      ((V * Vᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * X := by
  have hL : ∀ i t, ∑ s, (refRegAlgebra R.specialDaggerFrobenius).mul i (s, t) * (V * Vᴴ * R.unitCol) s () =
      (V * Vᴴ) i t := fun i t =>
    congrFun (congrFun (leftMulR_eq_of_mem (laws := R.specialDaggerFrobenius) hp) i) t
  set z := V * Vᴴ * R.unitCol with hz
  set p := V * Vᴴ with hp'
  ext ⟨i, w⟩ c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, leftMultMat, of_apply, kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [← hL i t, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **The multiplication map with a seed vector on the left** carries the second factor across the carrier by the
inverse of its compressed passage: `(p η ⊗ y) · X = c⁻¹ (y ⊗ p X)` (Section 15). -/
theorem regMul_regSeedTensor_left (pP : CPass R V P) (pQ : CPass R V Q) {C : Type} [Fintype C]
    (X : Matrix (Fin k × Y') C ℂ) :
    regMul R hV hp P Q pP pQ * (regSeedTensor R V Y ⊗ₖ X) =
      (passInMat (F.compPass P sort R.ι) Y')ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (((V * Vᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * X)) := by
  have hu : (passInMat (F.compPass P sort R.ι) Y')ᴴ * passInMat (F.compPass P sort R.ι) Y' = 1 :=
    passInMat_adj_mul _ (R.compPass_unitary' P).1
  have hj : passInMat (F.compPass P sort R.ι) Y' * regMul R hV hp P Q pP pQ =
      ((1 : Matrix Y Y ℂ) ⊗ₖ leftMultMat (refRegAlgebra R.specialDaggerFrobenius) Y') *
        passFirstMat (F.compPass P sort R.ι) Y' :=
    passInMat_mul_jt (refRegAlgebra R.specialDaggerFrobenius) (carrierData R P hV hp pP).recPass
  have hN : passFirstMat (F.compPass P sort R.ι) Y' * (regSeedTensor R V Y ⊗ₖ X) =
      (1 : Matrix Y Y ℂ) ⊗ₖ
        (Matrix.of fun (a : Fin k × (Fin k × Y')) (c : C) => (V * Vᴴ * R.unitCol) a.1 () * X a.2 c) := by
    rw [passFirstMat_mul_kron, compPass_regSeedTensor R hV P pP]
    ext ⟨z, s, m⟩ ⟨y, c⟩
    simp only [of_apply, kroneckerMap_apply, Matrix.one_apply]
    ring
  calc regMul R hV hp P Q pP pQ * (regSeedTensor R V Y ⊗ₖ X)
      = (passInMat (F.compPass P sort R.ι) Y')ᴴ * (passInMat (F.compPass P sort R.ι) Y' *
          regMul R hV hp P Q pP pQ * (regSeedTensor R V Y ⊗ₖ X)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    _ = _ := by
        rw [hj, Matrix.mul_assoc, hN, ← mul_kronecker_mul, Matrix.one_mul, leftMultMat_seed R hp X]

/-- **The multiplication map with a seed vector on the right** inserts the vector: `X · (p η ⊗ y) = p X ⊗ y`. -/
theorem regMul_regSeedTensor_right (pP : CPass R V P) (pQ : CPass R V Q) {C : Type} [Fintype C]
    (X : Matrix (Fin k × Y') C ℂ) :
    regMul R hV hp Q P pQ pP * (X ⊗ₖ regSeedTensor R V Y) = outIsom (((V * Vᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * X) Y := by
  ext ⟨i, y₁, y₂⟩ ⟨c, y⟩
  have h := congrFun (congrFun (OpenedCarrierData.jMat_mul_unitRight (carrierData R Q hV hp pQ)
    (carrierData R P hV hp pP) (Matrix.of fun (y' : Y) (_ : Unit) => if y' = y then (1 : ℂ) else 0) X)
    (i, (y₁, y₂))) (c, ((), ()))
  change (regMul R hV hp Q P pQ pP * (X ⊗ₖ ((V * Vᴴ * R.unitCol) ⊗ₖ
    (Matrix.of fun (y' : Y) (_ : Unit) => if y' = y then (1 : ℂ) else 0)))) (i, (y₁, y₂)) (c, ((), ())) = _ at h
  rw [Matrix.mul_apply] at h ⊢
  have hcol : ∀ b : (Fin k × Y') × (Fin k × Y), (X ⊗ₖ regSeedTensor R V Y) b (c, y) =
      (X ⊗ₖ ((V * Vᴴ * R.unitCol) ⊗ₖ
        (Matrix.of fun (y' : Y) (_ : Unit) => if y' = y then (1 : ℂ) else 0))) b (c, ((), ())) := by
    rintro ⟨b₁, s, y'⟩
    simp only [kroneckerMap_apply, regSeedTensor, of_apply]
  simp only [hcol]
  rw [h]
  simp only [of_apply, outIsom, submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_symm_apply, id]
  exact mul_comm _ _

/-- The opened tensor comparison of two carriers in the coordinates of the reference: `(Vᴴ ⊗ 1) J (W ⊗ W)`. -/
theorem tensorMap_eq_regMul (pP : CPass R V P) (pQ : CPass R V Q) :
    (show Matrix (Fin r × (Y × Y')) ((Fin r × Y) × (Fin r × Y')) ℂ from
      OpenedCarrierData.tensorMap (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)) =
      (Vᴴ ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * regMul R hV hp P Q pP pQ *
        ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (V ⊗ₖ (1 : Matrix Y' Y' ℂ))) :=
  rfl

/-- The multiplication map of the openings is supported on the component. -/
theorem proj_regMul_W (pP : CPass R V P) (pQ : CPass R V Q) :
    ((V * Vᴴ) ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * regMul R hV hp P Q pP pQ *
        ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (V ⊗ₖ (1 : Matrix Y' Y' ℂ))) =
      regMul R hV hp P Q pP pQ * ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (V ⊗ₖ (1 : Matrix Y' Y' ℂ))) :=
  OpenedCarrierData.jMat_W (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)

/-- **The comparison on the unit vectors `1 ⊗ y` of the first opening, in frame coordinates**:
`(ι ⊗ 1)(V ⊗ 1) Φ ((1 ⊗ y) ⊗ B) = Πᴴ (y ⊗ (ι ⊗ 1)(V ⊗ 1) B)`, `Π` the passage of the frame through `P` moved in front
of `Q` (Section 15). -/
theorem frame_tensorMap_unitTensor_left (pP : CPass R V P) (pQ : CPass R V Q) {C : Type} [Fintype C]
    (B : Matrix (Fin r × Y') C ℂ) :
    (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (V ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) *
        (show Matrix (Fin r × (Y × Y')) ((Fin r × Y) × (Fin r × Y')) ℂ from
          OpenedCarrierData.tensorMap (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)) *
        ((show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP) ⊗ₖ B) =
      (passInMat (F.framePassage P sort) Y')ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (V ⊗ₖ (1 : Matrix Y' Y' ℂ)) * B)) := by
  have e1 : (V ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e2 : ((V * Vᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (V ⊗ₖ (1 : Matrix Y' Y' ℂ)) = V ⊗ₖ (1 : Matrix Y' Y' ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, hV.iso, Matrix.mul_one, Matrix.one_mul]
  rw [tensorMap_eq_regMul]
  calc (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (V ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * regMul R hV hp P Q pP pQ *
          ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (V ⊗ₖ (1 : Matrix Y' Y' ℂ)))) *
        ((show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP) ⊗ₖ B)
      = (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (((V * Vᴴ) ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) *
          regMul R hV hp P Q pP pQ * ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (V ⊗ₖ (1 : Matrix Y' Y' ℂ)))) *
          ((show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP) ⊗ₖ B) := by
        rw [← e1]; simp only [Matrix.mul_assoc]
    _ = (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (regMul R hV hp P Q pP pQ *
          (regSeedTensor R V Y ⊗ₖ ((V ⊗ₖ (1 : Matrix Y' Y' ℂ)) * B))) := by
        rw [proj_regMul_W, ← W_unitTensor R hV hp P pP, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (passInMat (F.compPass P sort R.ι) Y')ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ ((V ⊗ₖ (1 : Matrix Y' Y' ℂ)) * B)) := by
        rw [regMul_regSeedTensor_left, ← Matrix.mul_assoc ((V * Vᴴ) ⊗ₖ _), e2, Matrix.mul_assoc]
    _ = _ := by
        rw [← passInMat_adj_ι, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- **The comparison on the unit vectors `1 ⊗ y` of the second opening, in frame coordinates**:
`(ι ⊗ 1)(V ⊗ 1) Φ (B ⊗ (1 ⊗ y)) = (ι ⊗ 1)(V ⊗ 1) B ⊗ y`. -/
theorem frame_tensorMap_unitTensor_right (pP : CPass R V P) (pQ : CPass R V Q) {C : Type} [Fintype C]
    [DecidableEq C] (B : Matrix (Fin r × Y') C ℂ) :
    (R.ι ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) * (V ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) *
        (show Matrix (Fin r × (Y' × Y)) ((Fin r × Y') × (Fin r × Y)) ℂ from
          OpenedCarrierData.tensorMap (carrierData R Q hV hp pQ) (carrierData R P hV hp pP)) *
        (B ⊗ₖ (show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP)) =
      outIsom ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (V ⊗ₖ (1 : Matrix Y' Y' ℂ)) * B) Y := by
  have e1 : (V ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e2 : ((V * Vᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (V ⊗ₖ (1 : Matrix Y' Y' ℂ)) = V ⊗ₖ (1 : Matrix Y' Y' ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, hV.iso, Matrix.mul_one, Matrix.one_mul]
  rw [tensorMap_eq_regMul]
  calc (R.ι ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) * (V ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) * regMul R hV hp Q P pQ pP *
          ((V ⊗ₖ (1 : Matrix Y' Y' ℂ)) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ)))) *
        (B ⊗ₖ (show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP))
      = (R.ι ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) * (((V * Vᴴ) ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) *
          regMul R hV hp Q P pQ pP * ((V ⊗ₖ (1 : Matrix Y' Y' ℂ)) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ)))) *
          (B ⊗ₖ (show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP)) := by
        rw [← e1]; simp only [Matrix.mul_assoc]
    _ = (R.ι ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) * (regMul R hV hp Q P pQ pP *
          (((V ⊗ₖ (1 : Matrix Y' Y' ℂ)) * B) ⊗ₖ regSeedTensor R V Y)) := by
        rw [proj_regMul_W, ← W_unitTensor R hV hp P pP, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [regMul_regSeedTensor_right, ← Matrix.mul_assoc ((V * Vᴴ) ⊗ₖ _), e2, kron_mul_outIsom,
          Matrix.mul_assoc]

end Seeds

section Presented

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (P : F.Carrier Y) (Q : F.Carrier Y')
  {D Z : BimCat (cornerRefFrobenius hV)}

/-- **The comparison of two openings after a map into each, through the left free presentation of the first map**
(Lemma 15.16): `Φ (f ⊗ g) E = Φ (û ⊗ g) P_f`, `P_f` the left free presentation of the
cut `f`; balanced vectors of `F(P) ⊗ Z` are spanned by the vectors `(1 ⊗ y) ⊗ z`. -/
theorem tensorMap_present_left (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q))
    (f : D ⟶ FO R hV hp P pP) (g : Z ⟶ FO R hV hp Q pQ) :
    OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
        (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ *
        (BimCat.mat f ⊗ₖ BimCat.mat g) * (BimCat.bc D Z).E =
      OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
        (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ *
        (unitTensor R hV hp P pP ⊗ₖ BimCat.mat g) * presentCut R hV hp P Z pP f := by
  set T := OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
    (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ with hT
  set U := unitTensor R hV hp P pP with hU
  set B₁ := (FO R hV hp P pP).bim.balancing (FO R hV hp Q pQ).bim (cornerRefFrobenius hV).toSeparability with hB₁
  set B₂ := (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability with hB₂
  have hb : T * B₁ = T :=
    (FO R hV hp P pP).bim.mul_balancing_of_balanced (FO R hV hp Q pQ).bim _ _
      (OpenedCarrierData.tensorMap_hbal (carrierData R P hV hp pP) (carrierData R Q hV hp pQ) _ _ _ _)
  have b2 : B₁ * ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat g) =
      ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat g) * B₂ :=
    RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability (𝟙 (FO R hV hp P pP)) g
  have b3 : B₂ * (BimCat.mat f ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) =
      (BimCat.mat f ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * D.bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability :=
    RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability f (𝟙 Z)
  have b5 : B₂ * ((U ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * ((U ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ * B₂)) = B₂ := by
    have h := presentMap_balancing R hV hp P Z pP
    rw [presentMap, conjTranspose_mul, conjTranspose_conjTranspose, RefBimodule.balancing_conjTranspose] at h
    simp only [Matrix.mul_assoc] at h
    exact h
  have b6 : presentCut R hV hp P Z pP f =
      (U ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ * (B₂ * ((BimCat.mat f ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
        (BimCat.bc D Z).E)) := by
    rw [presentCut, presentLeft, presentMap, BimCat.tmat]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (BimCat.bc (FO R hV hp P pP) Z).E, (BimCat.bc (FO R hV hp P pP) Z).range,
      ← Matrix.mul_assoc B₂ B₂, RefBimodule.balancing_idem]
  have hTB : ∀ {W : Type} [Fintype W] (X : Matrix ((FO R hV hp P pP).bim.ι × Z.bim.ι) W ℂ),
      T * (((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat g) * X) =
        T * (((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat g) * (B₂ * X)) := by
    intro W _ X
    rw [← Matrix.mul_assoc ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat g) B₂ X,
      ← b2, Matrix.mul_assoc B₁, ← Matrix.mul_assoc T B₁, hb]
  have b5' : ∀ {W : Type} [Fintype W] (X : Matrix ((FO R hV hp P pP).bim.ι × Z.bim.ι) W ℂ),
      B₂ * ((U ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * ((U ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ * (B₂ * X))) =
        B₂ * X := by
    intro W _ X
    have h := congrArg (· * X) b5
    simp only [Matrix.mul_assoc] at h
    exact h
  have hU1 : U ⊗ₖ BimCat.mat g =
      ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat g) *
        (U ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hfg : BimCat.mat f ⊗ₖ BimCat.mat g =
      ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat g) *
        (BimCat.mat f ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hfg, hU1, b6]
  simp only [Matrix.mul_assoc]
  conv_rhs => rw [hTB, b5']
  rw [← Matrix.mul_assoc B₂, b3, Matrix.mul_assoc, (BimCat.bc D Z).balancing_E]

/-- **The comparison of two openings after a map into each, through the right free presentation of the second map**:
`Φ (g ⊗ f) E = Φ (g ⊗ û) P'_f`, `P'_f` the right free presentation of the cut `f`. -/
theorem tensorMap_present_right (pP : CPass R V P) (pQ : CPass R V Q) (pQP : CPass R V (Q.tensor P))
    (f : D ⟶ FO R hV hp P pP) (g : Z ⟶ FO R hV hp Q pQ) :
    OpenedCarrierData.tensorMapB (carrierData R Q hV hp pQ) (carrierData R P hV hp pP)
        (F.compPass (Q.tensor P) sort R.ι) (CodeFamily.compPass_tensor R Q P) (R.compPass_mul' _) pQP *
        (BimCat.mat g ⊗ₖ BimCat.mat f) * (BimCat.bc Z D).E =
      OpenedCarrierData.tensorMapB (carrierData R Q hV hp pQ) (carrierData R P hV hp pP)
        (F.compPass (Q.tensor P) sort R.ι) (CodeFamily.compPass_tensor R Q P) (R.compPass_mul' _) pQP *
        (BimCat.mat g ⊗ₖ unitTensor R hV hp P pP) * presentCutRight R hV hp P Z pP f := by
  set T := OpenedCarrierData.tensorMapB (carrierData R Q hV hp pQ) (carrierData R P hV hp pP)
    (F.compPass (Q.tensor P) sort R.ι) (CodeFamily.compPass_tensor R Q P) (R.compPass_mul' _) pQP with hT
  set U := unitTensor R hV hp P pP with hU
  set B₁ := (FO R hV hp Q pQ).bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability with hB₁
  set B₂ := Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability with hB₂
  have hb : T * B₁ = T :=
    (FO R hV hp Q pQ).bim.mul_balancing_of_balanced (FO R hV hp P pP).bim _ _
      (OpenedCarrierData.tensorMap_hbal (carrierData R Q hV hp pQ) (carrierData R P hV hp pP) _ _ _ _)
  have b2 : B₁ * (BimCat.mat g ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) =
      (BimCat.mat g ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) * B₂ :=
    RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability g (𝟙 (FO R hV hp P pP))
  have b3 : B₂ * ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat f) =
      ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat f) * Z.bim.balancing D.bim (cornerRefFrobenius hV).toSeparability :=
    RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability (𝟙 Z) f
  have b5 : B₂ * (((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ U) * (((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ U)ᴴ * B₂)) = B₂ := by
    have h := presentMapR_balancing R hV hp P Z pP
    rw [presentMapR, conjTranspose_mul, conjTranspose_conjTranspose, RefBimodule.balancing_conjTranspose] at h
    simp only [Matrix.mul_assoc] at h
    exact h
  have b6 : presentCutRight R hV hp P Z pP f =
      ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ U)ᴴ * (B₂ * (((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat f) *
        (BimCat.bc Z D).E)) := by
    rw [presentCutRight, presentRight, presentMapR, BimCat.tmat]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (BimCat.bc Z (FO R hV hp P pP)).E, (BimCat.bc Z (FO R hV hp P pP)).range,
      ← Matrix.mul_assoc B₂ B₂, RefBimodule.balancing_idem]
  have hTB : ∀ {W : Type} [Fintype W] (X : Matrix (Z.bim.ι × (FO R hV hp P pP).bim.ι) W ℂ),
      T * ((BimCat.mat g ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) * X) =
        T * ((BimCat.mat g ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) * (B₂ * X)) := by
    intro W _ X
    rw [← Matrix.mul_assoc (BimCat.mat g ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) B₂ X,
      ← b2, Matrix.mul_assoc B₁, ← Matrix.mul_assoc T B₁, hb]
  have b5' : ∀ {W : Type} [Fintype W] (X : Matrix (Z.bim.ι × (FO R hV hp P pP).bim.ι) W ℂ),
      B₂ * (((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ U) * (((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ U)ᴴ * (B₂ * X))) =
        B₂ * X := by
    intro W _ X
    have h := congrArg (· * X) b5
    simp only [Matrix.mul_assoc] at h
    exact h
  have hU1 : BimCat.mat g ⊗ₖ U =
      (BimCat.mat g ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) *
        ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ U) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hgf : BimCat.mat g ⊗ₖ BimCat.mat f =
      (BimCat.mat g ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) *
        ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat f) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hgf, hU1, b6]
  simp only [Matrix.mul_assoc]
  conv_rhs => rw [hTB, b5']
  rw [← Matrix.mul_assoc B₂, b3, Matrix.mul_assoc, (BimCat.bc Z D).balancing_E]

/-- **The opened tensor comparison after two maps**: `[(f ⊗ g) Φ] = Φ (f ⊗ g) E`. -/
theorem mat_comp_carrierTensorIso (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q))
    (f : D ⟶ FO R hV hp P pP) (g : Z ⟶ FO R hV hp Q pQ) :
    BimCat.mat ((f ⊗ₘ g) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) =
      OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
        (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ *
        (BimCat.mat f ⊗ₖ BimCat.mat g) * (BimCat.bc D Z).E := by
  have hb : OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
      (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ *
      (FO R hV hp P pP).bim.balancing (FO R hV hp Q pQ).bim (cornerRefFrobenius hV).toSeparability =
      OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
        (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ :=
    (FO R hV hp P pP).bim.mul_balancing_of_balanced (FO R hV hp Q pQ).bim _ _
      (OpenedCarrierData.tensorMap_hbal (carrierData R P hV hp pP) (carrierData R Q hV hp pQ) _ _ _ _)
  show OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
      (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ *
      (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).E *
      ((BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).Eᴴ * (BimCat.mat f ⊗ₖ BimCat.mat g) * (BimCat.bc D Z).E) = _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).E,
    (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).range, ← Matrix.mul_assoc _ (RefBimodule.balancing _ _ _), hb]

/-- **The frame coordinates of an opened carrier**: `(ι ⊗ 1)(V ⊗ 1)`, with the coordinates of the opening as columns. -/
def frameOpen (pP : CPass R V P) : Matrix (F.Tup sort × Y) (FO R hV hp P pP).bim.ι ℂ :=
  (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ))

/-- **The opened tensor comparison in frame coordinates, read through the left free presentation of a cut**: for
`f : D → F(P)` and `g : Z → F(Q)`, `J_{PQ} [(f ⊗ g) Φ] = Πᴴ (1 ⊗ J_Q g) P_f`, `Π` the passage of the frame through `P`
moved in front of `Q` and `P_f` the left free presentation of the cut `f` (Section 15:
`(1 ⊗ y) · (b ⊗ w) = c⁻¹(y ⊗ b) ⊗ w`). -/
theorem frame_tensorHom_left (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q))
    (f : D ⟶ FO R hV hp P pP) (g : Z ⟶ FO R hV hp Q pQ) :
    frameOpen R hV hp (P.tensor Q) pPQ * BimCat.mat ((f ⊗ₘ g) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) =
      (passInMat (F.framePassage P sort) Y')ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (frameOpen R hV hp Q pQ * BimCat.mat g)) * presentCut R hV hp P Z pP f := by
  have h : (show Matrix (Fin r × (Y × Y')) (Fin (BimCat.bc D Z).d) ℂ from
        BimCat.mat ((f ⊗ₘ g) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)) =
      (show Matrix (Fin r × (Y × Y')) ((Fin r × Y) × (Fin r × Y')) ℂ from
        OpenedCarrierData.tensorMap (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)) *
        ((show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP) ⊗ₖ
          (show Matrix (Fin r × Y') Z.bim.ι ℂ from BimCat.mat g)) * presentCut R hV hp P Z pP f :=
    (mat_comp_carrierTensorIso R hV hp P Q pP pQ pPQ f g).trans (tensorMap_present_left R hV hp P Q pP pQ pPQ f g)
  show (R.ι ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * (V ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) *
      (show Matrix (Fin r × (Y × Y')) (Fin (BimCat.bc D Z).d) ℂ from
        BimCat.mat ((f ⊗ₘ g) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)) =
    (passInMat (F.framePassage P sort) Y')ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      (V ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (show Matrix (Fin r × Y') Z.bim.ι ℂ from BimCat.mat g))) *
      presentCut R hV hp P Z pP f
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_tensorMap_unitTensor_left]

/-- **The opened tensor comparison in frame coordinates, read through the right free presentation of a cut**:
`J_{QP} [(g ⊗ f) Φ] = (J_Q g ⊗ 1) P'_f`. -/
theorem frame_tensorHom_right (pP : CPass R V P) (pQ : CPass R V Q) (pQP : CPass R V (Q.tensor P))
    (f : D ⟶ FO R hV hp P pP) (g : Z ⟶ FO R hV hp Q pQ) :
    frameOpen R hV hp (Q.tensor P) pQP * BimCat.mat ((g ⊗ₘ f) ≫ (carrierTensorIso R Q P hV hp pQ pP pQP).hom) =
      outIsom (frameOpen R hV hp Q pQ * BimCat.mat g) Y * presentCutRight R hV hp P Z pP f := by
  have h : (show Matrix (Fin r × (Y' × Y)) (Fin (BimCat.bc Z D).d) ℂ from
        BimCat.mat ((g ⊗ₘ f) ≫ (carrierTensorIso R Q P hV hp pQ pP pQP).hom)) =
      (show Matrix (Fin r × (Y' × Y)) ((Fin r × Y') × (Fin r × Y)) ℂ from
        OpenedCarrierData.tensorMap (carrierData R Q hV hp pQ) (carrierData R P hV hp pP)) *
        ((show Matrix (Fin r × Y') Z.bim.ι ℂ from BimCat.mat g) ⊗ₖ
          (show Matrix (Fin r × Y) Y ℂ from unitTensor R hV hp P pP)) * presentCutRight R hV hp P Z pP f :=
    (mat_comp_carrierTensorIso R hV hp Q P pQ pP pQP g f).trans (tensorMap_present_right R hV hp P Q pP pQ pQP f g)
  show (R.ι ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) * (V ⊗ₖ (1 : Matrix (Y' × Y) (Y' × Y) ℂ)) *
      (show Matrix (Fin r × (Y' × Y)) (Fin (BimCat.bc Z D).d) ℂ from
        BimCat.mat ((g ⊗ₘ f) ≫ (carrierTensorIso R Q P hV hp pQ pP pQP).hom)) =
    outIsom ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (V ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      (show Matrix (Fin r × Y') Z.bim.ι ℂ from BimCat.mat g)) Y * presentCutRight R hV hp P Z pP f
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_tensorMap_unitTensor_right]

/-- The frame coordinates of an opened carrier are an isometry. -/
theorem frameOpen_isometry (pP : CPass R V P) :
    (frameOpen R hV hp P pP)ᴴ * frameOpen R hV hp P pP = 1 := by
  show ((R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ * ((R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
    (V ⊗ₖ (1 : Matrix Y Y ℂ))) = (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ)
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)), ← mul_kronecker_mul, R.iso, Matrix.one_mul, one_kronecker_one,
    Matrix.one_mul, ← mul_kronecker_mul, hV.iso, Matrix.one_mul, one_kronecker_one]

end Presented

section Words

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

local notation "rd" => Words.real (letterRead R hV hp P pass)

/-- **The frame coordinates of the reading of a word** (Lemma 15.17 of the base change; Lemma 15.16): the reading
carried to the opening of the word carrier by `wordIso`, then into the frame by `(ι ⊗ 1)(V ⊗ 1)`. -/
def wordFrameIncl (u : Word L) : Matrix (F.Tup sort × wordTy Y u) (rd u).bim.ι ℂ :=
  frameOpen R hV hp (wordCar P u) (pass u) * BimCat.mat (wordIso R hV hp P pass u).hom

/-- **The frame coordinates of a reading are an isometry.** -/
theorem wordFrameIncl_isometry (u : Word L) :
    (wordFrameIncl R hV hp P pass u)ᴴ * wordFrameIncl R hV hp P pass u = 1 := by
  have h : (BimCat.mat (wordIso R hV hp P pass u).hom)ᴴ * BimCat.mat (wordIso R hV hp P pass u).hom = 1 := by
    rw [← BimCat.mat_adj, adj_wordIso, ← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]
  rw [wordFrameIncl, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (frameOpen R hV hp (wordCar P u) (pass u))ᴴ, frameOpen_isometry, Matrix.one_mul, h]

variable {R hV hp P pass}

/-- **A regular member whose compression is the transport of a map intertwines the frame coordinates** (Lemma 15.17,
proof of the base change): `M J_u = J_v f`. -/
theorem mul_wordFrameIncl {u v : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (rM : FrameBank.Regular (R := R) M) {f : rd u ⟶ rd v}
    {hb : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v) (FrameBank.cmp (R := R) M)}
    (e : wordTransport R hV hp P pass f = OpenedCarrierData.cmpHom _ hb) :
    M * wordFrameIncl R hV hp P pass u = wordFrameIncl R hV hp P pass v * BimCat.mat f := by
  have hι : M * (R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
      (R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * FrameBank.cmp (R := R) M := by
    have e1 : (R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [← FrameBank.proj_ι (R := R), ← Matrix.mul_assoc, rM, FrameBank.cmp, ← e1]
    simp only [Matrix.mul_assoc]
  have hproj : FrameBank.cmp (R := R) M * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
      (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        FrameBank.cmp (R := R) M * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) := by
    have h := hb.proj
    rw [OpenedCarrierData.W_adj] at h
    exact h
  have hm : BimCat.mat (OpenedCarrierData.cmpHom _ hb) =
      BimCat.mat (wordIso R hV hp P pass v).hom * BimCat.mat f * BimCat.mat (wordIso R hV hp P pass u).inv := by
    rw [← e, wordTransport, BimCat.mat_comp, BimCat.mat_comp]
  have hc : M * frameOpen R hV hp (wordCar P u) (pass u) =
      frameOpen R hV hp (wordCar P v) (pass v) * BimCat.mat (OpenedCarrierData.cmpHom _ hb) := by
    rw [mat_cmpHom_V R hV hp]
    show M * ((R.ι ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) =
      (R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * FrameBank.cmp (R := R) M *
          (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)))
    rw [← Matrix.mul_assoc M, hι, Matrix.mul_assoc (R.ι ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)), hproj]
    simp only [Matrix.mul_assoc]
  have hinv : BimCat.mat (wordIso R hV hp P pass u).inv * BimCat.mat (wordIso R hV hp P pass u).hom = 1 := by
    rw [← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]
  unfold wordFrameIncl
  rw [← Matrix.mul_assoc M, hc, hm]
  simp only [Matrix.mul_assoc]
  rw [hinv, Matrix.mul_one]

/-- **The full member of an actual map intertwines the frame coordinates**: `N_φ J_u = J_v φ`. -/
theorem fullMember_mul_wordFrameIncl {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    fullMember R hV hp P pass B φ * wordFrameIncl R hV hp P pass u =
      wordFrameIncl R hV hp P pass v * BimCat.mat φ.hom := by
  obtain ⟨-, rM, hb, e⟩ := fullMember_spec hφ
  exact mul_wordFrameIncl rM e

/-- **The frame coordinates of a product word after two maps, through the left free presentation of the first map**
(Section 15): `J_{uv} (k ⊗ j) = Πᴴ (1 ⊗ J_v j) P_k`, `Π` the passage of the frame through the carrier of `u`
moved in front of `v`, `P_k` the left free presentation of `k` followed by the comparison with the opening of `u`. -/
theorem wordFrameIncl_tensor_left {u v : Word L} {D Z : BimCat (cornerRefFrobenius hV)} (kk : D ⟶ rd u) (j : Z ⟶ rd v)
    (kj : D ⊗ Z ⟶ rd (.tensor u v)) (hkj : kj = kk ⊗ₘ j) :
    wordFrameIncl R hV hp P pass (.tensor u v) * BimCat.mat kj =
      (passInMat (F.framePassage (wordCar P u) sort) (wordTy Y v))ᴴ *
        ((1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) ⊗ₖ (wordFrameIncl R hV hp P pass v * BimCat.mat j)) *
        presentCut R hV hp (wordCar P u) Z (pass u) (kk ≫ (wordIso R hV hp P pass u).hom) := by
  have h := frame_tensorHom_left R hV hp (wordCar P u) (wordCar P v) (pass u) (pass v) (pass (.tensor u v))
    (kk ≫ (wordIso R hV hp P pass u).hom) (j ≫ (wordIso R hV hp P pass v).hom)
  have e : kj ≫ (wordIso R hV hp P pass (.tensor u v)).hom =
      ((kk ≫ (wordIso R hV hp P pass u).hom) ⊗ₘ (j ≫ (wordIso R hV hp P pass v).hom)) ≫
        (wordTensorIso R hV hp P pass u v).hom := by
    rw [hkj, wordIso_tensor_hom, ← Category.assoc, tensorHom_comp_tensorHom]
  unfold wordFrameIncl
  rw [Matrix.mul_assoc (frameOpen R hV hp (wordCar P (.tensor u v)) (pass (.tensor u v))), ← BimCat.mat_comp, e,
    Matrix.mul_assoc (frameOpen R hV hp (wordCar P v) (pass v)), ← BimCat.mat_comp]
  exact h

/-- **The frame coordinates of a product word after two maps, through the right free presentation of the second
map**: `J_{vu} (j ⊗ k) = (J_v j ⊗ 1) P'_k`. -/
theorem wordFrameIncl_tensor_right {u v : Word L} {D Z : BimCat (cornerRefFrobenius hV)} (kk : D ⟶ rd u)
    (j : Z ⟶ rd v) (jk : Z ⊗ D ⟶ rd (.tensor v u)) (hjk : jk = j ⊗ₘ kk) :
    wordFrameIncl R hV hp P pass (.tensor v u) * BimCat.mat jk =
      outIsom (wordFrameIncl R hV hp P pass v * BimCat.mat j) (wordTy Y u) *
        presentCutRight R hV hp (wordCar P u) Z (pass u) (kk ≫ (wordIso R hV hp P pass u).hom) := by
  have h := frame_tensorHom_right R hV hp (wordCar P u) (wordCar P v) (pass u) (pass v) (pass (.tensor v u))
    (kk ≫ (wordIso R hV hp P pass u).hom) (j ≫ (wordIso R hV hp P pass v).hom)
  have e : jk ≫ (wordIso R hV hp P pass (.tensor v u)).hom =
      ((j ≫ (wordIso R hV hp P pass v).hom) ⊗ₘ (kk ≫ (wordIso R hV hp P pass u).hom)) ≫
        (wordTensorIso R hV hp P pass v u).hom := by
    rw [hjk, wordIso_tensor_hom, ← Category.assoc, tensorHom_comp_tensorHom]
  unfold wordFrameIncl
  rw [Matrix.mul_assoc (frameOpen R hV hp (wordCar P (.tensor v u)) (pass (.tensor v u))), ← BimCat.mat_comp, e,
    Matrix.mul_assoc (frameOpen R hV hp (wordCar P v) (pass v)), ← BimCat.mat_comp]
  exact h

/-- **The full member of a transported passage on the frame coordinates** (Lemma 15.16, the padded passage at the full
frame): for `c : D ⊗ Z → Z ⊗ D` and isometric maps `kj`, `jk` of `D ⊗ Z`, `Z ⊗ D` into readings whose transport
`jk c kjᴴ` is actual over the members opened by the slots before the last two, the full member `N` of the transport
satisfies `N J_{uv} kj = J_{vu} jk c`. -/
theorem fullMember_mul_tensor {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {D Z : BimCat (cornerRefFrobenius hV)} (kj : D ⊗ Z ⟶ rd (.tensor u v)) (jk : Z ⊗ D ⟶ rd (.tensor v u))
    (c : D ⊗ Z ⟶ Z ⊗ D)
    (hφ : (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint kj ≫ c ≫ jk) :
      @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ (.tensor u v) (.tensor v u)) ∈
        (pairOpenedAct R hV hp P pass B).actual)
    (hkj : kj ≫ BimCat.bimMonoidalDagger.adjoint kj = 𝟙 _) :
    fullMember R hV hp P pass B (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint kj ≫ c ≫ jk)) *
        (wordFrameIncl R hV hp P pass (.tensor u v) * BimCat.mat kj) =
      wordFrameIncl R hV hp P pass (.tensor v u) * BimCat.mat jk * BimCat.mat c := by
  have hkj1 : BimCat.mat (BimCat.bimMonoidalDagger.adjoint kj) * BimCat.mat kj = 1 := by
    rw [← BimCat.mat_comp, hkj, BimCat.mat_id]
  rw [← Matrix.mul_assoc, fullMember_mul_wordFrameIncl hφ]
  show wordFrameIncl R hV hp P pass (.tensor v u) * BimCat.mat (BimCat.bimMonoidalDagger.adjoint kj ≫ c ≫ jk) *
    BimCat.mat kj = _
  rw [BimCat.mat_comp, BimCat.mat_comp]
  simp only [Matrix.mul_assoc]
  rw [hkj1, Matrix.mul_one]

end Words

section Balanced

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {hV : CornerData R.refAlg V}

/-- The matrix of a map between balanced products, indexed by the coordinates of the products. -/
abbrev balMat {A B A' B' : BimCat (cornerRefFrobenius hV)} (f : A ⊗ B ⟶ A' ⊗ B') :
    Matrix (Fin (BimCat.bc A' B').d) (Fin (BimCat.bc A B).d) ℂ :=
  BimCat.mat f

end Balanced

end SymPlGH.Evaluation.Odd.Fine
