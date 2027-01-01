module

public import SymPlGH.Evaluation.Odd.Fine.OpenedSeedTensor
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly

/-!
# The opening of the labels of two carriers (Section 15)

Lemma 15.16 (the fine host `C := D_R ⊗ D_L` with its chart and its product), Lemma 13.19.

On a slot resolution, at a component `p = V Vᴴ` passing two carriers `P`, `Q` and their tensor, a label
`y ∈ ℂ^(Y₁ × Y₂)` opens to the vector `Φ⁻¹ ((Vᴴ η) ⊗ y)` of the balanced product `H := F(P) ⊗_K F(Q)`, with
`Φ : F(P) ⊗_K F(Q) ≅ F(P ⊗ Q)` the comparison of the openings (`labelOpening`). A natural product `μ₀` of `P ⊗ Q`
opens to the product `hostMulOf` of `H` and a natural unit `u₀` to the unit `hostUnitOf`. The opening is a scaled
isometry carrying `μ₀` to the flat product of `H` and `u₀` to the image of the unit of the reference:

* `labelOpening_mul`: `L μ₀ = flatMul (hostMulOf μ₀) (L ⊗ L)`;
* `labelOpening_unit`: `L u₀ = hostUnitOf u₀ (1)`;
* `labelOpening_iso`: `Lᴴ L = |Vᴴ η|² · 1`.

For a unit `u₀ = (1 ⊗ u_Q) ρᴴ u_P` built from units of the two carriers, the opened unit is the unit
`η ⊗ η` of the two opened units (`hostUnitOf_eq_hostUnit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Vec

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
/-- `(x ⊗ 1)ᴴ (x ⊗ 1) = |x|² · 1`. -/
theorem vecLeft_conjTranspose_mul (x : Matrix X Unit ℂ) :
    ((vecLeft x : Matrix (X × Y) Y ℂ)ᴴ * (vecLeft x : Matrix (X × Y) Y ℂ) : Matrix Y Y ℂ) =
      ((xᴴ * x : Matrix Unit Unit ℂ) () ()) • (1 : Matrix Y Y ℂ) := by
  ext s t
  rw [Matrix.mul_apply (M := (vecLeft x : Matrix (X × Y) Y ℂ)ᴴ), Fintype.sum_prod_type, Matrix.smul_apply,
    smul_eq_mul]
  simp only [conjTranspose_apply, vecLeft_apply]
  by_cases h : s = t
  · subst h
    rw [one_apply_eq, mul_one, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [one_apply_ne h, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = s
    · subst hb
      simp [h]
    · simp [hb]


end Vec

section Unit

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The unit columns read the unit**: `unitColumns ε` applied to the coordinates of `1 ∈ K` is `ε`. -/
theorem unitColumns_mul_refCol (M : RefBimodule K) (ε : Matrix M.ι Unit ℂ) :
    (unitColumns F M ε * refCol F : Matrix M.ι Unit ℂ) = ε := by
  have h : M.left (∑ i, F.τ (F.b i) • F.b i) = 1 := by rw [sum_tau_smul_b, map_one]
  rw [map_sum] at h
  ext q u
  have e : ε q u = ((∑ i, M.left (F.τ (F.b i) • F.b i)) * ε) q u := by rw [h, Matrix.one_mul]
  rw [e, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [unitColumns, refCol, mul_comm]

end Unit

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] (P : F.Carrier Y₁) (Q : F.Carrier Y₂)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))

/-- The balanced product `F(P) ⊗_K F(Q)` of the two openings. -/
abbrev labelHost : BimCat (cornerRefFrobenius hV) :=
  BimCat.tensorObj (carrierData R P hV hp pP).letter (carrierData R Q hV hp pQ).letter

/-- The opening `y ↦ (Vᴴ η) ⊗ y` of the labels into the opening of `P ⊗ Q`. -/
def labelSeed : Matrix (carrierData R (P.tensor Q) hV hp pPQ).letter.bim.ι (Y₁ × Y₂) ℂ :=
  (carrierData R (P.tensor Q) hV hp pPQ).seedMat

/-- **The opening of the labels**: `y ↦ Φ⁻¹ ((Vᴴ η) ⊗ y)`. -/
def labelOpening : Matrix (labelHost R P Q hV hp pP pQ).bim.ι (Y₁ × Y₂) ℂ :=
  mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv * labelSeed R P Q hV hp pPQ

/-- **The opened product** of a natural product `μ₀` of `P ⊗ Q`: `Φ⁻¹ ∘ F(μ₀) ∘ Φ₂ ∘ (Φ ⊗ Φ)`. -/
def hostMulOf {μ₀ : Matrix (Y₁ × Y₂) ((Y₁ × Y₂) × (Y₁ × Y₂)) ℂ}
    (hμ : CodeFamily.Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μ₀)
    (pPQ2 : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass ((P.tensor Q).tensor (P.tensor Q)) sort R.ι) (V * Vᴴ)) :
    labelHost R P Q hV hp pP pQ ⊗ labelHost R P Q hV hp pP pQ ⟶ labelHost R P Q hV hp pP pQ :=
  ((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ⊗ₘ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ≫
    (carrierTensorIso R (P.tensor Q) (P.tensor Q) hV hp pPQ pPQ pPQ2).hom ≫ carrierHom R hV hp hμ pPQ2 pPQ ≫
      (carrierTensorIso R P Q hV hp pP pQ pPQ).inv

/-- **The opened unit** of a natural unit `u₀` of `P ⊗ Q`: `Φ⁻¹ ∘ F(u₀) ∘ (1 ≅ F(1))`. -/
def hostUnitOf {u₀ : Matrix (Y₁ × Y₂) Unit ℂ}
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) u₀)
    (pE : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι)
      (V * Vᴴ)) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ labelHost R P Q hV hp pP pQ :=
  (unitCarrierIso R hV hp pE).hom ≫ carrierHom R hV hp hu pE pPQ ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv

/-- The inverse of the carrier tensor isomorphism has an isometric matrix: its adjoint times itself
    is the identity. -/
theorem mat_carrierTensorIso_inv_adj :
    ((mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv)ᴴ * mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv :
      Matrix (carrierData R (P.tensor Q) hV hp pPQ).letter.bim.ι
        (carrierData R (P.tensor Q) hV hp pPQ).letter.bim.ι ℂ) = 1 := by
  have h := congrArg BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv_hom_id
  rw [mat_comp, mat_id] at h
  have e : (mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv)ᴴ = mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom :=
    conjTranspose_conjTranspose _
  rw [e]
  exact h

/-- **The opening is a scaled isometry**: `Lᴴ L = |Vᴴ η|² · 1`. -/
theorem labelOpening_iso :
    ((labelOpening R P Q hV hp pP pQ pPQ)ᴴ * labelOpening R P Q hV hp pP pQ pPQ : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) =
      (((Vᴴ * R.unitCol : Matrix (Fin r) Unit ℂ)ᴴ * (Vᴴ * R.unitCol : Matrix (Fin r) Unit ℂ) :
        Matrix Unit Unit ℂ) () ()) •
        (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) := by
  rw [labelOpening, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (mat _),
    mat_carrierTensorIso_inv_adj, Matrix.one_mul]
  exact vecLeft_conjTranspose_mul _

/-- **The opening carries the natural product to the flat product of the opened product.** -/
theorem labelOpening_mul {μ₀ : Matrix (Y₁ × Y₂) ((Y₁ × Y₂) × (Y₁ × Y₂)) ℂ}
    (hμ : CodeFamily.Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μ₀)
    (pPQ2 : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass ((P.tensor Q).tensor (P.tensor Q)) sort R.ι) (V * Vᴴ)) :
    (labelOpening R P Q hV hp pP pQ pPQ * μ₀ :
      Matrix (labelHost R P Q hV hp pP pQ).bim.ι ((Y₁ × Y₂) × (Y₁ × Y₂)) ℂ) =
      flatMul (hostMulOf R P Q hV hp pP pQ pPQ hμ pPQ2) *
        (labelOpening R P Q hV hp pP pQ pPQ ⊗ₖ labelOpening R P Q hV hp pP pQ pPQ) := by
  have hchart : ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ⊗ₘ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫
      hostMulOf R P Q hV hp pP pQ pPQ hμ pPQ2 =
      ((carrierTensorIso R (P.tensor Q) (P.tensor Q) hV hp pPQ pPQ pPQ2).hom ≫ carrierHom R hV hp hμ pPQ2 pPQ) ≫
        (carrierTensorIso R P Q hV hp pP pQ pPQ).inv := by
    simp only [hostMulOf, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]
  have hfm := flatMul_chart _ _ _ hchart
  set D := carrierData R (P.tensor Q) hV hp pPQ with hD
  set D₂ := carrierData R ((P.tensor Q).tensor (P.tensor Q)) hV hp pPQ2 with hD₂
  set T₂ : Matrix D₂.letter.bim.ι (D.letter.bim.ι × D.letter.bim.ι) ℂ :=
    OpenedCarrierData.tensorMapB D D (F.compPass ((P.tensor Q).tensor (P.tensor Q)) sort R.ι)
      (CodeFamily.compPass_tensor R (P.tensor Q) (P.tensor Q)) (R.compPass_mul' _) pPQ2 with hT₂
  have hbal : ∀ a, T₂ * (D.letter.bim.right (op a) ⊗ₖ (1 : Matrix D.letter.bim.ι D.letter.bim.ι ℂ)) =
      T₂ * ((1 : Matrix D.letter.bim.ι D.letter.bim.ι ℂ) ⊗ₖ D.letter.bim.left a) := fun a => by
    rw [OpenedCarrierData.letter_right, OpenedCarrierData.letter_left, unop_op]
    exact OpenedCarrierData.tensorMap_balanced D D (Supported.pre a).2
  have hTP := D.letter.bim.mul_balancing_of_balanced D.letter.bim (cornerRefFrobenius hV).toSeparability T₂ hbal
  have hflat : flatMul ((carrierTensorIso R (P.tensor Q) (P.tensor Q) hV hp pPQ pPQ pPQ2).hom ≫
      carrierHom R hV hp hμ pPQ2 pPQ) = mat (carrierHom R hV hp hμ pPQ2 pPQ) * T₂ := by
    change mat (carrierHom R hV hp hμ pPQ2 pPQ) * (T₂ * (bc D.letter D.letter).E) * (bc D.letter D.letter).Eᴴ = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (bc D.letter D.letter).range, hTP]
  have hseed : T₂ * (labelSeed R P Q hV hp pPQ ⊗ₖ labelSeed R P Q hV hp pPQ) =
      (vecLeft (Vᴴ * R.unitCol : Matrix (Fin r) Unit ℂ) :
        Matrix (Fin r × ((Y₁ × Y₂) × (Y₁ × Y₂))) ((Y₁ × Y₂) × (Y₁ × Y₂)) ℂ) :=
    OpenedCarrierData.tensorMap_seed D D
  symm
  rw [labelOpening, mul_kronecker_mul, ← Matrix.mul_assoc, ← hfm, hflat, Matrix.mul_assoc,
    Matrix.mul_assoc, hseed, Matrix.mul_assoc (mat _)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  exact (vecLeft_mul _ _).symm

/-- **The opening carries the natural unit to the opened unit applied to `1 ∈ K`.** -/
theorem labelOpening_unit {u₀ : Matrix (Y₁ × Y₂) Unit ℂ}
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) u₀)
    (pE : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι)
      (V * Vᴴ)) :
    (labelOpening R P Q hV hp pP pQ pPQ * u₀ : Matrix (labelHost R P Q hV hp pP pQ).bim.ι Unit ℂ) =
      mat (hostUnitOf R P Q hV hp pP pQ pPQ hu pE) * refCol (cornerRefFrobenius hV) := by
  set DE := carrierData R (CodeFamily.Carrier.unitC F) hV hp pE with hDE
  have hs : mat (unitCarrierIso R hV hp pE).hom = unitColumns (cornerRefFrobenius hV) DE.letter.bim
      (DE.seedVec (1 : Matrix Unit Unit ℂ)) := rfl
  have hcol : DE.seedVec (1 : Matrix Unit Unit ℂ) =
      (vecLeft (Vᴴ * R.unitCol : Matrix (Fin r) Unit ℂ) : Matrix (Fin r × Unit) Unit ℂ) := by
    ext ⟨i, ⟨⟩⟩ ⟨⟩
    change (Vᴴ * R.unitCol : Matrix (Fin r) Unit ℂ) i () * (1 : Matrix Unit Unit ℂ) () () = _
    rw [one_apply_eq, mul_one]
    change _ = _ * (if (PUnit.unit : Unit) = PUnit.unit then (1 : ℂ) else 0)
    simp
  rw [hostUnitOf, mat_comp, mat_comp, hs, Matrix.mul_assoc, unitColumns_mul_refCol, labelOpening,
    Matrix.mul_assoc, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [hcol]
  exact vecLeft_mul _ _

section Units

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {P : F.Carrier X}
  {Q : F.Carrier Y} {uD : Matrix X Unit ℂ} {uA : Matrix Y Unit ℂ}

/-- **The opened unit of `(1 ⊗ u_Q) ρᴴ u_P` is the unit `η ⊗ η` of the two opened units.** -/
theorem hostUnitOf_eq_hostUnit (huD : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P uD)
    (huA : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) Q uA) {u₀ : Matrix (X × Y) Unit ℂ}
    (huZ : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) u₀) (π : SHostPasses R (V := V) P Q)
    (huchain : u₀ = ((1 : Matrix X X ℂ) ⊗ₖ uA) * (CodeFamily.Carrier.rightUnitorMat X)ᴴ * uD) :
    hostUnitOf R P Q hV hp π.pP π.pQ π.pPQ huZ π.pU =
      hostUnit (openedUnitOf (hp := hp) π.pU P huD π.pP) (openedUnitOf (hp := hp) π.pU Q huA π.pQ) := by
  simp only [hostUnitOf, ← Category.assoc]
  rw [Iso.comp_inv_eq]
  have hr := carrierTensorIso_rightUnit' R hV hp P π.pU π.pP π.pPU
  have hr' : (FO R hV hp P π.pP ◁ (unitCarrierIso R hV hp π.pU).hom) ≫
      (carrierTensorIso R P (CodeFamily.Carrier.unitC F) hV hp π.pP π.pU π.pPU).hom =
      (ρ_ (FO R hV hp P π.pP)).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.hom_rightUnitor P).adjoint π.pP π.pPU := by
    rw [← hr, Iso.hom_inv_id_assoc]
  unfold hostUnit openedUnitOf
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [nat_right P huA π.pP π.pU π.pQ π.pPU π.pPQ, reassoc_of% hr',
    MonoidalCategory.rightUnitor_naturality_assoc, MonoidalCategory.rightUnitor_naturality_assoc,
    ← MonoidalCategory.unitors_equal, Iso.inv_hom_id_assoc]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  rw [huchain]

end Units

end Resolution

end SymPlGH.Evaluation.Odd.Fine
