module

public import SymPlGH.Paper.Section15StepsBundlesCoarseCable
public import SymPlGH.Paper.Section15StepsBundlesPairCross

/-!
# Section 15.11, Lemma 15.57: two bundles and the coarse label wires satisfy the Yang–Baxter relation

The passage `R̲_{X,Y}` of one bundle through another is a map of carriers from `P_X ⊗ P_Y` to `P_Y ⊗ P_X`, `P_X` the
carrier of the codes on the bundle; with the cable identity `τ_t = framePassage P_X t` (`longTau_eq_framePassage`) this
is the Yang–Baxter relation of the two bundles with every further list `ℛ` on the kinds `t`:

  `(1 ⊗ τ_X)(τ_Y ⊗ 1)(1 ⊗ R̲_{X,Y}) = (R̲_{X,Y} ⊗ 1)(1 ⊗ τ_Y)(τ_X ⊗ 1)`

on `ℛ ⊗ X̲ ⊗ Y̲`; at `t = ![b]` it is the relation with the passage `τ_b` of the coarse label wire `b`
(Lemma 15.57, "with the passages of the coarse classes, by (11a)").

* `framePassage_natural_of_hom`: a map of carriers carries the cable of every list wire;
* `framePassage_tensor_eq`: the cable through `P ⊗ Q` passes `P`, then `Q`;
* `carrierHom_of_compress`: a passage whose compression by a map of carriers `z` (`z^* z = ν ≠ 0`) is a map of
  carriers is a map of carriers;
* `crossYB_of_hom`: the Yang–Baxter relation of a map of carriers `P ⊗ Q → Q ⊗ P` with the cables;
* `bundleCross_coarse_yb_of_hom`: the relation for two bundles, from `R̲_{X,Y}` being a map of carriers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {X Y Z V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V]

/-- **A map of carriers carries the cable of every list wire**: `(ρ ⊗ 1) framePassage P t = framePassage Q t (1 ⊗ ρ)`. -/
theorem framePassage_natural_of_hom {P : F.Carrier X} {Q : F.Carrier Z} {ρ : Matrix Z X ℂ}
    (hρ : CodeFamily.Carrier.Hom P Q ρ) {Pt : ℕ} (t : Fin Pt → Bool) :
    (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage P t =
      F.framePassage Q t * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ρ) := by
  ext ⟨z, a⟩ ⟨c, l⟩
  have e := congrFun (congrFun (cableBlocks_hom hρ t a c) z) l
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, CodeFamily.framePassage, cablePass]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact e.symm

/-- **The cable through a tensor carrier passes the first factor, then the second**:
`framePassage (P ⊗ Q) t = (1 ⊗ framePassage Q t)(framePassage P t ⊗ 1)`. -/
theorem framePassage_tensor_eq (P : F.Carrier X) (Q : F.Carrier Y) {Pt : ℕ} (t : Fin Pt → Bool) :
    F.framePassage (P.tensor Q) t =
      ((1 : Matrix X X ℂ) ⊗ₖ F.framePassage Q t).submatrix (Equiv.prodAssoc X Y (F.Tup t)) id *
        (F.framePassage P t ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X (F.Tup t) Y).symm
          (Equiv.prodAssoc (F.Tup t) X Y).symm := by
  ext ⟨⟨x, y⟩, A⟩ ⟨C, ⟨x', y'⟩⟩
  rw [framePassage_tensor_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun H _ => mul_comm _ _

/-- **A passage compressed to a map of carriers is a map of carriers**: if `z : Z → V` is a map of carriers with
`z^* z = ν ≠ 0`, `H` is a map of carriers `P ⊗ Q' → Q' ⊗ P`, and `(z ⊗ 1) R = H (1 ⊗ z)`, then `R` is a map of carriers
`P ⊗ P_Z → P_Z ⊗ P`. -/
theorem carrierHom_of_compress {P : F.Carrier X} {PZ : F.Carrier Z} {Q' : F.Carrier V}
    (R : Matrix (Z × X) (X × Z) ℂ) (z : Matrix V Z ℂ) (hz : CodeFamily.Carrier.Hom PZ Q' z) {ν : ℂ} (hν : ν ≠ 0)
    (hg : zᴴ * z = ν • 1) (H : Matrix (V × X) (X × V) ℂ)
    (hH : CodeFamily.Carrier.Hom (P.tensor Q') (Q'.tensor P) H)
    (hc : (z ⊗ₖ (1 : Matrix X X ℂ)) * R = H * ((1 : Matrix X X ℂ) ⊗ₖ z)) :
    CodeFamily.Carrier.Hom (P.tensor PZ) (PZ.tensor P) R := by
  have e : R = ν⁻¹ • ((zᴴ ⊗ₖ (1 : Matrix X X ℂ)) * H * ((1 : Matrix X X ℂ) ⊗ₖ z)) := by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, ← mul_kronecker_mul, hg, Matrix.mul_one, smul_kronecker,
      Matrix.smul_mul, one_kronecker_one, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hν, one_smul]
  rw [e]
  refine CodeFamily.Carrier.Hom.smul _ ?_
  exact CodeFamily.Carrier.Hom.comp (CodeFamily.Carrier.Hom.kron (CodeFamily.Carrier.Hom.id P) hz)
    (CodeFamily.Carrier.Hom.comp hH (CodeFamily.Carrier.Hom.kron hz.adjoint (CodeFamily.Carrier.Hom.id P)))

/-- **The Yang–Baxter relation of a map of carriers `P ⊗ Q → Q ⊗ P` with the cables of a list wire**:
`(1 ⊗ τ_P)(τ_Q ⊗ 1)(1 ⊗ R) = (R ⊗ 1)(1 ⊗ τ_Q)(τ_P ⊗ 1)` with `τ_P = framePassage P t`. -/
theorem crossYB_of_hom {P : F.Carrier X} {Q : F.Carrier Y} (R : Matrix (Y × X) (X × Y) ℂ)
    (hR : CodeFamily.Carrier.Hom (P.tensor Q) (Q.tensor P) R) {Pt : ℕ} (t : Fin Pt → Bool) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ F.framePassage P t).submatrix (Equiv.prodAssoc Y X (F.Tup t)) id *
        (F.framePassage Q t ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Y (F.Tup t) X).symm
          (Equiv.prodAssoc (F.Tup t) Y X).symm *
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ R) =
      (R ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix X X ℂ) ⊗ₖ F.framePassage Q t).submatrix (Equiv.prodAssoc X Y (F.Tup t)) id *
        (F.framePassage P t ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X (F.Tup t) Y).symm
          (Equiv.prodAssoc (F.Tup t) X Y).symm := by
  have h := framePassage_natural_of_hom hR t
  rw [framePassage_tensor_eq, framePassage_tensor_eq] at h
  rw [Matrix.mul_assoc (R ⊗ₖ _), h]

/-- **The Yang–Baxter relation of a passage through a string with a list wire, in the form of Lemma 15.57 for the
passage through a string, is the form of `crossYB_of_hom`.** -/
theorem crossYB_of_stringForm {P : F.Carrier X} {Q : F.Carrier Y} (R : Matrix (Y × X) (X × Y) ℂ) {Pt : ℕ}
    (t : Fin Pt → Bool)
    (h : ((R ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix X X ℂ) ⊗ₖ F.framePassage Q t).submatrix (Equiv.prodAssoc X Y (F.Tup t))
          (Equiv.prodAssoc X (F.Tup t) Y) *
        (F.framePassage P t ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (Equiv.prodAssoc Y X (F.Tup t)).symm
          (Equiv.prodAssoc (F.Tup t) X Y).symm =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.framePassage P t) *
        (F.framePassage Q t ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Y (F.Tup t) X).symm
          (Equiv.prodAssoc (F.Tup t) Y X).symm *
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ R)) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ F.framePassage P t).submatrix (Equiv.prodAssoc Y X (F.Tup t)) id *
        (F.framePassage Q t ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Y (F.Tup t) X).symm
          (Equiv.prodAssoc (F.Tup t) Y X).symm *
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ R) =
      (R ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix X X ℂ) ⊗ₖ F.framePassage Q t).submatrix (Equiv.prodAssoc X Y (F.Tup t)) id *
        (F.framePassage P t ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X (F.Tup t) Y).symm
          (Equiv.prodAssoc (F.Tup t) X Y).symm := by
  ext ⟨⟨y, x⟩, o⟩ ⟨o', ⟨x', y'⟩⟩
  have e := congrFun (congrFun h (y, (x, o))) (o', (x', y'))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at e ⊢
  rw [← e]

/-- **A map `P ⊗ Q → Q ⊗ P` carrying the passage of every code is a map of carriers**: the Yang–Baxter relation of
`crossYB_of_hom` at every list `![b]` of one number gives the naturality. -/
theorem carrierHom_of_crossYB_one {P : F.Carrier X} {Q : F.Carrier Y} (R : Matrix (Y × X) (X × Y) ℂ)
    (h : ∀ b : Bool,
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.framePassage P ![b]).submatrix (Equiv.prodAssoc Y X (F.Tup ![b])) id *
          (F.framePassage Q ![b] ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Y (F.Tup ![b]) X).symm
            (Equiv.prodAssoc (F.Tup ![b]) Y X).symm *
          ((1 : Matrix (F.Tup ![b]) (F.Tup ![b]) ℂ) ⊗ₖ R) =
        (R ⊗ₖ (1 : Matrix (F.Tup ![b]) (F.Tup ![b]) ℂ)) *
          ((1 : Matrix X X ℂ) ⊗ₖ F.framePassage Q ![b]).submatrix (Equiv.prodAssoc X Y (F.Tup ![b])) id *
          (F.framePassage P ![b] ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X (F.Tup ![b]) Y).symm
            (Equiv.prodAssoc (F.Tup ![b]) X Y).symm) :
    CodeFamily.Carrier.Hom (P.tensor Q) (Q.tensor P) R := by
  refine carrierHom_of_one_intertwine R fun b => ?_
  rw [← framePassage_one, framePassage_tensor_eq, framePassage_tensor_eq, ← Matrix.mul_assoc]
  exact (h b).symm

end Generic

section Compressed

variable {F : CodeFamily Bool} {X Z T Bt : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype T] [DecidableEq T] [Fintype Bt] [DecidableEq Bt]

/-- **The passage of `X` through `T ⊗ ℬ`**: through the string `T` by `R_T`, then through the lists `ℬ` by the inverse
`τ^*` of their passage through `X`, `H = (1 ⊗ τ^*)(R_T ⊗ 1)`. -/
def stringListPass (RT : Matrix (T × X) (X × T) ℂ) (τ : Matrix (X × Bt) (Bt × X) ℂ) :
    Matrix ((T × Bt) × X) (X × (T × Bt)) ℂ :=
  CodeFamily.Carrier.assocMat T Bt X * ((1 : Matrix T T ℂ) ⊗ₖ τᴴ) * (CodeFamily.Carrier.assocMat T X Bt)ᴴ *
    (RT ⊗ₖ (1 : Matrix Bt Bt ℂ)) * CodeFamily.Carrier.assocMat X T Bt

/-- **`H = (1 ⊗ τ^*)(R_T ⊗ 1)` is a map of carriers** when `R_T` and `τ` are. -/
theorem stringListPass_hom {PX : F.Carrier X} {Q : F.Carrier T} {A : F.Carrier Bt} {RT : Matrix (T × X) (X × T) ℂ}
    (hRT : CodeFamily.Carrier.Hom (PX.tensor Q) (Q.tensor PX) RT) {τ : Matrix (X × Bt) (Bt × X) ℂ}
    (hτ : CodeFamily.Carrier.Hom (A.tensor PX) (PX.tensor A) τ) :
    CodeFamily.Carrier.Hom (PX.tensor (Q.tensor A)) ((Q.tensor A).tensor PX) (stringListPass RT τ) := by
  unfold stringListPass
  simp only [Matrix.mul_assoc]
  exact CodeFamily.Carrier.Hom.comp (CodeFamily.Carrier.Hom.comp (CodeFamily.Carrier.Hom.comp
    (CodeFamily.Carrier.Hom.comp (CodeFamily.Carrier.Hom.assoc PX Q A)
      (CodeFamily.Carrier.Hom.kron hRT (CodeFamily.Carrier.Hom.id A)))
    (CodeFamily.Carrier.Hom.assoc Q PX A).adjoint)
    (CodeFamily.Carrier.Hom.kron (CodeFamily.Carrier.Hom.id Q) hτ.adjoint))
    (CodeFamily.Carrier.Hom.assoc Q A PX)

/-- **A passage compressed by `z = c ρ` to `H = (1 ⊗ τ^*)(R_T ⊗ 1)` is a map of carriers**: if `ρ : Z → ℬ ⊗ T` is a map
of carriers with `ρ^* ρ = ν ≠ 0`, `c : ℬ ⊗ T → T ⊗ ℬ` a unitary map of carriers, `R_T` and `τ` maps of carriers, and
`(z ⊗ 1) R = H (1 ⊗ z)`, then `R` is a map of carriers `P_X ⊗ P_Z → P_Z ⊗ P_X`. -/
theorem carrierHom_of_stringListPass {PX : F.Carrier X} {PZ : F.Carrier Z} {Q : F.Carrier T} {A : F.Carrier Bt}
    {RT : Matrix (T × X) (X × T) ℂ} (hRT : CodeFamily.Carrier.Hom (PX.tensor Q) (Q.tensor PX) RT)
    {τ : Matrix (X × Bt) (Bt × X) ℂ} (hτ : CodeFamily.Carrier.Hom (A.tensor PX) (PX.tensor A) τ)
    {ρ : Matrix (Bt × T) Z ℂ} (hρ : CodeFamily.Carrier.Hom PZ (A.tensor Q) ρ) {ν : ℂ} (hν : ν ≠ 0)
    (hg : ρᴴ * ρ = ν • 1) {c : Matrix (T × Bt) (Bt × T) ℂ} (hc : CodeFamily.Carrier.Hom (A.tensor Q) (Q.tensor A) c)
    (hcu : cᴴ * c = 1) (R : Matrix (Z × X) (X × Z) ℂ)
    (hR : ((c * ρ) ⊗ₖ (1 : Matrix X X ℂ)) * R = stringListPass RT τ * ((1 : Matrix X X ℂ) ⊗ₖ (c * ρ))) :
    CodeFamily.Carrier.Hom (PX.tensor PZ) (PZ.tensor PX) R := by
  refine carrierHom_of_compress R (c * ρ) (CodeFamily.Carrier.Hom.comp hρ hc) hν ?_ _
    (stringListPass_hom hRT hτ) hR
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc cᴴ, hcu, Matrix.one_mul, hg]

/-- **`H` in coordinates**: `stringListPass` is `(1 ⊗ τ^*)(R_T ⊗ 1)`, reassociated. -/
theorem stringListPass_eq (RT : Matrix (T × X) (X × T) ℂ) (τ : Matrix (X × Bt) (Bt × X) ℂ) :
    (((1 : Matrix T T ℂ) ⊗ₖ τᴴ) * (RT ⊗ₖ (1 : Matrix Bt Bt ℂ)).submatrix (Equiv.prodAssoc T X Bt).symm
        (Equiv.prodAssoc X T Bt).symm).submatrix (Equiv.prodAssoc T Bt X) id = stringListPass RT τ := by
  ext ⟨⟨t, b⟩, x⟩ ⟨x', ⟨t', b'⟩⟩
  unfold stringListPass
  rw [CodeFamily.Carrier.mul_assocMat_apply]
  simp only [Matrix.mul_assoc]
  rw [CodeFamily.Carrier.assocMat_mul_apply]
  simp only [CodeFamily.Carrier.assocMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Prod.mk.injEq, ite_and]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Compressed

end SymPlGH.Paper.Section15Steps
