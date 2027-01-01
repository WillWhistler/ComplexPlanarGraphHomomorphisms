module

public import SymPlGH.Evaluation.Odd.Structure.OuterWireLaws
public import SymPlGH.Evaluation.Odd.Structure.OuterCornerAction
public import SymPlGH.Evaluation.Odd.Structure.OuterFine
public import SymPlGH.Evaluation.Odd.Structure.OuterHostDual

/-!
# The left action of the fine algebra on the wire (Lemma 15.16)

Lemma 15.16 (`j_L(e_λ)` is a composite of the left neutral action of `h_R^(1/2) J_L e_λ` on the left carrier;
`calA := F(D_L)`, a unital subalgebra; `act(d ⊗ y) = j_L(d) y`).

For a class map `c : Z → Y`, the *class action* `classAct c : Y ⊗ Z → Z` multiplies a function on `Z`
pointwise by the indicator of the class `c⁻¹(y)`: it is the pointwise product after the unscaled class
indicator. It is associative and unital for the coordinate COPY algebra on `Y`, and a dagger action
(`classAct_assoc`, `classAct_unit`, `classAct_dagger`).

At a support pair the class action of the right fine classes is natural from `D_L ⊗ V_(L,1)` to
`V_(L,1)` for both outer codes (`OddSupportPair.fineLeftAct_of_cyclic`): it is the pointwise product of
`A_L` on `V_(L,1)` after the inclusion `J_L` of `D_L`, up to the class scale. Its opening `λ_A` is an
associative, unital dagger left action of `F(D_L)` on the wire (`OuterOpening.fineLeftAct_assoc`,
`_unit`, `_dagger`), and the composite `(F(J_L) ▷ W) ≫ λ_W` is the class scale times `λ_A`
(`OuterOpening.fineWireAct_eq_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

section Matrices

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (c : Z → Y)

/-- The unscaled indicator of the classes of `c`. -/
def classIndicatorOne : Matrix Z Y ℂ := Matrix.of fun z y => if c z = y then 1 else 0

/-- **The class action**: the pointwise product after the unscaled class indicator. -/
def classAct : Matrix Z (Y × Z) ℂ := (coordinateCopy (C := Z))ᴴ * (classIndicatorOne c ⊗ₖ (1 : Matrix Z Z ℂ))

/-- The entry of the class action at `(z, (y, z'))` is `1` when `z' = z` and `c z = y`, and `0`
    otherwise. -/
theorem classAct_apply (z : Z) (y : Y) (z' : Z) :
    classAct c z (y, z') = if z' = z ∧ c z = y then 1 else 0 := by
  rw [classAct, Matrix.mul_apply, Finset.sum_eq_single (z, z)]
  · simp only [copyAdj_entry, and_self, ite_true, one_mul, kroneckerMap_apply, classIndicatorOne,
      of_apply, Matrix.one_apply]
    by_cases h1 : z' = z
    · subst h1
      simp
    · have h1' : ¬ z = z' := fun e => h1 e.symm
      simp [h1, h1']
  · rintro ⟨u, v⟩ _ h
    rw [copyAdj_entry]
    split_ifs with hh
    · obtain ⟨rfl, rfl⟩ := hh
      exact absurd rfl h
    · rw [zero_mul]
  · simp

end Matrices

/-- The fine incidence is the class scale times the unscaled class indicator. -/
theorem fineIncidence_eq_smul {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
    (C : MaskedHadamardClassNumbering H S) :
    fineIncidence C = hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) •
      classIndicatorOne (fun i => (C.row i).2) := by
  ext i l
  simp only [fineIncidence, submatrix_apply, hadamardClassIncidence, of_apply, Equiv.refl_apply,
    Matrix.smul_apply, classIndicatorOne, smul_eq_mul, mul_ite, mul_one, mul_zero]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Z : Type} [Fintype Z]
  [DecidableEq Z]
  {L1 AL : F.Carrier (Fin q)} {DA : F.Carrier Z}
  {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (c : Fin q → Z) (hact : CodeFamily.Carrier.Hom (DA.tensor L1) L1 (classAct c))
  (passD : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass DA O.sort O.res.ι) (V * Vᴴ))
  (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι)
    (V * Vᴴ))
  (passDL1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
    (F.compPass (DA.tensor L1) O.sort O.res.ι) (V * Vᴴ))

/-- **The left action of the fine algebra on the wire** `λ_A : F(D) ⊗ W → W`, the opening of the class
action. -/
def fineLeftAct :
    (carrierData O.res DA hV hp passD).letter ⊗ (carrierData O.res L1 hV hp pass_l1).letter ⟶
      (carrierData O.res L1 hV hp pass_l1).letter :=
  openedTensorHom O.res hV hp hact passD pass_l1 passDL1 pass_l1

variable (hμ : CodeFamily.Carrier.Hom (DA.tensor DA) DA (coordinateCopy (C := Z))ᴴ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) DA (onesCol Z))

/-- **The composite through `A_L` is the class scale times `λ_A`**: for an inclusion `J = s · 1_c`,
`(F(J) ▷ W) ≫ λ_W = s • λ_A`. -/
theorem fineWireAct_eq_smul {Jm : Matrix (Fin q) Z ℂ} (hJ : CodeFamily.Carrier.Hom DA AL Jm)
    (hl : CodeFamily.Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ) (s : ℂ)
    (hJm : Jm = s • classIndicatorOne c)
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι)
      (V * Vᴴ))
    (passALL1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (AL.tensor L1) O.sort O.res.ι) (V * Vᴴ)) :
    O.fineWireAct hV hp hJ hl passD pass_l1 pass_al passALL1 =
      s • O.fineLeftAct hV hp c hact passD pass_l1 passDL1 := by
  have nat := carrierTensorIso_natural O.res hV hp hJ (CodeFamily.Carrier.Hom.id L1) passD pass_l1 passDL1
    pass_al pass_l1 passALL1
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat
  have em : (coordinateCopy (C := Fin q))ᴴ * (Jm ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) = s • classAct c := by
    rw [hJm, smul_kronecker, Matrix.mul_smul, classAct]
  have e : carrierHom O.res hV hp ((hJ.kron (CodeFamily.Carrier.Hom.id L1)).comp hl) passDL1 pass_l1 =
      s • carrierHom O.res hV hp hact passDL1 pass_l1 := by
    rw [carrierHom_congr O.res hV hp _ (hact.smul s) em]
    apply BimCat.mat_injective
    rw [BimCat.mat_smul, mat_carrierHom, mat_carrierHom, Matrix.kronecker_smul]
    rfl
  unfold fineWireAct wireLeftAct fineLeftAct openedTensorHom openedIsometry
  rw [← Category.assoc, ← nat, Category.assoc, carrierHom_comp, e, Linear.comp_smul]

end OuterOpening

end SymPlGH.Evaluation.Odd
