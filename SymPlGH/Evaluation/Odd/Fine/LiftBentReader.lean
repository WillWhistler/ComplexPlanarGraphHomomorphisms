module

public import SymPlGH.Evaluation.Odd.Fine.ReaderMerge
public import SymPlGH.Evaluation.Odd.Fine.FineNatural
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections
public import SymPlGH.Evaluation.Frames.CarrierRightUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent reader of a code and the total-zero projection of `D D` through two readers
(Lemma 15.16)

Lemma 15.16 and its proof: with Omega := mu^* eta the COPY cup of D and B : D (x) K -> D
the bend of the reader, Omega^*(I (x) rho) = Omega^*(B (x) I) on D K D, where B(v (x) e_a) = P_a^t v is an actual
coupon with its code leg on the right of the strand, as that of rho is on the left; and the
total-zero projection `P_W` is the reader at each letter applied to the vector of `T_n`.

For a reader `ρ` of the code `s₀` on a carrier `Y` with the carrier column law and the row unit:

* `copyCupMat Y`: the COPY cup `Ω = μ^* η`, `Ω (y, y') = [y = y']`, a natural map from the unit carrier
  to `Y ⊗ Y` (`hom_copyCupMat`);
* `bentReaderMat ρ`: the bent reader `B : Y ⊗ K → Y`, `B(v ⊗ e_x) = ρ_xᵀ v`; it is the reader bent by the
  COPY cup and cap (`bentReaderMat_eq`), so it is natural from `Y ⊗ K` to `Y` (`hom_bentReaderMat`), `K`
  the line of the code.

At a `FineCodeData`, the total-zero projection of `D D` is the bent reader followed by the reader along
the code leg (`FineCodeData.totalZeroPair_eq_readers`): `P_DD = (1 ⊗ ρ) a⁻¹ (Bᴴ ⊗ 1)`, since
`Bᴴ v = ∑ₓ P_xᵀ v ⊗ e_x` and `P_DD = ∑ₓ P_xᵀ ⊗ P_x`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Kronecker

section Bend

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s₀ : σ}

/-- **The COPY cup** `Ω = μ^* η` of a carrier: `Ω (y, y') = [y = y']`. -/
def copyCupMat (Y : Type) [Fintype Y] [DecidableEq Y] : Matrix (Y × Y) Unit ℂ :=
  coordinateCopy (C := Y) * onesCol Y

/-- The entry of the COPY cup matrix at `((y, y'), u)` is `1` when `y = y'`, and `0` otherwise. -/
theorem copyCupMat_apply (y y' : Y) (u : Unit) :
    copyCupMat Y (y, y') u = if y = y' then 1 else 0 := by
  simp only [copyCupMat, Matrix.mul_apply, coordinateCopy, onesCol, Matrix.of_apply, mul_one,
    Prod.mk.injEq]
  by_cases h : y = y'
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- **The COPY cup of a carrier with the carrier column law and the row unit is natural.** -/
theorem hom_copyCupMat (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t)) :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor P) (copyCupMat Y) := by
  have hu := (CodeFamily.Carrier.hom_counit P hU).adjoint
  have e : (CodeFamily.Carrier.onesRow Y)ᴴ = onesCol Y := by
    ext i j
    simp [CodeFamily.Carrier.onesRow, onesCol]
  rw [e] at hu
  have h := hu.comp (CodeFamily.Carrier.hom_copy_of_carrierMagic P hM).adjoint
  rwa [conjTranspose_conjTranspose] at h

/-- **The bent reader** `B : Y ⊗ K → Y` of a reader, `B(v ⊗ e_x) = ρ_xᵀ v` (Lemma 15.16). -/
def bentReaderMat (ρ : F.Reader P s₀) : Matrix Y (Y × F.X s₀) ℂ :=
  Matrix.of fun y' q => ρ.proj q.2 q.1 y'

/-- Entry formula for the bent reader matrix: it reads off the projection entry `ρ.proj x y y'`. -/
theorem bentReaderMat_apply (ρ : F.Reader P s₀) (y' y : Y) (x : F.X s₀) :
    bentReaderMat ρ y' (y, x) = ρ.proj x y y' := rfl

section Steps

variable (ρ : F.Reader P s₀)

local notation "K" => F.X s₀

/-- The cup inserted on the right of `Y ⊗ K`, reassociated. -/
theorem bentReaderMat_step₁ :
    (CodeFamily.Carrier.assocMat Y K (Y × Y))ᴴ *
        ((1 : Matrix (Y × K) (Y × K) ℂ) ⊗ₖ copyCupMat Y) * (CodeFamily.Carrier.rightUnitorMat (Y × K))ᴴ =
      Matrix.of fun (a : Y × (K × (Y × Y))) (b : Y × K) =>
        if a.1 = b.1 ∧ a.2.1 = b.2 ∧ a.2.2.1 = a.2.2.2 then (1 : ℂ) else 0 := by
  ext ⟨y', x', z, z'⟩ ⟨y, x⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.assocMat, conjTranspose_apply, of_apply, copyCupMat_apply,
    CodeFamily.Carrier.rightUnitorMat, Fintype.sum_unique, Prod.mk.injEq]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h1 : y' = y
  · subst h1
    by_cases h2 : x' = x
    · subst h2
      simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- The reader applied inside, after the reassociation of the code leg with the first cup leg. -/
theorem bentReaderMat_step₂ :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (codeReaderMat ρ ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ CodeFamily.Carrier.assocMat K Y Y) *
        (Matrix.of fun (a : Y × (K × (Y × Y))) (b : Y × K) =>
          if a.1 = b.1 ∧ a.2.1 = b.2 ∧ a.2.2.1 = a.2.2.2 then (1 : ℂ) else 0) =
      Matrix.of fun (a : Y × (Y × Y)) (b : Y × K) => if a.1 = b.1 then ρ.proj b.2 a.2.1 a.2.2 else 0 := by
  ext ⟨y', w, z'⟩ ⟨y, x⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.assocMat, of_apply, codeReaderMat]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The cap closing the first two legs. -/
theorem bentReaderMat_step₃ :
    CodeFamily.Carrier.leftUnitorMat Y * ((copyCupMat Y)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        CodeFamily.Carrier.assocMat Y Y Y *
        (Matrix.of fun (a : Y × (Y × Y)) (b : Y × K) => if a.1 = b.1 then ρ.proj b.2 a.2.1 a.2.2 else 0) =
      bentReaderMat ρ := by
  ext z ⟨y, x⟩
  rw [bentReaderMat_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.assocMat, CodeFamily.Carrier.leftUnitorMat, conjTranspose_apply, copyCupMat_apply,
    of_apply, Fintype.sum_unique]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

end Steps

/-- **The bent reader is the reader bent by the COPY cup and cap** (Lemma 15.16): read from right to left,
the cup inserted on the right of `Y ⊗ K`, the reassociations, the reader on the code leg and the first cup
leg, and the cap closing the first two legs. -/
theorem bentReaderMat_eq (ρ : F.Reader P s₀) :
    bentReaderMat ρ = CodeFamily.Carrier.leftUnitorMat Y * (((copyCupMat Y)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.assocMat Y Y Y *
      (((1 : Matrix Y Y ℂ) ⊗ₖ (codeReaderMat ρ ⊗ₖ (1 : Matrix Y Y ℂ))) *
      (((1 : Matrix Y Y ℂ) ⊗ₖ CodeFamily.Carrier.assocMat (F.X s₀) Y Y) *
      ((CodeFamily.Carrier.assocMat Y (F.X s₀) (Y × Y))ᴴ *
      (((1 : Matrix (Y × F.X s₀) (Y × F.X s₀) ℂ) ⊗ₖ copyCupMat Y) *
      (CodeFamily.Carrier.rightUnitorMat (Y × F.X s₀))ᴴ)))))) := by
  rw [← bentReaderMat_step₃ ρ, ← bentReaderMat_step₂ ρ, ← bentReaderMat_step₁]
  simp only [Matrix.mul_assoc]

/-- **The bent reader is natural** from the carrier beside the line of the code to the carrier
(Lemma 15.16: an actual coupon with its code leg on the right of the strand). -/
theorem hom_bentReaderMat (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
    (ρ : F.Reader P s₀) :
    CodeFamily.Carrier.Hom (P.tensor (F.lineCarrier s₀)) P (bentReaderMat ρ) := by
  have h := (((((((CodeFamily.Carrier.hom_rightUnitor (P.tensor (F.lineCarrier s₀))).adjoint.comp
    ((CodeFamily.Carrier.Hom.id (P.tensor (F.lineCarrier s₀))).kron (hom_copyCupMat hM hU))).comp
    (CodeFamily.Carrier.Hom.assoc P (F.lineCarrier s₀) (P.tensor P)).adjoint).comp
    ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.Hom.assoc (F.lineCarrier s₀) P P))).comp
    ((CodeFamily.Carrier.Hom.id P).kron ((hom_codeReaderMat ρ).kron (CodeFamily.Carrier.Hom.id P)))).comp
    (CodeFamily.Carrier.Hom.assoc P P P)).comp
    ((hom_copyCupMat hM hU).adjoint.kron (CodeFamily.Carrier.Hom.id P))).comp
    (CodeFamily.Carrier.hom_unitor P)
  rwa [← bentReaderMat_eq] at h

end Bend

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The total-zero projection of `D D` through the bent reader and the reader** (Lemma 15.16):
`P_DD = (1 ⊗ ρ) a⁻¹ (Bᴴ ⊗ 1)`, since `Bᴴ v = ∑ₓ P_xᵀ v ⊗ e_x`. -/
theorem totalZeroPair_eq_readers (p : Bool) :
    d.totalZeroPair p =
      ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ codeReaderMat (d.strandReader p)) *
        (CodeFamily.Carrier.assocMat (FineProbeLabel S T p) (d.codeFamily.X p) (FineProbeLabel S T p))ᴴ *
        ((bentReaderMat (d.strandReader p))ᴴ ⊗ₖ
          (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [totalZeroPair_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.assocMat, conjTranspose_apply, of_apply, codeReaderMat, bentReaderMat_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  have herm : star ((d.strandReader p).proj x a c) = (d.D p).codeAtom x c a :=
    congrFun (congrFun ((d.D p).codeAtom_hermitian x).eq c) a
  rw [herm, mul_comm]
  rfl

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
