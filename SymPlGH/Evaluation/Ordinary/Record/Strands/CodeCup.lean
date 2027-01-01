module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreWords
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupMoves
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupMatchAlg

/-!
# The cup of the code letter

See Lemmas 17.27, 17.16 and 17.24. The code letter has no letter
bend; its cup is the copy after the adjoint of the counit (`codeLetterCup`). At opened points on which the copy and the
counit act literally, the counit is one on every opened point, so its adjoint sends the unit point to the sum of the
opened points (`counit_adj_unitPt`); the copy doubles each opened point, so the vector of the cup is the sum of the
doubled opened points (`codeLetterCup_vec`). Its component at a label is the matrix of the opened points times its
transpose, unitary because the opened points form an orthonormal basis, and off the diagonal the fibre of the code
letter is empty: the cup is standard (`codeLetterCup_standard`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The cup of the code letter**: the copy after the adjoint of the counit. -/
def codeLetterCup (O : CodeOps F) : F.homSpan .empty (.tensor codeLetter codeLetter) :=
  ⟨O.copy * O.counitᴴ, F.comp_mem (F.adjoint_mem O.counit_real.mem) O.copy_real.mem⟩

/-- The opened points as vectors of the coordinates of the underlying regular fibre. -/
def CodeFibre.pvReg (C : CodeFibre Φ D) (l : J₀) (i : Fin D) : Φ.toRegular.Idx codeLetter l l → ℂ := C.pv l i

/-- The matrix of the opened points at a label, the opened points as columns. -/
def CodeFibre.ptMat (C : CodeFibre Φ D) (l : J₀) : Matrix (Φ.toRegular.Idx codeLetter l l) (Fin D) ℂ :=
  fun k i => C.pvReg l i k

/-- The opened point matrix of the code fibre is an isometry. -/
theorem CodeFibre.ptMat_isometry (C : CodeFibre Φ D) (l : J₀) : (C.ptMat l)ᴴ * C.ptMat l = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← C.pv_orthonormal l i j]
  rfl

/-- The opened point matrix of the code fibre is a coisometry. -/
theorem CodeFibre.ptMat_coisometry (C : CodeFibre Φ D) (l : J₀) : C.ptMat l * (C.ptMat l)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq ((Fintype.card_fin D).trans (C.pv_card l).symm))).mp
    (C.ptMat_isometry l)

/-- **The adjoint of a literal counit sends the unit point to the sum of the opened points.** -/
theorem counit_adj_unitPt (C : CodeFibre Φ D) (O : CodeOps F) (hO : OpsLiteral C O) (l : J₀) :
    (Φ.toRegular.map O.counitH l l)ᴴ *ᵥ Pi.single (Φ.toRegular.unitPt l) 1 = ∑ i, C.pvReg l i := by
  have hrow : ∀ k, Φ.toRegular.map O.counitH l l (Φ.toRegular.unitPt l) k = ∑ i, star (C.pvReg l i k) := by
    intro k
    have e : Φ.toRegular.map O.counitH l l = Φ.toRegular.map O.counitH l l * C.ptMat l * (C.ptMat l)ᴴ := by
      rw [Matrix.mul_assoc, C.ptMat_coisometry, Matrix.mul_one]
    rw [e, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : Φ.toRegular.map O.counitH l l *ᵥ C.pvReg l i = Pi.single (Φ.toRegular.unitPt l) 1 := hO.counit l i
    have hc' := congrFun hc (Φ.toRegular.unitPt l)
    rw [Pi.single_eq_same] at hc'
    have h1 : (Φ.toRegular.map O.counitH l l * C.ptMat l) (Φ.toRegular.unitPt l) i = 1 := by
      rw [← hc']
      rfl
    rw [h1, one_mul]
    rfl
  funext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Φ.toRegular.unitPt l)]
  · rw [Pi.single_eq_same, mul_one, conjTranspose_apply, hrow, star_sum, Finset.sum_apply]
    simp only [star_star]
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, mul_zero]
  · simp

/-- **The vector of the cup of the code letter at a label is the sum of the doubled opened points.** -/
theorem codeLetterCup_vec (C : CodeFibre Φ D) (O : CodeOps F) (hO : OpsLiteral C O) (l : J₀) :
    cupVec Φ.toRegular (codeLetterCup O) l = ∑ i, relTensorVec (I₁ := fun m => Φ.toRegular.Idx codeLetter l m)
      (I₂ := fun m => Φ.toRegular.Idx codeLetter m l) l (C.pvReg l i) (C.pvReg l i) := by
  have hmap : Φ.toRegular.map (codeLetterCup O) l l =
      Φ.toRegular.map O.copyH l l * (Φ.toRegular.map O.counitH l l)ᴴ :=
    (Φ.toRegular.map_comp ⟨O.counitᴴ, F.adjoint_mem O.counit_real.mem⟩ O.copyH l l).trans
      (congrArg (Φ.toRegular.map O.copyH l l * ·) (Φ.toRegular.map_adjoint O.counitH l l))
  rw [cupVec, hmap, ← Matrix.mulVec_mulVec, counit_adj_unitPt C O hO l, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : Φ.toRegular.map O.copyH l l *ᵥ C.pvReg l i = Φ.toRegular.J codeLetter codeLetter l l *ᵥ
      relTensorVec (I₁ := fun m => Φ.toRegular.Idx codeLetter l m) (I₂ := fun m => Φ.toRegular.Idx codeLetter m l) l
        (C.pvReg l i) (C.pvReg l i) := hO.copy l i
  rw [hc, Matrix.mulVec_mulVec, (Φ.toRegular.j_unitary codeLetter codeLetter l l).1, Matrix.one_mulVec]

/-- **The cup of the code letter is standard** at opened points on which the copy and the counit act literally: its
component at a label is the matrix of the opened points times its transpose, and off the diagonal the fibre of the code
letter is empty. -/
theorem codeLetterCup_standard (C : CodeFibre Φ D) (O : CodeOps F) (hO : OpsLiteral C O) :
    CupStandard Φ.toRegular (codeLetterCup O) := by
  intro l m
  by_cases hlm : l = m
  · subst hlm
    have hcomp : cupComp Φ.toRegular (codeLetterCup O) l l = C.ptMat l * (C.ptMat l)ᵀ := by
      ext x y
      rw [cupComp_apply, codeLetterCup_vec C O hO l, Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [relTensorVec_apply_same]
      rfl
    rw [hcomp]
    have hP := C.ptMat_isometry l
    have hP' := C.ptMat_coisometry l
    have hT := Ribbon.transpose_unitary (C.ptMat l) ⟨hP, hP'⟩
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C.ptMat l)ᵀ, hT.2, Matrix.one_mul, hP']
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C.ptMat l)ᴴ, hP, Matrix.one_mul, hT.1]
  · have : IsEmpty (Φ.toRegular.Idx codeLetter l m) := C.neutral l m hlm
    have : IsEmpty (Φ.toRegular.Idx codeLetter m l) := C.neutral m l (Ne.symm hlm)
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
