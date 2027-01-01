module

public import SymPlGH.Paper.Section15StepsSymmetryCPassagesFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the cups of the letters with the numbering adjoined

The balanced tensor of two maps `e ⊗ A`, `e ⊗ B` cut by `e` is `e ⊗ (A ⊗ B)` (`bTens_ecut_kron`). The dual of the
letter of the string `X` of one side with the dual flags `δ` is the letter of the reversed string of the dual letters
(`famConj`); its cups are `1_𝒩 ⊗ (P ⊗ P̄) s` and `1_𝒩 ⊗ s̄^* (P̄ ⊗ P)` cut by `e` (`famCoev`, `famEv`), and they
satisfy the two snake equations on the identities of the letters (`famDual_zig`, `famDual_zag`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps.NumberedCalculus
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable (D : Data)

/-- **The balanced tensor of two maps cut by `e`**: `(e ⊗ A) ⊗_𝒩 (e ⊗ B) = e ⊗ (A ⊗ B)`. -/
theorem bTens_ecut_kron {U U' V V' : List D.ι} (A : Matrix (wordOf D.X V) (wordOf D.X U) ℂ)
    (B : Matrix (wordOf D.X V') (wordOf D.X U') ℂ) :
    bTens D (ecut D ⊗ₖ A) (ecut D ⊗ₖ B) =
      ecut D ⊗ₖ (A ⊗ₖ B).submatrix (wordAppend D.X V V') (wordAppend D.X U U') := by
  unfold bTens
  rw [carry_ecut, asc_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ecut_idem, Matrix.mul_one,
    Matrix.one_mul]
  ext ⟨g, w⟩ ⟨g', w'⟩
  simp [wordJoin, splitEq, asc, Matrix.kroneckerMap_apply, mul_assoc]

/-- The product of two maps cut by `e`. -/
theorem ecut_kron_mul {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    (ecut D ⊗ₖ M) * (ecut D ⊗ₖ N) = ecut D ⊗ₖ (M * N) := by
  rw [← Matrix.mul_kronecker_mul, ecut_idem]

end General

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (F : NumFactor (famX d) (famProj d)) (E : NumCut F)

/-- **The dual of a letter**: the reversed string of the dual letters. -/
def famConj (a : Bool × List Bool) : Bool × List Bool := (a.1, revFlags a.2)

/-- The cup of a letter on its string and the string of its dual. -/
def famCupM (a : Bool × List Bool) : Matrix (wordOf (famData F E).X [a, famConj a]) (wordOf (famData F E).X []) ℂ :=
  Matrix.of fun w _ => ((famProj d a ⊗ₖ eqCupT (sideRev d a.1 a.2) (famProj d a)) *
    eqCup (sideRev d a.1 a.2)) (w.1, w.2.1) ()

/-- The cap of a letter on the string of its dual and its string. -/
def famCapM (a : Bool × List Bool) : Matrix (wordOf (famData F E).X []) (wordOf (famData F E).X [famConj a, a]) ℂ :=
  Matrix.of fun _ w => ((eqCupD (sideRev d a.1 a.2))ᴴ *
    (eqCupT (sideRev d a.1 a.2) (famProj d a) ⊗ₖ famProj d a)) () (w.1, w.2.1)

/-- **The cup of a letter**, cut by `e`. -/
def famCoev (a : Bool × List Bool) : Matrix (wordSpace (famData F E) [a, famConj a]) (wordSpace (famData F E) []) ℂ :=
  ecut (famData F E) ⊗ₖ famCupM F E a

/-- **The cap of a letter**, cut by `e`. -/
def famEv (a : Bool × List Bool) : Matrix (wordSpace (famData F E) []) (wordSpace (famData F E) [famConj a, a]) ℂ :=
  ecut (famData F E) ⊗ₖ famCapM F E a

theorem famProj_conj (a : Bool × List Bool) :
    famProj d (famConj a) = eqCupT (sideRev d a.1 a.2) (famProj d a) :=
  (eqCupT_gradeZeroProj d a.1 a.2).symm

theorem famCupM_apply (a : Bool × List Bool) (x : famX d a) (y : famX d (famConj a)) (u v : Unit) :
    famCupM F E a (x, (y, u)) v = famProj d a x ((sideRev d a.1 a.2).symm y) :=
  eqCup_cut_apply (gradeZeroProj_idem d _) x y ()

theorem famCapM_apply (a : Bool × List Bool) (x : famX d a) (y : famX d (famConj a)) (u v : Unit) :
    famCapM F E a v (y, (x, u)) = famProj d a ((sideRev d a.1 a.2).symm y) x :=
  eqCupD_cut_apply (gradeZeroProj_idem d _) () y x

theorem famProj_conj_apply (a : Bool × List Bool) (y y' : famX d (famConj a)) :
    famProj d (famConj a) y y' = famProj d a ((sideRev d a.1 a.2).symm y') ((sideRev d a.1 a.2).symm y) := by
  rw [famProj_conj]; rfl

theorem projW_one_apply (a : Bool × List Bool) (x x' : famX d a) (u u' : Unit) :
    projW (famData F E) [a] (x, u) (x', u') = famProj d a x x' := by
  show famProj d a x x' * (1 : Matrix Unit Unit ℂ) u u' = famProj d a x x'
  rw [show (1 : Matrix Unit Unit ℂ) u u' = 1 from Matrix.one_apply_eq (), mul_one]

theorem famCupM_apply' (a : Bool × List Bool) (w : wordOf (famData F E).X [a, famConj a])
    (v : wordOf (famData F E).X []) :
    famCupM F E a w v = famProj d a w.1 ((sideRev d a.1 a.2).symm w.2.1) :=
  eqCup_cut_apply (gradeZeroProj_idem d _) w.1 w.2.1 ()

theorem famCapM_apply' (a : Bool × List Bool) (v : wordOf (famData F E).X []) (w : wordOf (famData F E).X [famConj a, a]) :
    famCapM F E a v w = famProj d a ((sideRev d a.1 a.2).symm w.1) w.2.1 :=
  eqCupD_cut_apply (gradeZeroProj_idem d _) () w.1 w.2.1

theorem projW_one_apply' (a : Bool × List Bool) (w w' : wordOf (famData F E).X [a]) :
    projW (famData F E) [a] w w' = famProj d a w.1 w'.1 := by
  show famProj d a w.1 w'.1 * (1 : Matrix (wordOf (famData F E).X []) (wordOf (famData F E).X []) ℂ) w.2 w'.2 = _
  rw [show w'.2 = w.2 from rfl, Matrix.one_apply_eq, mul_one]

/-- **The second snake equation for the cups of a letter**, on the identity of its dual. -/
theorem famDual_zig (a : Bool × List Bool) :
    @HMul.hMul (Matrix (wordSpace (famData F E) [famConj a]) (wordSpace (famData F E) [famConj a, a, famConj a]) ℂ)
      (Matrix (wordSpace (famData F E) [famConj a, a, famConj a]) (wordSpace (famData F E) [famConj a]) ℂ)
      (Matrix (wordSpace (famData F E) [famConj a]) (wordSpace (famData F E) [famConj a]) ℂ) _
      (bTens (famData F E) (U := [famConj a, a]) (V := []) (U' := [famConj a]) (V' := [famConj a]) (famEv F E a)
        (idw (famData F E) [famConj a]))
      (bTens (famData F E) (U := [famConj a]) (V := [famConj a]) (U' := []) (V' := [a, famConj a])
        (idw (famData F E) [famConj a]) (famCoev F E a)) =
      idw (famData F E) [famConj a] := by
  have h1 := bTens_ecut_kron (famData F E) (U := [famConj a, a]) (V := []) (U' := [famConj a]) (V' := [famConj a])
    (famCapM F E a) (projW (famData F E) [famConj a])
  have h2 := bTens_ecut_kron (famData F E) (U := [famConj a]) (V := [famConj a]) (U' := []) (V' := [a, famConj a])
    (projW (famData F E) [famConj a]) (famCupM F E a)
  unfold famEv famCoev idw
  rw [h1, h2]
  refine Eq.trans (ecut_kron_mul (famData F E) (A := wordOf (famData F E).X [famConj a])
    (B := wordOf (famData F E).X [famConj a, a, famConj a]) (C := wordOf (famData F E).X [famConj a]) _ _) ?_
  congr 1
  set c := famConj a
  set e := sideRev d a.1 a.2
  set P := famProj d a
  let W3 : (famX d c × (famX d a × (famX d c × Unit))) ≃ wordOf (famData F E).X [c, a, c] := Equiv.refl _
  ext ⟨z, ⟨⟩⟩ ⟨w, ⟨⟩⟩
  show ∑ k : wordOf (famData F E).X [c, a, c],
      (famCapM F E a ⊗ₖ projW (famData F E) [c]).submatrix (wordAppend (famData F E).X [] [c])
        (wordAppend (famData F E).X [c, a] [c]) (z, ()) k *
      (projW (famData F E) [c] ⊗ₖ famCupM F E a).submatrix (wordAppend (famData F E).X [c] [a, c])
        (wordAppend (famData F E).X [c] []) k (w, ()) = projW (famData F E) [c] (z, ()) (w, ())
  rw [← W3.sum_comp]
  simp only [W3, Equiv.refl_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ y₁, ∑ x₁, ∑ y₂, famCapM F E a () (y₁, (x₁, ())) * projW (famData F E) [c] (z, ()) (y₂, ()) *
      (projW (famData F E) [c] (y₁, ()) (w, ()) * famCupM F E a (x₁, (y₂, ())) ()) = projW (famData F E) [c] (z, ()) (w, ())
  calc _ = ∑ y₁, ∑ x₁, ∑ y₂, P (e.symm y₁) x₁ * P (e.symm y₂) (e.symm z) *
        (P (e.symm w) (e.symm y₁) * P x₁ (e.symm y₂)) := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        erw [famCapM_apply', famCupM_apply', projW_one_apply', projW_one_apply', famProj_conj_apply,
          famProj_conj_apply]
    _ = ∑ y₁, ∑ y₂, P (e.symm w) (e.symm y₁) * (∑ x₁, P (e.symm y₁) x₁ * P x₁ (e.symm y₂)) *
          P (e.symm y₂) (e.symm z) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x₁ _ => by ring
    _ = ∑ v, ∑ v', P (e.symm w) v * P v v' * P v' (e.symm z) := by
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Matrix.mul_apply, gradeZeroProj_idem]
    _ = P (e.symm w) (e.symm z) := proj_cube_apply (gradeZeroProj_idem d _) _ _
    _ = _ := by erw [projW_one_apply', famProj_conj_apply]

/-- **The first snake equation for the cups of a letter**, on the identity of the letter. -/
theorem famDual_zag (a : Bool × List Bool) :
    @HMul.hMul (Matrix (wordSpace (famData F E) [a]) (wordSpace (famData F E) [a, famConj a, a]) ℂ)
      (Matrix (wordSpace (famData F E) [a, famConj a, a]) (wordSpace (famData F E) [a]) ℂ)
      (Matrix (wordSpace (famData F E) [a]) (wordSpace (famData F E) [a]) ℂ) _
      (bTens (famData F E) (U := [a]) (V := [a]) (U' := [famConj a, a]) (V' := []) (idw (famData F E) [a]) (famEv F E a))
      (bTens (famData F E) (U := []) (V := [a, famConj a]) (U' := [a]) (V' := [a]) (famCoev F E a)
        (idw (famData F E) [a])) =
      idw (famData F E) [a] := by
  have h1 := bTens_ecut_kron (famData F E) (U := [a]) (V := [a]) (U' := [famConj a, a]) (V' := [])
    (projW (famData F E) [a]) (famCapM F E a)
  have h2 := bTens_ecut_kron (famData F E) (U := []) (V := [a, famConj a]) (U' := [a]) (V' := [a])
    (famCupM F E a) (projW (famData F E) [a])
  unfold famEv famCoev idw
  rw [h1, h2]
  refine Eq.trans (ecut_kron_mul (famData F E) (A := wordOf (famData F E).X [a])
    (B := wordOf (famData F E).X [a, famConj a, a]) (C := wordOf (famData F E).X [a]) _ _) ?_
  congr 1
  set c := famConj a
  set e := sideRev d a.1 a.2
  set P := famProj d a
  let W3 : (famX d a × (famX d c × (famX d a × Unit))) ≃ wordOf (famData F E).X [a, c, a] := Equiv.refl _
  ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
  show ∑ k : wordOf (famData F E).X [a, c, a],
      (projW (famData F E) [a] ⊗ₖ famCapM F E a).submatrix (wordAppend (famData F E).X [a] [])
        (wordAppend (famData F E).X [a] [c, a]) (x, ()) k *
      (famCupM F E a ⊗ₖ projW (famData F E) [a]).submatrix (wordAppend (famData F E).X [a, c] [a])
        (wordAppend (famData F E).X [] [a]) k (x', ()) = projW (famData F E) [a] (x, ()) (x', ())
  rw [← W3.sum_comp]
  simp only [W3, Equiv.refl_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ x₁, ∑ y, ∑ x₂, projW (famData F E) [a] (x, ()) (x₁, ()) * famCapM F E a () (y, (x₂, ())) *
      (famCupM F E a (x₁, (y, ())) () * projW (famData F E) [a] (x₂, ()) (x', ())) = projW (famData F E) [a] (x, ()) (x', ())
  calc _ = ∑ x₁, ∑ y, ∑ x₂, P x x₁ * P (e.symm y) x₂ * (P x₁ (e.symm y) * P x₂ x') := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x₂ _ => ?_
        erw [famCapM_apply', famCupM_apply', projW_one_apply', projW_one_apply']
    _ = ∑ x₁, ∑ y, P x x₁ * P x₁ (e.symm y) * (∑ x₂, P (e.symm y) x₂ * P x₂ x') := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x₂ _ => by ring
    _ = ∑ x₁, ∑ v, P x x₁ * P x₁ v * P v x' := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Equiv.symm_apply_apply, ← Matrix.mul_apply, gradeZeroProj_idem]
    _ = P x x' := proj_cube_apply (gradeZeroProj_idem d _) _ _
    _ = _ := by erw [projW_one_apply']

end SymPlGH.Paper.Section15Steps
