module

public import SymPlGH.Evaluation.Odd.Codes.FrobWordSwapUnit
public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrier
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameSlotRight
public import SymPlGH.Core.Matrix.MatrixUnitaries

/-!
# The right action of a vector beside the unit of a second word, regrouped through the crossing of the words

Theorem 13.16 and Lemma 13.19 (the right action through the cable of a carrier; the crossing of two words; `I ⊗ f` a
bimodule map exactly when `c_V (I ⊗ f) = (f ⊗ I) c_Y`).

For words `w`, `v` of a family with `v` its own identity (`wordProj v = 1`), a carrier `W` and a vector `n` of `w`:
the full right action of `n` beside the unit of `v` through the cable of `W` over `w ++ v` (`cableAct`) is the right
action of `n` through the cable over `w` of the tensor carrier `codeWordCarrier v ⊗ W`, between the identities of `w`,
regrouped (`cableAct_unitRight_regroup`). The proof crosses `v` over `w` (`wordSwap`): the crossing is multiplicative
and carries the vector to the unit of `v` before `n` (`mat_wordSwap_mulVec`, from `wordSwap_unit`), where the unit
on the first part passes the letters of the second (`cable_rightMulM_append_unitLeft`); the crossing is an isometry
onto the codes (`wordSwap_adj_mul`); its matrix is the cable of the word carrier of `v` over `w` (`mat_wordSwap`), and
the cable of a tensor carrier is the successive passage (`Carrier.cable_tensor`).

Hence a map of the tensor carriers natural for the letters of `w` commutes with these actions, beside the identity of
`w` (`cableAct_unitRight_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

section Regroup

variable {V U Y A B : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype V] [Fintype U] [Fintype Y] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] in
/-- A map read on new coordinates beside a second map. -/
theorem submatrix_kronecker_left {V' : Type} (M : Matrix V V' ℂ) (N : Matrix Y Y ℂ) (e : A → V) (f : B → V') :
    M.submatrix e f ⊗ₖ N = (M ⊗ₖ N).submatrix (Prod.map e id) (Prod.map f id) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  rfl

/-- **The regroup identity of two successive cables**: the conjugation by a crossing `D = c_A (P ⊗ 1)` of a right
action beside the identity is the conjugation of the action by the successive passage of `c_A` and `c_W`, between
`Pᴴ ⊗ 1` and `P ⊗ 1`, regrouped. -/
theorem regroup_successive (CA : Matrix (V × U) (U × V) ℂ) (CW : Matrix (Y × U) (U × Y) ℂ) (R P : Matrix U U ℂ)
    (eA : A ≃ V × U) (eB : B ≃ U × V) :
    ((CA * (P ⊗ₖ (1 : Matrix V V ℂ))).submatrix eA eB)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) *
        ((1 : Matrix V V ℂ) ⊗ₖ (CWᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * CW)).submatrix
          ((eA.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc V U Y))
          ((eA.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc V U Y)) *
        ((CA * (P ⊗ₖ (1 : Matrix V V ℂ))).submatrix eA eB ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((Pᴴ ⊗ₖ (1 : Matrix (V × Y) (V × Y) ℂ)) *
        ((((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id *
            (CA ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc V U Y).symm (Equiv.prodAssoc U V Y).symm)ᴴ *
          ((1 : Matrix (V × Y) (V × Y) ℂ) ⊗ₖ R) *
          (((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id *
            (CA ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc V U Y).symm (Equiv.prodAssoc U V Y).symm)) *
        (P ⊗ₖ (1 : Matrix (V × Y) (V × Y) ℂ))).submatrix
          ((eB.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc U V Y))
          ((eB.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc U V Y)) := by
  have hR : (1 : Matrix (V × Y) (V × Y) ℂ) ⊗ₖ R =
      ((1 : Matrix V V ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ R)).submatrix (Equiv.prodAssoc V Y U)
        (Equiv.prodAssoc V Y U) := by
    rw [← Matrix.one_kronecker_one, kronecker_assoc_submatrix]
  have hmid : (((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id)ᴴ *
      ((1 : Matrix (V × Y) (V × Y) ℂ) ⊗ₖ R) * ((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id =
      (1 : Matrix V V ℂ) ⊗ₖ (CWᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * CW) := by
    rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, hR, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_id_id, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
  have hM : (1 : Matrix V V ℂ) ⊗ₖ (CWᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * CW) =
      (((1 : Matrix V V ℂ) ⊗ₖ (CWᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * CW)).submatrix (Equiv.prodAssoc V U Y)
        (Equiv.prodAssoc V U Y)).submatrix (Equiv.prodAssoc V U Y).symm (Equiv.prodAssoc V U Y).symm := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hK : (((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id *
        (CA ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc V U Y).symm (Equiv.prodAssoc U V Y).symm)ᴴ *
        ((1 : Matrix (V × Y) (V × Y) ℂ) ⊗ₖ R) *
        (((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id *
          (CA ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc V U Y).symm (Equiv.prodAssoc U V Y).symm) =
      ((CAᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix V V ℂ) ⊗ₖ (CWᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * CW)).submatrix (Equiv.prodAssoc V U Y)
          (Equiv.prodAssoc V U Y) *
        (CA ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (Equiv.prodAssoc U V Y).symm (Equiv.prodAssoc U V Y).symm := by
    rw [Matrix.conjTranspose_mul]
    calc _ = ((CA ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc V U Y).symm (Equiv.prodAssoc U V Y).symm)ᴴ *
          ((((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id)ᴴ *
            ((1 : Matrix (V × Y) (V × Y) ℂ) ⊗ₖ R) *
            ((1 : Matrix V V ℂ) ⊗ₖ CW).submatrix (Equiv.prodAssoc V Y U) id) *
          (CA ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc V U Y).symm (Equiv.prodAssoc U V Y).symm := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hmid]
          conv_lhs => rw [hM]
          rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, submatrix_mul_equiv,
            submatrix_mul_equiv]
  have hP : ∀ Q : Matrix U U ℂ, Q ⊗ₖ (1 : Matrix (V × Y) (V × Y) ℂ) =
      ((Q ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc U V Y).symm
        (Equiv.prodAssoc U V Y).symm := by
    intro Q
    rw [kronecker_assoc_submatrix, submatrix_submatrix, Matrix.one_kronecker_one, Equiv.self_comp_symm,
      submatrix_id_id]
  rw [hK, hP, hP, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_submatrix]
  have hS : ((1 : Matrix V V ℂ) ⊗ₖ (CWᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * CW)).submatrix
      ((eA.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc V U Y))
      ((eA.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc V U Y)) =
      (((1 : Matrix V V ℂ) ⊗ₖ (CWᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * CW)).submatrix (Equiv.prodAssoc V U Y)
        (Equiv.prodAssoc V U Y)).submatrix (eA.prodCongr (Equiv.refl Y)) (eA.prodCongr (Equiv.refl Y)) := by
    rw [submatrix_submatrix]
    rfl
  rw [hS, conjTranspose_submatrix, submatrix_kronecker_left, submatrix_kronecker_left]
  rw [show (Prod.map eB id : B × Y → (U × V) × Y) = ⇑(eB.prodCongr (Equiv.refl Y)) from rfl,
    show (Prod.map eA id : A × Y → (V × U) × Y) = ⇑(eA.prodCongr (Equiv.refl Y)) from rfl,
    submatrix_mul_equiv, submatrix_mul_equiv]
  have hγ : (⇑(Equiv.prodAssoc U V Y).symm ∘ ⇑((eB.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc U V Y))) =
      ⇑(eB.prodCongr (Equiv.refl Y)) := by
    funext x
    simp [Prod.map]
  rw [hγ]
  congr 1
  rw [Matrix.conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_one (1 : Matrix Y Y ℂ),
    mul_kronecker_mul, mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end Regroup

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The right multiplication of a word by its unit is the identity diagram.** -/
theorem wordUnitRight_eq_id (u : List σ) : F.wordUnitRight u = 𝟙 (⟨u⟩ : F.Diag) := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  have hU : ∀ a b, C.read [] u (F.wordUnit u) a b = 1 := by
    intro a b; rw [Coords.read_wordUnit]; rfl
  rw [C.read_comp, C.read_comp, C.read_idLeft, Coords.read_wordMul, Coords.read_nilInv, C.read_id]
  ext a b
  rw [Matrix.one_apply, Matrix.mul_apply, Finset.sum_eq_single ((wordNil C.X u).symm b) (fun t _ ht => by
    rw [OrderedCoordinateMatrix.ofEquiv_apply, ite_eq_right ht, mul_zero]) (by simp),
    OrderedCoordinateMatrix.ofEquiv_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply,
    ← (wordAppend C.X u u).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun b' _ => by simp [hb]) (by simp),
    Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), ite_eq_left ⟨rfl, rfl⟩, one_mul]
  simp only [wordKron, submatrix_apply, kroneckerMap_apply, Equiv.apply_symm_apply, hU, mul_one]
  rw [wordAppend_nil, Equiv.apply_symm_apply, Matrix.one_apply]

/-- The matrix of the right word unit of `u` is the word projection of `u`. -/
theorem mat_wordUnitRight (u : List σ) : mat (F.wordUnitRight u) = F.wordProj u :=
  congrArg mat (F.wordUnitRight_eq_id u)

/-- The Kronecker product of two maps of words on a vector of the two parts. -/
theorem wordKron_mulVec_prod {u u' v v' : List σ} (A : Matrix (F.word u') (F.word u) ℂ)
    (B : Matrix (F.word v') (F.word v) ℂ) (n : F.word u → ℂ) (m : F.word v → ℂ) :
    wordKron A B *ᵥ (fun q => n (wordAppend _ u v q).1 * m (wordAppend _ u v q).2) =
      fun p => (A *ᵥ n) (wordAppend _ u' v' p).1 * (B *ᵥ m) (wordAppend _ u' v' p).2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, wordKron, submatrix_apply, kroneckerMap_apply]
  rw [← (wordAppend (fun s => (F.code s).H) u v).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [Equiv.apply_symm_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

/-- **The crossing of two words carries a vector beside the unit of the second word to the unit of the second word
before the vector**, cut by the identity of the first word. -/
theorem mat_wordSwap_mulVec (w v : List σ) (n : F.word w → ℂ) :
    mat (F.wordSwap w v) *ᵥ (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ()) =
      fun p => mat (F.wordUnit v) (wordAppend _ v w p).1 () * (F.wordProj w *ᵥ n) (wordAppend _ v w p).2 := by
  have hη : F.wordProj v *ᵥ (fun c => mat (F.wordUnit v) c ()) = fun c => mat (F.wordUnit v) c () := by
    funext c
    have e := congrFun (congrFun (F.wordProj_mul (mat_isDiagram (F.wordUnit v))) c) ()
    exact e
  have hη1 : mat (F.wordUnit v) *ᵥ (fun _ => (1 : ℂ)) = fun c => mat (F.wordUnit v) c () := by
    funext c
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact Fintype.sum_unique (fun x : Unit => mat (F.wordUnit v) c x)
  have hS : mat (F.wordSwap w v) * wordKron (F.wordProj w) (F.wordProj v) = mat (F.wordSwap w v) := by
    rw [← F.wordProj_append]
    exact F.mul_wordProj (mat_isDiagram _)
  have e := congrArg mat (F.wordSwap_unit w v)
  rw [mat_nilInv_comp, mat_comp] at e
  change (mat (F.wordSwap w v) * wordKron (F.wordProj w) (mat (F.wordUnit v))).submatrix id
    (wordNil (fun s => (F.code s).H) w).symm = wordKron (mat (F.wordUnit v)) (F.wordProj w) at e
  have e' : mat (F.wordSwap w v) * wordKron (F.wordProj w) (mat (F.wordUnit v)) =
      (wordKron (mat (F.wordUnit v)) (F.wordProj w)).submatrix id (wordNil (fun s => (F.code s).H) w) := by
    rw [← e, submatrix_submatrix]
    simp
  have k1 := wordKron_mulVec_prod F (F.wordProj w) (F.wordProj v) n (fun c => mat (F.wordUnit v) c ())
  have k2 := wordKron_mulVec_prod F (F.wordProj w) (mat (F.wordUnit v)) n (fun _ => (1 : ℂ))
  have k3 := wordKron_mulVec_prod F (mat (F.wordUnit v)) (F.wordProj w) (fun _ => (1 : ℂ)) n
  rw [hη] at k1
  rw [hη1] at k2 k3
  calc mat (F.wordSwap w v) *ᵥ (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ())
      = mat (F.wordSwap w v) *ᵥ (wordKron (F.wordProj w) (F.wordProj v) *ᵥ
          (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ())) := by
        rw [Matrix.mulVec_mulVec, hS]
    _ = mat (F.wordSwap w v) *ᵥ (wordKron (F.wordProj w) (mat (F.wordUnit v)) *ᵥ
          (fun q => n (wordAppend _ w [] q).1 * 1)) := by
        rw [k1, k2]
    _ = (wordKron (mat (F.wordUnit v)) (F.wordProj w)).submatrix id (wordNil (fun s => (F.code s).H) w) *ᵥ
          (fun q => n (wordAppend _ w [] q).1 * 1) := by
        rw [Matrix.mulVec_mulVec, e']
    _ = wordKron (mat (F.wordUnit v)) (F.wordProj w) *ᵥ (fun q => 1 * n (wordAppend _ [] w q).2) := by
        funext p
        simp only [Matrix.mulVec, dotProduct, submatrix_apply, id]
        refine Fintype.sum_equiv (wordNil (fun s => (F.code s).H) w) _ _ fun q => ?_
        rw [wordAppend_nil, one_mul, mul_one]
        rfl
    _ = _ := k3

/-- **The crossing of two words is an isometry onto the codes.** -/
theorem wordSwap_adj_mul (w v : List σ) :
    (mat (F.wordSwap w v))ᴴ * mat (F.wordSwap w v) = F.wordProj (w ++ v) := by
  obtain ⟨C⟩ := F.nonempty_coords
  have e : F.wordSwap w v ≫ (Diag.monoidalDagger F).adjoint (F.wordSwap w v) = 𝟙 _ := by
    apply C.read_injective
    rw [C.read_comp, C.read_adjoint, read_wordSwap, C.read_id]
    exact SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj_mul _
  exact congrArg mat e

variable {F} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The full right action of a vector of a word through the cable of a carrier over the word. -/
def cableAct (W : F.Carrier Y) (u : List σ) (x : F.word u → ℂ) : Matrix (F.word u × Y) (F.word u × Y) ℂ :=
  (W.cable u)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul u))) x) * W.cable u

/-- **The full right action through a cable lands on the codes.** -/
theorem wordProj_kron_cableAct (W : F.Carrier Y) (u : List σ) (x : F.word u → ℂ) :
    (F.wordProj u ⊗ₖ (1 : Matrix Y Y ℂ)) * cableAct W u x = cableAct W u x := by
  have hn : W.cable u * (F.wordProj u ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.wordProj u) * W.cable u := W.cable_natural (mat_isDiagram (𝟙 (⟨u⟩ : F.Diag)))
  have hb : (F.wordProj u ⊗ₖ (1 : Matrix Y Y ℂ)) * (W.cable u)ᴴ =
      (W.cable u)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ F.wordProj u) := by
    have e := congrArg Matrix.conjTranspose hn
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      F.wordProj_conjTranspose] using e
  have hP : F.wordProj u * rightMulM (wordPairMul (mat (F.wordMul u))) x =
      rightMulM (wordPairMul (mat (F.wordMul u))) x := by
    rw [rightMulM_eq_mul, ← Matrix.mul_assoc]
    first | refine congrArg (fun t => t * _) ?_ | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    have h := F.wordProj_mul (mat_isDiagram (F.wordMul u))
    ext k ab
    simp only [wordPairMul, Matrix.mul_apply, submatrix_apply, id]
    exact congrFun (congrFun h k) _
  unfold cableAct
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc (W.cable u)ᴴ, ← mul_kronecker_mul,
    Matrix.one_mul, hP]

/-- **The crossing carries the right action of a vector beside the unit of the second word** to the right action of
the vector through the cable over the first word, beside the identity of the second word. -/
theorem wordSwap_cableAct (W : F.Carrier Y) (w v : List σ) (hv : F.wordProj v = 1) (n : F.word w → ℂ) :
    (mat (F.wordSwap w v) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        cableAct W (w ++ v) (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ()) =
      ((1 : Matrix (F.word v) (F.word v) ℂ) ⊗ₖ cableAct W w n).submatrix
          (((wordAppend _ v w).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y))
          (((wordAppend _ v w).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y)) *
        (mat (F.wordSwap w v) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  obtain ⟨C⟩ := F.nonempty_coords
  have hm := wordMul_of_read C (F.wordSwap w v) (wordSwapRead C w v) (read_wordSwap C w v)
  have h := cable_rightMulM_of_mul (F.wordSwap w v) hm W
    (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ())
  rw [mat_wordSwap_mulVec, cable_rightMulM_append_unitLeft, mat_wordUnitRight, hv,
    rightMulM_wordProj_mulVec] at h
  exact h.symm

/-- **The right action of a vector beside the unit of the second word, through the crossing**: the adjoint crossing
after the right action through the cable over the first word beside the second word, after the crossing. -/
theorem cableAct_unitRight_swap (W : F.Carrier Y) (w v : List σ) (hv : F.wordProj v = 1) (n : F.word w → ℂ) :
    cableAct W (w ++ v) (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ()) =
      ((mat (F.wordSwap w v))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (F.word v) (F.word v) ℂ) ⊗ₖ cableAct W w n).submatrix
          (((wordAppend _ v w).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y))
          (((wordAppend _ v w).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y)) *
        (mat (F.wordSwap w v) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [Matrix.mul_assoc, ← wordSwap_cableAct W w v hv n, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul, wordSwap_adj_mul, wordProj_kron_cableAct]

variable (F) in
/-- **The matrix of the crossing of two words** is the cable of the word carrier of the second over the first, on the
codes, as matrices. -/
theorem mat_wordSwap_eq (w v : List σ) :
    mat (F.wordSwap w v) = ((F.codeWordCarrier v).cable w * (F.wordProj w ⊗ₖ F.wordProj v)).submatrix
      (wordAppend _ v w) (wordAppend _ w v) := by
  ext p q
  obtain ⟨⟨pv, pw⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) v w).symm.surjective p
  obtain ⟨⟨qw, qv⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) w v).symm.surjective q
  rw [mat_wordSwap, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The cable of a tensor of carriers**, as the product of the placements of the two cables. -/
theorem cable_tensor_placements {X : Type} [Fintype X] [DecidableEq X] (V : F.Carrier X) (W : F.Carrier Y)
    (w : List σ) :
    (V.tensor W).cable w = ((1 : Matrix X X ℂ) ⊗ₖ W.cable w).submatrix (Equiv.prodAssoc X Y (F.word w)) id *
      (V.cable w ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X (F.word w) Y).symm
        (Equiv.prodAssoc (F.word w) X Y).symm := by
  rw [Carrier.cable_tensor, successiveCarrierPassage, successiveCablePassage_adjoint_eq_placements,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- **The regroup identity** (Theorem 13.16 and Lemma 13.19): the full right action of a vector beside the unit of a
second word, its
own identity, through the cable of a carrier over the appended word, is the right action of the vector through the
cable over the first word of the tensor of the word carrier of the second word and the carrier, between the
identities of the first word, regrouped. -/
theorem cableAct_unitRight_regroup (W : F.Carrier Y) (w v : List σ) (hv : F.wordProj v = 1) (n : F.word w → ℂ) :
    cableAct W (w ++ v) (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ()) =
      ((F.wordProj w ⊗ₖ (1 : Matrix (F.word v × Y) (F.word v × Y) ℂ)) *
          cableAct ((F.codeWordCarrier v).tensor W) w n *
          (F.wordProj w ⊗ₖ (1 : Matrix (F.word v × Y) (F.word v × Y) ℂ))).submatrix
        (((wordAppend _ w v).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y))
        (((wordAppend _ w v).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y)) := by
  rw [cableAct_unitRight_swap W w v hv n, mat_wordSwap_eq, hv]
  unfold cableAct
  rw [regroup_successive, cable_tensor_placements, F.wordProj_conjTranspose]

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **A map of carriers natural for the letters of a word is natural for the cable over the word.** -/
theorem Carrier.cable_comm_of_mem {V : F.Carrier Y} {V' : F.Carrier Z} {M : Matrix Z Y ℂ} :
    ∀ w : List σ, (∀ s ∈ w, ∀ a b, passageBlock (V'.pass s) a b * M = M * passageBlock (V.pass s) a b) →
      V'.cable w * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) =
        (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) * V.cable w
  | [], _ => by
    rw [Carrier.cable_nil, Carrier.cable_nil]
    refine (matrixCarrierNaturality_iff_block (U := Unit) _ _ M).mpr fun a c => ?_
    rw [passageBlock_unitCarrierPassage, passageBlock_unitCarrierPassage]
    split_ifs <;> simp
  | s :: w, h => by
    rw [Carrier.cable_cons, Carrier.cable_cons]
    exact successiveCablePassage_carrierNaturality _ _ _ _ M
      ((matrixCarrierNaturality_iff_block _ _ M).mpr (h s List.mem_cons_self))
      (Carrier.cable_comm_of_mem w fun t ht => h t (List.mem_cons_of_mem s ht))

/-- **A map natural for the cable commutes with the full right actions through the cable.** -/
theorem cableAct_comm_of_cable {V : F.Carrier Y} {V' : F.Carrier Z} {M : Matrix Z Y ℂ} (w : List σ)
    (hc : V'.cable w * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) * V.cable w) (x : F.word w → ℂ) :
    cableAct V' w x * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) =
      ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * cableAct V w x := by
  have hadj : (V'.cable w)ᴴ * (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) =
      ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * (V.cable w)ᴴ := by
    calc (V'.cable w)ᴴ * (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ))
        = (V'.cable w)ᴴ * ((M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) * V.cable w) * (V.cable w)ᴴ := by
          simp only [Matrix.mul_assoc, (V.cable_unitary w).2, Matrix.mul_one]
      _ = ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) * (V.cable w)ᴴ := by
          rw [← hc, ← Matrix.mul_assoc, (V'.cable_unitary w).1, Matrix.one_mul]
  have hk : ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul w))) x) *
      (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) = (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul w))) x) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold cableAct
  rw [Matrix.mul_assoc _ (V'.cable w), hc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (M ⊗ₖ _), hk,
    ← Matrix.mul_assoc, hadj]
  simp only [Matrix.mul_assoc]

/-- **A map of the tensor carriers natural for the letters of the first word commutes with the full right actions of
a vector beside the unit of the second word**, beside the identity of the first word. -/
theorem cableAct_unitRight_comm (WY : F.Carrier Y) (WZ : F.Carrier Z) (w v : List σ) (hv : F.wordProj v = 1)
    (n : F.word w → ℂ) (f : Matrix (F.word v × Z) (F.word v × Y) ℂ)
    (hf : ∀ s ∈ w, ∀ a b, passageBlock (((F.codeWordCarrier v).tensor WZ).pass s) a b * f =
      f * passageBlock (((F.codeWordCarrier v).tensor WY).pass s) a b) :
    cableAct WZ (w ++ v) (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ()) *
        ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ f).submatrix
          (((wordAppend _ w v).prodCongr (Equiv.refl Z)).trans (Equiv.prodAssoc _ _ Z))
          (((wordAppend _ w v).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y)) =
      ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ f).submatrix
          (((wordAppend _ w v).prodCongr (Equiv.refl Z)).trans (Equiv.prodAssoc _ _ Z))
          (((wordAppend _ w v).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y)) *
        cableAct WY (w ++ v) (fun q => n (wordAppend _ w v q).1 * mat (F.wordUnit v) (wordAppend _ w v q).2 ()) := by
  rw [cableAct_unitRight_regroup WZ w v hv n, cableAct_unitRight_regroup WY w v hv n, submatrix_mul_equiv,
    submatrix_mul_equiv]
  congr 1
  have hK := cableAct_comm_of_cable w (Carrier.cable_comm_of_mem w hf) n
  have hP : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (g : Matrix A B ℂ),
      (F.wordProj w ⊗ₖ (1 : Matrix A A ℂ)) * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ g) =
        ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ g) * (F.wordProj w ⊗ₖ (1 : Matrix B B ℂ)) := by
    intro A B _ _ _ _ g
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, Matrix.mul_assoc _ (cableAct _ w n), hK, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hP]
  simp only [Matrix.mul_assoc]

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
