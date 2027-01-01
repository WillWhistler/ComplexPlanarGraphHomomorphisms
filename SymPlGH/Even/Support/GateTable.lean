module

public import SymPlGH.Even.Direct.LetterCodeCable
public import SymPlGH.Even.Support.CodeCube
public import SymPlGH.Even.Direct.LetterCubes

/-!
# The gate square of a letter in the coordinates of the table

See Section 14. The letter of the table reads
the passage of a strand and the passage of a code through its packet in orthonormal coordinates of the range of the
packet (an isometry `V` from the coordinates of the cut), numbered; the gate square of the packet passes to the
blocks of the table when the passages of the code through the strand are read with the numbering of the colours of
the code.

* `natBlock_transport_mul_code`: the product of a numbered block of a strand passage and of a code passage.
* `gateCube_of_matrixCube`: the letter has the gate square of its packet.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Even.Support

open SymPlGH.Record.Direct SymPlGH.CopyPartition
open scoped BigOperators Matrix Kronecker

variable {q nP d : ℕ} {X S Z : Type} [Fintype X] [DecidableEq X] [Fintype S] [Fintype Z] [DecidableEq Z]

/-- The product of a numbered block of a transported strand passage and of a numbered block of a transported code
passage. -/
theorem natBlock_transport_mul_code (B : Matrix S X ℂ) (iso : Bᴴ * B = 1) (eX : S ≃ Fin d) (eZ : Z ≃ Fin nP)
    (P₁ : Matrix (X × Fin q) (Fin q × X) ℂ) (P₂ : Matrix (X × Z) (Z × X) ℂ) (k f : Fin q) (l c : Fin nP)
    {dimn : ℕ} (hd : dimn = d) (i j : ℕ) (hi : i < d) (hj : j < d) :
    ∑ m : Fin dimn, natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B P₁)) k.val f.val i m.val *
        natBlock (reindexPassage eX eZ (transportCodePassage B P₂)) l.val c.val m.val j =
      (B * (passageBlock P₁ k f * passageBlock P₂ (eZ.symm l) (eZ.symm c)) * Bᴴ) (eX.symm ⟨i, hi⟩)
        (eX.symm ⟨j, hj⟩) := by
  subst hd
  simp only [natBlock_lt _ k.isLt f.isLt hi (Fin.isLt _), natBlock_lt _ l.isLt c.isLt (Fin.isLt _) hj,
    passageBlock_reindexPassage, transportCodePassage_block, Equiv.refl_symm, Equiv.refl_apply,
    Matrix.submatrix_apply, Fin.eta]
  have prod : (B * passageBlock P₁ k f * Bᴴ) * (B * passageBlock P₂ (eZ.symm l) (eZ.symm c) * Bᴴ) =
      B * (passageBlock P₁ k f * passageBlock P₂ (eZ.symm l) (eZ.symm c)) * Bᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᴴ B, iso, Matrix.one_mul]
  rw [← prod, Matrix.mul_apply]
  exact Fintype.sum_equiv eX.symm _ _ fun m => by simp

/-- The product of a numbered block of a transported code passage and of a numbered block of a transported strand
passage. -/
theorem natBlock_transport_mul_code' (B : Matrix S X ℂ) (iso : Bᴴ * B = 1) (eX : S ≃ Fin d) (eZ : Z ≃ Fin nP)
    (P₁ : Matrix (X × Fin q) (Fin q × X) ℂ) (P₂ : Matrix (X × Z) (Z × X) ℂ) (v y : Fin nP) (k x : Fin q)
    {dimn : ℕ} (hd : dimn = d) (i j : ℕ) (hi : i < d) (hj : j < d) :
    ∑ m : Fin dimn, natBlock (reindexPassage eX eZ (transportCodePassage B P₂)) v.val y.val i m.val *
        natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B P₁)) k.val x.val m.val j =
      (B * (passageBlock P₂ (eZ.symm v) (eZ.symm y) * passageBlock P₁ k x) * Bᴴ) (eX.symm ⟨i, hi⟩)
        (eX.symm ⟨j, hj⟩) := by
  subst hd
  simp only [natBlock_lt _ v.isLt y.isLt hi (Fin.isLt _), natBlock_lt _ k.isLt x.isLt (Fin.isLt _) hj,
    passageBlock_reindexPassage, transportCodePassage_block, Equiv.refl_symm, Equiv.refl_apply,
    Matrix.submatrix_apply, Fin.eta]
  have prod : (B * passageBlock P₂ (eZ.symm v) (eZ.symm y) * Bᴴ) * (B * passageBlock P₁ k x * Bᴴ) =
      B * (passageBlock P₂ (eZ.symm v) (eZ.symm y) * passageBlock P₁ k x) * Bᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᴴ B, iso, Matrix.one_mul]
  rw [← prod, Matrix.mul_apply]
  exact Fintype.sum_equiv eX.symm _ _ fun m => by simp

/-- **A letter has the gate square of its packet** (for Lemma 14.13): if the strand blocks and the code blocks
of the letter are the transported and numbered blocks of the passages `L` of the strand and `H` of the code through
the packet, and the passages `σa`, `σb` read, at the numbered colours of the code, the passages `Sa`, `Sb` of the code
through the strand, the gate square `Sa → Sb` of the packet is the gate square of the letter. -/
theorem gateCube_of_matrixCube (B : Matrix S X ℂ) (iso : Bᴴ * B = 1) (eX : S ≃ Fin d) (eZ : Z ≃ Fin nP)
    (L : Matrix (X × Fin q) (Fin q × X) ℂ) (H : Matrix (X × Z) (Z × X) ℂ) (Sa Sb : Matrix (Fin q × Z) (Z × Fin q) ℂ)
    (cube : successiveCablePassage L H * (Sa ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ Sb) * successiveCablePassage H L)
    {dim : ℕ → ℕ} {hA hP : Blocks ℂ} (a : Letter) (hd : dim a.1 = d)
    (hpA : ∀ j i u v, hA a j i u v = natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B L)) j i u v)
    (hpP : ∀ j i u v, hP a j i u v = natBlock (reindexPassage eX eZ (transportCodePassage B H)) j i u v)
    (σa σb : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hσa : ∀ (f x : Fin q) (c y : Fin nP), σa f.val c.val y.val x.val = Sa (f, eZ.symm c) (eZ.symm y, x))
    (hσb : ∀ (f x : Fin q) (c y : Fin nP), σb f.val c.val y.val x.val = Sb (f, eZ.symm c) (eZ.symm y, x)) :
    LetterGate dim q nP hA hP a σa σb := by
  intro y x k l i j hi hj
  rw [hd] at hi hj
  simp only [hσa, hσb, hpA, hpP]
  have expandL : (∑ f : Fin q, ∑ c : Fin nP, Sa (f, eZ.symm c) (eZ.symm y, x) *
      ∑ m : Fin (dim a.1), natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B L)) k.val f.val i
        m.val * natBlock (reindexPassage eX eZ (transportCodePassage B H)) l.val c.val m.val j) =
      ∑ f : Fin q, ∑ c : Fin nP, Sa (f, eZ.symm c) (eZ.symm y, x) *
        (B * (passageBlock L k f * passageBlock H (eZ.symm l) (eZ.symm c)) * Bᴴ) (eX.symm ⟨i, hi⟩)
          (eX.symm ⟨j, hj⟩) :=
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => by
      rw [natBlock_transport_mul_code B iso eX eZ L H k f l c hd i j hi hj]
  have expandR : (∑ v : Fin nP, ∑ k' : Fin q, Sb (k, eZ.symm l) (eZ.symm v, k') *
      ∑ m : Fin (dim a.1), natBlock (reindexPassage eX eZ (transportCodePassage B H)) v.val y.val i m.val *
        natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B L)) k'.val x.val m.val j) =
      ∑ v : Fin nP, ∑ k' : Fin q, Sb (k, eZ.symm l) (eZ.symm v, k') *
        (B * (passageBlock H (eZ.symm v) (eZ.symm y) * passageBlock L k' x) * Bᴴ) (eX.symm ⟨i, hi⟩)
          (eX.symm ⟨j, hj⟩) :=
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => by
      rw [natBlock_transport_mul_code' B iso eX eZ L H v y k' x hd i j hi hj]
  rw [expandL, expandR]
  have e := congrArg (fun M : Matrix X X ℂ => (B * M * Bᴴ) (eX.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩))
    ((cube_iff_blocks L H Sa Sb).mp cube k (eZ.symm l) (eZ.symm y) x)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type] at e
  have lhs : ∀ f : Fin q, (∑ c : Fin nP, Sa (f, eZ.symm c) (eZ.symm y, x) *
      (B * (passageBlock L k f * passageBlock H (eZ.symm l) (eZ.symm c)) * Bᴴ) (eX.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩)) =
      ∑ c : Z, Sa (f, c) (eZ.symm y, x) *
        (B * (passageBlock L k f * passageBlock H (eZ.symm l) c) * Bᴴ) (eX.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩) :=
    fun f => Fintype.sum_equiv eZ.symm _ _ fun c => rfl
  have rhs : (∑ v : Fin nP, ∑ k' : Fin q, Sb (k, eZ.symm l) (eZ.symm v, k') *
      (B * (passageBlock H (eZ.symm v) (eZ.symm y) * passageBlock L k' x) * Bᴴ) (eX.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩)) =
      ∑ v : Z, ∑ k' : Fin q, Sb (k, eZ.symm l) (v, k') *
        (B * (passageBlock H v (eZ.symm y) * passageBlock L k' x) * Bᴴ) (eX.symm ⟨i, hi⟩) (eX.symm ⟨j, hj⟩) :=
    Fintype.sum_equiv eZ.symm _ _ fun v => rfl
  rw [Finset.sum_congr rfl fun f _ => lhs f, rhs]
  simpa only [Matrix.mul_assoc] using e

end SymPlGH.Even.Support
