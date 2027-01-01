module

public import SymPlGH.Even.Support.Assoc
public import SymPlGH.Even.Support.Dominated

/-!
# The word of a concatenation

Theorem 42.2 (the native category is monoidal: the relation is transitive and compatible with tensor
product).

The word of `v ++ w` is the tensor product of the words of `v` and `w`, by a native unitary built from the
associators and the left unit (`wordAppendIso`, `wordAppendIso_mem`, `wordAppendIso_iso`, `wordAppendIso_coiso`). Hence a word of a
concatenation dominates and is dominated by the tensor product of the two words (`dominated_append`,
`append_dominated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix NativeObject MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

private theorem append_elim0_right {T : Type} {n : ℕ} (x : Fin n → T) (e : Fin 0 → T) :
    x ∘ Fin.cast (Nat.add_zero n) = Fin.append x e := by
  funext i
  have h : i = Fin.castAdd 0 (Fin.cast (Nat.add_zero n) i) := Fin.ext (by simp)
  conv_rhs => rw [h]
  rw [Fin.append_left]
  rfl

/-- **The right unitor** `W → W 1` of a native object: the reindexing of coordinates. -/
def runit (W : NativeObject R) : Matrix (W.tensor (unitObj R)).X W.X ℂ :=
  (1 : Matrix W.X W.X ℂ).submatrix (Equiv.prodUnique W.X Unit) id

/-- The right unitor is a native map. -/
theorem runit_mem (W : NativeObject R) : runit W ∈ W.Hom (W.tensor (unitObj R)) := by
  have hchart : W.chart.submatrix (fun y => y ∘ Fin.cast (Nat.add_zero W.n).symm)
      (Equiv.prodUnique W.X Unit) = (W.tensor (unitObj R)).chart := by
    ext y ⟨j, u⟩
    obtain ⟨⟨z, x⟩, rfl⟩ := (Fin.appendEquiv W.n 0).surjective y
    change W.chart (Fin.append z x ∘ Fin.cast (Nat.add_zero W.n).symm) j =
      (orderedProductChart W.chart (NativePacketCut.empty R P.field.complexEmbedding).chart) (Fin.append z x) (j, u)
    have hz : Fin.append z x ∘ Fin.cast (Nat.add_zero W.n).symm = z := by
      funext i
      have h : Fin.cast (Nat.add_zero W.n).symm i = Fin.castAdd 0 i := Fin.ext (by simp)
      simp only [Function.comp_apply, h, Fin.append_left]
    rw [hz]
    change W.chart z j = (W.chart ⊗ₖ (NativePacketCut.empty R P.field.complexEmbedding).chart)
      ((Fin.appendEquiv W.n 0).symm (Fin.appendEquiv W.n 0 (z, x))) (j, u)
    rw [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
    change W.chart z j = W.chart z j * emptyPacketChart x u
    simp [emptyPacketChart]
  have hT : W.chart * (1 : Matrix W.X W.X ℂ) * W.chartᴴ ∈ nativeSpan R W.word W.word W.cur W.cur := by
    rw [Matrix.mul_one]; exact W.proj
  exact mem_nativeSpan_of_recast rfl (Nat.add_zero W.n) rfl (append_elim0_right W.word Fin.elim0) rfl
    (append_elim0_right W.cur 0) (Equiv.refl _) (Equiv.prodUnique W.X Unit) (by ext x i; rfl) hchart hT

/-- The right unitor is an isometry. -/
theorem runit_iso (W : NativeObject R) : (runit W)ᴴ * runit W = 1 := by
  have e : ((1 : Matrix W.X W.X ℂ).submatrix (Equiv.prodUnique W.X Unit) id)ᴴ *
      (1 : Matrix W.X W.X ℂ).submatrix (Equiv.prodUnique W.X Unit) id = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    change (1 : Matrix W.X W.X ℂ).submatrix id (Equiv.prodUnique W.X Unit) *
      (1 : Matrix W.X W.X ℂ).submatrix (Equiv.prodUnique W.X Unit) id = 1
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  exact e

/-- The right unitor is a coisometry. -/
theorem runit_coiso (W : NativeObject R) : runit W * (runit W)ᴴ = 1 := by
  have e : (1 : Matrix W.X W.X ℂ).submatrix (Equiv.prodUnique W.X Unit) id *
      ((1 : Matrix W.X W.X ℂ).submatrix (Equiv.prodUnique W.X Unit) id)ᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    change (1 : Matrix W.X W.X ℂ).submatrix (Equiv.prodUnique W.X Unit) (Equiv.refl _) *
      (1 : Matrix W.X W.X ℂ).submatrix (Equiv.refl _) (Equiv.prodUnique W.X Unit) = 1
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]
  exact e

end NativeObject

variable {β : Type} (M : β → NativeObject R)

/-- **The comparison of the word of a concatenation with the tensor product of the two words.** -/
def wordAppendIso : ∀ (v w : List β),
    Matrix ((wordObj M v).tensor (wordObj M w)).X (wordObj M (v ++ w)).X ℂ
  | [], w => lunit (wordObj M w)
  | x :: v, w => (assocMat (M x) (wordObj M v) (wordObj M w))ᴴ *
      ((1 : Matrix (M x).X (M x).X ℂ) ⊗ₖ wordAppendIso v w)

/-- The concatenation isomorphism of words is a native map. -/
theorem wordAppendIso_mem (Mi : MirrorData R) : ∀ (v w : List β),
    wordAppendIso M v w ∈ (wordObj M (v ++ w)).Hom ((wordObj M v).tensor (wordObj M w))
  | [], w => lunit_mem (wordObj M w)
  | x :: v, w => comp_mem (tensor_mem (M x).one_mem (wordAppendIso_mem Mi v w))
      (adjoint_mem Mi (assocMat_mem (M x) (wordObj M v) (wordObj M w)))

/-- The concatenation isomorphism of words is an isometry. -/
theorem wordAppendIso_iso : ∀ (v w : List β), (wordAppendIso M v w)ᴴ * wordAppendIso M v w = 1
  | [], w => lunit_iso (wordObj M w)
  | x :: v, w => by
    simp only [wordAppendIso, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (assocMat (M x) (wordObj M v) (wordObj M w)), assocMat_coiso, Matrix.one_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      wordAppendIso_iso v w, Matrix.one_kronecker_one]

/-- The concatenation isomorphism of words is a coisometry. -/
theorem wordAppendIso_coiso : ∀ (v w : List β), wordAppendIso M v w * (wordAppendIso M v w)ᴴ = 1
  | [], w => lunit_coiso (wordObj M w)
  | x :: v, w => by
    simp only [wordAppendIso, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix (M x).X (M x).X ℂ) ⊗ₖ wordAppendIso M v w), Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, wordAppendIso_coiso v w,
      Matrix.one_kronecker_one, Matrix.one_mul, assocMat_iso]

/-- **The word of a concatenation is dominated by the tensor product of the two words.** -/
theorem dominated_append (Mi : MirrorData R) (v w : List β) :
    Dominated (wordObj M (v ++ w)) (fun _ : Unit => (wordObj M v).tensor (wordObj M w)) :=
  Dominated.of_isometry () (wordAppendIso M v w) (wordAppendIso_mem M Mi v w) (wordAppendIso_iso M v w)

/-- **The tensor product of two words is dominated by the word of the concatenation.** -/
theorem append_dominated (Mi : MirrorData R) (v w : List β) :
    Dominated ((wordObj M v).tensor (wordObj M w)) (fun _ : Unit => wordObj M (v ++ w)) := by
  refine Dominated.of_isometry () (wordAppendIso M v w)ᴴ (adjoint_mem Mi (wordAppendIso_mem M Mi v w)) ?_
  rw [Matrix.conjTranspose_conjTranspose]
  exact wordAppendIso_coiso M v w

end SymPlGH.Even.Support
