module

public import SymPlGH.Core.CopyUnitPlacement
public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.InterleavedCopyOrderedPassage
public import SymPlGH.Core.RegularProductMatchingSupport

/-!
# Horizontal placement of COPY pads

Concatenating the embeddings of the live ports concatenates the
two pads. An operator on the first block therefore acts on its
pad while keeping the second block unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

/-- Concatenate the live-port embeddings of two blocks. -/
def appendPadEmbedding {a b m n : ℕ} (f : Fin a ↪ Fin m) (g : Fin b ↪ Fin n) :
    Fin (a + b) ↪ Fin (m + n) :=
  (finSumFinEquiv.symm.toEmbedding.trans (f.sumMap g)).trans finSumFinEquiv.toEmbedding

/-- The appended pad embedding sends a left port to its image in the left block. -/
theorem appendPadEmbedding_left {a b m n : ℕ} (f : Fin a ↪ Fin m) (g : Fin b ↪ Fin n) (i : Fin a) :
    appendPadEmbedding f g (i.castAdd b) = (f i).castAdd n := by
  change finSumFinEquiv ((f.sumMap g) (finSumFinEquiv.symm (i.castAdd b))) = _
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  rfl

/-- The appended pad embedding sends a right port to its image in the right block. -/
theorem appendPadEmbedding_right {a b m n : ℕ} (f : Fin a ↪ Fin m) (g : Fin b ↪ Fin n) (i : Fin b) :
    appendPadEmbedding f g (Fin.natAdd a i) = Fin.natAdd m (g i) := by
  change finSumFinEquiv ((f.sumMap g) (finSumFinEquiv.symm (Fin.natAdd a i))) = _
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  rfl

variable {C : Type*}

/-- The pad of a concatenation is the horizontal product
of its two pads. -/
theorem copyUnitPad_append {a b m n : ℕ} (f : Fin a ↪ Fin m) (g : Fin b ↪ Fin n) :
    copyUnitPad (C := C) (appendPadEmbedding f g) =
      horizontalCableMatrix (copyUnitPad f) (copyUnitPad g) := by
  ext row column
  obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv m n).surjective row
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv a b).surjective column
  change copyUnitPad (appendPadEmbedding f g) (Fin.append u v) (Fin.append x y) =
    horizontalCableMatrix (copyUnitPad f) (copyUnitPad g) (Fin.append u v) (Fin.append x y)
  rw [horizontalCableMatrix_append_apply, copyUnitPad_apply, copyUnitPad_apply, copyUnitPad_apply]
  have patches : Fin.append u v ∘ appendPadEmbedding f g = Fin.append (u ∘ f) (v ∘ g) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Function.comp_apply, appendPadEmbedding_left, Fin.append_left, Fin.append_left]
      rfl
    · rw [Function.comp_apply, appendPadEmbedding_right, Fin.append_right, Fin.append_right]
      rfl
  have read : Fin.append u v ∘ appendPadEmbedding f g = Fin.append x y ↔
      u ∘ f = x ∧ v ∘ g = y := by
    rw [patches]
    change (Fin.appendEquiv a b) (u ∘ f, v ∘ g) = (Fin.appendEquiv a b) (x, y) ↔ _
    simp
  simp only [read]
  by_cases same₀ : u ∘ f = x <;> by_cases same₁ : v ∘ g = y <;> simp [same₀, same₁]

variable [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- Horizontal placement respects composition of the two boxes. -/
theorem horizontalCableMatrix_compose {a b c d e f : ℕ}
    (M : Matrix (Fin c → C) (Fin b → C) ℂ) (N : Matrix (Fin f → C) (Fin e → C) ℂ)
    (U : Matrix (Fin b → C) (Fin a → C) ℂ) (V : Matrix (Fin e → C) (Fin d → C) ℂ) :
    horizontalCableMatrix M N * horizontalCableMatrix U V = horizontalCableMatrix (M * U) (N * V) := by
  unfold horizontalCableMatrix
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

private theorem horizontalCableMatrix_unit_right {m n : ℕ}
    (M : Matrix (Fin m → C) (Fin m → C) ℂ) :
    horizontalCableMatrix M (1 : Matrix (Fin n → C) (Fin n → C) ℂ) =
      localizeMatrix (Fin.castAddEmb n) M := by
  ext y x
  obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv m n).surjective y
  obtain ⟨⟨c, d⟩, rfl⟩ := (Fin.appendEquiv m n).surjective x
  have read := congrFun (congrFun (localizeMatrix_castAdd_submatrix_append (a := m) (b := n) M) (a, b)) (c, d)
  change horizontalCableMatrix M (1 : Matrix (Fin n → C) (Fin n → C) ℂ) (Fin.append a b) (Fin.append c d) = _
  rw [horizontalCableMatrix_append_apply]
  exact read.symm

/-- A first-block operation on a pad leaves its final block intact.
The outer width can be presented by any equal natural number. -/
theorem localizeMatrix_copyUnitPad_append {a b m n w : ℕ} (width : m + n = w)
    (M : Matrix (Fin m → C) (Fin m → C) ℂ)
    {f f' : Fin a ↪ Fin m} (g : Fin b ↪ Fin n)
    (act : M * copyUnitPad f = copyUnitPad f') :
    localizeMatrix ((Fin.castAddEmb n).trans (finCongr width).toEmbedding) M *
        copyUnitPad ((appendPadEmbedding f g).trans (finCongr width).toEmbedding) =
      copyUnitPad ((appendPadEmbedding f' g).trans (finCongr width).toEmbedding) := by
  subst w
  change localizeMatrix (Fin.castAddEmb n) M * copyUnitPad (appendPadEmbedding f g) =
    copyUnitPad (appendPadEmbedding f' g)
  let I : Matrix (Fin n → C) (Fin n → C) ℂ := 1
  calc
    _ = horizontalCableMatrix M I * horizontalCableMatrix (copyUnitPad f) (copyUnitPad g) := by
      exact congrArg₂
        (fun (A : Matrix (Fin (m + n) → C) (Fin (m + n) → C) ℂ)
          (B : Matrix (Fin (m + n) → C) (Fin (a + b) → C) ℂ) => A * B)
        (horizontalCableMatrix_unit_right M).symm (copyUnitPad_append f g)
    _ = horizontalCableMatrix (M * copyUnitPad f) (I * copyUnitPad g) :=
      horizontalCableMatrix_compose M I (copyUnitPad f) (copyUnitPad g)
    _ = horizontalCableMatrix (copyUnitPad f') (copyUnitPad g) :=
      congrArg₂
        (fun (A : Matrix (Fin m → C) (Fin a → C) ℂ)
          (B : Matrix (Fin n → C) (Fin b → C) ℂ) => horizontalCableMatrix A B)
        act (Matrix.one_mul (copyUnitPad g))
    _ = _ := (copyUnitPad_append f' g).symm

/-- Extending a permutation of the first block acts on the live
ports in that block and fixes the final block. -/
theorem appendPadEmbedding_prefixPermutation {a b m n w : ℕ} (width : m + n = w)
    (f : Fin a ↪ Fin m) (g : Fin b ↪ Fin n) (σ : Perm (Fin m)) :
    ((appendPadEmbedding f g).trans (finCongr width).toEmbedding).trans
        (Perm.viaEmbeddingHom ((Fin.castAddEmb n).trans (finCongr width).toEmbedding) σ).toEmbedding =
      (appendPadEmbedding (f.trans σ.toEmbedding) g).trans (finCongr width).toEmbedding := by
  subst w
  apply Function.Embedding.ext
  intro j
  change (σ.viaEmbedding (Fin.castAddEmb n)) (appendPadEmbedding f g j) =
    appendPadEmbedding (f.trans σ.toEmbedding) g j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [appendPadEmbedding_left, appendPadEmbedding_left]
    exact Perm.viaEmbedding_apply σ (Fin.castAddEmb n) (f i)
  · rw [appendPadEmbedding_right, appendPadEmbedding_right]
    apply Perm.viaEmbedding_apply_of_notMem
    rintro ⟨a, h⟩
    have eq : a.val = m + (g i).val := congrArg Fin.val h
    have := a.isLt
    omega

end SymPlGH.CopyPartition
