module

public import SymPlGH.Decision.Compile.FMat
public import SymPlGH.Decision.Spaces.Concrete

/-!
# Flat reading of the generated maps on words

Section 43 (equalities of actual matrices are checked in these
conventions). The coordinates of a word are numbered in row-major order
(`flE`, with `finProdFinEquiv` at every product), so a matrix between two words
becomes a flat matrix (`matFM`). Composition becomes the product, the tensor
product the Kronecker product, the adjoint the conjugate transpose, and the
associators and unitors become identities (`toFM_associator_hom`, ...): in flat
coordinates the bracketing of a word is invisible. Reading is injective
(`toFM_injective`), and over the alphabet whose specified maps are all
matrices (`fullAlphabet`) every flat matrix is read from a map (`toFM_ofFM`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces OrderedCoordinateMatrix Finset
open scoped Matrix Kronecker

section Words

variable {L : Type} (dim : L → ℕ)

/-- The number of coordinates of a word. -/
def wsize : Word L → ℕ
  | .empty => 1
  | .letter a => dim a
  | .tensor X Y => wsize X * wsize Y

/-- Row-major numbering of the coordinates of a word. -/
def flE : (W : Word L) → Word.Index dim W ≃ Fin (wsize dim W)
  | .empty => show Unit ≃ Fin 1 from ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩
  | .letter _ => Equiv.refl _
  | .tensor X Y => ((flE X).prodCongr (flE Y)).trans finProdFinEquiv

variable {dim}

/-- The size of a tensor of words is the product of the sizes. -/
@[simp] theorem wsize_tensor (X Y : Word L) : wsize dim (.tensor X Y) = wsize dim X * wsize dim Y :=
  rfl

/-- The empty word has size one. -/
@[simp] theorem wsize_empty : wsize dim (.empty : Word L) = 1 := rfl

/-- A letter has its dimension as size. -/
@[simp] theorem wsize_letter (a : L) : wsize dim (.letter a) = dim a := rfl

/-- The flat numbering of the coordinates of a tensor word is lexicographic: `(x, y)` gets `flE Y y
    + |Y| · flE X x`. -/
theorem flE_tensor_val (X Y : Word L) (x : Word.Index dim X) (y : Word.Index dim Y) :
    ((flE dim (.tensor X Y)) (x, y) : ℕ) = (flE dim Y y : ℕ) + wsize dim Y * (flE dim X x : ℕ) := rfl

/-- The inverse flat enumeration of a tensor word splits an index into quotient and remainder by
    the size of the second factor. -/
theorem flE_symm_tensor (X Y : Word L) (i : ℕ) (h : i < wsize dim (.tensor X Y)) :
    (flE dim (.tensor X Y)).symm ⟨i, h⟩ =
      ((flE dim X).symm ⟨i / wsize dim Y, div_lt_of_lt_mul' h⟩,
        (flE dim Y).symm ⟨i % wsize dim Y, Nat.mod_lt _ (pos_of_lt_mul_right h)⟩) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [flE_tensor_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (Nat.mod_add_div i _).symm

/-- The flat matrix of a matrix between two words. -/
def matFM {X Y : Word L} (M : Word.Mat dim X Y) : FM := fun i j =>
  if h : i < wsize dim Y ∧ j < wsize dim X then
    M ((flE dim Y).symm ⟨i, h.1⟩) ((flE dim X).symm ⟨j, h.2⟩) else 0

variable {X Y Z X' Y' : Word L}

/-- The flat matrix of a matrix between words is boxed at the word sizes. -/
theorem boxed_matFM (M : Word.Mat dim X Y) : Boxed (wsize dim Y) (wsize dim X) (matFM M) :=
  fun i j h => by simp [matFM, h]

/-- Inside its box, the flat matrix of `M` at `(i, j)` is the entry of `M` at the coordinates
    numbered `i` and `j`. -/
theorem matFM_apply (M : Word.Mat dim X Y) (i j : ℕ) (hi : i < wsize dim Y) (hj : j < wsize dim X) :
    matFM M i j = M ((flE dim Y).symm ⟨i, hi⟩) ((flE dim X).symm ⟨j, hj⟩) := by
  simp [matFM, hi, hj]

/-- The flat matrix of `M` at the numbers of `y` and `x` is `M y x`. -/
theorem matFM_flE (M : Word.Mat dim X Y) (y : Word.Index dim Y) (x : Word.Index dim X) :
    matFM M (flE dim Y y) (flE dim X x) = M y x := by
  rw [matFM_apply M _ _ (flE dim Y y).isLt (flE dim X x).isLt]
  simp

/-- Flattening matrices between words is injective. -/
theorem matFM_injective : Function.Injective (matFM : Word.Mat dim X Y → FM) := by
  intro M N h
  ext y x
  rw [← matFM_flE M, ← matFM_flE N, h]

/-- A sum over the indices of a word is the sum over the flat range. -/
theorem sum_index (W : Word L) (f : Word.Index dim W → ℂ) :
    ∑ w, f w = ∑ k ∈ range (wsize dim W), if h : k < wsize dim W then
      f ((flE dim W).symm ⟨k, h⟩) else 0 := by
  rw [← Fintype.sum_equiv (flE dim W).symm (fun k => f ((flE dim W).symm k)) f (fun _ => rfl),
    ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_congr _ _ fun k => by simp [k.isLt]

/-- Flattening commutes with matrix multiplication. -/
theorem matFM_mul (M : Word.Mat dim Y Z) (N : Word.Mat dim X Y) :
    matFM (M * N : Word.Mat dim X Z) =
      fmul (wsize dim Z) (wsize dim Y) (wsize dim X) (matFM M) (matFM N) := by
  refine Boxed.ext (boxed_matFM _) (boxed_fmul _ _ _ _ _) fun i hi j hj => ?_
  rw [matFM_apply _ _ _ hi hj, fmul, ite_eq_left ⟨hi, hj⟩, Matrix.mul_apply, sum_index]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  rw [dite_eq_left hk', matFM_apply _ _ _ hi hk', matFM_apply _ _ _ hk' hj]

/-- Flattening sends Kronecker products to flat Kronecker products. -/
theorem matFM_kron (M : Word.Mat dim X Y) (N : Word.Mat dim X' Y') :
    matFM (X := .tensor X X') (Y := .tensor Y Y') (M ⊗ₖ N) =
      fkron (wsize dim Y) (wsize dim X) (wsize dim Y') (wsize dim X') (matFM M) (matFM N) := by
  refine Boxed.ext (boxed_matFM _) (boxed_fkron _ _ _ _ _ _) fun i hi j hj => ?_
  rw [matFM_apply _ _ _ hi hj]
  rw [fkron, ite_eq_left ⟨hi, hj⟩, flE_symm_tensor _ _ _ hi, flE_symm_tensor _ _ _ hj,
    Matrix.kroneckerMap_apply, matFM_apply _ _ _ (div_lt_of_lt_mul' hi) (div_lt_of_lt_mul' hj),
    matFM_apply _ _ _ (Nat.mod_lt _ (pos_of_lt_mul_right hi))
      (Nat.mod_lt _ (pos_of_lt_mul_right hj))]

/-- The flat matrix of the identity is the flat identity. -/
theorem matFM_one : matFM (1 : Word.Mat dim X X) = fid (wsize dim X) := by
  refine Boxed.ext (boxed_matFM _) (boxed_fid _) fun i hi j hj => ?_
  rw [matFM_apply _ _ _ hi hj, fid, Matrix.one_apply]
  by_cases e : i = j
  · subst e; simp [hi]
  · rw [ite_eq_right, ite_eq_right]
    · exact fun h => e h.1
    · intro h
      have := congrArg (fun w => ((flE dim X) w : ℕ)) h
      simp at this
      exact e this

/-- Flattening commutes with the conjugate transpose. -/
theorem matFM_conjTranspose (M : Word.Mat dim X Y) :
    matFM (Mᴴ : Word.Mat dim Y X) = fadj (wsize dim Y) (wsize dim X) (matFM M) := by
  refine Boxed.ext (boxed_matFM _) (boxed_fadj _ _ _) fun i hi j hj => ?_
  rw [matFM_apply _ _ _ hi hj, fadj, ite_eq_left ⟨hi, hj⟩, matFM_apply _ _ _ hj hi,
    Matrix.conjTranspose_apply]

/-- A coordinate bijection preserving the flat numbering reads as an identity. -/
theorem matFM_ofEquiv (e : Word.Index dim X ≃ Word.Index dim Y) {n : ℕ}
    (hX : wsize dim X = n) (hY : wsize dim Y = n)
    (he : ∀ x, ((flE dim Y) (e x) : ℕ) = (flE dim X x : ℕ)) :
    matFM (ofEquiv e : Word.Mat dim X Y) = fid n := by
  subst hY
  refine Boxed.ext ((boxed_matFM _).mono rfl hX) (boxed_fid _) fun i hi j hj => ?_
  rw [matFM_apply _ _ _ hi (hX ▸ hj), ofEquiv_apply, fid]
  have key : ((flE dim Y).symm ⟨i, hi⟩ = e ((flE dim X).symm ⟨j, hX ▸ hj⟩)) ↔ i = j := by
    rw [← (flE dim Y).apply_eq_iff_eq, Equiv.apply_symm_apply, Fin.ext_iff, he,
      Equiv.apply_symm_apply]
  by_cases h : i = j
  · rw [ite_eq_left (key.2 h), ite_eq_left ⟨h, hi⟩]
  · rw [ite_eq_right (fun h' => h (key.1 h')), ite_eq_right (fun h' => h h'.1)]

/-- The flat numbering is associative: the coordinates of `X(YZ)` and `(XY)Z` get the same numbers. -/
theorem flE_assoc (X Y Z : Word L) (x : Word.Index dim X) (y : Word.Index dim Y)
    (z : Word.Index dim Z) :
    ((flE dim (.tensor X (.tensor Y Z))) (x, (y, z)) : ℕ) =
      ((flE dim (.tensor (.tensor X Y) Z)) ((x, y), z) : ℕ) := by
  rw [flE_tensor_val, flE_tensor_val, flE_tensor_val, flE_tensor_val]
  simp only [wsize_tensor]; ring

/-- The coordinate of the empty word has number `0`. -/
theorem flE_empty (u : Word.Index dim (.empty : Word L)) : ((flE dim .empty) u : ℕ) = 0 :=
  Nat.lt_one_iff.1 (flE dim .empty u).isLt

/-- Tensoring with the empty word on the left keeps the flat numbering. -/
theorem flE_empty_left (X : Word L) (u : Word.Index dim (.empty : Word L)) (x : Word.Index dim X) :
    ((flE dim (.tensor .empty X)) (u, x) : ℕ) = (flE dim X x : ℕ) := by
  rw [flE_tensor_val, flE_empty]; simp

/-- Tensoring with the empty word on the right keeps the flat numbering. -/
theorem flE_empty_right (X : Word L) (u : Word.Index dim (.empty : Word L)) (x : Word.Index dim X) :
    ((flE dim (.tensor X .empty)) (x, u) : ℕ) = (flE dim X x : ℕ) := by
  rw [flE_tensor_val, flE_empty]; simp

/-- Flattening is additive. -/
theorem matFM_add (M N : Word.Mat dim X Y) : matFM (M + N) = matFM M + matFM N := by
  funext i j; simp only [matFM, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Flattening commutes with scalar multiplication. -/
theorem matFM_smul (a : ℂ) (M : Word.Mat dim X Y) : matFM (a • M) = a • matFM M := by
  funext i j; simp only [matFM, Pi.smul_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- The flat matrix of zero is zero. -/
theorem matFM_zero : matFM (0 : Word.Mat dim X Y) = 0 := by
  funext i j; simp [matFM]

end Words

/-! ### Maps of the category of generated maps -/

section Obj

variable {L : Type} {F : Alphabet L}

/-- The flat matrix of a generated map. -/
def toFM {X Y : Obj F} (f : X ⟶ Y) : FM := matFM (Obj.read f)

/-- The size of an object. -/
abbrev osize (X : Obj F) : ℕ := wsize F.dim X.word

variable {X Y Z X' Y' : Obj F}

/-- The flat matrix of a map is boxed at the object sizes. -/
theorem boxed_toFM (f : X ⟶ Y) : Boxed (osize Y) (osize X) (toFM f) := boxed_matFM _

/-- Flattening maps is injective. -/
theorem toFM_injective : Function.Injective (toFM : (X ⟶ Y) → FM) := fun _ _ h =>
  Obj.read_injective (matFM_injective h)

/-- The size of a tensor of objects is the product of the sizes. -/
@[simp] theorem osize_tensor (X Y : Obj F) : osize (X ⊗ Y) = osize X * osize Y := rfl

/-- The unit object has size one. -/
@[simp] theorem osize_unit : osize (𝟙_ (Obj F)) = 1 := rfl

/-- The flat matrix of a composite is the flat product of the flat matrices in reverse order. -/
theorem toFM_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    toFM (f ≫ g) = fmul (osize Z) (osize Y) (osize X) (toFM g) (toFM f) :=
  matFM_mul _ _

/-- The flat matrix of a tensor of maps is the flat Kronecker product. -/
theorem toFM_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') :
    toFM (f ⊗ₘ g) = fkron (osize Y) (osize X) (osize Y') (osize X') (toFM f) (toFM g) :=
  matFM_kron _ _

/-- The flat matrix of an identity is the flat identity. -/
theorem toFM_id (X : Obj F) : toFM (𝟙 X) = fid (osize X) := matFM_one

/-- The flat matrix of `X ◁ f` is the flat identity of `X` Kronecker the flat matrix of `f`. -/
theorem toFM_whiskerLeft (X : Obj F) (f : Y ⟶ Z) :
    toFM (X ◁ f) = fkron (osize X) (osize X) (osize Z) (osize Y) (fid (osize X)) (toFM f) := by
  rw [← toFM_id]; exact matFM_kron _ _

/-- The flat matrix of `f ▷ Z` is the flat matrix of `f` Kronecker the flat identity of `Z`. -/
theorem toFM_whiskerRight (f : X ⟶ Y) (Z : Obj F) :
    toFM (f ▷ Z) = fkron (osize Y) (osize X) (osize Z) (osize Z) (toFM f) (fid (osize Z)) := by
  rw [← toFM_id]; exact matFM_kron _ _

/-- The flat matrix of the associator is the flat identity. -/
theorem toFM_associator_hom (X Y Z : Obj F) :
    toFM (α_ X Y Z).hom = fid (osize X * (osize Y * osize Z)) := by
  rw [toFM, Obj.read_associator_hom]
  exact matFM_ofEquiv _ (Nat.mul_assoc _ _ _) rfl fun ⟨⟨x, y⟩, z⟩ => flE_assoc _ _ _ x y z

/-- The flat matrix of the inverse associator is the flat identity. -/
theorem toFM_associator_inv (X Y Z : Obj F) :
    toFM (α_ X Y Z).inv = fid (osize X * (osize Y * osize Z)) := by
  rw [toFM, Obj.read_associator_inv]
  exact matFM_ofEquiv _ rfl (Nat.mul_assoc _ _ _) fun ⟨x, ⟨y, z⟩⟩ =>
    (flE_assoc _ _ _ x y z).symm

/-- The flat matrix of the left unitor is the flat identity. -/
theorem toFM_leftUnitor_hom (X : Obj F) : toFM (λ_ X).hom = fid (osize X) := by
  rw [toFM, Obj.read_leftUnitor_hom]
  exact matFM_ofEquiv _ (Nat.one_mul _) rfl fun ⟨u, x⟩ => (flE_empty_left X.word u x).symm

/-- The flat matrix of the right unitor is the flat identity. -/
theorem toFM_rightUnitor_hom (X : Obj F) : toFM (ρ_ X).hom = fid (osize X) := by
  rw [toFM, Obj.read_rightUnitor_hom]
  exact matFM_ofEquiv _ (Nat.mul_one _) rfl fun ⟨x, u⟩ => (flE_empty_right X.word u x).symm

/-- The flat matrix of the inverse left unitor is the flat identity. -/
theorem toFM_leftUnitor_inv (X : Obj F) : toFM (λ_ X).inv = fid (osize X) := by
  rw [toFM, Obj.read_leftUnitor_inv]
  exact matFM_ofEquiv _ rfl (Nat.one_mul _) fun x => flE_empty_left X.word () x

/-- The flat matrix of the inverse right unitor is the flat identity. -/
theorem toFM_rightUnitor_inv (X : Obj F) : toFM (ρ_ X).inv = fid (osize X) := by
  rw [toFM, Obj.read_rightUnitor_inv]
  exact matFM_ofEquiv _ rfl (Nat.mul_one _) fun x => flE_empty_right X.word () x

/-- Flattening maps is additive. -/
theorem toFM_add (f g : X ⟶ Y) : toFM (f + g) = toFM f + toFM g := matFM_add _ _

/-- Flattening maps commutes with scalar multiplication. -/
theorem toFM_smul (a : ℂ) (f : X ⟶ Y) : toFM (a • f) = a • toFM f := matFM_smul _ _

end Obj

/-! ### The alphabet of all matrices -/

/-- The alphabet on letters `ℕ` with the given dimensions whose specified maps
are all matrices: every matrix between two words is a generated map. -/
def fullAlphabet (dim : ℕ → ℕ) : Alphabet ℕ where
  dim := dim
  Gen X Y := Word.Mat dim X Y
  read g := g

variable {dim : ℕ → ℕ}

end SymPlGH.Decision.Compile
