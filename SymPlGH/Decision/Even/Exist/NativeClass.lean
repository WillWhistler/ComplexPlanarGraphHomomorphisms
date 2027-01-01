module

public import SymPlGH.Even.Support.Assoc
public import SymPlGH.Decision.Even.Exist.Native

@[expose] public section

attribute [local simp] Function.swap

/-!
# The native class of a family of native objects

Section 42 (in the native category one takes the spans of cyclic diagrams on replica charge words, with finite
sums and orthogonal ranges of projections in the spans; by Theorem 41.3 and the coordinate cups this is a
rigid dagger category with scalar unit, its maps read in fixed orthonormal charts).

A family of native objects for the letters (`LetterFamily`: the physical kinds and the remainders, the unit letter
`R₀` being the unit object, each object with flat coordinates of its size) gives a native class of flat matrices
(`LetterFamily.nc`): the matrices between two words of letters are the flat reads of the native maps between the
word objects (`wordObj`, nested to the right and closed by the unit object), in the row-major coordinates of the
words (`LetterFamily.wordEqv`, `LetterFamily.flat`). Composition, adjoint and identities are those of the native
objects; the Kronecker product is the tensor product of native maps, carried to the word of the concatenation by
the native reassociation of the word objects (`LetterFamily.splitMat`, made of the associators and the left unitor
of the native category).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted Matrix SymPlGH.Decision.Compile
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **A family of native objects for the letters** of an even certificate: the physical kinds and the remainders
(the remainder `c` has the code `c + 1`), each with flat coordinates of its size. -/
structure LetterFamily (R : ResiduePalette P) where
  kind : ℕ → NativeObject R
  rem : ℕ → NativeObject R
  kindSz : ℕ → ℕ
  remSz : ℕ → ℕ
  kindEqv : ∀ k, (kind k).X ≃ Fin (kindSz k)
  remEqv : ∀ c, (rem c).X ≃ Fin (remSz c)

namespace LetterFamily

variable (F : LetterFamily R)

/-- The object of a letter; the unit letter `R₀` is the unit object. -/
def obj : ELtr → NativeObject R
  | .kind k => F.kind k
  | .rem 0 => unitObj R
  | .rem (c + 1) => F.rem c

/-- The size of a letter. -/
def sz : ELtr → ℕ
  | .kind k => F.kindSz k
  | .rem 0 => 1
  | .rem (c + 1) => F.remSz c

/-- The flat coordinates of a letter. -/
def eqv : ∀ ℓ, (F.obj ℓ).X ≃ Fin (F.sz ℓ)
  | .kind k => F.kindEqv k
  | .rem 0 => Equiv.ofUnique Unit (Fin 1)
  | .rem (c + 1) => F.remEqv c

/-- **The row-major flat coordinates of a word object.** -/
def wordEqv : ∀ X : List ELtr, (wordObj F.obj X).X ≃ Fin (eszL F.sz X)
  | [] => (Equiv.ofUnique Unit (Fin 1)).trans (finCongr (eszL_nil F.sz).symm)
  | ℓ :: X => ((F.eqv ℓ).prodCongr (wordEqv X)).trans (finProdFinEquiv.trans (finCongr (eszL_cons F.sz ℓ X).symm))

/-- The empty word has its unique coordinate numbered `0`. -/
theorem wordEqv_nil (z : (wordObj F.obj []).X) : ((F.wordEqv [] z : Fin (eszL F.sz [])) : ℕ) = 0 := by
  have h1 := (F.wordEqv [] z).isLt
  have h2 : eszL F.sz [] = 1 := eszL_nil F.sz
  omega

/-- The coordinate `(a, w)` of `ℓ :: X` is numbered lexicographically. -/
theorem wordEqv_cons (ℓ : ELtr) (X : List ELtr) (a : (F.obj ℓ).X) (w : (wordObj F.obj X).X) :
    ((F.wordEqv (ℓ :: X) (a, w) : Fin (eszL F.sz (ℓ :: X))) : ℕ) =
      (F.eqv ℓ a : ℕ) * eszL F.sz X + (F.wordEqv X w : ℕ) := by
  simp only [wordEqv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val]
  ring

/-! ### The flat read of a native map -/

/-- **The flat read of a map between two word objects** in their row-major coordinates. -/
def flat (X Y : List ELtr) (f : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ) : FM := fun i j =>
  if h : i < eszL F.sz Y ∧ j < eszL F.sz X then f ((F.wordEqv Y).symm ⟨i, h.1⟩) ((F.wordEqv X).symm ⟨j, h.2⟩)
  else 0

/-- The flat read as a linear map. -/
def flatₗ (X Y : List ELtr) : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ →ₗ[ℂ] FM where
  toFun := F.flat X Y
  map_add' f g := by
    funext i j
    simp only [flat, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext i j
    simp only [flat, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    split_ifs <;> simp

/-- The flat matrix of a matrix between words is boxed at the word sizes. -/
theorem boxed_flat (X Y : List ELtr) (f : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ) :
    Boxed (eszL F.sz Y) (eszL F.sz X) (F.flat X Y f) := fun i j h => by
  simp only [flat, h, dite_false]

/-- The flat matrix of `f` holds `f y x` at the numbers of `y` and `x`. -/
theorem flat_apply {X Y : List ELtr} (f : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ)
    (y : (wordObj F.obj Y).X) (x : (wordObj F.obj X).X) :
    F.flat X Y f (F.wordEqv Y y) (F.wordEqv X x) = f y x := by
  simp only [flat, (F.wordEqv Y y).isLt, (F.wordEqv X x).isLt, and_self, dite_true, Fin.eta,
    Equiv.symm_apply_apply]

/-- The flat matrix of the identity is the flat identity. -/
theorem flat_one (X : List ELtr) : F.flat X X 1 = fid (eszL F.sz X) := by
  funext i j
  simp only [flat, fid, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq]
  by_cases h : i < eszL F.sz X ∧ j < eszL F.sz X
  · rw [dite_eq_left h]
    by_cases hij : i = j
    · simp [hij, h.2]
    · simp [hij]
  · rw [dite_eq_right h]
    by_cases hij : i = j ∧ i < eszL F.sz X
    · exact absurd ⟨hij.2, hij.1 ▸ hij.2⟩ h
    · rw [ite_eq_right hij]

/-- A sum over the points of a word object is the sum over its flat range. -/
theorem sum_wordEqv {X : List ELtr} (g : (wordObj F.obj X).X → ℂ) :
    ∑ x, g x = ∑ k ∈ Finset.range (eszL F.sz X), if h : k < eszL F.sz X then g ((F.wordEqv X).symm ⟨k, h⟩) else 0 := by
  rw [← Fintype.sum_equiv (F.wordEqv X).symm (fun k => g ((F.wordEqv X).symm k)) g (fun _ => rfl),
    ← Fin.sum_univ_eq_sum_range (fun k => if h : k < eszL F.sz X then g ((F.wordEqv X).symm ⟨k, h⟩) else 0)]
  exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]

/-- The flat matrix of a product is the flat product of the flat matrices. -/
theorem flat_mul {X Y Z : List ELtr} (f : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ)
    (g : Matrix (wordObj F.obj Z).X (wordObj F.obj Y).X ℂ) :
    F.flat X Z (g * f) = fmul (eszL F.sz Z) (eszL F.sz Y) (eszL F.sz X) (F.flat Y Z g) (F.flat X Y f) := by
  funext i j
  simp only [flat, fmul, Matrix.mul_apply]
  by_cases h : i < eszL F.sz Z ∧ j < eszL F.sz X
  · rw [dite_eq_left h, ite_eq_left h, F.sum_wordEqv]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [dite_eq_left hk', dite_eq_left ⟨h.1, hk'⟩, dite_eq_left ⟨hk', h.2⟩]
  · rw [dite_eq_right h, ite_eq_right h]

/-- The flat matrix of a conjugate transpose is the flat adjoint. -/
theorem flat_conjTranspose {X Y : List ELtr} (f : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ) :
    F.flat Y X fᴴ = fadj (eszL F.sz Y) (eszL F.sz X) (F.flat X Y f) := by
  funext i j
  simp only [flat, fadj, Matrix.conjTranspose_apply]
  by_cases h : i < eszL F.sz X ∧ j < eszL F.sz Y
  · rw [dite_eq_left h, ite_eq_left h, dite_eq_left ⟨h.2, h.1⟩]
  · rw [dite_eq_right h, ite_eq_right h]

/-! ### Splitting the word of a concatenation -/

/-- **The coordinates of the word of a concatenation split** into those of the two words. -/
def split : ∀ X X' : List ELtr, (wordObj F.obj (X ++ X')).X ≃ (wordObj F.obj X).X × (wordObj F.obj X').X
  | [], X' => (Equiv.uniqueProd (wordObj F.obj X').X Unit).symm
  | ℓ :: X, X' => ((Equiv.refl (F.obj ℓ).X).prodCongr (split X X')).trans
      (Equiv.prodAssoc (F.obj ℓ).X (wordObj F.obj X).X (wordObj F.obj X').X).symm

/-- **The row-major coordinates of a concatenation**: the flat index of the word of `X ++ X'` is that of the pair. -/
theorem wordEqv_append : ∀ (X X' : List ELtr) (z : (wordObj F.obj (X ++ X')).X),
    ((F.wordEqv (X ++ X') z : Fin _) : ℕ) =
      (F.wordEqv X (F.split X X' z).1 : ℕ) * eszL F.sz X' + (F.wordEqv X' (F.split X X' z).2 : ℕ)
  | [], X', z => by
    simp only [split, F.wordEqv_nil, zero_mul, zero_add]
    rfl
  | ℓ :: X, X', (a, z) => by
    have ih := wordEqv_append X X' z
    have e1 : ((F.wordEqv (ℓ :: (X ++ X')) (a, z) : Fin _) : ℕ) =
        (F.eqv ℓ a : ℕ) * eszL F.sz (X ++ X') + (F.wordEqv (X ++ X') z : ℕ) := F.wordEqv_cons ℓ (X ++ X') a z
    have e2 : ((F.wordEqv (ℓ :: X) (a, (F.split X X' z).1) : Fin _) : ℕ) =
        (F.eqv ℓ a : ℕ) * eszL F.sz X + (F.wordEqv X (F.split X X' z).1 : ℕ) := F.wordEqv_cons ℓ X a _
    show ((F.wordEqv (ℓ :: (X ++ X')) (a, z) : Fin _) : ℕ) =
      (F.wordEqv (ℓ :: X) (a, (F.split X X' z).1) : ℕ) * eszL F.sz X' + (F.wordEqv X' (F.split X X' z).2 : ℕ)
    rw [e1, e2, ih, eszL_append]
    ring

/-- **The splitting of a concatenation as a map**: `W(X ++ X') → W(X) ⊗ W(X')`. -/
def splitMat (X X' : List ELtr) : Matrix ((wordObj F.obj X).tensor (wordObj F.obj X')).X (wordObj F.obj (X ++ X')).X ℂ :=
  permMat (F.split X X')

/-- **The splitting is native** (the associators and the left unitor of the native category). -/
theorem splitMat_mem (Mi : MirrorData R) : ∀ X X' : List ELtr,
    F.splitMat X X' ∈ (wordObj F.obj (X ++ X')).Hom ((wordObj F.obj X).tensor (wordObj F.obj X'))
  | [], X' => lunit_mem (wordObj F.obj X')
  | ℓ :: X, X' => by
    have h1 := tensor_mem (one_mem (F.obj ℓ)) (splitMat_mem Mi X X')
    have h2 := adjoint_mem Mi (assocMat_mem (F.obj ℓ) (wordObj F.obj X) (wordObj F.obj X'))
    have h := comp_mem h1 h2
    have e : F.splitMat (ℓ :: X) X' = (assocMat (F.obj ℓ) (wordObj F.obj X) (wordObj F.obj X'))ᴴ *
        ((1 : Matrix (F.obj ℓ).X (F.obj ℓ).X ℂ) ⊗ₖ F.splitMat X X') := by
      rw [assocMat_eq_permMat, permMat_conjTranspose, splitMat, splitMat, one_kron_permMat, permMat_mul]
      rfl
    rw [e]
    exact h

/-- Conjugating by permutation matrices reindexes the matrix. -/
theorem conj_permMat {S T S' T' : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    [Fintype S'] [DecidableEq S'] [Fintype T'] [DecidableEq T'] (e : S ≃ T) (e' : S' ≃ T') (M : Matrix T' T ℂ) :
    (permMat e')ᴴ * M * permMat e = M.submatrix e' e := by
  ext y x
  rw [permMat_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (e' y)]
    · simp [permMat_apply]
    · intro b _ hb
      rw [permMat_apply, Equiv.symm_symm, ite_eq_right (fun h => hb h.symm), zero_mul]
    · simp
  · intro b _ hb
    rw [permMat_apply, ite_eq_right (fun h => hb (by rw [← h]; simp)), mul_zero]
  · simp

/-- For `b < n`, `(a n + b) / n = a`. -/
theorem rowmajor_div {a b n : ℕ} (hb : b < n) : (a * n + b) / n = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]

/-- For `b < n`, `(a n + b) mod n = b`. -/
theorem rowmajor_mod {a b n : ℕ} (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- **The flat read of a tensor product carried to the concatenations is the Kronecker product of the flat reads.** -/
theorem flat_kron {X Y X' Y' : List ELtr} (f : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ)
    (g : Matrix (wordObj F.obj Y').X (wordObj F.obj X').X ℂ) :
    F.flat (X ++ X') (Y ++ Y') ((F.splitMat Y Y')ᴴ * (f ⊗ₖ g) * F.splitMat X X') =
      fkron (eszL F.sz Y) (eszL F.sz X) (eszL F.sz Y') (eszL F.sz X') (F.flat X Y f) (F.flat X' Y' g) := by
  funext i j
  rw [splitMat, splitMat, conj_permMat]
  unfold fkron
  rw [← eszL_append, ← eszL_append]
  by_cases h : i < eszL F.sz (Y ++ Y') ∧ j < eszL F.sz (X ++ X')
  · rw [ite_eq_left h]
    obtain ⟨zY, rfl⟩ : ∃ zY, ((F.wordEqv (Y ++ Y') zY : Fin _) : ℕ) = i :=
      ⟨(F.wordEqv (Y ++ Y')).symm ⟨i, h.1⟩, by simp⟩
    obtain ⟨zX, rfl⟩ : ∃ zX, ((F.wordEqv (X ++ X') zX : Fin _) : ℕ) = j :=
      ⟨(F.wordEqv (X ++ X')).symm ⟨j, h.2⟩, by simp⟩
    rw [F.flat_apply, F.wordEqv_append Y Y' zY, F.wordEqv_append X X' zX,
      rowmajor_div (F.wordEqv Y' _).isLt, rowmajor_mod (F.wordEqv Y' _).isLt,
      rowmajor_div (F.wordEqv X' _).isLt, rowmajor_mod (F.wordEqv X' _).isLt, F.flat_apply, F.flat_apply]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  · rw [ite_eq_right h]
    simp only [flat]
    rw [dite_eq_right h]

/-! ### The native class -/

/-- The left unitor of the unit object, adjoined, has the entry `1`. -/
theorem lunit_unit_adj_apply (u : (unitObj R).X) (p : ((unitObj R).tensor (unitObj R)).X) :
    (lunit (unitObj R))ᴴ u p = 1 := by
  rw [Matrix.conjTranspose_apply, lunit, Matrix.submatrix_apply]
  have e : (Equiv.uniqueProd (unitObj R).X Unit) p = u := rfl
  rw [e, Matrix.one_apply_eq, star_one]

/-- **The native class of a family of native objects** (Theorem 42.2): the flat reads of the native maps between the
word objects. -/
def nc (Mi : MirrorData R) : NClass F.sz where
  N X Y := ((wordObj F.obj X).Hom (wordObj F.obj Y)).map (F.flatₗ X Y)
  unitSz := rfl
  boxed := by
    rintro X Y _ ⟨f, -, rfl⟩
    exact F.boxed_flat X Y f
  id X := ⟨1, one_mem _, F.flat_one X⟩
  comp := by
    rintro X Y Z _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨g * f, comp_mem hf hg, F.flat_mul f g⟩
  kron := by
    rintro X Y X' Y' _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨(F.splitMat Y Y')ᴴ * (f ⊗ₖ g) * F.splitMat X X', ?_, F.flat_kron f g⟩
    exact comp_mem (F.splitMat_mem Mi X X') (comp_mem (tensor_mem hf hg) (adjoint_mem Mi (F.splitMat_mem Mi Y Y')))
  adj := by
    rintro X Y _ ⟨f, hf, rfl⟩
    exact ⟨fᴴ, adjoint_mem Mi hf, F.flat_conjTranspose f⟩
  unit := by
    refine ⟨(lunit (unitObj R))ᴴ, adjoint_mem Mi (lunit_mem (unitObj R)), ?_⟩
    funext i j
    simp only [flatₗ, LinearMap.coe_mk, AddHom.coe_mk, flat, fid]
    by_cases h : i < 1 ∧ j < 1
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      have e1 : eszL F.sz [] = 1 := eszL_nil F.sz
      have e2 : eszL F.sz [ELtr.rem 0] = 1 := by simp [eszL, sz]
      rw [dite_eq_left ⟨by rw [e1]; exact Nat.one_pos, by rw [e2]; exact Nat.one_pos⟩]
      refine (lunit_unit_adj_apply _ _).trans ?_
      simp
    · rw [dite_eq_right (by intro h'; apply h; simp [eszL, sz] at h'; omega)]
      split_ifs with h'
      · exact absurd ⟨by omega, by omega⟩ h
      · rfl

end LetterFamily

end SymPlGH.Decision.Even.Exist
