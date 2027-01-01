module

public import SymPlGH.Evaluation.Frames.CodeOpeningFamily
public import SymPlGH.Evaluation.Frames.PointReader

@[expose] public section

attribute [local simp] Function.swap

/-!
# Words of the code of the first opening

See Lemma 13.19 and Section 17: a word of the literal code category is realized
on the pair words of the strand, each letter by the pair carrying the code `K`. In copy coordinates
the inclusion of the code is the isometry `ι` of the copy basis, and on words the tree tensor power
`iotaWord`; its range projection is the tree tensor power of `P_K` (`codeWord`). A physical map in
copy coordinates is generated when its image under `ι` is a generated map of the strand
(`physGen`); generated maps are closed under composition, tensor product and adjoint.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

/-- The pair word realizing a literal word: every letter is the pair. -/
@[reducible] def physWord : Word Bool → Word Unit
  | .empty => .empty
  | .letter _ => pair
  | .tensor X Z => .tensor (physWord X) (physWord Z)

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "J[" w "]" => Word.Index F.dim (physWord w)
local notation "L[" w "]" => Word.Index (fun _ : Bool => B.k) w

/-- The inclusion of the copy coordinates of a word. -/
def iotaWord : (w : Word Bool) → Matrix J[w] L[w] ℂ
  | .empty => 1
  | .letter _ => B.iota
  | .tensor X Z => iotaWord X ⊗ₖ iotaWord Z

/-- The projection onto the code on every letter of a word. -/
def codeWord : (w : Word Bool) → Matrix J[w] J[w] ℂ
  | .empty => 1
  | .letter _ => Kin.code
  | .tensor X Z => codeWord X ⊗ₖ codeWord Z

/-- The code inclusion of every word is an isometry. -/
theorem iotaWord_isometry : ∀ w : Word Bool, (B.iotaWord w)ᴴ * B.iotaWord w = 1
  | .empty => by simp [iotaWord]
  | .letter _ => B.iota_isometry
  | .tensor X Z => by
    rw [iotaWord, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, iotaWord_isometry X,
      iotaWord_isometry Z, Matrix.one_kronecker_one]

/-- The range projection of the code inclusion of a word is the code projection of the word. -/
theorem iotaWord_range : ∀ w : Word Bool, B.iotaWord w * (B.iotaWord w)ᴴ = codeWord (Kin := Kin) w
  | .empty => by simp [iotaWord, codeWord]
  | .letter _ => B.iota_range
  | .tensor X Z => by
    rw [iotaWord, codeWord, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      iotaWord_range X, iotaWord_range Z]

/-- The code projection of every word lies in the literal span. -/
theorem codeWord_mem : ∀ w : Word Bool, codeWord (Kin := Kin) w ∈ F.homSpan (physWord w) (physWord w)
  | .empty => F.one_mem _
  | .letter _ => Kin.code_mem
  | .tensor X Z => F.tensor_mem (codeWord_mem X) (codeWord_mem Z)

/-- Conjugation of copy coordinates into the pair words. -/
def conjWord (X Y : Word Bool) : Matrix L[Y] L[X] ℂ →ₗ[ℂ] Word.Mat F.dim (physWord X) (physWord Y) where
  toFun g := B.iotaWord Y * g * (B.iotaWord X)ᴴ
  map_add' g h := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c g := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- The physical maps in copy coordinates whose image in the pair words is generated. -/
def physGen (X Y : Word Bool) : Submodule ℂ (Matrix L[Y] L[X] ℂ) :=
  (F.homSpan (physWord X) (physWord Y)).comap (B.conjWord X Y)

/-- A matrix is in the generated physical span iff its conjugate by the code inclusions lies in the
    code span. -/
theorem mem_physGen {X Y : Word Bool} (g : Matrix L[Y] L[X] ℂ) :
    g ∈ B.physGen X Y ↔ B.iotaWord Y * g * (B.iotaWord X)ᴴ ∈ F.homSpan (physWord X) (physWord Y) :=
  Iff.rfl

/-- The generated physical span is closed under composition. -/
theorem physGen_comp {X Y Z : Word Bool} {g : Matrix L[Y] L[X] ℂ} {h : Matrix L[Z] L[Y] ℂ}
    (hg : g ∈ B.physGen X Y) (hh : h ∈ B.physGen Y Z) : h * g ∈ B.physGen X Z := by
  rw [mem_physGen] at *
  have := F.comp_mem hg hh
  have e : B.iotaWord Z * (h * g) * (B.iotaWord X)ᴴ =
      B.iotaWord Z * h * (B.iotaWord Y)ᴴ * (B.iotaWord Y * g * (B.iotaWord X)ᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B.iotaWord Y)ᴴ, B.iotaWord_isometry, Matrix.one_mul]
  rw [e]
  exact this

/-- The generated physical span is closed under Kronecker products. -/
theorem physGen_tensor {X Y Z W : Word Bool} {g : Matrix L[Y] L[X] ℂ} {h : Matrix L[W] L[Z] ℂ}
    (hg : g ∈ B.physGen X Y) (hh : h ∈ B.physGen Z W) :
    (g ⊗ₖ h : Matrix L[.tensor Y W] L[.tensor X Z] ℂ) ∈ B.physGen (.tensor X Z) (.tensor Y W) := by
  rw [mem_physGen] at *
  have := F.tensor_mem hg hh
  change B.iotaWord (.tensor Y W) * (g ⊗ₖ h) * (B.iotaWord (.tensor X Z))ᴴ ∈ _
  rw [iotaWord, iotaWord, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  exact this

/-- The generated physical span is closed under adjoints. -/
theorem physGen_adjoint {X Y : Word Bool} {g : Matrix L[Y] L[X] ℂ} (hg : g ∈ B.physGen X Y) :
    gᴴ ∈ B.physGen Y X := by
  rw [mem_physGen] at *
  have := F.adjoint_mem hg
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc] at this
  exact this

/-- The generated physical span contains the identities. -/
theorem physGen_one (X : Word Bool) : (1 : Matrix L[X] L[X] ℂ) ∈ B.physGen X X := by
  rw [mem_physGen, Matrix.mul_one, B.iotaWord_range]
  exact codeWord_mem (Kin := Kin) X

/-- A matrix whose conjugate by the code inclusions is a code map lies in the generated physical
    span. -/
theorem physGen_of_range {X Y : Word Bool} (g : Matrix L[Y] L[X] ℂ)
    (G : Word.Mat F.dim (physWord X) (physWord Y)) (hG : G ∈ F.homSpan (physWord X) (physWord Y))
    (h : B.iotaWord Y * g = G * B.iotaWord X) : g ∈ B.physGen X Y := by
  rw [mem_physGen, h, Matrix.mul_assoc, B.iotaWord_range]
  exact F.comp_mem (codeWord_mem (Kin := Kin) X) hG

/-- The generated physical span contains the associators. -/
theorem physGen_assoc (X Y Z : Word Bool) :
    ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]) ∈ B.physGen (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) := by
  refine B.physGen_of_range _ (ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z])) (F.read_mem (.assoc _ _ _)) ?_
  change (B.iotaWord X ⊗ₖ (B.iotaWord Y ⊗ₖ B.iotaWord Z)) * _ = _ * ((B.iotaWord X ⊗ₖ B.iotaWord Y) ⊗ₖ B.iotaWord Z)
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [mul_assoc]

/-- The generated physical span contains the left unitors. -/
theorem physGen_unitL (X : Word Bool) :
    ofEquiv (Equiv.uniqueProd L[X] Unit) ∈ B.physGen (.tensor .empty X) X := by
  refine B.physGen_of_range _ (ofEquiv (Equiv.uniqueProd J[X] Unit)) (F.read_mem (.unitL _)) ?_
  change B.iotaWord X * _ = _ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.iotaWord X)
  rw [mul_ofEquiv, ofEquiv_mul]
  ext a ⟨⟨⟩, a'⟩
  simp

/-- The generated physical span contains the right unitors. -/
theorem physGen_unitR (X : Word Bool) :
    ofEquiv (Equiv.prodUnique L[X] Unit) ∈ B.physGen (.tensor X .empty) X := by
  refine B.physGen_of_range _ (ofEquiv (Equiv.prodUnique J[X] Unit)) (F.read_mem (.unitR _)) ?_
  change B.iotaWord X * _ = _ * (B.iotaWord X ⊗ₖ (1 : Matrix Unit Unit ℂ))
  rw [mul_ofEquiv, ofEquiv_mul]
  ext a ⟨a', ⟨⟩⟩
  simp

/-- The generated physical span contains the coordinate multiplication. -/
theorem physGen_mul (a b c : Bool) :
    B.coordMul ∈ B.physGen (.tensor (.letter a) (.letter b)) (.letter c) :=
  B.physGen_of_range _ Kin.mul Kin.mul_mem (B.mul_iota).symm

/-- The generated physical span contains the coordinate unit. -/
theorem physGen_unit (b : Bool) : B.coordUnit ∈ B.physGen .empty (.letter b) := by
  refine B.physGen_of_range _ Kin.unit Kin.unit_mem ?_
  change B.iota * B.coordUnit = Kin.unit * (1 : Matrix Unit Unit ℂ)
  rw [Matrix.mul_one, B.unit_eq_iota]

/-- The generated physical span contains the self-passage. -/
theorem physGen_flip (a b : Bool) :
    B.selfPassage ∈ B.physGen (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a)) := by
  refine B.physGen_of_range _ (T.c pair pair) (T.mem pair pair) ?_
  change (B.iota ⊗ₖ B.iota) * B.selfPassage = T.c pair pair * (B.iota ⊗ₖ B.iota)
  rw [selfPassage, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.iotaiota_range,
    ← passage_commute_code (Kin := Kin), Matrix.mul_assoc, B.code_mul_iotaiota]

/-- The inner product of the column tensor of `x` and `y` with that of `p` and `p` is the product
    of the inner products of `x` and `y` with `p`. -/
theorem columnTensor_inner_pair {Z : Type} [Fintype Z] (x y p : Matrix Z Unit ℂ) :
    ((columnTensor x y)ᴴ * columnTensor p p) () () = (xᴴ * p) () () * (yᴴ * p) () () := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columnTensor_apply, Fintype.sum_prod_type,
    star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The vacuum is a copy basis vector**: the named point of the code is one of the copied
idempotents of the basis (it is copied and has counit one). -/
theorem exists_point_eq : ∃ a₀ : Fin B.k, Kin.point = B.e a₀ := by
  set c : Fin B.k → ℂ := fun a => (B.iotaᴴ * Kin.point) a ()
  have read (a : Fin B.k) : ((B.e a)ᴴ * Kin.point) () () = c a := by
    simp only [c, Matrix.mul_apply, Matrix.conjTranspose_apply, iota, Matrix.of_apply]
  have expand : Kin.point = B.iota * (B.iotaᴴ * Kin.point) := by
    rw [← Matrix.mul_assoc, B.iota_range, Kin.point_support]
  have pair (a b : Fin B.k) : c a * c b = if a = b then c a else 0 := by
    have h := congrArg (fun M => ((columnTensor (B.e a) (B.e b))ᴴ * M) () ()) Kin.point_copy
    have tensor : (Kin.point ⊗ₖ Kin.point) * ofEquiv (Equiv.prodUnique Unit Unit).symm =
        columnTensor Kin.point Kin.point := by
      ext ⟨i, j⟩ u
      simp [Matrix.mul_apply, ofEquiv_apply, columnTensor_apply, Fintype.sum_prod_type]
    rw [tensor, columnTensor_inner_pair, read, read, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
      B.prod] at h
    rw [← h]
    split_ifs
    · exact (read a).symm
    · simp
  have total : ∑ b, c b = 1 := by
    have h := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) Kin.point_counit
    simp only [Matrix.one_apply_eq] at h
    rw [← h, ← B.sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun b _ => (read b).symm
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, c a₀ ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    simp [hne] at total
  have one : c a₀ = 1 := by
    have h := pair a₀ a₀
    simp only [↓reduceIte] at h
    have : c a₀ * (c a₀ - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 ha₀
    · exact sub_eq_zero.mp h1
  have zero (b : Fin B.k) (hb : b ≠ a₀) : c b = 0 := by
    have h := pair b a₀
    simp only [hb, ↓reduceIte, one, mul_one] at h
    exact h
  refine ⟨a₀, ?_⟩
  rw [expand, ← B.iota_col]
  congr 1
  ext a u
  change c a = _
  by_cases h : a = a₀
  · subst h; simp [one]
  · simp [zero a h, Ne.symm h]

/-- The generated physical span contains the basis vector of the named point. -/
theorem physGen_point {a₀ : Fin B.k} (h : Kin.point = B.e a₀) (b : Bool) :
    (Matrix.of fun (i : Fin B.k) (_ : Unit) => if i = a₀ then (1 : ℂ) else 0) ∈
      B.physGen .empty (.letter b) := by
  refine B.physGen_of_range _ Kin.point Kin.point_mem ?_
  change B.iota * _ = Kin.point * (1 : Matrix Unit Unit ℂ)
  rw [Matrix.mul_one, h]
  ext x u
  simp [Matrix.mul_apply, iota]

/-- Relabel the copy basis by a type of the same size. -/
def reindex (k' : ℕ) (h : B.k = k') : CopyCoordinates Kin where
  k := k'
  e a := B.e (Fin.cast h.symm a)
  prod a b := by
    rw [B.prod]
    simp only [Fin.cast_inj]
  sum := by
    rw [← B.sum]
    exact Fintype.sum_equiv (finCongr h.symm) _ _ (fun _ => rfl)
  orth a b := by
    rw [B.orth]
    simp only [Fin.cast_inj]
  span := by
    rw [← B.span]
    congr 1
    ext v
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h a, by simp⟩
  copy a := B.copy _

/-- The self-passage swaps the basis vector `(a₀, a)` with `(a, a₀)` at the named point `a₀`. -/
theorem selfPassage_point_column {a₀ : Fin B.k} (h : Kin.point = B.e a₀) (a : Fin B.k) :
    B.selfPassage * Matrix.single (a₀, a) () (1 : ℂ) = Matrix.single (a, a₀) () 1 := by
  have mem : Kin.code * B.e a = B.e a := by rw [← B.iota_col, ← Matrix.mul_assoc, B.code_mul_iota]
  have swapCol : ofEquiv (Equiv.prodComm Unit (Word.Index F.dim pair)) *
      columnTensor (1 : Matrix Unit Unit ℂ) (B.e a) = columnTensor (B.e a) (1 : Matrix Unit Unit ℂ) := by
    rw [ofEquiv_mul]
    ext ⟨x, u⟩ v
    simp [columnTensor_apply, mul_comm]
  have pass : T.c pair pair * columnTensor Kin.point (B.e a) = columnTensor (B.e a) Kin.point := by
    have l : columnTensor Kin.point (B.e a) =
        (Kin.point ⊗ₖ Kin.code) * columnTensor (1 : Matrix Unit Unit ℂ) (B.e a) := by
      rw [kronecker_mul_columnTensor, Matrix.mul_one, mem]
    rw [l, ← Matrix.mul_assoc, Kin.point_flip_left, Matrix.mul_assoc, swapCol,
      kronecker_mul_columnTensor, Matrix.mul_one, mem]
  rw [selfPassage, Matrix.mul_assoc, Matrix.mul_assoc, B.iotaiota_single, ← h, pass, h,
    Matrix.conjTranspose_kronecker, kronecker_mul_columnTensor, B.iota_adjoint_e, B.iota_adjoint_e,
    columnTensor_single]

/-- The vacuum flips with every point of the code Lemma 17.6, in copy coordinates. -/
theorem codeFamily_pointFlips {a₀ : Fin B.k} (h : Kin.point = B.e a₀) :
    B.codeFamily.PointFlips () a₀ := by
  intro t (a : Fin B.k) (i : Fin B.k × Fin B.k)
  have col : B.selfPassage i (a₀, a) = Matrix.single (a, a₀) () (1 : ℂ) i () := by
    rw [← B.selfPassage_point_column h a, Matrix.mul_apply,
      Finset.sum_eq_single (a₀, a) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have adj := congrFun (congrFun B.selfPassage_adjoint (a₀, a)) i
  change star (B.selfPassage i (a₀, a)) = B.selfPassage (a₀, a) i at adj
  change B.selfPassage (a₀, a) i = _
  rw [← adj, col]
  by_cases hi : i = (a, a₀)
  · subst hi
    simp only [Matrix.single_apply_same, star_one]
    split_ifs with h'
    · rfl
    · exact absurd rfl h'
  · simp only [Matrix.single_apply, Ne.symm hi]
    simp only [false_and, ↓reduceIte, star_zero]
    split_ifs with h'
    · exact absurd h' hi
    · rfl
end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
