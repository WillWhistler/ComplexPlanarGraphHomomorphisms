module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCode
public import SymPlGH.Evaluation.Ordinary.FermionicTensor

/-!
# The opened points of words of code letters

Lemmas 17.27 and 17.24 (Routing), Section 17.

A word whose letters are code letters has at every label `x` the tensor products of opened points
(`ptW`): the unit point on the empty word, the opened point `pv x i` on the code letter, the joined
vector `J (p ⊗ p')` on a tensor product. A generated map **acts on points by a map `φ`** of the point
indices (`PtMap`) when its fibre at `(x, x)` sends the point `i` to the point `φ i`. Point maps are
closed under composition and tensor products (`PtMap.comp`, `PtMap.kron`), the identity, the
associator and the unitors and their inverses act by the corresponding bijections, and by
`CodeFibreLiteral` the copy, the counit and the passage of two codes act literally. The adjoint of
the counit sends the unit point to the sum of the opened points (`cocounit_mulVec`), since the opened
points are an orthonormal basis (`pv_complete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## The relative tensor product of vectors -/

/-- The relative tensor is homogeneous in its left factor. -/
alias relTensorVec_smul_left' := SymPlGH.Evaluation.Ordinary.RegularFermionFibre.relTensorVec_smul_left

/-- The relative tensor is homogeneous in its right factor. -/
theorem relTensorVec_smul_right' {Lab : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (r : ℂ) (x : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b x (r • y) = r • relTensorVec b x y := by
  funext p
  simp only [relTensorVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The relative tensor is additive over finite sums in its left factor. -/
theorem relTensorVec_sum_left' {Lab κ : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (S : Finset κ) (x : κ → I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (∑ k ∈ S, x k) y = ∑ k ∈ S, relTensorVec b (x k) y := by
  funext p
  simp only [relTensorVec, Finset.sum_apply]
  split_ifs with h
  · subst h; simp [Finset.sum_mul]
  · simp

/-- The relative tensor is additive over finite sums in its right factor. -/
theorem relTensorVec_sum_right' {Lab κ : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (S : Finset κ) (x : I₁ b → ℂ) (y : κ → I₂ b → ℂ) :
    relTensorVec b x (∑ k ∈ S, y k) = ∑ k ∈ S, relTensorVec b x (y k) := by
  funext p
  simp only [relTensorVec, Finset.sum_apply]
  split_ifs with h
  · subst h; simp [Finset.mul_sum]
  · simp

/-- The matrix of `e.symm` times the matrix of `e` is the identity. -/
theorem ofEquiv_symm_mul_self' {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    ofEquiv e.symm * ofEquiv e = (1 : Matrix X X ℂ) := by
  ext x x'
  rw [ofEquiv_mul, Matrix.submatrix_apply, ofEquiv_apply, Matrix.one_apply]
  simp [e.injective.eq_iff]

/-! ## Points -/

/-- The point indices of a word: `D` points on every letter. -/
abbrev PIdx (D : ℕ) (W : Word (Option ι)) : Type := Index (fun _ : Option ι => D) W

variable (C : CodeFibre Φ D)

/-- **The opened points of a word** at a label: the unit point on the empty word, the opened points
on the code letter, joined by `J` on a tensor product. -/
def ptW : ∀ (W : Word (Option ι)) (x : J₀), PIdx D W → Φ.Idx W x x → ℂ
  | .empty, x, _ => Pi.single (Φ.unitPt x) 1
  | .letter none, x, i => C.pv x i
  | .letter (some _), _, _ => 0
  | .tensor X Y, x, i => Φ.J X Y x x *ᵥ
      relTensorVec (I₁ := fun m => Φ.Idx X x m) (I₂ := fun m => Φ.Idx Y m x) x (ptW X x i.1) (ptW Y x i.2)

/-- The opened point of a tensor word is the tensor isometry applied to the relative tensor of the
    points. -/
theorem ptW_tensor (X Y : Word (Option ι)) (x : J₀) (i : PIdx D X) (j : PIdx D Y) :
    ptW C (.tensor X Y) x ((i, j) : PIdx D (.tensor X Y)) = Φ.J X Y x x *ᵥ
      relTensorVec (I₁ := fun m => Φ.Idx X x m) (I₂ := fun m => Φ.Idx Y m x) x (ptW C X x i) (ptW C Y x j) :=
  rfl

/-- **A generated map acts on points by `φ`**: at every label its fibre sends the point `i` of the
input word to the point `φ i` of the output word. -/
def PtMap {X Y : Word (Option ι)} (M : Mat F.dim X Y) (hM : M ∈ F.homSpan X Y)
    (φ : PIdx D X → PIdx D Y) : Prop :=
  ∀ (x : J₀) (i : PIdx D X), Φ.map ⟨M, hM⟩ x x *ᵥ ptW C X x i = ptW C Y x (φ i)

variable {C}

/-- The fibre map depends only on the matrix, not on the membership proof. -/
theorem map_congr' {X Y : Word (Option ι)} {M M' : Mat F.dim X Y} (h : M = M') (hM : M ∈ F.homSpan X Y)
    (hM' : M' ∈ F.homSpan X Y) (a b : J₀) : Φ.map ⟨M, hM⟩ a b = Φ.map ⟨M', hM'⟩ a b := by
  subst h; rfl

/-- Point maps are invariant under equality of the index maps. -/
theorem PtMap.congr {X Y : Word (Option ι)} {M M' : Mat F.dim X Y} {hM : M ∈ F.homSpan X Y}
    {φ φ' : PIdx D X → PIdx D Y} (h : PtMap C M hM φ) (e : M = M') (eφ : φ = φ')
    (hM' : M' ∈ F.homSpan X Y) : PtMap C M' hM' φ' := by
  subst e eφ; exact h

/-- The identity maps opened points by the identity. -/
theorem ptMap_one (X : Word (Option ι)) : PtMap C (1 : Mat F.dim X X) (F.one_mem X) id := by
  intro x i
  rw [Φ.map_one, Matrix.one_mulVec]
  rfl

/-- Point maps compose. -/
theorem PtMap.comp {X Y Z : Word (Option ι)} {M : Mat F.dim X Y} {N : Mat F.dim Y Z}
    {hM : M ∈ F.homSpan X Y} {hN : N ∈ F.homSpan Y Z} {φ : PIdx D X → PIdx D Y} {ψ : PIdx D Y → PIdx D Z}
    (h₁ : PtMap C M hM φ) (h₂ : PtMap C N hN ψ) : PtMap C (N * M) (F.comp_mem hM hN) (ψ ∘ φ) := by
  intro x i
  have e := Φ.map_comp ⟨M, hM⟩ ⟨N, hN⟩ x x
  rw [e, ← Matrix.mulVec_mulVec, h₁ x i, h₂ x (φ i)]
  rfl

/-- Point maps tensor. -/
theorem PtMap.kron {X Y X' Y' : Word (Option ι)} {M : Mat F.dim X Y} {N : Mat F.dim X' Y'}
    {hM : M ∈ F.homSpan X Y} {hN : N ∈ F.homSpan X' Y'} {φ : PIdx D X → PIdx D Y}
    {ψ : PIdx D X' → PIdx D Y'} (h₁ : PtMap C M hM φ) (h₂ : PtMap C N hN ψ) :
    PtMap C (X := .tensor X X') (Y := .tensor Y Y') (M ⊗ₖ N) (F.tensor_mem hM hN) (Prod.map φ ψ) := by
  rintro x ⟨i, j⟩
  have e := Φ.j_natural ⟨M, hM⟩ ⟨N, hN⟩ x x x (ptW C X x i) (ptW C X' x j)
  rw [ptW_tensor]
  refine e.trans ?_
  rw [h₁ x i, h₂ x j]
  rfl

/-- **An invertible map acts on points by the inverse bijection.** -/
theorem PtMap.symm {X Y : Word (Option ι)} {M : Mat F.dim X Y} {N : Mat F.dim Y X}
    {hM : M ∈ F.homSpan X Y} (hN : N ∈ F.homSpan Y X) {e : PIdx D X ≃ PIdx D Y}
    (h : PtMap C M hM e) (hNM : N * M = 1) : PtMap C N hN e.symm := by
  intro x j
  have h1 := h x (e.symm j)
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1, Matrix.mulVec_mulVec, ← Φ.map_comp ⟨M, hM⟩ ⟨N, hN⟩ x x,
    map_congr' hNM _ (F.one_mem X) x x, Φ.map_one, Matrix.one_mulVec]

/-- The associator maps opened points by reassociation. -/
theorem ptMap_assoc (X Y Z : Word (Option ι)) :
    PtMap C (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)) :
        Mat F.dim (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)))
      (F.read_mem (.assoc X Y Z)) (Equiv.prodAssoc (PIdx D X) (PIdx D Y) (PIdx D Z)) := by
  rintro x ⟨⟨i, j⟩, k⟩
  exact Φ.J_assoc X Y Z x x x x (ptW C X x i) (ptW C Y x j) (ptW C Z x k)

/-- The inverse associator lies in the span. -/
theorem mem_assoc_symm (X Y Z : Word (Option ι)) :
    (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)).symm :
      Mat F.dim (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)) ∈
      F.homSpan (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z) := by
  rw [← ofEquiv_adj]; exact F.adjoint_mem (F.read_mem (.assoc X Y Z))

/-- The inverse associator maps opened points by reassociation. -/
theorem ptMap_assoc_symm (X Y Z : Word (Option ι)) :
    PtMap C (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)).symm :
        Mat F.dim (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z))
      (mem_assoc_symm X Y Z)
      (Equiv.prodAssoc (PIdx D X) (PIdx D Y) (PIdx D Z)).symm :=
  PtMap.symm (e := Equiv.prodAssoc (PIdx D X) (PIdx D Y) (PIdx D Z)) (mem_assoc_symm X Y Z)
    (ptMap_assoc X Y Z) (ofEquiv_symm_mul_self' _)

/-- The left unitor maps opened points by dropping the unit. -/
theorem ptMap_unitL (X : Word (Option ι)) :
    PtMap C (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit) : Mat F.dim (.tensor .empty X) X)
      (F.read_mem (.unitL X)) (Equiv.uniqueProd (PIdx D X) Unit) := by
  rintro x ⟨u, i⟩
  exact Φ.J_unitL X x x (ptW C X x i)

/-- The inverse left unitor lies in the span. -/
theorem mem_unitL_symm (X : Word (Option ι)) :
    (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit).symm : Mat F.dim X (.tensor .empty X)) ∈
      F.homSpan X (.tensor .empty X) := by
  rw [← ofEquiv_adj]; exact F.adjoint_mem (F.read_mem (.unitL X))

/-- The inverse left unitor maps opened points by adding the unit. -/
theorem ptMap_unitL_symm (X : Word (Option ι)) :
    PtMap C (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit).symm : Mat F.dim X (.tensor .empty X))
      (mem_unitL_symm X)
      (Equiv.uniqueProd (PIdx D X) Unit).symm :=
  PtMap.symm (e := Equiv.uniqueProd (PIdx D X) Unit) (mem_unitL_symm X) (ptMap_unitL X)
    (ofEquiv_symm_mul_self' _)

/-- The inverse right unitor lies in the span. -/
theorem mem_unitR_symm (X : Word (Option ι)) :
    (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit).symm : Mat F.dim X (.tensor X .empty)) ∈
      F.homSpan X (.tensor X .empty) := by
  rw [← ofEquiv_adj]; exact F.adjoint_mem (F.read_mem (.unitR X))

/-! ## The code maps on points -/

/-- A literal copy maps each opened point to its pair. -/
theorem ptMap_copy {copy : F.homSpan codeLetter (.tensor codeLetter codeLetter)} (h : CopyLiteral C copy) :
    PtMap (Y := .tensor codeLetter codeLetter) C copy.1 copy.2 (fun i => (i, i)) := by
  intro x i
  exact h x i

/-- A literal counit maps opened points to the unit. -/
theorem ptMap_counit {counit : F.homSpan codeLetter .empty} (h : CounitLiteral C counit) :
    PtMap (Y := .empty) C counit.1 counit.2 (fun _ => ()) := by
  intro x i
  exact h x i

/-- A literal code crossing maps opened points by swapping. -/
theorem ptMap_crossKK {crossKK : F.homSpan (.tensor codeLetter codeLetter) (.tensor codeLetter codeLetter)}
    (h : CrossKKLiteral C crossKK) :
    PtMap (X := .tensor codeLetter codeLetter) (Y := .tensor codeLetter codeLetter) C crossKK.1 crossKK.2
      Prod.swap := by
  rintro x ⟨i, j⟩
  exact h x i j

/-! ## The opened points are an orthonormal basis -/

/-- **The opened points span the fibre of the code letter**: every vector is the sum of its
components along the opened points. -/
theorem pv_complete (x : J₀) (v : Φ.Idx codeLetter x x → ℂ) :
    v = ∑ i, (∑ k, star (C.pv x i k) * v k) • C.pv x i := by
  classical
  let U : Matrix (Φ.Idx codeLetter x x) (Fin D) ℂ := Matrix.of fun k i => C.pv x i k
  have h1 : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← C.pv_orthonormal x i j]
    rfl
  have hcard : Fintype.card (Fin D) = Fintype.card (Φ.Idx codeLetter x x) := by
    rw [Fintype.card_fin, C.pv_card x]
  have h2 : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hcard).some).1 h1
  have hv : v = (U * Uᴴ) *ᵥ v := by rw [h2, Matrix.one_mulVec]
  conv_lhs => rw [hv]
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply]
  ring

/-- **The adjoint of the counit** sends the unit point to the sum of the opened points. -/
theorem cocounit_mulVec {counit : F.homSpan codeLetter .empty} (h : CounitLiteral C counit) (x : J₀) :
    Φ.map ⟨counit.1ᴴ, F.adjoint_mem counit.2⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1 = ∑ i, C.pv x i := by
  rw [pv_complete (C := C) x (Φ.map ⟨counit.1ᴴ, F.adjoint_mem counit.2⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ∑ k, star (C.pv x i k) *
      (Φ.map ⟨counit.1ᴴ, F.adjoint_mem counit.2⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1) k = 1 := by
    rw [Φ.map_adjoint counit x x]
    have e := congrFun (h x i) (Φ.unitPt x)
    simp only [Matrix.mulVec, dotProduct, Pi.single_eq_same] at e
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e' := congrArg star e
    rw [star_one, star_sum] at e'
    rw [← e']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', mul_comm]
  rw [hi, one_smul]

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
