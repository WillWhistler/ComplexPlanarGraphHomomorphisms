module

public import SymPlGH.Evaluation.Frames.FrameProduct
public import SymPlGH.Evaluation.Frames.KinWords
public import SymPlGH.Evaluation.Frames.CodeOpeningFamily

/-!
# The physical frame algebra in the copy coordinates of the code

See Lemma 13.19 and Theorem 13.16 (the coordinate rule: on this category all calculations can be made
faithfully with literal exchanges and coordinate COPY on abstract sets; in coordinates the frame is the
function algebra on all tuples, a special dagger Frobenius algebra).

A physical rule `D` of the literal code category, read in the copy coordinates `ι` of the code on
every letter (`physCopy M = ι_Yᴴ · D M · ι_X`), is a strict realization: it is multiplicative, monoidal,
compatible with adjoints, sends identities to identities and the coherence maps of the words to
those of the copy coordinates (`physCopy_comp`, `physCopy_tensor`, `physCopy_adjoint`, `physCopy_one`,
`physCopy_assoc`, `physCopy_unitL`, `physCopy_unitR`). Hence it carries special dagger Frobenius
algebras of the literal category to special dagger Frobenius algebras in the copy coordinates
(`physCopy_sdf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric CopyCoordinates
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section Reindex

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Placing a unit before the input is the unit tensored with the identity after the left unitor. -/
theorem insertLeftUnit_eq_kron (η : Matrix X Unit ℂ) :
    insertLeftUnit η = (η ⊗ₖ (1 : Matrix X X ℂ)) ⬝ (ofEquiv (Equiv.uniqueProd X Unit))ᴴ := by
  ext ⟨a, b⟩ i
  rw [Matrix.mul_apply, Finset.sum_eq_single ((), i)]
  · simp [insertLeftUnit, ofEquiv, conjTranspose_apply]
  · intro q _ hq
    obtain ⟨u, j⟩ := q
    have hj : j ≠ i := fun h => hq (by rw [h])
    simp [ofEquiv, conjTranspose_apply, Ne.symm hj]
  · simp

/-- Placing a unit after the input is the identity tensored with the unit after the right unitor. -/
theorem insertRightUnit_eq_kron (η : Matrix X Unit ℂ) :
    insertRightUnit η = ((1 : Matrix X X ℂ) ⊗ₖ η) ⬝ (ofEquiv (Equiv.prodUnique X Unit))ᴴ := by
  ext ⟨a, b⟩ i
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, ())]
  · simp [insertRightUnit, ofEquiv, conjTranspose_apply]
  · intro q _ hq
    obtain ⟨j, u⟩ := q
    have hj : j ≠ i := fun h => hq (by rw [h])
    simp [ofEquiv, conjTranspose_apply, Ne.symm hj]
  · simp

/-- Multiplying the first pair is the product tensored with the identity after the associator. -/
theorem multiplyFirstPair_eq_kron (m : Matrix X (X × X) ℂ) :
    multiplyFirstPair m = (m ⊗ₖ (1 : Matrix X X ℂ)) ⬝ (ofEquiv (Equiv.prodAssoc X X X))ᴴ := by
  ext ⟨a, b⟩ ⟨c, d, e⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((c, d), e)]
  · simp [multiplyFirstPair, ofEquiv, conjTranspose_apply]
  · intro q _ hq
    obtain ⟨⟨c', d'⟩, e'⟩ := q
    have hne : (c', d', e') ≠ (c, d, e) := fun h => hq (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    simp [ofEquiv, conjTranspose_apply, Ne.symm hne]
  · simp

end Reindex

section PartialTrace

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

/-- The coordinate cup `Σ_a e_a ⊗ e_a`. -/
def copyCup (A : Type) [Fintype A] [DecidableEq A] : Matrix (A × A) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- The coordinate cup on the first factor of `A ⊗ (A ⊗ V)`, read from `V`. -/
def copyCupOn (V : Type) [Fintype V] [DecidableEq V] : Matrix (A × (A × V)) V ℂ :=
  ofEquiv (Equiv.prodAssoc A A V) ⬝ ((copyCup A ⊗ₖ (1 : Matrix V V ℂ)) ⬝ (ofEquiv (Equiv.uniqueProd V Unit))ᴴ)

/-- The entries of the copy cup. -/
theorem copyCupOn_apply (a b : A) (v w : V) :
    copyCupOn (A := A) V (a, (b, v)) w = if a = b ∧ v = w then 1 else 0 := by
  rw [copyCupOn, Matrix.mul_apply, Finset.sum_eq_single ((a, b), v)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ((), w)]
    · simp only [ofEquiv, Matrix.of_apply, Equiv.prodAssoc_apply, ite_true, one_mul, kroneckerMap_apply,
        copyCup, conjTranspose_apply, Equiv.uniqueProd_apply, star_one]
      by_cases h1 : a = b <;> by_cases h2 : v = w <;> simp [h1, h2, Matrix.one_apply]
    · intro q _ hq
      obtain ⟨u, w'⟩ := q
      have hw : w' ≠ w := fun h => hq (by rw [h])
      simp [ofEquiv, conjTranspose_apply, Ne.symm hw]
    · simp
  · intro q _ hq
    obtain ⟨⟨a', b'⟩, v'⟩ := q
    have hne : ¬ ((a, (b, v)) = (a', (b', v'))) := fun h => hq (by
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2.1, h.2.2])
    simp only [ofEquiv, Matrix.of_apply, Equiv.prodAssoc_apply]
    simp [hne]
  · simp

/-- The adjoint copy cup followed by a map, entrywise. -/
theorem copyCupOn_adj_mul (G : Matrix (A × (A × V)) V ℂ) (v w : V) :
    ((copyCupOn (A := A) V)ᴴ ⬝ G) v w = ∑ a, G (a, (a, v)) w := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (a, v)]
  · rw [conjTranspose_apply, copyCupOn_apply]
    simp
  · intro q _ hq
    obtain ⟨b, u⟩ := q
    rw [conjTranspose_apply, copyCupOn_apply]
    have hne : ¬ (a = b ∧ u = v) := fun h => hq (by rw [← h.1, h.2])
    simp [hne]
  · simp

/-- `1 ⊗ₖ F` after the copy cup, entrywise. -/
theorem one_kron_mul_copyCupOn (F : Matrix (A × V) (A × V) ℂ) (a b : A) (u w : V) :
    (((1 : Matrix A A ℂ) ⊗ₖ F) ⬝ copyCupOn (A := A) V) (a, (b, u)) w = F (b, u) (a, w) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, (a, w))]
  · rw [kroneckerMap_apply, copyCupOn_apply]
    simp
  · intro q _ hq
    obtain ⟨a', b', u'⟩ := q
    rw [kroneckerMap_apply, copyCupOn_apply]
    by_cases h1 : a = a'
    · subst h1
      have hne : ¬ (a = b' ∧ u' = w) := fun h => hq (by rw [← h.1, h.2])
      simp [hne]
    · simp [Matrix.one_apply_ne h1]
  · simp

/-- **The partial trace over the first factor** read through the coordinate cup:
`(cup ⊗ 1)ᴴ (1 ⊗ F) (cup ⊗ 1) = Σ_a F(a, ·)(a, ·)`. -/
theorem copyCupOn_conj (F : Matrix (A × V) (A × V) ℂ) :
    (copyCupOn (A := A) V)ᴴ ⬝ (((1 : Matrix A A ℂ) ⊗ₖ F) ⬝ copyCupOn (A := A) V) =
      Matrix.of fun v w => ∑ a, F (a, v) (a, w) := by
  ext v w
  rw [copyCupOn_adj_mul, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => one_kron_mul_copyCupOn F a a v w

/-- Taking the trace of the partial trace over `A` gives the full trace. -/
theorem trace_partial (F : Matrix (A × V) (A × V) ℂ) :
    (Matrix.of fun v w => ∑ a, F (a, v) (a, w) : Matrix V V ℂ).trace = F.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

end PartialTrace

namespace CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  (B : CopyCoordinates Kin) {k : ℕ} {x₀ : Fin k}

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)
local notation "L[" w "]" => Word.Index (fun _ : Bool => B.k) w
local notation "J[" w "]" => Word.Index F₁.dim (physWord w)

/-- The code projection of a word fixes its code inclusion. -/
theorem codeWord_mul_iotaWord (w : Word Bool) :
    codeWord (Kin := Kin) w ⬝ B.iotaWord w = B.iotaWord w := by
  rw [← B.iotaWord_range, Matrix.mul_assoc, B.iotaWord_isometry, Matrix.mul_one]

/-- The adjoint code inclusion absorbs the code projection. -/
theorem iotaWord_adj_mul_codeWord (w : Word Bool) :
    (B.iotaWord w)ᴴ ⬝ codeWord (Kin := Kin) w = (B.iotaWord w)ᴴ := by
  rw [← B.iotaWord_range, ← Matrix.mul_assoc, B.iotaWord_isometry, Matrix.one_mul]

/-- **The realization of a generated literal map in the copy coordinates of the code.** -/
def physCopy (D : PhysicalRule Kin k x₀) {X Y : Word Bool} (M : Word.Mat (fun _ => k) X Y)
    (hM : M ∈ (Lit).homSpan X Y) : Matrix L[Y] L[X] ℂ :=
  (B.iotaWord Y)ᴴ ⬝ D.phys M hM ⬝ B.iotaWord X

variable (D : PhysicalRule Kin k x₀)

/-- The physical realization of a morphism of the span is its copy-coordinate form conjugated by
    the code inclusions of the two words. -/
theorem phys_eq_physCopy {X Y : Word Bool} (M : Word.Mat (fun _ => k) X Y) (hM : M ∈ (Lit).homSpan X Y) :
    D.phys M hM = B.iotaWord Y ⬝ B.physCopy D M hM ⬝ (B.iotaWord X)ᴴ := by
  rw [physCopy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.iotaWord_range, D.codeWord_mul_phys,
    Matrix.mul_assoc, B.iotaWord_range, D.phys_mul_codeWord]

/-- The copy-coordinate realization depends only on the morphism, not on the membership proof. -/
theorem physCopy_congr {X Y : Word Bool} {M M' : Word.Mat (fun _ => k) X Y} (h : M = M')
    (hM : M ∈ (Lit).homSpan X Y) (hM' : M' ∈ (Lit).homSpan X Y) :
    B.physCopy D M hM = B.physCopy D M' hM' := by
  subst h; rfl

/-- The copy-coordinate realization preserves composition. -/
theorem physCopy_comp {X Y Z : Word Bool} {M : Word.Mat (fun _ => k) X Y} {N : Word.Mat (fun _ => k) Y Z}
    (hM : M ∈ (Lit).homSpan X Y) (hN : N ∈ (Lit).homSpan Y Z) :
    B.physCopy D (N ⬝ M) ((Lit).comp_mem hM hN) = B.physCopy D N hN ⬝ B.physCopy D M hM := by
  have h1 : D.phys (N ⬝ M) ((Lit).comp_mem hM hN) = D.phys N hN ⬝ D.phys M hM := D.phys_comp hM hN
  have h2 : codeWord (Kin := Kin) Y ⬝ D.phys M hM = D.phys M hM := D.codeWord_mul_phys M hM
  have h3 : B.iotaWord Y ⬝ (B.iotaWord Y)ᴴ = codeWord (Kin := Kin) Y := B.iotaWord_range Y
  simp only [physCopy]
  rw [h1]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B.iotaWord Y) (B.iotaWord Y)ᴴ, h3, ← Matrix.mul_assoc (codeWord (Kin := Kin) Y), h2]

/-- The copy-coordinate realization preserves tensor products. -/
theorem physCopy_tensor {X Y Z W : Word Bool} {M : Word.Mat (fun _ => k) X Y} {N : Word.Mat (fun _ => k) Z W}
    (hM : M ∈ (Lit).homSpan X Y) (hN : N ∈ (Lit).homSpan Z W) :
    B.physCopy D (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) ((Lit).tensor_mem hM hN) =
      B.physCopy D M hM ⊗ₖ B.physCopy D N hN := by
  simp only [physCopy]
  rw [D.phys_tensor hM hN]
  change (B.iotaWord Y ⊗ₖ B.iotaWord W)ᴴ ⬝ (D.phys M hM ⊗ₖ D.phys N hN) ⬝ (B.iotaWord X ⊗ₖ B.iotaWord Z) = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The copy-coordinate realization preserves adjoints. -/
theorem physCopy_adjoint {X Y : Word Bool} {M : Word.Mat (fun _ => k) X Y} (hM : M ∈ (Lit).homSpan X Y) :
    B.physCopy D Mᴴ ((Lit).adjoint_mem hM) = (B.physCopy D M hM)ᴴ := by
  simp only [physCopy]
  rw [D.phys_adjoint hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- The copy-coordinate realization sends identities to identities. -/
theorem physCopy_one (X : Word Bool) :
    B.physCopy D (1 : Word.Mat (fun _ => k) X X) ((Lit).one_mem X) = 1 := by
  simp only [physCopy]
  rw [D.phys_one, B.iotaWord_adj_mul_codeWord, B.iotaWord_isometry]

/-- The copy-coordinate realization sends the associator to the associator. -/
theorem physCopy_assoc (X Y Z : Word Bool)
    (hM : (ofEquiv (Equiv.prodAssoc (Word.Index (fun _ : Bool => k) X) (Word.Index (fun _ : Bool => k) Y)
      (Word.Index (fun _ : Bool => k) Z)) : Word.Mat (fun _ => k)
      (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) ∈ (Lit).homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) :
    B.physCopy D _ hM = ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]) := by
  have h1 : D.phys _ hM = ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) ⬝
      codeWord (Kin := Kin) (.tensor (.tensor X Y) Z) := D.phys_assoc X Y Z hM
  have h2 := B.codeWord_mul_iotaWord (.tensor (.tensor X Y) Z)
  simp only [physCopy]
  rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, h2]
  have e : ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) ⬝ B.iotaWord (.tensor (.tensor X Y) Z) =
      B.iotaWord (.tensor X (.tensor Y Z)) ⬝ ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]) := by
    change ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) ⬝ ((B.iotaWord X ⊗ₖ B.iotaWord Y) ⊗ₖ B.iotaWord Z) =
      (B.iotaWord X ⊗ₖ (B.iotaWord Y ⊗ₖ B.iotaWord Z)) ⬝ ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z])
    rw [mul_ofEquiv, ofEquiv_mul]
    ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [mul_assoc]
  rw [e, ← Matrix.mul_assoc, B.iotaWord_isometry, Matrix.one_mul]

/-- The copy-coordinate realization sends the left unitor to the left unitor. -/
theorem physCopy_unitL (X : Word Bool)
    (hM : (ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Bool => k) X) Unit) :
      Word.Mat (fun _ => k) (.tensor .empty X) X) ∈ (Lit).homSpan (.tensor .empty X) X) :
    B.physCopy D _ hM = ofEquiv (Equiv.uniqueProd L[X] Unit) := by
  have h1 : D.phys _ hM = ofEquiv (Equiv.uniqueProd J[X] Unit) ⬝
      codeWord (Kin := Kin) (.tensor .empty X) := D.phys_unitL X hM
  have h2 := B.codeWord_mul_iotaWord (.tensor .empty X)
  simp only [physCopy]
  rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, h2]
  have e : ofEquiv (Equiv.uniqueProd J[X] Unit) ⬝ B.iotaWord (.tensor .empty X) =
      B.iotaWord X ⬝ ofEquiv (Equiv.uniqueProd L[X] Unit) := by
    change ofEquiv (Equiv.uniqueProd J[X] Unit) ⬝ ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.iotaWord X) =
      B.iotaWord X ⬝ ofEquiv (Equiv.uniqueProd L[X] Unit)
    rw [mul_ofEquiv, ofEquiv_mul]
    ext a ⟨⟨⟩, a'⟩
    simp
  rw [e, ← Matrix.mul_assoc, B.iotaWord_isometry, Matrix.one_mul]

/-- The copy-coordinate realization sends the right unitor to the right unitor. -/
theorem physCopy_unitR (X : Word Bool)
    (hM : (ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Bool => k) X) Unit) :
      Word.Mat (fun _ => k) (.tensor X .empty) X) ∈ (Lit).homSpan (.tensor X .empty) X) :
    B.physCopy D _ hM = ofEquiv (Equiv.prodUnique L[X] Unit) := by
  have h1 : D.phys _ hM = ofEquiv (Equiv.prodUnique J[X] Unit) ⬝
      codeWord (Kin := Kin) (.tensor X .empty) := D.phys_unitR X hM
  have h2 := B.codeWord_mul_iotaWord (.tensor X .empty)
  simp only [physCopy]
  rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, h2]
  have e : ofEquiv (Equiv.prodUnique J[X] Unit) ⬝ B.iotaWord (.tensor X .empty) =
      B.iotaWord X ⬝ ofEquiv (Equiv.prodUnique L[X] Unit) := by
    change ofEquiv (Equiv.prodUnique J[X] Unit) ⬝ (B.iotaWord X ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      B.iotaWord X ⬝ ofEquiv (Equiv.prodUnique L[X] Unit)
    rw [mul_ofEquiv, ofEquiv_mul]
    ext a ⟨a', ⟨⟩⟩
    simp
  rw [e, ← Matrix.mul_assoc, B.iotaWord_isometry, Matrix.one_mul]

/-- **The realization carries special dagger Frobenius algebras to special dagger Frobenius
algebras** in the copy coordinates: each law is an equation between composites of the product, the
unit, identities and coherence maps, which the realization preserves. -/
theorem physCopy_sdf {W : Word Bool} {m : Word.Mat (fun _ => k) (.tensor W W) W}
    {η : Word.Mat (fun _ => k) .empty W} {P : Word.Mat (fun _ => k) W W}
    (hm : m ∈ (Lit).homSpan (.tensor W W) W) (hη : η ∈ (Lit).homSpan .empty W)
    (hP : P ∈ (Lit).homSpan W W) (laws : SpecialDaggerFrobeniusMatrix m η P) :
    SpecialDaggerFrobeniusMatrix (B.physCopy D m hm) (B.physCopy D η hη) (B.physCopy D P hP) := by
  have h1 := (Lit).one_mem W
  have e1 : B.physCopy D _ h1 = 1 := B.physCopy_one D W
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the left unit
    have hUL := (Lit).unitL_mem W
    have hT := (Lit).tensor_mem hη h1
    have hA := (Lit).adjoint_mem hUL
    have hC := (Lit).comp_mem hA hT
    have hmC := (Lit).comp_mem hC hm
    have e2 : B.physCopy D _ hC = B.physCopy D _ hT ⬝ B.physCopy D _ hA := B.physCopy_comp D hA hT
    have e3 : B.physCopy D _ hT = B.physCopy D η hη ⊗ₖ B.physCopy D _ h1 := B.physCopy_tensor D hη h1
    have e4 : B.physCopy D _ hA = (B.physCopy D _ hUL)ᴴ := B.physCopy_adjoint D hUL
    have e5 : B.physCopy D _ hUL = ofEquiv (Equiv.uniqueProd L[W] Unit) := B.physCopy_unitL D W hUL
    have e6 : B.physCopy D _ hmC = B.physCopy D m hm ⬝ B.physCopy D _ hC := B.physCopy_comp D hC hm
    have e7 : B.physCopy D _ hmC = B.physCopy D P hP :=
      B.physCopy_congr D (by rw [← laws.leftUnit, insertLeftUnit_eq_kron]; rfl) hmC hP
    rw [insertLeftUnit_eq_kron, ← e7, e6, e2, e3, e4, e5, e1]
  · -- the right unit
    have hUR := (Lit).unitR_mem W
    have hT := (Lit).tensor_mem h1 hη
    have hA := (Lit).adjoint_mem hUR
    have hC := (Lit).comp_mem hA hT
    have hmC := (Lit).comp_mem hC hm
    have e2 : B.physCopy D _ hC = B.physCopy D _ hT ⬝ B.physCopy D _ hA := B.physCopy_comp D hA hT
    have e3 : B.physCopy D _ hT = B.physCopy D _ h1 ⊗ₖ B.physCopy D η hη := B.physCopy_tensor D h1 hη
    have e4 : B.physCopy D _ hA = (B.physCopy D _ hUR)ᴴ := B.physCopy_adjoint D hUR
    have e5 : B.physCopy D _ hUR = ofEquiv (Equiv.prodUnique L[W] Unit) := B.physCopy_unitR D W hUR
    have e6 : B.physCopy D _ hmC = B.physCopy D m hm ⬝ B.physCopy D _ hC := B.physCopy_comp D hC hm
    have e7 : B.physCopy D _ hmC = B.physCopy D P hP :=
      B.physCopy_congr D (by rw [← laws.rightUnit, insertRightUnit_eq_kron]; rfl) hmC hP
    rw [insertRightUnit_eq_kron, ← e7, e6, e2, e3, e4, e5, e1]
  · -- associativity
    have hα := (Lit).assoc_mem W W W
    have hT := (Lit).tensor_mem hm h1
    have hA := (Lit).adjoint_mem hα
    have hC := (Lit).comp_mem hA hT
    have hmC := (Lit).comp_mem hC hm
    have hT' := (Lit).tensor_mem h1 hm
    have hmC' := (Lit).comp_mem hT' hm
    have e2 : B.physCopy D _ hC = B.physCopy D _ hT ⬝ B.physCopy D _ hA := B.physCopy_comp D hA hT
    have e3 : B.physCopy D _ hT = B.physCopy D m hm ⊗ₖ B.physCopy D _ h1 := B.physCopy_tensor D hm h1
    have e4 : B.physCopy D _ hA = (B.physCopy D _ hα)ᴴ := B.physCopy_adjoint D hα
    have e5 : B.physCopy D _ hα = ofEquiv (Equiv.prodAssoc L[W] L[W] L[W]) := B.physCopy_assoc D W W W hα
    have e6 : B.physCopy D _ hmC = B.physCopy D m hm ⬝ B.physCopy D _ hC := B.physCopy_comp D hC hm
    have e6' : B.physCopy D _ hmC' = B.physCopy D m hm ⬝ B.physCopy D _ hT' := B.physCopy_comp D hT' hm
    have e3' : B.physCopy D _ hT' = B.physCopy D _ h1 ⊗ₖ B.physCopy D m hm := B.physCopy_tensor D h1 hm
    have e7 : B.physCopy D _ hmC = B.physCopy D _ hmC' :=
      B.physCopy_congr D (by
        have := laws.assoc
        rw [multiplyFirstPair_eq_kron] at this
        exact this) hmC hmC'
    rw [multiplyFirstPair_eq_kron]
    have e8 := e6.symm.trans (e7.trans e6')
    rw [e2, e3, e4, e5, e1, e3', e1] at e8
    exact e8
  · -- specialness
    have hA := (Lit).adjoint_mem hm
    have hmC := (Lit).comp_mem hA hm
    have e2 : B.physCopy D _ hmC = B.physCopy D m hm ⬝ B.physCopy D _ hA := B.physCopy_comp D hA hm
    have e3 : B.physCopy D _ hA = (B.physCopy D m hm)ᴴ := B.physCopy_adjoint D hm
    have e4 : B.physCopy D _ hmC = B.physCopy D P hP := B.physCopy_congr D laws.special hmC hP
    rw [← e3, ← e2, e4]
  · -- the Frobenius law
    have hα := (Lit).assoc_mem W W W
    have hT := (Lit).tensor_mem hm h1
    have hA := (Lit).adjoint_mem hα
    have hC := (Lit).comp_mem hA hT
    have hT' := (Lit).tensor_mem h1 hm
    have hT'A := (Lit).adjoint_mem hT'
    have hR := (Lit).comp_mem hT'A hC
    have hmA := (Lit).adjoint_mem hm
    have hL := (Lit).comp_mem hm hmA
    have e2 : B.physCopy D _ hC = B.physCopy D _ hT ⬝ B.physCopy D _ hA := B.physCopy_comp D hA hT
    have e3 : B.physCopy D _ hT = B.physCopy D m hm ⊗ₖ B.physCopy D _ h1 := B.physCopy_tensor D hm h1
    have e4 : B.physCopy D _ hA = (B.physCopy D _ hα)ᴴ := B.physCopy_adjoint D hα
    have e5 : B.physCopy D _ hα = ofEquiv (Equiv.prodAssoc L[W] L[W] L[W]) := B.physCopy_assoc D W W W hα
    have eR : B.physCopy D _ hR = B.physCopy D _ hC ⬝ B.physCopy D _ hT'A := B.physCopy_comp D hT'A hC
    have eR2 : B.physCopy D _ hT'A = (B.physCopy D _ hT')ᴴ := B.physCopy_adjoint D hT'
    have eR3 : B.physCopy D _ hT' = B.physCopy D _ h1 ⊗ₖ B.physCopy D m hm := B.physCopy_tensor D h1 hm
    have eL : B.physCopy D _ hL = B.physCopy D _ hmA ⬝ B.physCopy D m hm := B.physCopy_comp D hm hmA
    have eL2 : B.physCopy D _ hmA = (B.physCopy D m hm)ᴴ := B.physCopy_adjoint D hm
    have e7 : B.physCopy D _ hL = B.physCopy D _ hR :=
      B.physCopy_congr D (by
        have := laws.frobenius
        rw [multiplyFirstPair_eq_kron] at this
        exact this) hL hR
    rw [multiplyFirstPair_eq_kron]
    have e8 := eL.symm.trans (e7.trans eR)
    rw [eL2, e2, e3, e4, e5, e1, eR2, eR3, e1] at e8
    exact e8

end CopyCoordinates

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
