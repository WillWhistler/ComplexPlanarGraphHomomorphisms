module

public import SymPlGH.Paper.Section17StepsSlidingClosure

/-!
# Lemma 17.13: sliding, for the maps built from the building blocks

The maps of `𝒩 ⊗ Y` to `𝒩 ⊗ Y'` (`MapN A B`, matrices on `(list wire) ⊗ Y`) obtained from

* the maps `1 ⊗ f` with `f` structural (a map of carriers natural for every code), restricted to `𝒩`,
* the maps `atnum γ : 𝒩 ⊗ L → 𝒩`, `η ⊗ v ↦ η ι_γ(v)` (`atnumM`), and their adjoints,

by composition, by the tensor product over `𝒩` (`tensorN`: `(T ⊗ 1)(P_{𝒩Y}⁻¹ ⊗ 1)(1 ⊗ T')(P_{𝒩Y} ⊗ 1)`) and by
closures of strings of colour wires (`closureM`, the closed value `∑_y T(·, y)(·, y)` of Section 13.5) form the
class `Built`.

`sliding_maps` (Lemma 17.13): a map of `𝒩` to itself in this class is the multiplication by an element `ζ` of the
centre, and for every colour wire `c` the character of `ζ` is the same at two base points that `c` links.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- A map of `𝒩 ⊗ Y` to `𝒩 ⊗ Y'`, a matrix on the list wire tensor the wire. -/
abbrev MapN (A B : Wire F) : Type := Matrix (H × B.Y) (H × A.Y) ℂ

variable {F}

/-- The map with the elements `t`: `x ⊗ e_b ↦ ∑_a x t_{ab} ⊗ e_a`, its blocks the right multiplications. -/
def toMap {A B : Wire F} (t : B.Y → A.Y → H → ℂ) : MapN F s n A B :=
  Matrix.of fun p q => rightMulM m (t p.2 q.2) p.1 q.1

variable (F)

/-- The map `atnum γ : 𝒩 ⊗ L → 𝒩`, `η ⊗ v ↦ η ι_γ(v)` (Lemma 13.19(c)). -/
def atnumM (i : Fin (n + 2)) : MapN F s n (Wire.label F s) (Wire.unit F) :=
  Matrix.of fun p q => SymPlGH.Paper.NumberedWires.numberedBeta F s n i p.1 q

variable {F}

/-- **The tensor product over `𝒩`** of a map `T` of `𝒩 ⊗ Y₁` and a map `T'` of `𝒩 ⊗ Y₂`:
`T ⊗_𝒩 T' = (T ⊗ 1)(P_{𝒩Y₁}⁻¹ ⊗ 1)(1 ⊗ T')(P_{𝒩Y₁} ⊗ 1)` on `𝒩 ⊗ Y₁ ⊗ Y₂`, in entries. -/
def tensorN {A B A' B' : Wire F} (T : MapN F s n A B) (T' : MapN F s n A' B') :
    MapN F s n (A.tensor A') (B.tensor B') :=
  Matrix.of fun p q => ∑ h₁, ∑ c₁, T (p.1, p.2.1) (h₁, c₁) *
    ∑ y, ∑ h₂, ∑ h₃, (numPass F s n (A.P.pass s))ᴴ (h₁, c₁) (y, h₂) * T' (h₂, p.2.2) (h₃, q.2.2) *
      numPass F s n (A.P.pass s) (y, h₃) (q.1, q.2.1)

/-- **The closure** of a map of `𝒩 ⊗ Y` to itself: the closed value `∑_y T(·, y)(·, y)` (Lemma 13.23). -/
def closureM {L : Wire F} (T : MapN F s n L L) : MapN F s n (Wire.unit F) (Wire.unit F) :=
  Matrix.of fun p q => closedValue F s n T p.1 q.1

variable (F)

/-- **The maps of Lemma 17.13**: built from `1 ⊗ f` (`f` structural), `atnum γ` and its adjoint, by composition,
`⊗_𝒩` and closures of strings of colour wires. -/
inductive Built : (A B : Wire F) → MapN F s n A B → Prop
  | lift {A B : Wire F} (f : Matrix B.Y A.Y ℂ) (hf : CodeFamily.Carrier.Hom A.P B.P f) :
      Built A B (O ⊗ₖ f)
  | atnum (i : Fin (n + 2)) : Built (Wire.label F s) (Wire.unit F) (atnumM F s n i)
  | atnumAdj (i : Fin (n + 2)) : Built (Wire.unit F) (Wire.label F s) (atnumM F s n i)ᴴ
  | comp {A B C : Wire F} {T : MapN F s n A B} {T' : MapN F s n B C} :
      Built A B T → Built B C T' → Built A C (T' * T)
  | tensor {A B A' B' : Wire F} {T : MapN F s n A B} {T' : MapN F s n A' B'} :
      Built A B T → Built A' B' T' → Built (A.tensor A') (B.tensor B') (tensorN s n T T')
  | closure {L : Wire F} {T : MapN F s n L L} :
      Closable F L → Built L L T → Built (Wire.unit F) (Wire.unit F) (closureM s n T)

/-! ### The maps in coordinates -/

theorem rightMulM_smul' (r : ℂ) (w : H → ℂ) : rightMulM m (r • w) = r • rightMulM m w := by
  ext k' k
  simp only [rightMulM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem toMap_lift {A B : Wire F} (f : Matrix B.Y A.Y ℂ) : O ⊗ₖ f = toMap s n (liftT F s n f) := by
  ext ⟨k', a⟩ ⟨k, b⟩
  simp only [toMap, liftT, Matrix.of_apply, kroneckerMap_apply, rightMulM_smul', Matrix.smul_apply,
    smul_eq_mul]
  have e : rightMulM m (F.regularUnit s n) = O := SymPlGH.Paper.NumberedWires.rightMulM_unit_eq F s n
  rw [e]
  ring

theorem toMap_atnum (i : Fin (n + 2)) : atnumM F s n i = toMap s n (atnumT F s n i) := by
  ext ⟨k', u⟩ ⟨k, v⟩
  simp only [atnumM, toMap, atnumT, Matrix.of_apply, SymPlGH.Paper.NumberedWires.numberedBeta_apply,
    rightImage_eq]

theorem toMap_atnumAdj (i : Fin (n + 2)) : (atnumM F s n i)ᴴ = toMap s n (atnumAdjT F s n i) := by
  ext ⟨k', v⟩ ⟨k, u⟩
  have h := congrFun (congrFun (SymPlGH.Paper.NumberedWires.rightImage_hermitian F s n v i) k') k
  simp only [Matrix.conjTranspose_apply, rightImage_eq] at h
  simp only [Matrix.conjTranspose_apply, atnumM, toMap, atnumAdjT, Matrix.of_apply,
    SymPlGH.Paper.NumberedWires.numberedBeta_apply, rightImage_eq]
  exact h

theorem toMap_comp {A B C : Wire F} (t : B.Y → A.Y → H → ℂ) (t' : C.Y → B.Y → H → ℂ) :
    toMap s n t' * toMap s n t = toMap s n (compT F s n t t') := by
  ext ⟨k', a⟩ ⟨k, b⟩
  simp only [toMap, compT, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, rightMulM_sum',
    Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← rightMulM_mul_rightMulM, Matrix.mul_apply]

theorem toMap_closure {L : Wire F} (t : L.Y → L.Y → H → ℂ) :
    closureM s n (toMap s n t) = toMap s n (closureT s n t) := by
  ext ⟨k', u⟩ ⟨k, v⟩
  simp only [closureM, closedValue, toMap, closureT, Matrix.of_apply, rightMulM_sum', Matrix.sum_apply]

/-- `prod (O z) v = prod z v`. -/
theorem prod_O_left (z v : H → ℂ) : prod F s n (O *ᵥ z) v = prod F s n z v := by
  rw [← rightMulM_mulVec_eq_prod, ← rightMulM_mulVec_eq_prod, Matrix.mulVec_mulVec,
    rightMulM_regularProjection]

/-- `passVec a y (O z) = passVec a y z`. -/
theorem pv_O (A : Wire F) (a y : A.Y) (z : H → ℂ) : A.pv s n a y (O *ᵥ z) = A.pv s n a y z := by
  have M : (numPass F s n (A.P.pass s))ᴴ * ((1 : Matrix A.Y A.Y ℂ) ⊗ₖ O) = (numPass F s n (A.P.pass s))ᴴ := by
    unfold numPass projectedMatrixPassage
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      F.regularProjection_adjoint s n, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      F.regularProjection_idem s n]
  have e : ∀ t j, ∑ h, (numPass F s n (A.P.pass s))ᴴ (t, a) (y, h) * O h j =
      (numPass F s n (A.P.pass s))ᴴ (t, a) (y, j) := by
    intro t j
    have e := congrFun (congrFun M (t, a)) (y, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [← e, Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp [hb]
    · simp
  funext t
  simp only [Wire.pv, passVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e t j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {F}

/-- The block `(e_c^* ⊗ 1) P_{𝒩Y}⁻¹ (e_y ⊗ ·)` of the passage back through `Y`. -/
def pvM (A : Wire F) (c y : A.Y) : Matrix H H ℂ :=
  Matrix.of fun h₁ h₂ => (numPass F s n (A.P.pass s))ᴴ (h₁, c) (y, h₂)

/-- The block of the passage of `𝒩` through `Y`. -/
def fwM (A : Wire F) (b y : A.Y) : Matrix H H ℂ :=
  Matrix.of fun h₃ h' => numPass F s n (A.P.pass s) (y, h₃) (h', b)

variable (F)

theorem pvM_mulVec (A : Wire F) (c y : A.Y) (z : H → ℂ) : pvM s n A c y *ᵥ z = A.pv s n c y z := rfl

theorem pvM_rightMulM (A : Wire F) (c y : A.Y) {v : H → ℂ} (hv : InN F s n v) :
    pvM s n A c y * rightMulM m v = ∑ d, rightMulM m (A.pv s n c d v) * pvM s n A d y := by
  refine mat_ext_mulVec F s n fun z => ?_
  rw [← Matrix.mulVec_mulVec, rightMulM_mulVec_eq_prod, pvM_mulVec, Matrix.sum_mulVec]
  simp only [← Matrix.mulVec_mulVec, pvM_mulVec, rightMulM_mulVec_eq_prod]
  rw [← prod_O_left]
  refine (passVec_mul F s n A.P c y (z := v) (x := O *ᵥ z) (by
    show O *ᵥ (O *ᵥ z) = O *ᵥ z
    rw [Matrix.mulVec_mulVec, F.regularProjection_idem s n]) hv).trans ?_
  exact Finset.sum_congr rfl fun x _ => by
    rw [show passVec F s n (A.P.pass s) x y (O *ᵥ z) = passVec F s n (A.P.pass s) x y z from pv_O F s n A x y z]

theorem sum_pvM_fwM (A : Wire F) (d b : A.Y) :
    ∑ y, pvM s n A d y * fwM s n A b y = if d = b then O else 0 := by
  have u := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n A.P).2.1
  ext h₁ h'
  have e := congrFun (congrFun u (h₁, d)) (h', b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
  simp only [Matrix.sum_apply, pvM, fwM, Matrix.mul_apply, Matrix.of_apply]
  have e' : (∑ y, ∑ h₂, (numPass F s n (A.P.pass s))ᴴ (h₁, d) (y, h₂) * numPass F s n (A.P.pass s) (y, h₂) (h', b)) =
      O h₁ h' * (if d = b then 1 else 0) := e
  rw [e']
  by_cases hdb : d = b
  · subst hdb; simp
  · simp [hdb]

theorem toMap_tensor {A B A' B' : Wire F} (t : B.Y → A.Y → H → ℂ) (t' : B'.Y → A'.Y → H → ℂ)
    (hN' : ∀ a b, InN F s n (t' a b)) :
    tensorN s n (toMap s n t) (toMap s n t') = toMap s n (tensorT s n t t') := by
  have inner : ∀ (c₁ : A.Y) (b₁ : A.Y) (v : H → ℂ), InN F s n v → ∀ h₁ h',
      ∑ y, ∑ h₂, ∑ h₃, (numPass F s n (A.P.pass s))ᴴ (h₁, c₁) (y, h₂) * rightMulM m v h₂ h₃ *
        numPass F s n (A.P.pass s) (y, h₃) (h', b₁) = rightMulM m (A.pv s n c₁ b₁ v) h₁ h' := by
    intro c₁ b₁ v hv h₁ h'
    have e : ∑ y, pvM s n A c₁ y * rightMulM m v * fwM s n A b₁ y = rightMulM m (A.pv s n c₁ b₁ v) := by
      simp only [pvM_rightMulM F s n A _ _ hv]
      simp only [Matrix.sum_mul, Matrix.mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Matrix.mul_sum, sum_pvM_fwM]
      rw [Finset.sum_eq_single b₁]
      · simp [rightMulM_regularProjection]
      · intro d _ hd; simp [hd]
      · simp
    have e' := congrFun (congrFun e h₁) h'
    rw [Matrix.sum_apply] at e'
    rw [← e']
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [pvM, fwM, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  ext ⟨k', a₁, a₂⟩ ⟨k, b₁, b₂⟩
  simp only [tensorN, toMap, tensorT, Matrix.of_apply]
  simp only [inner _ _ _ (hN' _ _)]
  simp only [rightMulM_sum', Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← rightMulM_mul_rightMulM, Matrix.mul_apply]

/-- **Every map of the class has elements with the two properties.** -/
theorem built_good (full : Fintype.card (F.X s) = n + 2) {A B : Wire F} {T : MapN F s n A B}
    (h : Built F s n A B T) : ∃ t, Good F s n A B t ∧ T = toMap s n t := by
  induction h with
  | lift f hf => exact ⟨_, good_lift F s n _ _ f hf, toMap_lift F s n f⟩
  | atnum i => exact ⟨_, good_atnum F s n full i, toMap_atnum F s n i⟩
  | atnumAdj i => exact ⟨_, good_atnumAdj F s n full i, toMap_atnumAdj F s n i⟩
  | comp _ _ ih ih' =>
    obtain ⟨t, ht, rfl⟩ := ih
    obtain ⟨t', ht', rfl⟩ := ih'
    exact ⟨_, good_comp F s n ht ht', toMap_comp F s n t t'⟩
  | tensor _ _ ih ih' =>
    obtain ⟨t, ht, rfl⟩ := ih
    obtain ⟨t', ht', rfl⟩ := ih'
    exact ⟨_, good_tensor F s n ht ht', toMap_tensor F s n t t' ht'.1⟩
  | closure hL _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact ⟨_, good_closure F s n hL ht, toMap_closure F s n t⟩

end SymPlGH.Paper.Section17Steps
