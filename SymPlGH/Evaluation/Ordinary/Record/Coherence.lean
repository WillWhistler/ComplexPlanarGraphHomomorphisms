module

public import SymPlGH.Evaluation.Ordinary.Record.FibreMatrix

/-!
# The Kronecker embedding of a concatenation

Lemma 17.27,
Lemma 17.16 (the tensor structure `J`, natural, associative and unital).

The Kronecker embedding of a concatenation `u ++ u'`, read through the generated splitting of
its word and `J`, is the relative tensor product of the embeddings of `u` and `u'`
(`kron_append`): at labels `a, b, c` and vectors `ξ` of `u` at `(a, b)` and `η` of `u'` at
`(b, c)`, the Kronecker coordinates of `J(ξ ⊗ η)` are the products of those of `ξ` and `η`.
The proof is by induction on `u`, with the associativity of `J` at each letter and its
unitality (`FibreUnits`) at the empty list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

/-- **Unitality of the tensor structure** (Lemma 17.16, the unit `k^{J₀}`): a unit vector of the
unit fibre at every label, and `F'(λ_X) J(1_a ⊗ x) = x`. -/
structure FibreUnits where
  /-- The unit vector of the unit fibre at each label. -/
  unitPt : ∀ b, Φ.Idx .empty b b
  /-- `J` is unital on the left. -/
  unitL : ∀ (X : Word L) a c (x : Φ.Idx X a c → ℂ),
    Φ.map ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.unitL_mem X⟩ a c *ᵥ
      (Φ.J .empty X a c *ᵥ relTensorVec a (Pi.single (unitPt a) 1) x) = x

variable {n : ℕ} (σ : Fin n → L)

/-- Appending to the empty word is the left unit equivalence. -/
theorem appendEquiv'_nil (u' : List (Fin n)) :
    appendEquiv' F σ [] u' = (Equiv.uniqueProd (Index F.dim (ofList σ u')) Unit).symm := by
  refine Equiv.ext fun x => Prod.ext rfl ?_
  change wordEquiv F σ u' ((wordEquiv F σ u').symm x) = x
  exact Equiv.apply_symm_apply _ _

/-- The generated joining of the words of two lists into the word of their concatenation. -/
def appInv (u u' : List (Fin n)) :
    F.homSpan (.tensor (ofList σ u) (ofList σ u')) (ofList σ (u ++ u')) :=
  ⟨ofEquiv (appendEquiv' F σ u u').symm, F.ofEquiv_mem_symm (appendIso_mem F σ u u')⟩

/-- The Kronecker embedding at fixed labels. -/
def kronAt (w : List (Fin n)) (a c : J₀) :
    Matrix (WordIdx (pdim Φ σ) w) (Φ.Idx (ofList σ w) a c) ℂ :=
  fun s y => kron Φ σ w s ⟨(a, c), y⟩

/-- The relative tensor product with a fixed second vector, as a matrix. -/
def relMat {X Y : Word L} {a c : J₀} (b : J₀) (η : Φ.Idx Y b c → ℂ) :
    Matrix (RelIdx Φ X Y a c) (Φ.Idx X a b) ℂ :=
  fun q y => if h : q.1 = b then (if h ▸ q.2.1 = y then η (h ▸ q.2.2) else 0) else 0

/-- The relative tensor of two vectors is the Kronecker embedding applied to them. -/
theorem relTensorVec_eq_mulVec {X Y : Word L} {a c : J₀} (b : J₀) (ξ : Φ.Idx X a b → ℂ)
    (η : Φ.Idx Y b c → ℂ) :
    relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b ξ η =
      relMat Φ b η *ᵥ ξ := by
  funext ⟨b', y, z⟩
  by_cases h : b' = b
  · subst h
    simp [relTensorVec, relMat, mulVec, dotProduct, mul_comm]
  · simp [relTensorVec, relMat, h, mulVec, dotProduct]

/-- Two linear functionals agreeing on the columns of a unitary agree. -/
theorem dotProduct_eq_of_unitary_cols {m k : Type} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k]
    (J : Matrix m k ℂ) (hJ : J * Jᴴ = 1) (α β : m → ℂ)
    (h : ∀ q, α ⬝ᵥ (J *ᵥ Pi.single q 1) = β ⬝ᵥ (J *ᵥ Pi.single q 1)) (ξ : m → ℂ) :
    α ⬝ᵥ ξ = β ⬝ᵥ ξ := by
  have hv : α ᵥ* J = β ᵥ* J := by
    funext q
    have := h q
    rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one,
      mul_one] at this
    exact this
  have : α = β := by
    calc α = α ᵥ* (J * Jᴴ) := by rw [hJ, vecMul_one]
      _ = (α ᵥ* J) ᵥ* Jᴴ := (vecMul_vecMul _ _ _).symm
      _ = (β ᵥ* J) ᵥ* Jᴴ := by rw [hv]
      _ = β := by rw [vecMul_vecMul, hJ, vecMul_one]
  rw [this]

/-- The Kronecker embedding of `x :: v` at fixed labels. -/
theorem kronAt_cons (x : Fin n) (v : List (Fin n)) (a c : J₀) :
    kronAt Φ σ (x :: v) a c =
      (Matrix.of fun s (r : RelIdx Φ (.letter (σ x)) (ofList σ v) a c) =>
        kronRel Φ σ x v s ⟨(a, c), r⟩) * (Φ.J (.letter (σ x)) (ofList σ v) a c)ᴴ := by
  ext s y
  simp only [kronAt, kron, Matrix.mul_apply, Matrix.conjTranspose_apply, BD, Matrix.of_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (a, c)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [blockDiagonal'_apply_eq]
    rfl
  · intro p _ hp
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hp), star_zero, mul_zero]
  · simp

/-- The Kronecker coordinates of `J(e_i ⊗ ζ)` on `x :: v`. -/
theorem kronAt_cons_J (x : Fin n) (v : List (Fin n)) (a b c : J₀) (i : Φ.Idx (.letter (σ x)) a b)
    (ζ : Φ.Idx (ofList σ v) b c → ℂ) (t : Fin (pdim Φ σ x)) (s : WordIdx (pdim Φ σ) v) :
    (kronAt Φ σ (x :: v) a c *ᵥ (Φ.J (.letter (σ x)) (ofList σ v) a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx (.letter (σ x)) a m) (I₂ := fun m => Φ.Idx (ofList σ v) m c)
          b (Pi.single i 1) ζ)) (t, s) =
      letterCol Φ σ x a b t i * (kronAt Φ σ v b c *ᵥ ζ) s := by
  rw [kronAt_cons, Matrix.mulVec_mulVec, Matrix.mul_assoc, (Φ.j_unitary _ _ a c).1,
    Matrix.mul_one]
  simp only [mulVec, dotProduct, Matrix.of_apply, kronRel, relTensorVec, Fintype.sum_sigma,
    Fintype.sum_prod_type, kronAt]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceDIte]
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Pi.single_eq_same]
      ring
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Pi.single_eq_of_ne hi', zero_mul, mul_zero]
    · simp
  · intro b' _ hb'
    simp [hb']
  · simp

/-- The joining of `x :: w` and `u'` is the joining of `w` and `u'` after the associator. -/
theorem appInv_cons (x : Fin n) (w u' : List (Fin n)) :
    (appInv (F := F) σ (x :: w) u').1 =
      ((1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (appInv (F := F) σ w u').1) *
        ofEquiv (Equiv.prodAssoc (Index F.dim (.letter (σ x))) (Index F.dim (ofList σ w))
          (Index F.dim (ofList σ u'))) := by
  change ofEquiv (appendEquiv' F σ (x :: w) u').symm = _
  have e : (appendEquiv' F σ (x :: w) u').symm =
      (Equiv.prodAssoc (Index F.dim (.letter (σ x))) (Index F.dim (ofList σ w))
          (Index F.dim (ofList σ u'))).trans
        (Equiv.prodCongr (Equiv.refl (Index F.dim (.letter (σ x)))) (appendEquiv' F σ w u').symm) :=
    Equiv.ext fun _ => rfl
  rw [e, ← ofEquiv_trans, ← ofEquiv_prod, ofEquiv_refl]
  rfl

/-- The inverse append equivalence on `x :: w`. -/
theorem appendEquiv_cons_symm (x : Fin n) (w u' : List (Fin n)) (t : Fin (pdim Φ σ x))
    (s₁ : WordIdx (pdim Φ σ) w) (s' : WordIdx (pdim Φ σ) u') :
    (appendEquiv (pdim Φ σ) (x :: w) u').symm ((t, s₁), s') =
      (t, (appendEquiv (pdim Φ σ) w u').symm (s₁, s')) := by
  apply (appendEquiv (pdim Φ σ) (x :: w) u').injective
  rw [Equiv.apply_symm_apply, appendEquiv_cons_apply, Equiv.apply_symm_apply]

/-- **The Kronecker embedding of a concatenation** (Lemma 17.27): through the generated joining
and `J`, the Kronecker coordinates of `ξ ⊗ e_z` are the products of those of `ξ` and `e_z`. -/
theorem kron_append (U : FibreUnits Φ) : ∀ (u u' : List (Fin n)) (a b c : J₀)
    (ξ : Φ.Idx (ofList σ u) a b → ℂ) (z : Φ.Idx (ofList σ u') b c) (s : WordIdx (pdim Φ σ) u)
    (s' : WordIdx (pdim Φ σ) u'),
    (kronAt Φ σ (u ++ u') a c *ᵥ (Φ.map (appInv σ u u') a c *ᵥ
        (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m) (I₂ := fun m => Φ.Idx (ofList σ u') m c)
            b ξ (Pi.single z 1)))) ((appendEquiv (pdim Φ σ) u u').symm (s, s')) =
      (kronAt Φ σ u a b *ᵥ ξ) s * kronAt Φ σ u' b c s' z
  | [], u', a, b, c, ξ, z, s, s' => by
    have hidx : (appendEquiv (pdim Φ σ) [] u').symm (s, s') = s' := rfl
    rw [hidx]
    by_cases hab : a = b
    · subst hab
      have hξ : ξ = ξ (U.unitPt a) • Pi.single (U.unitPt a) 1 := by
        funext e
        obtain rfl : e = U.unitPt a := (unit_subsingleton Φ a a).elim e _
        simp
      have happ : appInv (F := F) σ [] u' =
          ⟨ofEquiv (Equiv.uniqueProd (Index F.dim (ofList σ u')) Unit), F.unitL_mem _⟩ :=
        Subtype.ext (by
          change ofEquiv (appendEquiv' F σ [] u').symm = _
          rw [appendEquiv'_nil, Equiv.symm_symm])
      have hsum : (kronAt Φ σ [] a a *ᵥ ξ) s = ξ (U.unitPt a) := by
        rw [hξ, Matrix.mulVec_smul, mulVec_single_one]
        simp [kronAt, kron]
      have hv : Φ.map (appInv (F := F) σ [] u') a c *ᵥ (Φ.J (ofList σ []) (ofList σ u') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList σ []) a m)
            (I₂ := fun m => Φ.Idx (ofList σ u') m c) a ξ (Pi.single z 1)) =
          ξ (U.unitPt a) • Pi.single z 1 := by
        rw [happ]
        conv_lhs => rw [hξ]
        rw [relTensorVec_eq_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          ← relTensorVec_eq_mulVec]
        exact congrArg (ξ (U.unitPt a) • ·) (U.unitL (ofList σ u') a c (Pi.single z 1))
      rw [hsum, hv, Matrix.mulVec_smul, mulVec_single_one]
      rfl
    · have hzero : relTensorVec (I₁ := fun m => Φ.Idx (ofList σ []) a m)
          (I₂ := fun m => Φ.Idx (ofList σ u') m c) b ξ (Pi.single z 1) = 0 := by
        funext ⟨b', e, y⟩
        have hb : b' ≠ b := fun h => hab ((unit_eq_of_idx Φ e).trans h)
        simp [relTensorVec, hb]
      have : IsEmpty (Φ.Idx .empty a b) := ⟨fun e => hab (unit_eq_of_idx Φ e)⟩
      have hrhs : (kronAt Φ σ [] a b *ᵥ ξ) s = 0 := by
        simp [Matrix.mulVec, dotProduct]
      rw [hzero, hrhs, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_mul]
      rfl
  | x :: w, u', a, b, c, ξ, z, s, s' => by
    obtain ⟨t, s₁⟩ := s
    rw [appendEquiv_cons_symm]
    set idx : WordIdx (pdim Φ σ) (x :: (w ++ u')) := (t, (appendEquiv (pdim Φ σ) w u').symm (s₁, s'))
    set K := kronAt Φ σ (x :: w ++ u') a c
    set M := Φ.map (appInv (F := F) σ (x :: w) u') a c
    set JJ := Φ.J (ofList σ (x :: w)) (ofList σ u') a c
    set R : Matrix _ (Φ.Idx (ofList σ (x :: w)) a b) ℂ := relMat Φ (X := ofList σ (x :: w))
      (Y := ofList σ u') (a := a) (c := c) b (Pi.single z 1)
    have lhs_eq : ∀ ξ' : Φ.Idx (ofList σ (x :: w)) a b → ℂ,
        (K *ᵥ (M *ᵥ (JJ *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (ofList σ (x :: w)) a m)
          (I₂ := fun m => Φ.Idx (ofList σ u') m c) b ξ' (Pi.single z 1)))) idx =
        (fun k => (K * M * JJ * R) idx k) ⬝ᵥ ξ' := by
      intro ξ'
      rw [relTensorVec_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rfl
    have rhs_eq : ∀ ξ' : Φ.Idx (ofList σ (x :: w)) a b → ℂ,
        (kronAt Φ σ (x :: w) a b *ᵥ ξ') (t, s₁) * kronAt Φ σ u' b c s' z =
        (fun k => kronAt Φ σ (x :: w) a b (t, s₁) k * kronAt Φ σ u' b c s' z) ⬝ᵥ ξ' := by
      intro ξ'
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [lhs_eq, rhs_eq]
    refine dotProduct_eq_of_unitary_cols (Φ.J (.letter (σ x)) (ofList σ w) a b)
      (Φ.j_unitary _ _ a b).2 _ _ (fun ⟨b', i, j⟩ => ?_) ξ
    rw [← lhs_eq, ← rhs_eq, ← relTensorVec_single]
    let A : F.homSpan (.tensor (.tensor (.letter (σ x)) (ofList σ w)) (ofList σ u'))
        (.tensor (.letter (σ x)) (.tensor (ofList σ w) (ofList σ u'))) :=
      ⟨ofEquiv (Equiv.prodAssoc (Index F.dim (.letter (σ x))) (Index F.dim (ofList σ w))
        (Index F.dim (ofList σ u'))), F.assoc_mem _ _ _⟩
    let B : F.homSpan (.tensor (.letter (σ x)) (.tensor (ofList σ w) (ofList σ u')))
        (.tensor (.letter (σ x)) (ofList σ (w ++ u'))) :=
      ⟨(1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (appInv (F := F) σ w u').1,
        F.tensor_mem (F.one_mem _) (appInv (F := F) σ w u').2⟩
    have hsplit : M = Φ.map B a c * Φ.map A a c := by
      rw [← Φ.map_comp]
      exact congrArg (fun g => Φ.map g a c) (Subtype.ext (appInv_cons σ x w u'))
    have hassoc := Φ.J_assoc (.letter (σ x)) (ofList σ w) (ofList σ u') a b' b c
      (Pi.single i 1) (Pi.single j 1) (Pi.single z 1)
    have hnat := Φ.j_natural ⟨1, F.one_mem (.letter (σ x))⟩ (appInv (F := F) σ w u') a c b'
      (Pi.single i 1) (Φ.J (ofList σ w) (ofList σ u') b' c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx (ofList σ w) b' m)
          (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single j 1) (Pi.single z 1))
    rw [Φ.map_one, Matrix.one_mulVec] at hnat
    rw [hsplit, ← Matrix.mulVec_mulVec]
    erw [hassoc, hnat, kronAt_cons_J, kronAt_cons_J,
      kron_append U w u' b' b c (Pi.single j 1) z s₁ s']
    ring

end SymPlGH.Evaluation.Ordinary.TypedRecord
