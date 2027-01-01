module

public import SymPlGH.Evaluation.Odd.Record.Words

/-!
# Plane expressions, the reference tree and the labelled record

Lemma 13.25 (in the reference tree, for a closed expression of value `z` the resulting
map is `z m` and precomposition with `σ` gives `z I`, and every central character reads the whole
value), Lemma 13.27 (the slot variables of a reference edge), Section 15 (summing
over the slot variables restores the identity on every segment, summing over the
reader positions restores it on every pair (Lemma 15.17), the reference tree returns `Z I`, and
`ζ_α(h Z) = Z`) and Lemma 15.18.

A plane expression is built from coupons, identities, readers, composition and tensor
product (`Expr`); its value is the composite matrix (`Expr.value`). With the regular summand
`R` (coordinates `Λ`, product `m`, unit `η`) and the passages through the letters, the reference
tree of an expression (`Expr.refValue`, a map `E F(dom) → F(cod)`) is built by the two rules of
Lemma 13.25 (`compNode`, `tensorNode`) from the completed coupons; it is the completion of the
value (`refValue_eq_completion`).

The record labels (`Expr.Labels`) are a slot permutation `g` on the reference edge of every
node, and a slot of the sort of the letter at every reader. The term at fixed labels
(`Expr.term`) is the reference tree with the resolution `Π_g = π_g^* π_g` of the outer bimodule
`E` Lemma 13.27 inserted on every edge and the reader `Θ_i` at every reader: a composite of
resolved blocks with no internal sum. Since `∑_g Π_g = I` and `∑_i Θ_i = I`, the terms sum to the
reference tree (`sum_term`). For a closed expression of value `z` the reference tree is `z m`
(`refValue_closed`); reading it at `σ(h) = m^*(h)` and `ζ_α` gives `z ζ_α(m m^* h) = z ζ_α(h) = z`
(`record_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {dim : Fin n → ℕ}

/-- The coupon signature: coupon types with their input and output words. -/
structure CouponSignature (n : ℕ) where
  coupons : ℕ
  input : Fin coupons → List (Fin n)
  output : Fin coupons → List (Fin n)

/-- **Plane expressions** from `dom` to `cod`: coupons, identities, readers (on one letter),
composition (`comp f g` is `f` then `g`) and tensor product. -/
inductive Expr (S : CouponSignature n) : List (Fin n) → List (Fin n) → Type
  | coupon (k : Fin S.coupons) : Expr S (S.input k) (S.output k)
  | id (w : List (Fin n)) : Expr S w w
  | read (a : Fin n) : Expr S [a] [a]
  | comp {u v w : List (Fin n)} : Expr S u v → Expr S v w → Expr S u w
  | tensor {u v u' v' : List (Fin n)} : Expr S u v → Expr S u' v' → Expr S (u ++ u') (v ++ v')

namespace Expr

variable {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜]

/-- The value of an expression: the composite matrix (rows at the output word). -/
def value (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) :
    ∀ {u v : List (Fin n)}, Expr S u v → Matrix (WordIdx dim v) (WordIdx dim u) 𝕜
  | _, _, coupon k => mat k
  | _, _, id _ => 1
  | _, _, read _ => 1
  | _, _, comp f g => value dim mat g * value dim mat f
  | _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g =>
      (value dim mat f ⊗ₖ value dim mat g).submatrix (appendEquiv dim v v') (appendEquiv dim u u')

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The reference tree of an expression** (Lemma 13.25): completed coupons, the composition
rule and the tensor rule. -/
def refValue (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) :
    ∀ {u v : List (Fin n)}, Expr S u v →
      Matrix (Λ × WordIdx dim v) ((Λ × Λ) × WordIdx dim u) 𝕜
  | _, _, coupon k => completion A (wordPassage P (S.input k)) (wordPassage P (S.output k)) (mat k)
  | _, _, id w => completion A (wordPassage P w) (wordPassage P w) 1
  | _, _, read a => completion A (wordPassage P [a]) (wordPassage P [a]) 1
  | _, _, comp f g => compNode A (refValue A dim P mat g) (refValue A dim P mat f)
  | _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g =>
      (tensorNode A (wordPassage P u) (refValue A dim P mat f) (refValue A dim P mat g)).submatrix
        (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))

end Expr

section Reindex

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y Y₂ V V₂ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₂] [DecidableEq Y₂]
  [Fintype V] [DecidableEq V] [Fintype V₂] [DecidableEq V₂]

omit [DecidableEq Λ] in
/-- Taking a submatrix commutes with finite sums. -/
theorem submatrix_finset_sum {ι m m' k k' : Type} (s : Finset ι) (f : ι → Matrix m k 𝕜)
    (r : m' → m) (c : k' → k) : (∑ i ∈ s, f i).submatrix r c = ∑ i ∈ s, (f i).submatrix r c := by
  ext a b
  simp [Matrix.sum_apply]

/-- Completion commutes with reindexing the carriers by equivalences that carry the
passages. -/
theorem completion_submatrix (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (PY₂ : RefPassage Λ Y₂ 𝕜) (PV₂ : RefPassage Λ V₂ 𝕜) (eY : Y₂ ≃ Y) (eV : V₂ ≃ V)
    (hY : PY₂.c = PY.c.submatrix (Equiv.prodCongr eY (Equiv.refl Λ)) (Equiv.prodCongr (Equiv.refl Λ) eY))
    (hV : PV₂.cinv = PV.cinv.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr eV (Equiv.refl Λ)))
    (M : Matrix V Y 𝕜) :
    completion A PY₂ PV₂ (M.submatrix eV eY) =
      (completion A PY PV M).submatrix (Equiv.prodCongr (Equiv.refl Λ) eV)
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) eY) := by
  have conj : conjugate PY₂ PV₂ (M.submatrix eV eY) =
      (conjugate PY PV M).submatrix (Equiv.prodCongr (Equiv.refl Λ) eV)
        (Equiv.prodCongr (Equiv.refl Λ) eY) := by
    simp only [conjugate, hY, hV]
    have k : (M.submatrix eV eY) ⊗ₖ (1 : Matrix Λ Λ 𝕜) =
        (M ⊗ₖ (1 : Matrix Λ Λ 𝕜)).submatrix (Equiv.prodCongr eV (Equiv.refl Λ))
          (Equiv.prodCongr eY (Equiv.refl Λ)) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [kroneckerMap_apply]
    rw [k, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  simp only [completion, Matrix.of_apply, Matrix.submatrix_apply, conj, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id]

end Reindex

namespace Expr

variable {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The passage of a concatenated word is the cabled passage of the two words, reindexed along the splitting of the
word indices. -/
theorem wordPassage_append_c (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (u u' : List (Fin n)) :
    (wordPassage P (u ++ u')).c = ((wordPassage P u).cable (wordPassage P u')).c.submatrix
      (Equiv.prodCongr (appendEquiv dim u u') (Equiv.refl Λ))
      (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim u u')) := by
  ext ⟨y, v⟩ ⟨x, z⟩
  rw [wordPassage_c, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.prodCongr_apply]
  simp only [Equiv.coe_refl, Prod.map]
  rw [wordC_append, RefPassage.cable_c_apply, wordPassage_c, wordPassage_c]
  rfl

/-- The inverse passage of a concatenated word is the inverse of the cabled passage of the two words, reindexed along
the splitting of the word indices. -/
theorem wordPassage_append_cinv (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (u u' : List (Fin n)) :
    (wordPassage P (u ++ u')).cinv = ((wordPassage P u).cable (wordPassage P u')).cinv.submatrix
      (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim u u'))
      (Equiv.prodCongr (appendEquiv dim u u') (Equiv.refl Λ)) := by
  ext ⟨x, z⟩ ⟨y, v⟩
  rw [wordPassage_cinv, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.prodCongr_apply]
  simp only [Equiv.coe_refl, Prod.map]
  rw [wordCinv_append, RefPassage.cable_cinv_apply, wordPassage_cinv, wordPassage_cinv]
  rfl

/-- **The reference tree is the completion of the value** (Lemma 13.25, both rules). -/
theorem refValue_eq_completion (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ)
    (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      refValue A dim P mat e = completion A (wordPassage P u) (wordPassage P v) (value dim mat e)
  | _, _, coupon k => rfl
  | _, _, id _ => rfl
  | _, _, read _ => rfl
  | _, _, comp (v := v) f g => by
    simp only [refValue, value, refValue_eq_completion A dim P mat f,
      refValue_eq_completion A dim P mat g]
    rw [completion_mul A _ (wordPassage P v) _]
  | _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    simp only [refValue, value, refValue_eq_completion A dim P mat f,
      refValue_eq_completion A dim P mat g]
    rw [completion_submatrix A ((wordPassage P u).cable (wordPassage P u'))
      ((wordPassage P v).cable (wordPassage P v')) (wordPassage P (u ++ u'))
      (wordPassage P (v ++ v')) (appendEquiv dim u u') (appendEquiv dim v v')
      (wordPassage_append_c P u u') (wordPassage_append_cinv P v v'), completion_tensor]

/-! ## The labelled record -/

variable {G : Type} [Fintype G]

/-- **The record labels of an expression** (Theorem 15.20 preamble, Lemma 13.27): a slot permutation on
the reference edge of every node, and a slot of the sort of the letter at every reader. -/
@[reducible] def Labels (G : Type) (readers : Fin n → ℕ) : ∀ {u v : List (Fin n)}, Expr S u v → Type
  | _, _, coupon _ => G
  | _, _, id _ => G
  | _, _, read a => G × Fin (readers a)
  | _, _, comp f g => G × Labels G readers f × Labels G readers g
  | _, _, tensor f g => G × Labels G readers f × Labels G readers g

/-- The labels are finite. -/
@[instance_reducible]
def labelsFintype (readers : Fin n → ℕ) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Fintype (Labels G readers e)
  | _, _, coupon _ => inferInstanceAs (Fintype G)
  | _, _, id _ => inferInstanceAs (Fintype G)
  | _, _, read a => inferInstanceAs (Fintype (G × Fin (readers a)))
  | _, _, comp f g => @instFintypeProd _ _ _ (@instFintypeProd _ _ (labelsFintype readers f)
      (labelsFintype readers g))
  | _, _, tensor f g => @instFintypeProd _ _ _ (@instFintypeProd _ _ (labelsFintype readers f)
      (labelsFintype readers g))

instance (readers : Fin n → ℕ) {u v : List (Fin n)} (e : Expr S u v) :
    Fintype (Labels G readers e) := labelsFintype readers e

/-- The resolution `Π_g` inserted on the reference edge of a map `E F(Y) → F(V)`. -/
def resolve {Y V : Type} [Fintype Y] [DecidableEq Y] (Pi : Matrix (Λ × Λ) (Λ × Λ) 𝕜)
    (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜 :=
  M * (Pi ⊗ₖ (1 : Matrix Y Y 𝕜))

/-- **The term of the record at fixed labels**: the reference tree with `Π_g` on every edge and
`Θ_i` at every reader (Theorem 15.20 and Lemma 13.27)Theorem -/
def term (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e →
      Matrix (Λ × WordIdx dim v) ((Λ × Λ) × WordIdx dim u) 𝕜
  | _, _, coupon k, g => resolve (Pi g) (refValue A dim P mat (coupon k))
  | _, _, id w, g => resolve (Pi g) (refValue A dim P mat (id w))
  | _, _, read a, ℓ => resolve (Pi ℓ.1) (leftExtend A (Θ a ℓ.2))
  | _, _, comp f g, ℓ => resolve (Pi ℓ.1)
      (compNode A (term A dim P mat Pi readers Θ g ℓ.2.2) (term A dim P mat Pi readers Θ f ℓ.2.1))
  | _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ => resolve (Pi ℓ.1)
      ((tensorNode A (wordPassage P u) (term A dim P mat Pi readers Θ f ℓ.2.1)
        (term A dim P mat Pi readers Θ g ℓ.2.2)).submatrix
        (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')))

section Linearity

variable {Y V W Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']
  {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype V] [DecidableEq V] in
/-- Resolving along a complete family of projections and summing gives the matrix back. -/
theorem sum_resolve (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (complete : ∑ g, Pi g = 1)
    (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) : ∑ g, resolve (Pi g) M = M := by
  simp only [resolve, ← Matrix.mul_sum]
  have : ∑ g, Pi g ⊗ₖ (1 : Matrix Y Y 𝕜) = 1 := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    have h := congrFun (congrFun complete a) b
    simp only [Matrix.sum_apply] at h
    simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.sum_mul, h, Matrix.one_apply]
    by_cases h1 : a = b <;> by_cases h2 : y = y' <;> simp [h1, h2]
  rw [this, Matrix.mul_one]

omit [DecidableEq Λ] [Fintype V] [DecidableEq V] in
/-- Resolving commutes with sums. -/
theorem resolve_sum (Pi' : Matrix (Λ × Λ) (Λ × Λ) 𝕜) (M : ι → Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    resolve Pi' (∑ i, M i) = ∑ i, resolve Pi' (M i) := by
  simp only [resolve, Matrix.sum_mul]

omit [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] in
/-- The left extension commutes with sums. -/
theorem leftExtend_sum (A : RegAlgebra Λ 𝕜) (X : ι → Matrix (Λ × V) (Λ × Y) 𝕜) :
    leftExtend A (∑ i, X i) = ∑ i, leftExtend A (X i) := by
  ext p q
  simp only [leftExtend, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The composition rule as a bilinear map. -/
def compNodeL (A : RegAlgebra Λ 𝕜) :
    Matrix (Λ × W) ((Λ × Λ) × V) 𝕜 →ₗ[𝕜] Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜 →ₗ[𝕜]
      Matrix (Λ × W) ((Λ × Λ) × Y) 𝕜 :=
  LinearMap.mk₂ 𝕜 (compNode A)
    (fun Z Z' X => by
      ext p q
      simp only [compNode, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c Z X => by
      ext p q
      simp only [compNode, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun Z X X' => by
      ext p q
      simp only [compNode, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c Z X => by
      ext p q
      simp only [compNode, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm c])

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The composition node is additive in each argument. -/
theorem compNode_sum (A : RegAlgebra Λ 𝕜) (Z : ι → Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (X : κ → Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A (∑ i, Z i) (∑ j, X j) = ∑ i, ∑ j, compNode A (Z i) (X j) := by
  have h : ∀ Z X, compNode A Z X = compNodeL (Y := Y) (V := V) (W := W) A Z X := fun _ _ => rfl
  simp only [h, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- The tensor rule (before the left factor) as a bilinear map. -/
def tensorConjL (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) :
    Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜 →ₗ[𝕜] Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜 →ₗ[𝕜]
      Matrix (Λ × (V × V')) (Λ × (Y × Y')) 𝕜 :=
  LinearMap.mk₂ 𝕜 (tensorConj A PY)
    (fun Z Z' X => by
      ext p q
      simp only [tensorConj, atUnit, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        mul_add, add_mul, Finset.sum_add_distrib])
    (fun c Z X => by
      ext p q
      simp only [tensorConj, atUnit, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_left_comm c, mul_assoc])
    (fun Z X X' => by
      ext p q
      simp only [tensorConj, atUnit, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib])
    (fun c Z X => by
      ext p q
      simp only [tensorConj, atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_left_comm c, mul_assoc])

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- The tensor node is additive in each argument. -/
theorem tensorNode_sum (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (Z : ι → Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : κ → Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNode A PY (∑ i, Z i) (∑ j, X j) = ∑ i, ∑ j, tensorNode A PY (Z i) (X j) := by
  have h : ∀ Z X, tensorConj A PY Z X = tensorConjL (V := V) (V' := V') (Y' := Y') A PY Z X :=
    fun _ _ => rfl
  simp only [tensorNode, h, map_sum, LinearMap.sum_apply, leftExtend_sum]
  exact Finset.sum_comm

end Linearity

/-- **The record sums to the reference tree** (Theorem 15.20: summing the slot variables restores
the identity on every reference edge, summing the reader positions restores it on every pair). -/
theorem sum_term (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (complete : ∑ g, Pi g = 1) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (readers_complete : ∀ a, ∑ i, Θ a i = 1) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      ∑ ℓ : Labels G readers e, term A dim P mat Pi readers Θ e ℓ = refValue A dim P mat e
  | _, _, coupon k => by
    change ∑ g : G, _ = _
    exact sum_resolve Pi complete _
  | _, _, id w => by
    change ∑ g : G, _ = _
    exact sum_resolve Pi complete _
  | _, _, read a => by
    change ∑ ℓ : G × Fin (readers a), _ = _
    simp only [term, Fintype.sum_prod_type]
    simp only [← resolve_sum, ← leftExtend_sum, readers_complete, sum_resolve Pi complete]
    simp only [refValue, completion_eq_leftExtend, conjugate_one]
  | _, _, comp f g => by
    change ∑ ℓ : G × Labels G readers f × Labels G readers g, _ = _
    simp only [term, Fintype.sum_prod_type]
    have hc : ∀ g0, ∑ ℓf : Labels G readers f, ∑ ℓg : Labels G readers g,
        resolve (Pi g0) (compNode A (term A dim P mat Pi readers Θ g ℓg)
          (term A dim P mat Pi readers Θ f ℓf)) =
        resolve (Pi g0) (compNode A (refValue A dim P mat g) (refValue A dim P mat f)) := by
      intro g0
      rw [← sum_term A dim P mat Pi complete readers Θ readers_complete f,
        ← sum_term A dim P mat Pi complete readers Θ readers_complete g, compNode_sum, resolve_sum]
      rw [Finset.sum_comm]
      simp only [resolve_sum]
    simp only [hc, sum_resolve Pi complete]
    rfl
  | _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    change ∑ ℓ : G × Labels G readers f × Labels G readers g, _ = _
    simp only [term, Fintype.sum_prod_type]
    have hc : ∀ g0, ∑ ℓf : Labels G readers f, ∑ ℓg : Labels G readers g,
        resolve (Pi g0) ((tensorNode A (wordPassage P u) (term A dim P mat Pi readers Θ f ℓf)
          (term A dim P mat Pi readers Θ g ℓg)).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))) =
        resolve (Pi g0) ((tensorNode A (wordPassage P u) (refValue A dim P mat f)
          (refValue A dim P mat g)).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))) := by
      intro g0
      rw [← sum_term A dim P mat Pi complete readers Θ readers_complete f,
        ← sum_term A dim P mat Pi complete readers Θ readers_complete g, tensorNode_sum,
        submatrix_finset_sum, resolve_sum]
      simp only [submatrix_finset_sum, resolve_sum]
    simp only [hc, sum_resolve Pi complete]
    rfl

/-- **The closed expression** (Lemma 13.25): the reference tree of an expression without
boundary is `z m`. -/
theorem refValue_closed (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ)
    (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (e : Expr S [] []) (i a b : Λ) :
    refValue A dim P mat e (i, ()) ((a, b), ()) = value dim mat e () () * A.mul i (a, b) := by
  rw [refValue_eq_completion]
  exact completion_trivial A (value dim mat e) i a b

/-- The reference value of a closed expression is its scalar value times the product of the regular algebra. -/
theorem refValue_closed_eq (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ)
    (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) (e : Expr S [] []) :
    refValue A dim P mat e = Matrix.of fun p q => value dim mat e () () * A.mul p.1 q.1 := by
  ext ⟨i, u⟩ ⟨⟨a, b⟩, w⟩
  exact refValue_closed A dim P mat e i a b

/-- The reading of a closed reference tree at the root `σ(h) = m^*(h)` and the character `ζ`. -/
def readRoot (comul : Matrix (Λ × Λ) Λ 𝕜) (h ζ : Λ → 𝕜) :
    Matrix (Λ × WordIdx dim []) ((Λ × Λ) × WordIdx dim []) 𝕜 →ₗ[𝕜] 𝕜 where
  toFun M := ∑ i, ζ i * ∑ a, ∑ b, M (i, ()) ((a, b), ()) * ∑ j, comul (a, b) j * h j
  map_add' M M' := by
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring

/-- **The record of a closed expression** (for Lemma 15.18): at the labels `ℓ`, the term
read at the root `σ(h) = m^*(h)` and at the character `ζ`. -/
def record (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (comul : Matrix (Λ × Λ) Λ 𝕜) (h ζ : Λ → 𝕜) (e : Expr S [] []) (ℓ : Labels G readers e) : 𝕜 :=
  readRoot comul h ζ (term A dim P mat Pi readers Θ e ℓ)

/-- **The record identity** (for Lemma 15.18): with the resolutions and the readers
complete, `m m^* = I` and `ζ(h) = 1`, the record of a closed expression sums to its value. -/
theorem record_sum (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (complete : ∑ g, Pi g = 1) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (readers_complete : ∀ a, ∑ i, Θ a i = 1) (comul : Matrix (Λ × Λ) Λ 𝕜)
    (special : A.mul * comul = 1) (h ζ : Λ → 𝕜) (hζ : ∑ i, ζ i * h i = 1) (e : Expr S [] []) :
    ∑ ℓ, record A dim P mat Pi readers Θ comul h ζ e ℓ = value dim mat e () () := by
  simp only [record, ← map_sum, sum_term A dim P mat Pi complete readers Θ readers_complete e]
  rw [refValue_closed_eq]
  simp only [readRoot, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have inner : ∀ i, ∑ a, ∑ b, value dim mat e () () * A.mul i (a, b) * ∑ j, comul (a, b) j * h j =
      value dim mat e () () * h i := by
    intro i
    have hs : ∀ j, ∑ a, ∑ b, A.mul i (a, b) * comul (a, b) j = if i = j then 1 else 0 := by
      intro j
      have := congrFun (congrFun special i) j
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
    calc ∑ a, ∑ b, value dim mat e () () * A.mul i (a, b) * ∑ j, comul (a, b) j * h j
        = value dim mat e () () * ∑ j, (∑ a, ∑ b, A.mul i (a, b) * comul (a, b) j) * h j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          conv_rhs => enter [2, a]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = value dim mat e () () * h i := by
          simp only [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [inner]
  calc ∑ i, ζ i * (value dim mat e () () * h i) = value dim mat e () () * ∑ i, ζ i * h i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = value dim mat e () () := by rw [hζ, mul_one]

end Expr

end SymPlGH.Evaluation.Odd.Record
