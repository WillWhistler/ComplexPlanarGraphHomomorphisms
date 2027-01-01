module

public import SymPlGH.Evaluation.Ordinary.Record.Tagged

/-!
# The bit split of a tagged value

See Lemma 17.27. When the coordinates of every letter are pairs of
a matrix-index coordinate and a bit coordinate (`splitW`), every coupon is the Kronecker product of a matrix part and
a bit part (`krW`) and every tag acts on the matrix part only, the tagged value is the Kronecker product of the tagged
value of the matrix parts and the value of the bit parts (`taggedValue_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.Expr (value)
open Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- **The split of the coordinates of a word**: the matrix-index coordinates and the bit coordinates of its
letters. -/
def splitW : ∀ w : List (Fin n), WordIdx dim w ≃ WordIdx dim₀ w × WordIdx μ w
  | [] => (Equiv.prodPUnit Unit).symm
  | a :: w => (Equiv.prodCongr (sp a) (splitW w)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- The bit split of an index on `a :: w` combines the splits of the head and the tail. -/
theorem splitW_cons (a : Fin n) (w : List (Fin n)) (i : Fin (dim a)) (j : WordIdx dim w) :
    splitW sp (a :: w) (i, j) = (((sp a i).1, (splitW sp w j).1), ((sp a i).2, (splitW sp w j).2)) := rfl

/-- The split of a concatenation is the concatenation of the splits. -/
theorem splitW_append : ∀ (u u' : List (Fin n)) (i : WordIdx dim (u ++ u')),
    (appendEquiv dim₀ u u' (splitW sp (u ++ u') i).1, appendEquiv μ u u' (splitW sp (u ++ u') i).2) =
      (((splitW sp u (appendEquiv dim u u' i).1).1, (splitW sp u' (appendEquiv dim u u' i).2).1),
        ((splitW sp u (appendEquiv dim u u' i).1).2, (splitW sp u' (appendEquiv dim u u' i).2).2))
  | [], u', i => rfl
  | a :: u, u', (ia, i) => by
    have h := splitW_append u u' i
    simp only [Prod.mk.injEq] at h
    have e1 : appendEquiv dim₀ (a :: u) u' (splitW sp (a :: u ++ u') (ia, i)).1 =
        (((sp a ia).1, (appendEquiv dim₀ u u' (splitW sp (u ++ u') i).1).1),
          (appendEquiv dim₀ u u' (splitW sp (u ++ u') i).1).2) := rfl
    have e2 : appendEquiv μ (a :: u) u' (splitW sp (a :: u ++ u') (ia, i)).2 =
        (((sp a ia).2, (appendEquiv μ u u' (splitW sp (u ++ u') i).2).1),
          (appendEquiv μ u u' (splitW sp (u ++ u') i).2).2) := rfl
    rw [e1, e2, h.1, h.2]
    rfl

variable {𝕜 : Type} [CommRing 𝕜]

/-- **The Kronecker product of a matrix part and a bit part** on the coordinates of words. -/
def krW {u v : List (Fin n)} (A : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) 𝕜)
    (B : Matrix (WordIdx μ v) (WordIdx μ u) 𝕜) : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜 :=
  (A ⊗ₖ B).submatrix (splitW sp v) (splitW sp u)

/-- Entrywise formula for the split Kronecker product. -/
theorem krW_apply {u v : List (Fin n)} (A : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) 𝕜)
    (B : Matrix (WordIdx μ v) (WordIdx μ u) 𝕜) (i : WordIdx dim v) (j : WordIdx dim u) :
    krW sp A B i j = A (splitW sp v i).1 (splitW sp u j).1 * B (splitW sp v i).2 (splitW sp u j).2 := rfl

/-- The split Kronecker product of identities is the identity. -/
theorem krW_one (w : List (Fin n)) : krW sp (1 : Matrix (WordIdx dim₀ w) (WordIdx dim₀ w) 𝕜) 1 = 1 := by
  rw [krW, one_kronecker_one, submatrix_one_equiv]

/-- The split Kronecker product is multiplicative. -/
theorem krW_mul {u v w : List (Fin n)} (A₁ : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) 𝕜)
    (B₁ : Matrix (WordIdx μ v) (WordIdx μ u) 𝕜) (A₂ : Matrix (WordIdx dim₀ w) (WordIdx dim₀ v) 𝕜)
    (B₂ : Matrix (WordIdx μ w) (WordIdx μ v) 𝕜) :
    krW sp A₂ B₂ * krW sp A₁ B₁ = krW sp (A₂ * A₁) (B₂ * B₁) := by
  rw [krW, krW, krW, submatrix_mul_equiv, mul_kronecker_mul]

variable (readers : Fin n → ℕ) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (M₀ : ∀ k, Matrix (WordIdx dim₀ (S.output k)) (WordIdx dim₀ (S.input k)) 𝕜)
  (Bt : ∀ k, Matrix (WordIdx μ (S.output k)) (WordIdx μ (S.input k)) 𝕜)
  (tag : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) 𝕜)
  (T₀ : ∀ a, Fin (readers a) → Matrix (Fin (dim₀ a)) (Fin (dim₀ a)) 𝕜)

section Crossing
/-- **The plain crossing of two letters**: the coordinates of the two letters exchanged. -/
def swapW (d : Fin n → ℕ) (a b : Fin n) : Matrix (WordIdx d [b, a]) (WordIdx d [a, b]) 𝕜 :=
  fun o i => if o.1 = i.2.1 ∧ o.2.1 = i.1 then 1 else 0


end Crossing

section Occurrences

/-- **The coupon occurrences of an expression.** -/
def Occ : ∀ {u v : List (Fin n)}, Expr S u v → Type
  | _, _, Expr.coupon _ => Unit
  | _, _, Expr.id _ => Empty
  | _, _, Expr.read _ => Empty
  | _, _, Expr.comp f g => Occ f ⊕ Occ g
  | _, _, Expr.tensor f g => Occ f ⊕ Occ g

/-- The occurrences are finite. -/
@[instance_reducible]
def occFintype : ∀ {u v : List (Fin n)} (e : Expr S u v), Fintype (Occ e)
  | _, _, Expr.coupon _ => inferInstanceAs (Fintype Unit)
  | _, _, Expr.id _ => inferInstanceAs (Fintype Empty)
  | _, _, Expr.read _ => inferInstanceAs (Fintype Empty)
  | _, _, Expr.comp f g => @instFintypeSum _ _ (occFintype f) (occFintype g)
  | _, _, Expr.tensor f g => @instFintypeSum _ _ (occFintype f) (occFintype g)

instance {u v : List (Fin n)} (e : Expr S u v) : Fintype (Occ e) := occFintype e

/-- The occurrences have decidable equality. -/
@[instance_reducible]
def occDecEq : ∀ {u v : List (Fin n)} (e : Expr S u v), DecidableEq (Occ e)
  | _, _, Expr.coupon _ => inferInstanceAs (DecidableEq Unit)
  | _, _, Expr.id _ => inferInstanceAs (DecidableEq Empty)
  | _, _, Expr.read _ => inferInstanceAs (DecidableEq Empty)
  | _, _, Expr.comp f g => @instDecidableEqSum _ _ (occDecEq f) (occDecEq g)
  | _, _, Expr.tensor f g => @instDecidableEqSum _ _ (occDecEq f) (occDecEq g)

instance {u v : List (Fin n)} (e : Expr S u v) : DecidableEq (Occ e) := occDecEq e

variable {dimT : Fin n → ℕ} (tagT : ∀ a, Fin (readers a) → Matrix (Fin (dimT a)) (Fin (dimT a)) 𝕜)

end Occurrences

section Paths

variable {O P M : Type*} [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P] [AddCommMonoid M]

/-- **The choices collapse to one per path** (Lemma 17.27, Clifford summands): when the terms at choices that are not
constant on the classes of a surjective class map vanish (`hvan`), the sum over all choices is the sum over one choice
per class. -/
theorem sum_choices_collapse (pathOf : O → P) (hsurj : Function.Surjective pathOf) (F : (O → Fin 2) → M)
    (hvan : ∀ τ : O → Fin 2, (∀ t : P → Fin 2, τ ≠ t ∘ pathOf) → F τ = 0) :
    ∑ τ : O → Fin 2, F τ = ∑ t : P → Fin 2, F (t ∘ pathOf) := by
  classical
  have hinj : Function.Injective fun t : P → Fin 2 => t ∘ pathOf := by
    intro t t' h
    funext p
    obtain ⟨o, rfl⟩ := hsurj p
    exact congrFun h o
  rw [← Finset.sum_image (s := Finset.univ) (g := fun t : P → Fin 2 => t ∘ pathOf) (f := F)
    fun t _ t' _ h => hinj h]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ => hvan τ fun t ht => hτ ?_
  exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht.symm⟩

end Paths

section Assembled

variable {P : Type} [Fintype P] [DecidableEq P]

end Assembled

end SymPlGH.Evaluation.Ordinary.TypedRecord
