module

public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Decision.Spaces.Symmetric

/-!
# Plane expressions over generated maps

Lemma 17.27 (the tagged closed diagram is built from coupons of the palette) and
Lemma 17.19. The letters of a plane expression are named by a map
`σ : Fin n → L` into the letters of a typed alphabet `F`, and every coupon is a generated map
between the words of its input and output letters. A list of letters is read as the
right-nested word `ofList σ w` (`[] ↦ .empty`, `a :: w ↦ letter (σ a) ⊗ ofList σ w`), whose
coordinates are those of the list (`wordEquiv`).

* `appendEquiv'`, `appendIso_mem`: the coordinates of a concatenation split, by a generated
  permutation (associators and the left unitor).
* `physOf`, `physOf_mem`: the value of an expression in word coordinates is a generated map.
  For a closed expression it is the value itself (`physOf_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {L : Type} (F : Alphabet L) {n : ℕ} (σ : Fin n → L)

/-- The right-nested word of a list of letters. -/
@[reducible] def ofList : List (Fin n) → Word L
  | [] => .empty
  | a :: w => .tensor (.letter (σ a)) (ofList w)

/-- The physical dimensions of the letters. -/
def physDim (a : Fin n) : ℕ := F.dim (σ a)

/-- The coordinates of a list are those of its word. -/
def wordEquiv : ∀ w : List (Fin n), WordIdx (physDim F σ) w ≃ Index F.dim (ofList σ w)
  | [] => Equiv.refl Unit
  | _ :: w => Equiv.prodCongr (Equiv.refl _) (wordEquiv w)

/-- The splitting of the coordinates of a concatenation, in word coordinates. -/
def appendEquiv' (u u' : List (Fin n)) :
    Index F.dim (ofList σ (u ++ u')) ≃ Index F.dim (.tensor (ofList σ u) (ofList σ u')) :=
  (wordEquiv F σ (u ++ u')).symm.trans
    ((appendEquiv (physDim F σ) u u').trans (Equiv.prodCongr (wordEquiv F σ u) (wordEquiv F σ u')))

/-- **The splitting is a generated permutation** (associators and the left unitor). -/
theorem appendIso_mem : ∀ u u' : List (Fin n),
    ofEquiv (appendEquiv' F σ u u') ∈ F.homSpan (ofList σ (u ++ u')) (.tensor (ofList σ u) (ofList σ u'))
  | [], u' => by
    have h : appendEquiv' F σ [] u' = (Equiv.uniqueProd (Index F.dim (ofList σ u')) Unit).symm := by
      refine Equiv.ext fun x => Prod.ext rfl ?_
      change wordEquiv F σ u' ((wordEquiv F σ u').symm x) = x
      exact Equiv.apply_symm_apply _ _
    rw [h]
    exact F.ofEquiv_mem_symm (F.unitL_mem _)
  | a :: w, u' => by
    have h : appendEquiv' F σ (a :: w) u' =
        (Equiv.prodCongr (Equiv.refl (Fin (F.dim (σ a)))) (appendEquiv' F σ w u')).trans
          (Equiv.prodAssoc (Fin (F.dim (σ a))) (Index F.dim (ofList σ w))
            (Index F.dim (ofList σ u'))).symm := by
      exact Equiv.ext fun _ => rfl
    rw [h]
    exact F.ofEquiv_mem_trans (F.ofEquiv_mem_prod (F.ofEquiv_refl_mem (.letter (σ a)))
      (appendIso_mem w u')) (F.ofEquiv_mem_symm (F.assoc_mem _ _ _))

variable {S : CouponSignature n}
  (gen : ∀ k, F.homSpan (ofList σ (S.input k)) (ofList σ (S.output k)))

/-- The coupon matrices in list coordinates. -/
def physMat (k : Fin S.coupons) :
    Matrix (WordIdx (physDim F σ) (S.output k)) (WordIdx (physDim F σ) (S.input k)) ℂ :=
  (gen k).1.submatrix (wordEquiv F σ (S.output k)) (wordEquiv F σ (S.input k))

/-- The value of an expression in word coordinates. -/
def physOf {u v : List (Fin n)} (e : Expr S u v) : Mat F.dim (ofList σ u) (ofList σ v) :=
  (Expr.value (physDim F σ) (physMat F σ gen) e).submatrix (wordEquiv F σ v).symm
    (wordEquiv F σ u).symm

/-- The physical value of a tensor expression is the Kronecker product of the values, reindexed. -/
theorem physOf_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') :
    physOf F σ gen (Expr.tensor f g) =
      ofEquiv (appendEquiv' F σ v v').symm * (physOf F σ gen f ⊗ₖ physOf F σ gen g) *
        ofEquiv (appendEquiv' F σ u u') := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext x y
  simp [physOf, Expr.value, appendEquiv', Matrix.kroneckerMap_apply]

/-- The physical value of a coupon is its generator. -/
theorem physOf_coupon (k : Fin S.coupons) : physOf F σ gen (Expr.coupon k) = (gen k).1 := by
  ext x y
  simp [physOf, Expr.value, physMat]

/-- The physical value of an identity expression is the identity. -/
theorem physOf_id (w : List (Fin n)) : physOf F σ gen (Expr.id (S := S) w) = 1 := by
  ext x y
  simp [physOf, Expr.value, Matrix.one_apply]

/-- The physical value of a reader is the identity. -/
theorem physOf_read (a : Fin n) : physOf F σ gen (Expr.read (S := S) a) = 1 := by
  ext x y
  simp [physOf, Expr.value, Matrix.one_apply]

/-- The physical value of a composite is the product of the values. -/
theorem physOf_comp {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) :
    physOf F σ gen (Expr.comp f g) = physOf F σ gen g * physOf F σ gen f := by
  ext x y
  simp only [physOf, Expr.value, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv (wordEquiv F σ _) _ _ (fun z => by simp)).trans rfl

/-- **Every expression over generated coupons has a generated value.** -/
theorem physOf_mem : ∀ {u v : List (Fin n)} (e : Expr S u v),
    physOf F σ gen e ∈ F.homSpan (ofList σ u) (ofList σ v)
  | _, _, Expr.coupon k => by
    rw [physOf_coupon]
    exact (gen k).2
  | _, _, Expr.id w => by
    rw [physOf_id]
    exact F.one_mem _
  | _, _, Expr.read a => by
    rw [physOf_read]
    exact F.one_mem _
  | _, _, Expr.comp f g => by
    rw [physOf_comp]
    exact F.comp_mem (physOf_mem f) (physOf_mem g)
  | _, _, Expr.tensor f g => by
    rw [physOf_tensor, Matrix.mul_assoc]
    exact F.comp_mem (F.comp_mem (appendIso_mem F σ _ _) (F.tensor_mem (physOf_mem f) (physOf_mem g)))
      (F.ofEquiv_mem_symm (appendIso_mem F σ _ _))

/-- The generated map of an expression. -/
def physMap {u v : List (Fin n)} (e : Expr S u v) : F.homSpan (ofList σ u) (ofList σ v) :=
  ⟨physOf F σ gen e, physOf_mem F σ gen e⟩

/-- A closed expression is its own word value. -/
theorem physOf_closed (e : Expr S [] []) :
    physOf F σ gen e () () = Expr.value (physDim F σ) (physMat F σ gen) e () () := rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord
