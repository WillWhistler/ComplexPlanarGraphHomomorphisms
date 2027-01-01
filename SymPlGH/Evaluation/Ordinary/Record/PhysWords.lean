module

public import SymPlGH.Evaluation.Ordinary.ProjPassesCalc
public import SymPlGH.Evaluation.Ordinary.Record.Physical

/-!
# Plane expressions read on words of the code alphabet

See Lemmas 17.27 and 17.9. The letters of
a plane expression are read as words of the code alphabet (`τ : Fin m → Word Unit`: the strand, the
pair carrying an odd strand, the word of a line); a list of letters is read as the right-nested word
`ofListW τ w`, whose coordinates are those of the list (`wordEquivW`). The value of an expression in
word coordinates is `physOfW`; it is composed from the values of its coupons by products, tensor
products and the splitting of a concatenation (`appendEquivW`), a generated permutation
(`appendEquivW_mem`).

For a projection `E` on the pair, an expression whose coupons are passed by `E` is passed by `E`
(`projPasses_physOfW`), when the generated maps are passed by `E` and the passage of the pair past
every word is natural for the idempotent `E`. The coupons used by an expression are recorded by
`Expr.Uses`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  {m : ℕ} (τ : Fin m → Word Unit)

/-- The right-nested word of a list of letters read as words. -/
@[reducible] def ofListW : List (Fin m) → Word Unit
  | [] => .empty
  | a :: w => .tensor (τ a) (ofListW w)

/-- The dimension of a letter read as a word. -/
def physDimW (a : Fin m) : ℕ := Fintype.card (cI D PK (τ a))

/-- The coordinates of a letter are those of its word. -/
def wordLetterEquiv (a : Fin m) : Fin (physDimW D PK τ a) ≃ cI D PK (τ a) := (Fintype.equivFin _).symm

/-- The coordinates of a list are those of its word. -/
def wordEquivW : ∀ w : List (Fin m), WordIdx (physDimW D PK τ) w ≃ cI D PK (ofListW τ w)
  | [] => Equiv.refl Unit
  | a :: w => Equiv.prodCongr (wordLetterEquiv D PK τ a) (wordEquivW w)

/-- The splitting of the coordinates of a concatenation, in word coordinates. -/
def appendEquivW (u u' : List (Fin m)) :
    cI D PK (ofListW τ (u ++ u')) ≃ cI D PK (.tensor (ofListW τ u) (ofListW τ u')) :=
  (wordEquivW D PK τ (u ++ u')).symm.trans
    ((appendEquiv (physDimW D PK τ) u u').trans
      (Equiv.prodCongr (wordEquivW D PK τ u) (wordEquivW D PK τ u')))

/-- **The splitting is a generated permutation** (associators and the left unitor). -/
theorem appendEquivW_mem : ∀ u u' : List (Fin m),
    ofEquiv (appendEquivW D PK τ u u') ∈
      (codeAlphabet D PK).homSpan (ofListW τ (u ++ u')) (.tensor (ofListW τ u) (ofListW τ u'))
  | [], u' => by
    have h : appendEquivW D PK τ [] u' = (Equiv.uniqueProd (cI D PK (ofListW τ u')) Unit).symm := by
      refine Equiv.ext fun x => Prod.ext rfl ?_
      change wordEquivW D PK τ u' ((wordEquivW D PK τ u').symm x) = x
      exact Equiv.apply_symm_apply _ _
    rw [h]
    exact (codeAlphabet D PK).ofEquiv_mem_symm ((codeAlphabet D PK).unitL_mem _)
  | a :: w, u' => by
    have h : appendEquivW D PK τ (a :: w) u' =
        (Equiv.prodCongr (Equiv.refl (cI D PK (τ a))) (appendEquivW D PK τ w u')).trans
          (Equiv.prodAssoc (cI D PK (τ a)) (cI D PK (ofListW τ w))
            (cI D PK (ofListW τ u'))).symm := by
      refine Equiv.ext fun x => ?_
      obtain ⟨xa, xw⟩ := x
      simp [appendEquivW, wordEquivW, appendEquiv]
    rw [h]
    exact (codeAlphabet D PK).ofEquiv_mem_trans ((codeAlphabet D PK).ofEquiv_mem_prod
      ((codeAlphabet D PK).ofEquiv_refl_mem (τ a)) (appendEquivW_mem w u'))
      ((codeAlphabet D PK).ofEquiv_mem_symm ((codeAlphabet D PK).assoc_mem _ _ _))

variable {S : CouponSignature m}
  (mat : ∀ k, Matrix (WordIdx (physDimW D PK τ) (S.output k)) (WordIdx (physDimW D PK τ) (S.input k)) ℂ)

/-- The value of an expression in word coordinates. -/
def physOfW {u v : List (Fin m)} (e : Expr S u v) :
    Matrix (cI D PK (ofListW τ v)) (cI D PK (ofListW τ u)) ℂ :=
  (Expr.value (physDimW D PK τ) mat e).submatrix (wordEquivW D PK τ v).symm (wordEquivW D PK τ u).symm

/-- The word-read value of a tensor expression is the Kronecker product, reindexed. -/
theorem physOfW_tensor {u v u' v' : List (Fin m)} (f : Expr S u v) (g : Expr S u' v') :
    physOfW D PK τ mat (Expr.tensor f g) =
      ofEquiv (appendEquivW D PK τ v v').symm * (physOfW D PK τ mat f ⊗ₖ physOfW D PK τ mat g) *
        ofEquiv (appendEquivW D PK τ u u') := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext x y
  simp [physOfW, Expr.value, appendEquivW, Matrix.kroneckerMap_apply]

/-- The word-read value of an identity is the identity. -/
theorem physOfW_id (w : List (Fin m)) : physOfW D PK τ mat (Expr.id (S := S) w) = 1 := by
  ext x y
  simp [physOfW, Expr.value, Matrix.one_apply]

/-- The word-read value of a reader is the identity. -/
theorem physOfW_read (a : Fin m) : physOfW D PK τ mat (Expr.read (S := S) a) = 1 := by
  ext x y
  simp [physOfW, Expr.value, Matrix.one_apply]

/-- The word-read value of a composite is the product. -/
theorem physOfW_comp {u v w : List (Fin m)} (f : Expr S u v) (g : Expr S v w) :
    physOfW D PK τ mat (Expr.comp f g) = physOfW D PK τ mat g * physOfW D PK τ mat f := by
  ext x y
  simp only [physOfW, Expr.value, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv (wordEquivW D PK τ _) _ _ (fun z => by simp)).trans rfl

/-- The coupons used by an expression satisfy a predicate. -/
def _root_.SymPlGH.Evaluation.Odd.Record.Expr.Uses {S : CouponSignature m} (p : Fin S.coupons → Prop) :
    ∀ {u v : List (Fin m)}, Expr S u v → Prop
  | _, _, .coupon k => p k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => f.Uses p ∧ g.Uses p
  | _, _, .tensor f g => f.Uses p ∧ g.Uses p

variable {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- **An expression whose coupons are passed by `E` is passed by `E`**, given that `E` passes the
generated maps, is idempotent, and is natural for the passage of the pair past every word. -/
theorem projPasses_physOfW (p : Fin S.coupons → Prop)
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ},
      g ∈ (codeAlphabet D PK).homSpan X Y → ProjPasses D PK E g)
    (idem : E * E = E)
    (natE : ∀ W : Word Unit, NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W)
    (hk : ∀ k, p k → ProjPasses D PK E (physOfW D PK τ mat (Expr.coupon k))) :
    ∀ {u v : List (Fin m)} (e : Expr S u v), e.Uses p → ProjPasses D PK E (physOfW D PK τ mat e) := by
  intro u v e
  induction e with
  | coupon k => exact fun h => hk k h
  | id w => intro _; rw [physOfW_id]; exact projPasses_one _
  | read a => intro _; rw [physOfW_read]; exact projPasses_one _
  | comp f g ihf ihg =>
    intro h
    rw [physOfW_comp]
    exact (ihf h.1).comp (ihg h.2)
  | @tensor u₁ v₁ u₂ v₂ f g ihf ihg =>
    intro h
    rw [physOfW_tensor]
    have hf := ihf h.1
    have hg := ihg h.2
    have h1 : ProjPasses D PK E (X := ofListW τ (u₁ ++ u₂)) (Y := .tensor (ofListW τ u₁) (ofListW τ u₂))
        (ofEquiv (appendEquivW D PK τ u₁ u₂)) := hgen (appendEquivW_mem D PK τ _ _)
    have h3 : ProjPasses D PK E (X := .tensor (ofListW τ v₁) (ofListW τ v₂)) (Y := ofListW τ (v₁ ++ v₂))
        (ofEquiv (appendEquivW D PK τ v₁ v₂).symm) :=
      hgen ((codeAlphabet D PK).ofEquiv_mem_symm (appendEquivW_mem D PK τ _ _))
    have h2 := hf.kron hg idem (natE (ofListW τ v₁))
    rw [Matrix.mul_assoc]
    exact (h1.comp h2).comp h3

end SymPlGH.Evaluation.Ordinary.TypedRecord
