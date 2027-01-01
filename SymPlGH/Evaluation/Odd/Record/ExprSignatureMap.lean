module

public import SymPlGH.Evaluation.Odd.Record.Expression

/-!
# Plane expressions along a map of coupon types

Theorem 15.20 (the record of a closed expression depends on its coupons through their
matrices), Lemma 17.24.

A map `f` of coupon types keeping the input and output words carries every plane expression to one on the same
words (`Expr.mapSig`), with the same labels (`Expr.labels_mapSig`). When the matrix of `f k` is that of `k`, the
terms at corresponding labels agree (`Expr.term_mapSig`), hence the records (`Expr.record_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

namespace Expr

variable {n : ℕ} {S S' : CouponSignature n}

/-- **An expression along a map of coupon types** keeping their words. -/
def mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) : ∀ {u v : List (Fin n)}, Expr S u v → Expr S' u v
  | _, _, coupon k => hout k ▸ hin k ▸ coupon (f k)
  | _, _, id w => id w
  | _, _, read a => read a
  | _, _, comp e e' => comp (mapSig f hin hout e) (mapSig f hin hout e')
  | _, _, tensor e e' => tensor (mapSig f hin hout e) (mapSig f hin hout e')

variable (G : Type) (readers : Fin n → ℕ)

/-- The labels of an expression cast along equal words are the labels of the expression. -/
theorem labels_cast {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b) :
    Labels G readers (hb ▸ ha ▸ e : Expr S' u v) = Labels G readers e := by
  subst ha hb
  rfl

/-- **The labels of an expression carried along a map of coupon types.** -/
def labelsMap (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e → Labels G readers (mapSig f hin hout e)
  | _, _, coupon k, g => cast (labels_cast G readers (hin k) (hout k) (coupon (f k))).symm g
  | _, _, id _, ℓ => ℓ
  | _, _, read _, ℓ => ℓ
  | _, _, comp e e', ℓ => (ℓ.1, labelsMap f hin hout e ℓ.2.1, labelsMap f hin hout e' ℓ.2.2)
  | _, _, tensor e e', ℓ => (ℓ.1, labelsMap f hin hout e ℓ.2.1, labelsMap f hin hout e' ℓ.2.2)

variable {G readers}
variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜)
  (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)

/-- The term of an expression cast along equal words, at corresponding labels, is heterogeneously equal to the term of
the expression. -/
theorem term_cast (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b)
    (ℓ : Labels G readers (hb ▸ ha ▸ e : Expr S' u v)) (ℓ' : Labels G readers e) (h : HEq ℓ ℓ') :
    HEq (term A dim P mat' Pi readers Θ (hb ▸ ha ▸ e : Expr S' u v) ℓ) (term A dim P mat' Pi readers Θ e ℓ') := by
  subst ha hb
  cases h
  rfl

/-- The resolved completion of heterogeneously equal matrices between equal words is heterogeneously equal. -/
theorem completion_heq (g : G) {a b a' b' : List (Fin n)} (ha : a = a') (hb : b = b')
    {M : Matrix (WordIdx dim b) (WordIdx dim a) 𝕜} {M' : Matrix (WordIdx dim b') (WordIdx dim a') 𝕜}
    (h : HEq M M') :
    HEq (resolve (Pi g) (completion A (wordPassage P a) (wordPassage P b) M))
      (resolve (Pi g) (completion A (wordPassage P a') (wordPassage P b') M')) := by
  subst ha hb
  cases h
  rfl

/-- **The terms along a map of coupon types** agree at corresponding labels, when the matrix of every image
coupon is that of the coupon. -/
theorem term_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    (hmat : ∀ k, HEq (mat' (f k)) (mat k)) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      term A dim P mat' Pi readers Θ (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ) =
        term A dim P mat Pi readers Θ e ℓ
  | _, _, coupon k, g => by
    refine eq_of_heq ((term_cast A dim P Pi Θ mat' (hin k) (hout k) (coupon (f k)) _ g (cast_heq _ _)).trans ?_)
    exact completion_heq A dim P Pi g (hin k) (hout k) (hmat k)
  | _, _, id _, _ => rfl
  | _, _, read _, _ => rfl
  | _, _, comp e e', ℓ => by
    change resolve (Pi ℓ.1) (compNode A (term A dim P mat' Pi readers Θ (mapSig f hin hout e')
        (labelsMap G readers f hin hout e' ℓ.2.2))
      (term A dim P mat' Pi readers Θ (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ.2.1))) = _
    rw [term_mapSig f hin hout mat mat' hmat e, term_mapSig f hin hout mat mat' hmat e']
    rfl
  | _, _, tensor e e', ℓ => by
    change resolve (Pi ℓ.1) ((tensorNode A (wordPassage P _)
        (term A dim P mat' Pi readers Θ (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ.2.1))
        (term A dim P mat' Pi readers Θ (mapSig f hin hout e') (labelsMap G readers f hin hout e' ℓ.2.2))).submatrix
        _ _) = _
    rw [term_mapSig f hin hout mat mat' hmat e, term_mapSig f hin hout mat mat' hmat e']
    rfl

end Expr

end SymPlGH.Evaluation.Odd.Record
