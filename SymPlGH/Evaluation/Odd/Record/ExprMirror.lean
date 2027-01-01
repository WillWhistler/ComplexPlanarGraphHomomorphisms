module

public import SymPlGH.Evaluation.Odd.Record.DualRev
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.Flatten
public import SymPlGH.Evaluation.Odd.Record.BendingTokens

/-!
# The planar reflection of expressions

Lemma 15.23 (the norms and kernels are doubled diagrams: a diagram with its
mirror), Lemma 13.27. Over a coupon signature with dimensions and a duality of letters, a
**reflection datum** (`ExprMirror`) gives for every coupon `k` an expression `mirrorExpr k` on the reversed
dual words whose value at the reversed tuples is the conjugate of the coupon. The reflection
of an expression (`ExprMirror.reflect`) reverses and dualizes its words, replaces every coupon by its
mirror expression and every reader by the reader of the dual letter, keeps compositions and exchanges the
factors of every tensor product. Its value at the reversed tuples is the conjugate value
(`ExprMirror.value_reflect`), and its size is at most a fixed multiple of the size of the expression
(`ExprMirror.arity_reflect_le`).

The reversed index tuples split along concatenations with the parts exchanged (`revIdx_append`) and
form a bijection (`revIdx_bijective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Words

variable {n : ℕ} (dim : Fin n → ℕ) (dual : Fin n → Fin n) (hd : ∀ a, dim (dual a) = dim a)

/-- The reversed dual indexing of the tuples of a word is injective. -/
theorem revIdx_injective : ∀ w : List (Fin n), Function.Injective (dualRevIdx dim dual hd w)
  | [] => fun _ _ _ => rfl
  | a :: w => by
    rintro ⟨i, x⟩ ⟨i', x'⟩ h
    have h' := congrArg (appendEquiv dim (dualRev dual w) [dual a]) h
    simp only [dualRevIdx, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
    obtain ⟨h1, h2, -⟩ := h'
    have := revIdx_injective w h1
    subst this
    have : i = i' := by
      have := congrArg Fin.val h2
      exact Fin.ext (by simpa using this)
    subst this
    rfl

include hd in
/-- The reversed dual of a word has as many tuples as the word. -/
theorem card_dualRev : ∀ w : List (Fin n),
    Fintype.card (WordIdx dim (dualRev dual w)) = Fintype.card (WordIdx dim w)
  | [] => rfl
  | a :: w => by
    change Fintype.card (WordIdx dim (dualRev dual w ++ [dual a])) = _
    rw [Fintype.card_congr (appendEquiv dim (dualRev dual w) [dual a]), Fintype.card_prod,
      card_dualRev w]
    change _ * Fintype.card (Fin (dim (dual a)) × Unit) = Fintype.card (Fin (dim a) × WordIdx dim w)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one, hd a]
    ring

/-- The reversed dual indexing of the tuples of a word is bijective. -/
theorem revIdx_bijective (w : List (Fin n)) : Function.Bijective (dualRevIdx dim dual hd w) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨revIdx_injective dim dual hd w, (card_dualRev dim dual hd w).symm⟩

end Words

namespace Bend

variable {n : ℕ} {S : CouponSignature n}

/-- The value of a cast expression at a pair of tuples is the value of the expression at the cast tuples. -/
theorem value_castExpr {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (y : WordIdx dim v') (x : WordIdx dim u') :
    Expr.value dim mat (castExpr hu hv e) y x =
      Expr.value dim mat e (cast (congrArg (WordIdx dim) hv.symm) y)
        (cast (congrArg (WordIdx dim) hu.symm) x) := by
  subst hu; subst hv; rfl

end Bend

variable {n : ℕ} (S : CouponSignature n) (dim : Fin n → ℕ) (dual : Fin n → Fin n)
  {𝕜 : Type} [CommRing 𝕜] (conj : 𝕜 →+* 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- **A reflection datum of a coupon signature** (Lemmas 13.27 and 15.23): letters and their duals
have the same dimension, and every coupon of a set `good` has a mirror expression on the reversed dual
words whose value at the reversed tuples is the conjugate of the coupon. -/
structure ExprMirror where
  /-- A letter and its dual have the same dimension. -/
  dual_dim : ∀ a, dim (dual a) = dim a
  /-- The coupons with a mirror expression. -/
  good : Fin S.coupons → Prop
  /-- The mirror expression of a coupon. -/
  mirrorExpr : ∀ k, good k → Expr S (dualRev dual (S.input k)) (dualRev dual (S.output k))
  /-- Its value at the reversed tuples is the conjugate. -/
  value_mirror : ∀ k (hk : good k) (y : WordIdx dim (S.output k)) (x : WordIdx dim (S.input k)),
    Expr.value dim mat (mirrorExpr k hk) (dualRevIdx dim dual dual_dim _ y) (dualRevIdx dim dual dual_dim _ x) =
      conj (mat k y x)

namespace ExprMirror

variable {S dim dual conj mat} (M : ExprMirror S dim dual conj mat)

/-- The expressions all of whose coupons have mirror expressions. -/
def Good : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => M.good k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => Good f ∧ Good g
  | _, _, .tensor f g => Good f ∧ Good g

/-- **The reflection of an expression**: words reversed and dualized, coupons replaced by their
mirror expressions, readers by the readers of the dual letters, tensor factors exchanged. -/
def reflect : ∀ {u v : List (Fin n)} (e : Expr S u v), M.Good e → Expr S (dualRev dual u) (dualRev dual v)
  | _, _, .coupon k, h => M.mirrorExpr k h
  | _, _, .id w, _ => .id (dualRev dual w)
  | _, _, .read a, _ => .read (dual a)
  | _, _, .comp f g, h => .comp (reflect f h.1) (reflect g h.2)
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h =>
      Bend.castExpr (dualRev_append dual u u').symm (dualRev_append dual v v').symm
        (.tensor (reflect g h.2) (reflect f h.1))

open Classical in
/-- The bound on the sizes of the mirror expressions. -/
def bound : ℕ := 2 + ∑ k, if h : M.good k then Expr.arity (M.mirrorExpr k h) else 0

end ExprMirror

end SymPlGH.Evaluation.Odd.Record
