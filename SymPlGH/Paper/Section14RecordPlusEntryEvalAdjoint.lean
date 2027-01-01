module

public import SymPlGH.Even.Direct.Even.EvenRouteForced
public import SymPlGH.Even.Direct.TransportSquares

/-!
# The adjoint of a natural coupon is natural

The passages of a code through the letters of the datum have self-adjoint blocks (they are magic), so the passages
through a word of two letters have self-adjoint blocks (`passageBlock_wordC_pair_conjTranspose`). Hence the adjoint
of a map intertwining the passages through two words intertwines them in the other direction
(`wordIntertwines_conjTranspose`), and a coupon of two letters on each side whose words are those of a natural coupon
exchanged, with the conjugate entries read across, is natural for every code (`codeNatural_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

section Words

variable {n : ℕ} {dim : Fin n → ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The adjoint of a map intertwining two passages with self-adjoint blocks intertwines them the other way.** -/
theorem wordIntertwines_conjTranspose {u v : List (Fin n)} {cu : Matrix (WordIdx dim u × X) (X × WordIdx dim u) ℂ}
    {cv : Matrix (WordIdx dim v × X) (X × WordIdx dim v) ℂ} {f : Matrix (WordIdx dim v) (WordIdx dim u) ℂ}
    (hu : ∀ l' l, (passageBlock cu l' l)ᴴ = passageBlock cu l' l)
    (hv : ∀ l' l, (passageBlock cv l' l)ᴴ = passageBlock cv l' l) (h : WordIntertwines cu cv f) :
    WordIntertwines cv cu fᴴ := by
  intro l' l
  have h' := congrArg Matrix.conjTranspose (h l' l)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hu, hv] at h'
  exact h'.symm

/-- **The passage through a word of two letters has self-adjoint blocks** when the passages through the letters do. -/
theorem passageBlock_wordC_pair_conjTranspose (c : ∀ j, Matrix (Fin (dim j) × X) (X × Fin (dim j)) ℂ)
    (hc : ∀ j l' l, (passageBlock (c j) l' l)ᴴ = passageBlock (c j) l' l) (a b : Fin n) (l' l : X) :
    (passageBlock (wordC c [a, b]) l' l)ᴴ = passageBlock (wordC c [a, b]) l' l := by
  rw [passageBlock_wordC_pair, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hc, hc, Matrix.conjTranspose_one]

end Words

section Datum

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The passages of a code through the letters of the datum have self-adjoint blocks** (they are magic). -/
theorem passageBlock_letter_conjTranspose (s : C.sorts) (j : Fin (2 * names.length)) (l' l : C.family.X s) :
    (passageBlock ((C.letterCarrier j).pass s) l' l)ᴴ = passageBlock ((C.letterCarrier j).pass s) l' l :=
  ((C.letterCarrier j).magic s).hermitian l' l

/-- **A coupon whose words are those of a natural coupon of two letters on each side exchanged, with the conjugate
entries read across, is natural for every code**: its matrix is the adjoint of the matrix of the natural
coupon. -/
theorem codeNatural_adjoint {k k' : Fin C.coupons} {a b a' b' : Letter}
    (hk : C.couponWords k = ([a, b], [a', b'])) (hk' : C.couponWords k' = ([a', b'], [a, b]))
    (ht : ∀ o i, e (C.couponTable k' o i) = star (e (C.couponTable k i o))) (h : C.CodeNatural k) :
    C.CodeNatural k' := by
  intro s
  have hs := h s
  unfold SymPlGH.Record.Direct.EvenDatumCore.couponMatrixC at hs ⊢
  rw [hk] at hs
  rw [hk']
  have hA := wordIntertwines_conjTranspose
    (fun l' l => passageBlock_wordC_pair_conjTranspose _ (fun j => passageBlock_letter_conjTranspose C s j) _ _ l' l)
    (fun l' l => passageBlock_wordC_pair_conjTranspose _ (fun j => passageBlock_letter_conjTranspose C s j) _ _ l' l)
    hs
  have hm : (fun o i => e (C.couponTable k' (idxList C.dim [C.lo a, C.lo b] o)
        (idxList C.dim [C.lo a', C.lo b'] i)) : Matrix (WordIdx C.dim [C.lo a, C.lo b])
          (WordIdx C.dim [C.lo a', C.lo b']) ℂ) =
      (fun o i => e (C.couponTable k (idxList C.dim [C.lo a', C.lo b'] o) (idxList C.dim [C.lo a, C.lo b] i)) :
        Matrix (WordIdx C.dim [C.lo a', C.lo b']) (WordIdx C.dim [C.lo a, C.lo b]) ℂ)ᴴ := by
    funext o i
    exact ht _ _
  have key : WordIntertwines (wordC (fun j => (C.letterCarrier j).pass s) [C.lo a', C.lo b'])
      (wordC (fun j => (C.letterCarrier j).pass s) [C.lo a, C.lo b])
      (fun o i => e (C.couponTable k' (idxList C.dim [C.lo a, C.lo b] o) (idxList C.dim [C.lo a', C.lo b'] i)) :
        Matrix (WordIdx C.dim [C.lo a, C.lo b]) (WordIdx C.dim [C.lo a', C.lo b']) ℂ) := by
    rw [hm]
    exact hA
  exact key

end Datum

end SymPlGH.Paper.Section14Record
