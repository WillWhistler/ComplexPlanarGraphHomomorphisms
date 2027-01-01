module

public import SymPlGH.Even.Direct.IslandReconstruction

/-!
# The value of an island owner

Lemma 14.22: an owner whose recipe is `J ∘ (ω ⊗ 1)` (shore R) or `J ∘ (1 ⊗ ω)` (shore L), with `ω` a vacuum of the bank
of the shore `s` on the one-letter word of the dual of its current and `J` reading the candidate of
Lemma 14.22 on the boundary word `Y`, is the filled state `ψ` of the island on `Y`, provided the range of
`ψ` lies in the current of `ω` (`islandOwner_eval`, from `IslandCompletion.reconstruct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {s : Bool}

omit [StarRing K] in
/-- A sum over the assignments of a one-letter word. -/
theorem sumOver_single (dim : ℕ → ℕ) (a : Letter) (f : List ℕ → K) :
    sumOver dim [a] f = ∑ i : Fin (dim a.1), f [i.val] := rfl

/-- The owner `J ∘ (ω ⊗ 1)` or `J ∘ (1 ⊗ ω)` sums `J` against the vacuum over the one letter of its
current. -/
theorem islandOwner_value (ω : ℕ) (N : ℕ) (ws : WordProgram) (e src tgt : ℕ) (J : Expr) (he : ws.word e = [])
    (hsrc : ws.word src = []) (htgt : ws.word tgt = [(N,true)]) (hJ : J.src ws = [(N,true)]) (r : List ℕ) :
    (Expr.comp (islandVacua s e (.coupon ω src tgt)) J).eval T.alphabet ws r [] =
      ∑ t : Fin (T.alphabet.dim N), T.alphabet.coupon ω [] [(N,true)] [t.val] [] * J.eval T.alphabet ws r [t.val] := by
  have tgtT : (islandVacua s e (.coupon ω src tgt)).tgt ws = [(N,true)] := by
    cases s <;> simp [islandVacua,Expr.tgt,he,htgt]
  have vacEval : ∀ t : ℕ, (islandVacua s e (.coupon ω src tgt)).eval T.alphabet ws [t] [] =
      T.alphabet.coupon ω [] [(N,true)] [t] [] := by
    intro t
    cases s <;> simp [islandVacua,Expr.eval,Expr.tgt,Expr.src,he,hsrc,htgt]
  simp only [Expr.eval,tgtT,hJ,ite_true,sumOver_single,vacEval]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end SymPlGH.Record.Direct
