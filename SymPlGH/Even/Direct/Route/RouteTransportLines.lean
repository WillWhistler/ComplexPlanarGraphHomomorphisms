module

public import SymPlGH.Even.Direct.Route.RouteWordLines
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransportFold
public import SymPlGH.Evaluation.Odd.Record.TransportRead
public import SymPlGH.Even.Direct.TransportLabel

/-!
# The typed images of the transports are line expressions

Lemma 14.37, read at the lifts of the letters
(Lemma 14.24).

A transport read through a word `X` from the current `M` has line letters at every lift (`lineL_transportRead`) when
the letters of `X` are lines at every lift and so is every current reached from `M` along `X`: the currents form a set
closed under the transports, containing `M`, of line letters (`lineL_transportFold`). An expression equal to it up to
its words has the same line letters (`lineL_of_heq`), so at a transport label whose entries are transport reads
(`TransportTableRead`) the typed image of every entry is a line expression at every lift
(`lineExpr_typedImage_transportTable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lines

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}

/-- Two expressions equal up to their words have the same line letters. -/
theorem lineL_of_heq {u v u' v' : List (Fin R₀.letters)} {e : OExpr R₀.signature u v}
    {e' : OExpr R₀.signature u' v'} (hu : u = u') (hv : v = v') (h : HEq e e') :
    LineL M T e ↔ LineL M T e' := by
  subst hu hv
  cases eq_of_heq h
  rfl

variable {lo : Letter → Fin R₀.letters} {cl : ℕ → Fin R₀.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R₀.signature.coupons}
  {tin : ∀ x M, R₀.signature.input (tp x M) = [lo x, cl M]}
  {tout : ∀ x M, R₀.signature.output (tp x M) = [cl (tr x M), lo x]}

/-- **A letter transport has line letters at every lift** when its letter and its two currents do. -/
theorem lineL_transportLeaf (x : Letter) (N : ℕ) (hx : ∀ l : H, M.isLine (T.lo l (lo x)))
    (hN : ∀ l : H, M.isLine (T.lo l (cl N))) (hN' : ∀ l : H, M.isLine (T.lo l (cl (tr x N)))) :
    LineL M T (transportLeaf lo cl tr tp tin tout x N) := by
  rw [transportLeaf_eq, lineL_castTarget, lineL_castSource]
  intro a ha l
  rw [tin, tout] at ha
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact hx l
  · exact hN l
  · exact hN' l
  · exact hx l

variable (P : ℕ → Prop) (hc : ∀ N, P N → ∀ l : H, M.isLine (T.lo l (cl N))) (hP : ∀ x N, P N → P (tr x N))

include hc hP in
/-- **The transport fold through a word has line letters at every lift** when the letters of the word do and the
current is in a set of currents of line letters closed under the transports. -/
theorem lineL_transportFold (M₀ : ℕ) (hM : P M₀) :
    ∀ X : Word, (∀ y ∈ X, ∀ l : H, M.isLine (T.lo l (lo y))) →
      LineL M T (transportFold lo cl tr tp tin tout X M₀)
  | [], _ => by
      intro a ha l
      rw [List.mem_singleton.mp ha]
      exact hc M₀ hM l
  | x :: X, hX => by
      have hX' : ∀ y ∈ X, ∀ l : H, M.isLine (T.lo l (lo y)) := fun y hy => hX y (List.mem_cons_of_mem x hy)
      have hW : P (trW tr X M₀) := TransportLabel.trW_mem tr {N | P N} (fun y N h => hP y N h) X M₀ hM
      refine And.intro (And.intro ?_ (lineL_transportFold M₀ hM X hX'))
        (And.intro (lineL_transportLeaf x _ (hX x List.mem_cons_self) (hc _ hW) (hc _ (hP x _ hW))) ?_)
      · intro a ha l
        rw [List.mem_singleton.mp ha]
        exact hX x List.mem_cons_self l
      · intro a ha l
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        exact hX' y hy l

include hc hP in
/-- **The transport read has line letters at every lift** under the hypotheses of `lineL_transportFold`. -/
theorem lineL_transportRead (M₀ : ℕ) (hM : P M₀) (X : Word) (hX : ∀ y ∈ X, ∀ l : H, M.isLine (T.lo l (lo y))) :
    LineL M T (transportRead lo cl tr tp tin tout X M₀) := by
  have hW : P (trW tr X M₀) := TransportLabel.trW_mem tr {N | P N} (fun y N h => hP y N h) X M₀ hM
  refine And.intro (lineL_transportFold P hc hP M₀ hM X hX) (And.intro (And.intro ?_ (hc _ hW)) ?_)
  · intro a ha l
    rw [List.mem_singleton.mp ha]
    exact hc _ hW l
  · intro a ha l
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact hX y hy l

end Lines

section Table

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) {X : CompressedExpansion R₀.signature} {cl : ℕ → Fin R₀.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R₀.signature.coupons}
  {tin : ∀ x M, R₀.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R₀.signature.output (tp x M) = [cl (tr x M), X.letterOf x]} {trLabel : ℕ}

/-- **The typed images of the entries of a transport table are line expressions** (Lemma 14.37): at a
transport label whose entries are transport reads, when the letters of the travelling words are lines at every lift and
the currents of the source port words are in a set of currents of line letters closed under the transports. -/
theorem lineExpr_typedImage_transportTable
    (htable : TransportTableRead X cl tr tp tin tout trLabel) (hcl : ∀ N, cl N = X.letterOf (N, false))
    (P : ℕ → Prop)
    (hc : ∀ N, P N → ∀ l : H, M.isLine (T.lo l (cl N))) (hP : ∀ x N, P N → P (tr x N))
    (hcur : ∀ (u v : Word) (e : OExpr R₀.signature (u.map X.letterOf) (v.map X.letterOf)),
      X.table trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → P N)
    (hY : ∀ (u v : Word) (e : OExpr R₀.signature (u.map X.letterOf) (v.map X.letterOf)),
      X.table trLabel u v = some e → ∀ y ∈ u, ∀ l : H, M.isLine (T.lo l (X.letterOf y))) :
    ∀ (u v : Word) (e : OExpr R₀.signature (u.map X.letterOf) (v.map X.letterOf)),
      X.table trLabel u v = some e → ∀ (ρ : H) (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ e),
        LineExpr M (LiftedLetters.typedImage I ρ e hU) := by
  intro u v e he ρ hU
  refine lineExpr_typedImage_of_lineL I ρ e hU ?_
  obtain ⟨Y, N, hu, hv, hheq⟩ := htable u v e he
  have hN := hcur u v e he Y N hu
  have hYl : ∀ y ∈ Y, ∀ l : H, M.isLine (T.lo l (X.letterOf y)) := fun y hy =>
    hY u v e he y (by rw [hu]; exact List.mem_append_left _ hy)
  refine (lineL_of_heq ?_ ?_ hheq).mpr (lineL_transportRead P hc hP N hN Y hYl)
  · rw [hu, List.map_append, List.map_singleton, hcl]
  · rw [hv, List.map_cons, hcl]

end Table

end SymPlGH.Record.Direct
