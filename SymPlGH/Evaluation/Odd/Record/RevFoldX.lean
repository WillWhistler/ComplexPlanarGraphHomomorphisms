module

public import SymPlGH.Evaluation.Odd.Record.JoinFoldX

/-!
# The fold of a tree of intervals over its reversed preorder entries

Lemma 15.24 (at a join the two child matrices are tensored).

The code of a tree of intervals is printed in preorder: a join before its two halves. Reversed, the preorder lists the
entries of the right half, then those of the left half, then the join. The fold over the reversed preorder entries
with a stack (`joinStepXr`: a leaf pushes its value, a join replaces the two top values `x₁ :: x₂ :: _` by the value of
the join of `x₁` and `x₂`, the top value being the left half) pushes the value of the root (`stateAfterXr_pre`), and
the capped fold returns it when the values of all subtrees are bounded (`treeFoldXr_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} {P : Presentation d}

local notation "NB" => natBitEncoding

namespace JVTreeX

variable {K E : Type}

/-- **The preorder entries**: a join flag with the static data of a join, before the entries of its halves. -/
def preEntries (x₀ : NodeVal K × E) : JVTreeX K E → List ((Bool × (NodeVal K × E)) × JoinData K)
  | leaf x e => [((true, (x, e)), ([], ([], ([], 0))))]
  | node sch vsch tests gram l r => ((false, x₀), (sch, (vsch, (tests, gram)))) :: (preEntries x₀ l ++ preEntries x₀ r)

end JVTreeX

variable (P)

/-- **One step of the fold over the reversed preorder**: a leaf pushes its value, a join replaces the two top values
`x₁ :: x₂ :: _` by the value of the join of `x₁` and `x₂`. -/
def joinStepXr (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    Program (List (NodeVal P.K × X.E) × ((Bool × (NodeVal P.K × X.E)) × JoinData P.K))
      (List (NodeVal P.K × X.E)) (prodBitEncoding (stackXBits P X) (entryXBits P X)) (stackXBits P X) :=
  let S := stackXBits P X
  let E := entryXBits P X
  let V := valXBits P X
  let st : Program _ _ (prodBitEncoding S E) S := projectFirst S E
  let e : Program _ _ (prodBitEncoding S E) E := projectSecond S E
  let flag := (projectFirst boolBitEncoding V).comp ((projectFirst _ _).comp e)
  let val := (projectSecond boolBitEncoding V).comp ((projectFirst _ _).comp e)
  let jd := (projectSecond _ (joinDataBits P)).comp e
  let x₁ := (getAt V (valX₀ X)).comp ((constant _ NB 0).fanout st)
  let x₂ := (getAt V (valX₀ X)).comp ((constant _ NB 1).fanout st)
  let pushLeaf := (consFramedList V).comp (val.fanout st)
  let pushNode := (consFramedList V).comp (((joinValXProgram conj c X).comp (jd.fanout (x₁.fanout x₂))).fanout
    ((dropPrefixFramedList V 2).comp st))
  (selectByBool S).comp (flag.fanout (pushLeaf.fanout pushNode))

variable {P}

/-- The reverse join step on a leaf pushes its value. -/
theorem joinStepXr_leaf (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (st : List (NodeVal P.K × X.E))
    (x : NodeVal P.K × X.E) (jd : JoinData P.K) :
    (joinStepXr P conj c X).run (st, ((true, x), jd)) = x :: st := by
  simp [joinStepXr]

/-- The reverse join step on a node pushes the joined value of the two top entries. -/
theorem joinStepXr_node (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (st : List (NodeVal P.K × X.E))
    (x₁ x₂ x₀ : NodeVal P.K × X.E) (jd : JoinData P.K) :
    (joinStepXr P conj c X).run (x₁ :: x₂ :: st, ((false, x₀), jd)) =
      joinValX conj c X jd.1 jd.2.1 jd.2.2.1 jd.2.2.2 x₁ x₂ :: st := by
  simp [joinStepXr, joinValXProgram_run]

/-- **The fold over the reversed preorder entries pushes the value of the root.** -/
theorem stateAfterXr_pre (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    ∀ (t : JVTreeX P.K X.E) (st : List (NodeVal P.K × X.E)),
      stateAfter (joinStepXr P conj c X).run st (t.preEntries (valX₀ X)).reverse = t.eval conj c X :: st
  | .leaf x e, st => by
    simp [stateAfter, JVTreeX.preEntries, JVTreeX.eval, joinStepXr_leaf]
  | .node sch vsch tests gram l r, st => by
    have hr := stateAfterXr_pre conj c X r st
    have hl := stateAfterXr_pre conj c X l (r.eval conj c X :: st)
    simp only [stateAfter] at hl hr ⊢
    simp only [JVTreeX.preEntries, List.reverse_cons, List.reverse_append, List.foldl_append, hr, hl,
      List.foldl_cons, List.foldl_nil, joinStepXr_node]
    rfl

/-- The reversed pre-entries of a node end with the node entry. -/
theorem preEntries_reverse_node {K E : Type} (x₀ : NodeVal K × E) (sch : List (List Term))
    (vsch : List (List (VTerm K))) (tests : List ℕ) (gram : ℕ) (l r : JVTreeX K E) :
    ((JVTreeX.node sch vsch tests gram l r).preEntries x₀).reverse =
      (r.preEntries x₀).reverse ++ (l.preEntries x₀).reverse ++ [((false, x₀), (sch, (vsch, (tests, gram))))] := by
  simp [JVTreeX.preEntries]

/-- **Every intermediate state of the fold over the reversed preorder is the start with some subtree values on top.** -/
theorem stateAfterXr_prefix (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    ∀ (t : JVTreeX P.K X.E) (st : List (NodeVal P.K × X.E)) (consumed : List ((Bool × (NodeVal P.K × X.E)) ×
      JoinData P.K)), consumed <+: (t.preEntries (valX₀ X)).reverse →
      ∃ sub : List (NodeVal P.K × X.E), stateAfter (joinStepXr P conj c X).run st consumed = sub ++ st ∧
        sub.Subperm (t.evals conj c X)
  | .leaf x e, st, consumed, h => by
    simp only [JVTreeX.preEntries, List.reverse_singleton] at h
    rcases List.prefix_cons_iff.mp h with rfl | ⟨u, rfl, hu⟩
    · exact ⟨[], rfl, List.nil_subperm⟩
    · have hu' : u = [] := List.eq_nil_of_prefix_nil hu
      subst hu'
      exact ⟨[(x, e)], by simp [stateAfter, joinStepXr_leaf], List.Subperm.refl _⟩
  | .node sch vsch tests gram l r, st, consumed, h => by
    rw [preEntries_reverse_node] at h
    rcases List.prefix_concat_iff.mp h with hfull | hpre
    · refine ⟨[JVTreeX.eval conj c X (.node sch vsch tests gram l r)], ?_, ?_⟩
      · rw [hfull, ← preEntries_reverse_node]
        exact stateAfterXr_pre conj c X (.node sch vsch tests gram l r) st
      · exact List.Sublist.subperm (by simp [JVTreeX.evals, JVTreeX.eval])
    · rcases prefix_append_cases hpre with hr | ⟨u, rfl, hu⟩
      · obtain ⟨sub, hs, hp⟩ := stateAfterXr_prefix conj c X r st consumed hr
        exact ⟨sub, hs, hp.trans (List.Sublist.subperm (by simp [JVTreeX.evals]))⟩
      · obtain ⟨sub, hs, hp⟩ := stateAfterXr_prefix conj c X l (r.eval conj c X :: st) u hu
        refine ⟨sub ++ [r.eval conj c X], ?_, ?_⟩
        · have hst : stateAfter (joinStepXr P conj c X).run st ((r.preEntries (valX₀ X)).reverse ++ u) =
              stateAfter (joinStepXr P conj c X).run (stateAfter (joinStepXr P conj c X).run st
                (r.preEntries (valX₀ X)).reverse) u := by
            simp [stateAfter, List.foldl_append]
          rw [hst, stateAfterXr_pre, hs]
          simp
        · have h1 : (sub ++ [r.eval conj c X]).Subperm (l.evals conj c X ++ r.evals conj c X) :=
            hp.append (List.singleton_subperm_iff.mpr (JVTreeX.eval_mem_evals conj c X r))
          refine h1.trans (List.Sublist.subperm ?_)
          simp [JVTreeX.evals]

/-- **The states of the fold over the reversed preorder are bounded** when the values of every subtree are. -/
theorem stateAfterXr_size_le (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (t : JVTreeX P.K X.E) (B : ℕ)
    (hB : ∀ x ∈ t.evals conj c X, (valXBits P X).size x ≤ B)
    (consumed : List ((Bool × (NodeVal P.K × X.E)) × JoinData P.K))
    (h : consumed <+: (t.preEntries (valX₀ X)).reverse) :
    (stackXBits P X).size (stateAfter (joinStepXr P conj c X).run [] consumed) ≤ 2 * (t.size * (B + 1) + 1) := by
  obtain ⟨sub, hs, hp⟩ := stateAfterXr_prefix conj c X t [] consumed h
  rw [hs, List.append_nil]
  refine (listBitEncoding_size_le _ sub B fun x hx => hB x (hp.subset hx)).trans ?_
  have hlen : sub.length ≤ t.size := (JVTreeX.length_evals conj c X t) ▸ hp.length_le
  have : sub.length * (B + 1) ≤ t.size * (B + 1) := Nat.mul_le_mul_right _ hlen
  omega

end SymPlGH.Evaluation.Odd.Record.JoinProg
