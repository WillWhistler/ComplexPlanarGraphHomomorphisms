module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedTail
public import SymPlGH.Evaluation.Frames.FrameAppendRight

/-!
# Right actions of the frame with pairs by elements independent of the last pairs (Lemmas 15.17 and 13.19)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a bundle, the right
`K'`-action being the inverse passage of `K'`), Lemma 13.19.

* `cableBlocks_tupRenumber`, `rightActM_tupRenumber`: cables and right actions are unchanged when the slots are
  renumbered along an equality of lengths;
* `rightActM_adjoinedTailConst`: **the right action through the inverse passage of a carrier `P` of an element of the
  frame with `pB + pD` pairs that does not depend on the last pairs** is, with the labels of the last pairs moved
  beside the carrier, the right action of the frame with `pB` pairs through the inverse passage of the tensor of a
  carrier `Q` of those labels, passed by the crossings with their codes, with `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The cable through renumbered slots** is the cable through the original slots. -/
theorem cableBlocks_tupRenumber {Y : Type} [Fintype Y] [DecidableEq Y] (Q : ∀ r, Matrix (Y × F.X r) (F.X r × Y) ℂ)
    {n n' : ℕ} (h : n = n') {u : Fin n → σ} {u' : Fin n' → σ} (hu : ∀ i, u i = u' (Fin.cast h i)) (a c : F.Tup u) :
    cableBlocks (fun i => Q (u' i)) (F.tupRenumber h hu a) (F.tupRenumber h hu c) =
      cableBlocks (fun i => Q (u i)) a c := by
  subst h
  have e : u = u' := funext fun i => (hu i).trans (congrArg u' (Fin.cast_eq_self i))
  subst e
  rfl

/-- **The right action through the inverse passage is unchanged when the slots are renumbered.** -/
theorem rightActM_tupRenumber {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {n n' : ℕ} (h : n = n')
    {u : Fin n → σ} {u' : Fin n' → σ} (hu : ∀ i, u i = u' (Fin.cast h i)) (w : F.Tup u' → ℂ) (z x : F.Tup u)
    (y y' : Y) :
    rightActM (F.frameMul u') (F.framePassage P u')ᴴ w (F.tupRenumber h hu z, y) (F.tupRenumber h hu x, y') =
      rightActM (F.frameMul u) (F.framePassage P u)ᴴ (fun a => w (F.tupRenumber h hu a)) (z, y) (x, y') := by
  simp only [rightActM, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [← (F.tupRenumber h hu).sum_comp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [F.frameMul_tupRenumber, ← (F.tupRenumber h hu).sum_comp]
  refine congrArg (HMul.hMul _) ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 2
  exact congrFun (congrFun (F.cableBlocks_tupRenumber P.pass h hu B S) y') y

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The right action through the inverse passage of an element independent of the last pairs**
(Lemmas 15.17 and 13.19): read with the labels of the last `pD` pairs moved beside the carrier
through `ε`, it is the right action
of the frame with the first `pB` pairs through the inverse passage of the tensor of a carrier `Q` of those labels,
passed by the crossings with their codes (`hQ`), with `P`. -/
theorem rightActM_adjoinedTailConst {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {p pB pD : ℕ} (hp : p = pB + pD) (P : F.Carrier Y) (Q : F.Carrier Z) (ε : Z ≃ F.Tup (pairSorts pD))
    (hQ : ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (pairSorts pD j) r) (ε C) (ε A) x' x)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    rightActM (F.frameMul (adjoinedSort F O p)) (F.framePassage P (adjoinedSort F O p))ᴴ (adjoinedTailConst F O hp v) =
      (rightActM (F.frameMul (adjoinedSort F O pB)) (F.framePassage (Q.tensor P) (adjoinedSort F O pB))ᴴ v).submatrix
        (fun q => ((adjoinedSplit F O hp q.1).1, (ε.symm (adjoinedSplit F O hp q.1).2, q.2)))
        (fun q => ((adjoinedSplit F O hp q.1).1, (ε.symm (adjoinedSplit F O hp q.1).2, q.2))) := by
  ext ⟨z, y⟩ ⟨x, y'⟩
  have key := congrFun (congrFun (F.rightActM_appendedConst_eq P Q (pairSorts pD) ε hQ (adjoinedSort F O pB) v)
    (F.tupRenumber (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp) z, y))
    (F.tupRenumber (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp) x, y')
  rw [F.rightActM_tupRenumber] at key
  exact key

end SymPlGH.Evaluation.Odd
