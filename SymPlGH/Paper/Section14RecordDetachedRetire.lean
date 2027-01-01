module

public import SymPlGH.Paper.Section14RecordInterface

/-!
# The box of a detached tree placed in the content of a face (Lemma 14.22)

When a detached tree is replaced by its box, the box is placed in the content of the unshaded face whose reading holds
the items of the tree: the content, rotated so that the items come last, is juxtaposed with the box, and the strings
are closed against each other (`NVal.closeOut_tensor`): the new content at an index list `u c` of the remaining
string is the sum over the closed letters `v` of the old content at `u v` times the box at `v^r c`.

Lemma 14.22, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace NVal

theorem length_dualWord' (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

/-- **Closing a content against a box**: for a content on `U V` and a box on `V^∨ C`, the closing of their
juxtaposition at the end of `U` against `|V|` letters is, at `u c`, the sum over `v` of the content at `u v` times the
box at `v^r c`. -/
theorem closeOut_tensor (dim : ℕ → ℕ) (R φ : NVal) (U V C : Word) (hR : R.tgt = U ++ V)
    (hφ : φ.tgt = WordNode.dualWord V ++ C) (hRs : R.src = []) (hφs : φ.src = []) (u c : List ℕ)
    (hu : u.length = U.length) :
    (closeOut dim U.length V.length (R.tensor φ)).tgt = U ++ C ∧
      (closeOut dim U.length V.length (R.tensor φ)).f (u ++ c) [] =
        sumOver dim V (fun v => R.f (u ++ v) [] * φ.f (v.reverse ++ c) []) := by
  have lV := length_dualWord' V
  refine ⟨?_, ?_⟩
  · simp only [closeOut, tensor, hR, hφ, List.append_assoc]
    rw [List.take_left' rfl, show U.length + 2 * V.length = (U ++ (V ++ WordNode.dualWord V)).length by
      simp [lV]; omega]
    rw [show U ++ (V ++ (WordNode.dualWord V ++ C)) = (U ++ (V ++ WordNode.dualWord V)) ++ C by simp,
      List.drop_left]
  · simp only [closeOut, tensor, hR, hφ, hRs, hφs, List.length_nil, List.take_zero, List.drop_zero,
      List.append_assoc]
    have e : (List.drop U.length (U ++ (V ++ (WordNode.dualWord V ++ C)))).take V.length = V := by
      rw [List.drop_left, List.take_left' rfl]
    rw [e]
    refine sumOver_congr dim V fun v vv => ?_
    have lv : v.length = V.length := valid_length vv
    have e1 : (u ++ c).take U.length = u := List.take_left' hu
    have e2 : (u ++ c).drop U.length = c := List.drop_left' hu
    rw [e1, e2]
    have lUV : (U ++ V).length = U.length + V.length := List.length_append
    rw [lUV, show u ++ (v ++ (v.reverse ++ c)) = (u ++ v) ++ (v.reverse ++ c) by simp,
      List.take_left' (by simp [hu, lv]), List.drop_left' (by simp [hu, lv])]

end NVal

end SymPlGH.Paper.Section14Record
