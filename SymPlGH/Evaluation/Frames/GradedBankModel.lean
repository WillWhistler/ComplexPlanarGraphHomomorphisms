module

public import SymPlGH.Evaluation.Frames.GradedBank

/-!
# The model graded bank and the reason for the grading

See Lemma 13.19 (the balanced tensor product of bimodules over the reference `K`: the
tensorator `F(Y) ⊗ F(Z) → F(YZ)` is a coisometry, unitary on the balanced range) and Lemma 15.17.

* `physBank G`: the graded bank whose words are bigraded families themselves, tensored by the fibred
  product, with charts the graded maps into the word and as members every compression `Bᴴ T A` of a
  graded map `T`. Every field holds (series, parallel over the fibred product, relabelling,
  reassociation, isometries), for any finite set of points, in particular with off-diagonal letters.
* `offLetter`: at two points, the letter with one coordinate at the pair `(0, 1)` and none elsewhere (the
  shape of a carrier `W_{αβ}` of `K = M₂ ⊕ ℂ` between different points). Its balanced square is zero
  (`fprod_offLetter_empty`), while the product of its flat coordinates has one element; hence no chart of
  the square on the ungraded product `I × J` is isometric (`not_isometry_flat_offLetter`). This is why the
  tensor of charts is taken on the fibred product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- Reindexing a graded matrix along identity equivalences leaves it unchanged. -/
theorem gsub_refl {I J : GIdx G} (M : GMat I J) : gsub M (grefl J) (grefl I) = M := by
  funext a b
  simp [gsub, grefl]

omit [Fintype G] [DecidableEq G] in
/-- Reindexing a graded matrix twice is reindexing along the composite equivalences. -/
theorem gsub_gsub {I I' I'' J J' J'' : GIdx G} (M : GMat I J) (eJ : GEquiv J' J) (eI : GEquiv I' I)
    (fJ : GEquiv J'' J') (fI : GEquiv I'' I') :
    gsub (gsub M eJ eI) fJ fI = gsub M (gtrans fJ eJ) (gtrans fI eI) := by
  funext a b
  simp [gsub, gtrans, Matrix.submatrix_submatrix]

end SymPlGH.Evaluation.Frames
