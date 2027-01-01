module

public import SymPlGH.Paper.AbsorbLemma

/-!
# Lemma 25.1 (couplings `± i` belong to `H`)

Lemma 25.1 of the paper: if a matrix without magnitudes has a factorisation with the sign law
(`GridPresentation`, whose fields include the sign law), for a bipartite or for a nonbipartite
block (`GridPresentation.IsOrdinary`), it has one of the same kind in which no coupling is
equal to `± i` (`GridPresentation.Reduced`). The factorisation is `GridPresentation.absorb`.

* `exists_noImaginaryCoupling`: bipartite blocks;
* `exists_noImaginaryCoupling_ordinary`: nonbipartite blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AbsorbPrinted

open SymPlGH.Structure

/-- **Lemma 25.1**, bipartite blocks. -/
theorem exists_noImaginaryCoupling_core {l r : ℕ} {A : Fin l → Fin r → ℂ} (P : GridPresentation A) :
    ∃ Q : GridPresentation A, Q.Reduced :=
  ⟨P.absorb, P.absorb_reduced⟩

/-- **Lemma 25.1**, nonbipartite blocks: the factorisation stays of the form of Theorem 24.2. -/
theorem exists_noImaginaryCoupling_ordinary {q : ℕ} {A : Fin q → Fin q → ℂ}
    (P : GridPresentation A) (ordinary : P.IsOrdinary) :
    ∃ Q : GridPresentation A, Q.IsOrdinary ∧ Q.Reduced :=
  ⟨P.absorb, P.absorb_isOrdinary ordinary, P.absorb_reduced⟩

end SymPlGH.Paper.AbsorbPrinted
