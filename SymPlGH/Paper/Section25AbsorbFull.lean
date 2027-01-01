module

public import SymPlGH.Paper.Section25AbsorbPrinted

/-!
# Lemma 25.1 as printed

`SymPlGH.Paper.AbsorbPrinted.exists_noImaginaryCoupling_full`: Lemma 25.1 (couplings `± i` belong
to `H`) for bipartite and for nonbipartite blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AbsorbPrinted

open SymPlGH.Structure

/-- **Lemma 25.1 (couplings `± i` belong to `H`)**, as printed. If a matrix without magnitudes
has a factorisation with the sign law (`GridPresentation`), for a bipartite block, it has one in
which no coupling is equal to `± i` (`GridPresentation.Reduced`); and if the factorisation is for
a nonbipartite block (`GridPresentation.IsOrdinary`, the form of Theorem 24.2), it has one of the
same kind in which no coupling is equal to `± i`. -/
theorem exists_noImaginaryCoupling_full :
    (∀ {l r : ℕ} {A : Fin l → Fin r → ℂ} (_ : GridPresentation A),
      ∃ Q : GridPresentation A, Q.Reduced) ∧
    (∀ {q : ℕ} {A : Fin q → Fin q → ℂ} (P : GridPresentation A), P.IsOrdinary →
      ∃ Q : GridPresentation A, Q.IsOrdinary ∧ Q.Reduced) :=
  ⟨fun P => exists_noImaginaryCoupling_core P,
    fun P ordinary => exists_noImaginaryCoupling_ordinary P ordinary⟩

/-- **Lemma 25.1 (couplings ±i belong to H).** The printed statement: `exists_noImaginaryCoupling_full`. -/
alias exists_noImaginaryCoupling := exists_noImaginaryCoupling_full

end SymPlGH.Paper.AbsorbPrinted
