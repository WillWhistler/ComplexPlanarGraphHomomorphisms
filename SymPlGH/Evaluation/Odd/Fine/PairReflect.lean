module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange

/-!
# Equalities of full members from their regular readings (Section 15)

Lemma 15.16 (the full power `K⁺` and the restriction to the regular corner), Lemma 15.17 (the
realisation `F_B(f)` of a matrix at the last pair of slots), Section 13 (the count of free
labels `Q Hᴴ Q' H Q = (|X| − m) Q`).

A full member of the form `PairOpened sort M f` (the identity on the slots before the last two, tensored with `f` on the
last two slots and the word) that reduces the regular projection `Q` is determined by its regular reading: two such
members with the same compression satisfy `(Q ⊗ 1)(M − N) = 0`, so their matrices on the last two slots agree when every
code has at least as many points as slots of its sort and the last two slots have different sorts
(`PairOpened.eq_zero_of_regular`, `PairReads.unique`), and a member is then determined by that matrix:

* `PairOpened.eq_of_same_tail`: two `PairOpened` members with the same matrix on the last two slots are equal.

Equations of the structural passage proved at the regular level hold for all of their full witnesses on the whole tuple
space (`fullMember_comp` and the other laws of the full member). Only witnesses of this form are compared; no other full
lift is claimed to be determined by its compression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Fine
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

omit [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] in
/-- Two members of the form `F_B(f)` with the same matrix `f` on the last two slots are equal. -/
theorem PairOpened.eq_of_same_tail : ∀ {n : ℕ} {sort : Fin (n+2) → σ}
    {M N : Matrix (F.Tup sort × W) (F.Tup sort × U) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × W) (F.Tup (lastTwo sort) × U) ℂ},
    PairOpened sort M f → PairOpened sort N f → M = N
  | 0, _, _, _, _, h, h' => Eq.trans h (Eq.symm h')
  | n + 1, sort, M, N, _, ⟨g, h, hg⟩, ⟨g', h', hg'⟩ => by
    have e : g = g' := PairOpened.eq_of_same_tail (n := n) hg hg'
    ext ⟨t,w⟩ ⟨u,v⟩
    rw [← Fin.cons_self_tail t, ← Fin.cons_self_tail u, h, h', e]

end SymPlGH.Evaluation.Odd.Fine
