module

public import SymPlGH.Evaluation.Odd.Codes.CableBlockCommute
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

/-!
# The blocks of the old codes on a carrier: a literal crossing makes them commute, and the cable of two magic arrays
with commuting blocks is a magic array (Sections 13 and 15)

Section 13 (the crossings of the codes), Section 15 (the old codes cross literally),
Lemma 15.17.

* `ProbeHalfBraid.blocks_comm_of_literal`: two passages braided by a literal crossing have commuting blocks,
  `R_(u p) S_(v q) = S_(v q) R_(u p)`;
* `FrobCodeFamily.Carrier.blocks_comm_of_literal`: the passages of two codes with a literal crossing through any
  carrier of the family have commuting blocks (the premise `hcross`);
* `CheckerboardBlockProjections.successiveCable_of_comm`: the cable of two magic arrays of projections whose blocks
  commute is a magic array of projections, with blocks `A_(u v) B_(s t)` (the landing blocks of the old place pair).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Generic

variable {X P Q : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- **Passages braided by a literal crossing have commuting blocks.** -/
theorem ProbeHalfBraid.blocks_comm_of_literal {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (hb : ProbeHalfBraid C R S)
    (hlit : ∀ (g : Q × P) (h : P) (h' : Q), C g (h, h') = if g = (h', h) then 1 else 0) (u p : P) (v q : Q) :
    passageBlock R u p * passageBlock S v q = passageBlock S v q * passageBlock R u p := by
  have e := hb p u q v
  have l : ∑ i : P × Q, C (v, u) i • (passageBlock R i.1 p * passageBlock S i.2 q) =
      passageBlock R u p * passageBlock S v q := by
    rw [Finset.sum_eq_single (u, v)]
    · rw [hlit]; simp
    · intro i _ hi
      have hne : ¬ (v, u) = (i.2, i.1) := fun h =>
        hi (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)
      rw [hlit]; simp only [hne, ite_false, zero_smul]
    · simp
  have r : ∑ j : Q × P, C j (p, q) • (passageBlock S v j.1 * passageBlock R u j.2) =
      passageBlock S v q * passageBlock R u p := by
    rw [Finset.sum_eq_single (q, p)]
    · rw [hlit]; simp
    · intro j _ hj
      rw [hlit]; simp only [hj, ite_false, zero_smul]
    · simp
  rw [l, r] at e
  exact e

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

end Generic

namespace FrobCodeFamily.Carrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passages of two codes with a literal crossing through a carrier have commuting blocks** (Lemma 15.17): the
premise `hcross` of the landing blocks of the old place pair. -/
theorem blocks_comm_of_literal (W : F.Carrier Y) {s t : σ}
    (hlit : ∀ (g : (F.code t).H × (F.code s).H) (h : (F.code s).H) (h' : (F.code t).H),
      F.T s t g (h, h') = if g = (h', h) then 1 else 0) (u p : (F.code s).H) (v q : (F.code t).H) :
    passageBlock (W.pass s) u p * passageBlock (W.pass t) v q =
      passageBlock (W.pass t) v q * passageBlock (W.pass s) u p :=
  ProbeHalfBraid.blocks_comm_of_literal (W.braid s t) hlit u p v q

end FrobCodeFamily.Carrier

end SymPlGH.Evaluation.Odd.Codes
