module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWirePfaffian

/-!
Local mode interleaving phases on one edge: the parity of crossings of right occupied modes past
later left occupied modes in the physical and in the public paired-state word, both computed in
closed form.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

/-- Crossings of right occupied modes past later left occupied modes
in the canonical interleaving of a single edge. -/
def physicalSameEdgePhase (k : ℕ) : ZMod 2 :=
  ∑ i : Fin k, ∑ j : Fin k,
    if j < i then 1 else 0

/-- Exactly one crossing for each increasing pair of occupied modes. -/
theorem physicalSameEdgePhase_eq_choose (k : ℕ) :
    physicalSameEdgePhase k = (k.choose 2 : ZMod 2) := by
  unfold physicalSameEdgePhase
  have hinner (i : Fin k) :
      (∑ j : Fin k, if j < i then (1 : ZMod 2) else 0) =
        (i.val : ZMod 2) := by
    rw [Finset.sum_boole]
    have hfilter :
        (Finset.univ.filter fun j : Fin k => j < i) =
          Finset.Iio i := by
      ext j
      simp
    rw [hfilter, Fin.card_Iio]
  simp_rw [hinner]
  have hsum : (∑ i : Fin k, i.val : ℕ) = k.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) k,
      Finset.sum_range_id, Nat.choose_two_right]
  calc
    (∑ i : Fin k, (i.val : ZMod 2)) =
        ((∑ i : Fin k, i.val : ℕ) : ZMod 2) := by norm_cast
    _ = (k.choose 2 : ZMod 2) :=
      congrArg (fun n : ℕ => (n : ZMod 2)) hsum

/-- In the public paired-state destination word, the complete right
block passes the complete left block. Each has parity `k mod 2`. -/
def publicSameEdgePhase (k : ℕ) : ZMod 2 :=
  (k : ZMod 2) * (k : ZMod 2)

/-- The public same-edge phase of `k` modes is `k` modulo two. -/
theorem publicSameEdgePhase_eq (k : ℕ) :
    publicSameEdgePhase k = (k : ZMod 2) := by
  have hcast : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) :=
    (ZMod.natCast_mod k 2).symm
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h | h <;>
    simp [publicSameEdgePhase, hcast, h]

/-- The exact local correction that a variance-aware Fock cup or
dual basis must account for. -/
theorem physical_add_public_sameEdgePhase (k : ℕ) :
    physicalSameEdgePhase k + publicSameEdgePhase k =
      ((k.choose 2 + k : ℕ) : ZMod 2) := by
  rw [physicalSameEdgePhase_eq_choose, publicSameEdgePhase_eq]
  norm_cast

/-- With two modes the physical phase is one and the public phase zero. -/
@[simp] theorem twoMode_sameEdgePhase :
    physicalSameEdgePhase 2 = 1 ∧ publicSameEdgePhase 2 = 0 := by
  constructor
  · rw [physicalSameEdgePhase_eq_choose]
    decide
  · rw [publicSameEdgePhase_eq]
    decide

end SymPlGH.Core.Gaussian
