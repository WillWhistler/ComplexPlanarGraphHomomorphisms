module

public import SymPlGH.Paper.Section15PrintedFullTransparentWeight
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum
public import SymPlGH.Problem.Cyclic.CyclicFramedCheckerboard
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType

/-!
# Lemma 15.26 (iii) at the datum of the odd branch

Lemma 15.26 (iii) at the support pair of the datum of the odd branch (the odd replica of an
outcome of Lemma 45.1, at the period `2^t`), for every pair of Hadamard charts of the pair: the
weight `w` of the pair is transparent for the passage of `F_L` through `Y`, and `H w` for the
passage of `F_R` through the support wire of the leg `l(L, 1)`, with every multiple of them. The
period, the torsion of the entries, the Hadamard core, the finitely many rays, the conjugation
and the square roots are those of the datum.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **Lemma 15.26 (iii)** at the datum of the odd branch, for every pair of Hadamard charts of its
support pair. -/
theorem lemma_15_26_iii_at_datum {P : SymPlGH.Decision.Branch.PrimaryData F B} (X : OddRNatDatum P)
    (Xc : DoubleHadamardCharts (oddReplicaFrame P).presentation X.pair.rightSupport X.pair.leftSupport) :
    type_of% (lemma_15_26_iii_printed X.pair Xc (2 ^ P.t) (oddReplica P).entryPositive
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) (oddReplica P).entryPeriodic
      ((oddReplica P).local_isHadamard OddRNatDatum.colours_pos)
      (fun _ word => (oddReplica P).finite_markedRays_of_rawType X.finite word) X.conj X.keep X.roots) :=
  lemma_15_26_iii_printed X.pair Xc (2 ^ P.t) (oddReplica P).entryPositive
    (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) (oddReplica P).entryPeriodic
    ((oddReplica P).local_isHadamard OddRNatDatum.colours_pos)
    (fun _ word => (oddReplica P).finite_markedRays_of_rawType X.finite word) X.conj X.keep X.roots

end SymPlGH.Paper.Section15Steps
