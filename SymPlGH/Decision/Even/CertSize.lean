module

public import SymPlGH.Decision.Even.CertAugComp
public import SymPlGH.Decision.Compile.Bal.Graded.PrimBound
public import SymPlGH.Algorithm.PrimrecFactorial
public import SymPlGH.Util.SharedFacts

/-!
# The size bound and the bounded specification of the sorted even branch

See Section 42.

The certificate of the even branch is a pair (shape, certificate of Theorem 11.1). The certificate of
Theorem 11.1 has size at most `primSize c` (with the bound of Theorem 45.2). The parameters
of Theorem 42.2 are monotone in the period and the order, so `evenM n` evaluates them at `h = n`, `q = n ^ (n + 2)`
(the order of the replica of a matrix of order at most `n`) and `b = n ≥ φ(h)`; the input length
`u` and `h`, `q_in` are bounded by `n = encode c + primSize c`. A shape of the even certificate has
length polynomial in `m` (Theorem 42.2): `evenSize κ c` bounds the pair by `primSize c + evenM n ^ κ`, for the
exponent `κ` of Theorem 42.2. The interval lists of Section 42 are unknowns of the sentence (`evenAug`), so they do not
count towards the size.

`evenSpecB` is the bounded specification of the branch with the even checks of `evenValid`, the
augmented sentence and this size. `evenSpecB_completeB` derives completeness from the existence statement
`EvenExistsW` (Lemma 14.20 with the bounds of Theorem 42.2), and `evenSpecB_soundBP` derives soundness from
the cyclic datum, the containment and the decision direction at a passing certificate. Completeness
needs one passing pair, so `EvenExistsW` asks for some candidate of Theorem 11.1 passing the full check
together with a shape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Bounded SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Algorithm.Language
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.TwoSorted

/-- **The quantity `m` of Theorem 42.2** at the bound `n` of the period, the order before replication and
the input length: `h = n`, `q = n ^ (n + 2)`, `b = n`, `P = 3 ^ (b q⁴)`, `k = q!`, `N = h / 2`,
`B_* = 2 N k² q^N (k Σ_{j ≤ q} (P q)^j)²` and `m = 2 + n + h + q + P + B_*`. -/
def evenM (n : ℕ) : ℕ :=
  let q := n ^ (n + 2)
  let P := 3 ^ (n * q ^ 4)
  let k := q.factorial
  let Bs := 2 * (n / 2) * k ^ 2 * q ^ (n / 2) * (k * ((List.range (q + 1)).map fun j => (P * q) ^ j).sum) ^ 2
  2 + n + n + q + P + Bs

/-- **The size bound of the even branch** at the exponent `κ` of Theorem 42.2. -/
def evenSize (κ : ℕ) (c : SheetCode) : ℕ := primSize c + evenM (Encodable.encode c + primSize c) ^ κ

section Comp

open Primrec

/-- The function `Nat.factorial` is primitive recursive. -/
alias factorial_pr := SymPlGH.Shared.primrec_factorial

/-- The function `evenM` is primitive recursive. -/
theorem evenM_primrec : Primrec evenM := by
  have hq : Primrec fun n : ℕ => n ^ (n + 2) := natPow_pr.comp Primrec.id (succ.comp succ)
  have hP : Primrec fun n : ℕ => 3 ^ (n * (n ^ (n + 2)) ^ 4) :=
    natPow_pr.comp (const 3) (nat_mul.comp Primrec.id (natPow_pr.comp hq (const 4)))
  have hk : Primrec fun n : ℕ => (n ^ (n + 2)).factorial := factorial_pr.comp hq
  have hN : Primrec fun n : ℕ => n / 2 := nat_div.comp Primrec.id (const 2)
  have hsum : Primrec fun n : ℕ => ((List.range (n ^ (n + 2) + 1)).map fun j =>
      (3 ^ (n * (n ^ (n + 2)) ^ 4) * n ^ (n + 2)) ^ j).sum :=
    list_sum_pr.comp (list_map (list_range.comp (succ.comp hq))
      (natPow_pr.comp (nat_mul.comp (hP.comp fst) (hq.comp fst)) snd).to₂)
  have hB := nat_mul.comp (nat_mul.comp (nat_mul.comp (nat_mul.comp (const 2) hN) (natPow_pr.comp hk (const 2)))
    (natPow_pr.comp hq hN)) (natPow_pr.comp (nat_mul.comp hk hsum) (const 2))
  exact (nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp (const 2) Primrec.id) Primrec.id)
    hq) hP) hB).of_eq fun _ => rfl

/-- **The size bound is computable.** -/
theorem evenSize_computable (κ : ℕ) : Computable (evenSize κ) :=
  Primrec.nat_add.to_comp.comp primSize_computable
    ((natPow_pr.comp evenM_primrec (const κ)).to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.encode primSize_computable))

end Comp

/-! ### The bounded specification -/

variable (more : MoreIds)
  (hmore : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => more x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- **The bounded specification of the sorted even branch** (Theorems 42.2 and 45.2): the even checks
`evenValid more`, the augmented sentence of the header layout and the size `evenSize κ`. -/
def evenSpecB (κ : ℕ) : BoundedSpec :=
  evenSpecA (evenValid more) (evenValid_computable hmore) evenAug_layOf_computable (evenSize κ)
    (evenSize_computable κ)

/-- **Soundness of the even branch in the bounded form** (for Theorem 42.1): if at every
passing certificate at a sorted sheet there are the cyclic datum of Theorem 11.1 at the size of the layout, with its
tag period not divisible by `3`, the containment of Theorem 42.1 for the data of the slot model and
the decision direction
of Theorem 11.1,
the branch is sound; the structure of the certificate comes from the even checks (`evenValid_struct`). -/
theorem evenSpecB_soundBP {κ : ℕ} (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedEven = evenSpecB more hmore κ)
    (producers : ∀ (c : SheetCode) (S : EdgeProblem) (s : Shape) (w : PrimCert),
      branchOf c = Compile.Bal.Branch.sortedEven → Denotes c S → (sheet : S.IsSheet) → PrimaryDataOf S →
        primaryCertFull c w = true → evenValid more c (cycOf c w) s = true → (hok : LayOK s (layOf s)) →
        (hq : (layOf s).q ^ 4 = (layOf s).kd (layOf s).mk) →
        ∃ (entryPeriod : ℕ) (Pr : Presentation (layOf s).q (layOf s).q) (Rp : ResiduePalette Pr)
          (Dp : FramedProductData Pr Rp) (Cy : FramedCyclicPresentation Dp entryPeriod),
          Nat.Coprime 3 Cy.tagPeriod ∧ EvenContain s (layOf s) hok hq Cy ∧
          ((∀ f ∈ Cy.leftNeutralTables, SymPlGH.HasTorsionRatios f) → S.ExactFlat (S.sheetPeriod sheet))) :
    BranchSoundBP spec Compile.Bal.Branch.sortedEven :=
  evenSpecA_soundBP spec he (evenSpecA_inputs (fun _ _ _ h => evenValid_struct h) producers)

end SymPlGH.Decision.Even.Cert
