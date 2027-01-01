module

public import SymPlGH.Decision.Even.EndState

@[expose] public section

noncomputable section

/-!
# The certified space of a certificate of the even case (Section 42.1)

The certified space of a certificate of the even case is the span of the tensors at two terminals that its sentence
tests: the members of the spanning list of the two-mark tree space at the name `0`, read on the marks, and the
contractions `x · (d^{0,a}_{ij})^* · yᵀ` (and with the transposed decomposition) of pairs of members of the spanning
lists of the one-mark tree spaces (`testVectors`).

* `certifiedSpace L`: the span of the test vectors of the lists `L`.
* `requiredTLL_le_certifiedSpace`: when the lists are closed under the rules, the tested space `T_LL` of the required
  spans lies in the certified space: the containment half of the certificate.
* `headTail_certifiedSpace_iff`: every head–tail difference vanishes on the certified space exactly when it vanishes at
  every test vector, which is what the sentence asks.
-/

namespace SymPlGH.Decision.Even

open Matrix

variable {K : Type} [Field K] {ι : Type} {M : Type} [Fintype M] [DecidableEq M]
  {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
  {N : NameData (K := K) Hc} {F : IntervalFrame (K := K) M Hc}

omit [Fintype M] [DecidableEq M] in
variable (N F) in
/-- **The certified space** of a certificate of the even case: the span of its test vectors, the two-mark list at the
name `0` read on the marks and the contractions of pairs from the one-mark lists. -/
def certifiedSpace (L : ∀ t, Set (F.V t)) : Submodule K (Matrix M M K) :=
  Submodule.span K (testVectors (N := N) (F := F) L)

omit [Fintype M] [DecidableEq M] in
/-- **Containment**: if every rule value on a tuple from the lists lies in the span of the receiving list, the tested
space `T_LL` of the required spans lies in the certified space. -/
theorem requiredTLL_le_certifiedSpace {R : ∀ t, Set (Rule K F.V t)} (L : ∀ t, Set (F.V t))
    (hL : ∀ t, ∀ r ∈ R t, ∀ x : ∀ i, F.V (r.input i),
      (∀ i, x i ∈ L (r.input i)) → r.map x ∈ Submodule.span K (L t)) :
    requiredTLL (N := N) (F := F) R ≤ certifiedSpace N F L :=
  TLL_le_span_testVectors L hL

/-- **The head–tail differences vanish on the certified space exactly when they vanish at every test vector**: a
head–tail difference of the reading `zipL` is a linear form. -/
theorem headTail_certifiedSpace_iff {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}
    {N' : NameData (K := K) Hc} {F' : IntervalFrame (K := K) (Fin d → C) Hc}
    (L : ∀ t, Set (F'.V t)) (head tail : (Fin d → C × C)) :
    (∀ v ∈ certifiedSpace N' F' L, zipL d v head = zipL d v tail) ↔
      ∀ v ∈ testVectors (N := N') (F := F') L, zipL d v head = zipL d v tail := by
  constructor
  · exact fun h v hv => h v (Submodule.subset_span hv)
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | smul a x _ hx => simp only [map_smul, Pi.smul_apply, hx]

end SymPlGH.Decision.Even
