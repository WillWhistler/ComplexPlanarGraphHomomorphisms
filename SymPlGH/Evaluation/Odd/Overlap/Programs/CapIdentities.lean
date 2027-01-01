module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.NormIdentity
public import SymPlGH.Evaluation.Odd.Overlap.Programs.BlockGram
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PathSum

/-!
# The partial overlaps at a cut

Theorem 15.22 (with `w_j` the remaining vector, at step `j` the next two
legs are permuted to the front and the positive reduced operator `M_z` is taken there; for the next squared norm
the unused legs of the partial diagram are joined to its adjoint) and Lemmas 12.7 and 12.8 (cap rule).

For a valid input with product states `a, b` on a word `w` of length `n`, the partial overlap
`u_j(X, Y) = Σ_x conj b(x Y) a(x X)` (`normU`) satisfies
* `u_0(X, Y) = conj b(Y) a(X)` (`normU_zero`), `u_n([], []) = b^* a` (`normU_full`);
* `u_{j+1}(X, Y) = Σ_e u_j(e X, e Y)` (`normU_succ`): the cap at the site `j`;
* the squared norm of `u_j` is the sum of the squared moduli of the reshaped vector
  `U (e₁, e₂) (X, Y) = u_j(e₁ X, e₂ Y)` (`normSq_split`), and the squared norm of `u_{j+1}` is
  the squared norm of its contraction `Σ_e U (e, e)` (`normSq_succ`).

`kernM` is the entry table of the reduced operator on the site `j`, `M(e, f) = Σ_r U e r conj U f r`.
`KernelIdentityStatement` is the kernel identity of the cap rule: the kernel test is `Tr(M M′)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Koszul CapBlocks
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The empty word has only the empty assignment. -/
theorem validLists_nil : Factor.validLists ([] : List (Fin S.types)) = {[]} := by
  ext ℓ
  rw [Factor.mem_validLists]
  simp

/-- A sum over the assignments of a one-letter word is a sum over the spin range. -/
theorem sum_validLists_single {M : Type} [AddCommMonoid M] (t : Fin S.types) (F : List ℕ → M) :
    ∑ y ∈ Factor.validLists [t], F y = ∑ e ∈ Finset.range (S.spin t), F [e] := by
  rw [sum_validLists_cons]
  simp [validLists_nil]

/-- The sum over the letters of the word after the site `j` splits off the letter at `j`. -/
theorem sum_validLists_drop {M : Type} [AddCommMonoid M] (w : List (Fin S.types)) {j : ℕ} (hj : j < w.length)
    (F : List ℕ → M) :
    ∑ X ∈ Factor.validLists (w.drop j), F X =
      ∑ e ∈ Finset.range (S.spin w[j]), ∑ X ∈ Factor.validLists (w.drop (j + 1)), F (e :: X) := by
  rw [List.drop_eq_getElem_cons hj, sum_validLists_cons]

/-- The partial overlap before any site: the product of the two states. -/
theorem normU_zero (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size)
    (X Y : List ℕ) :
    normU spinors conj raw 0 X Y =
      conj (productValueL spinors raw.1 raw.2.2 Y) * productValueL spinors raw.1 raw.2.1 X := by
  unfold normU
  rw [List.take_zero, validLists_nil, Finset.sum_singleton]
  rfl

/-- The partial overlap over the whole word is the overlap. -/
theorem normU_full (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size) :
    normU spinors conj raw raw.1.length [] [] = overlapValue spinors conj raw := by
  rw [overlapValue_eq_sum_lists]
  unfold normU
  rw [List.take_length]
  simp

/-- **The cap at the site `j`**: `u_{j+1}(X, Y) = Σ_e u_j(e X, e Y)`. -/
theorem normU_succ (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size)
    {j : ℕ} (hj : j < raw.1.length) (X Y : List ℕ) :
    normU spinors conj raw (j + 1) X Y =
      ∑ e ∈ Finset.range (S.spin raw.1[j]), normU spinors conj raw j (e :: X) (e :: Y) := by
  unfold normU
  rw [List.take_succ_eq_append_getElem hj, sum_validLists_append (K := L.K)]
  simp only [sum_validLists_single]
  rw [Finset.sum_comm]
  simp

/-- The reshaped partial overlap at the site `j`: `U (e₁, e₂) (X, Y) = u_j(e₁ X, e₂ Y)`. -/
def capU (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size) (j : ℕ)
    (e₁ e₂ : ℕ) (r : List ℕ × List ℕ) : L.K :=
  normU spinors conj raw j (e₁ :: r.1) (e₂ :: r.2)

/-- The pairs of letter lists after the site `j`. -/
def capR (w : List (Fin S.types)) (j : ℕ) : Finset (List ℕ × List ℕ) :=
  Factor.validLists (w.drop (j + 1)) ×ˢ Factor.validLists (w.drop (j + 1))

/-- **The entry table of the reduced operator** on the site `j`. -/
def kernM (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size) (j : ℕ) :
    ℕ × ℕ → ℕ × ℕ → L.K :=
  gramE conj (capR raw.1 j) (capU spinors conj raw j)

/-- **The squared norm of the partial overlap** is that of the reshaped vector. -/
theorem normSq_split (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size)
    {j : ℕ} (hj : j < raw.1.length) :
    ∑ X ∈ Factor.validLists (raw.1.drop j), ∑ Y ∈ Factor.validLists (raw.1.drop j),
        normU spinors conj raw j X Y * conj (normU spinors conj raw j X Y) =
      ∑ e ∈ pairs (S.spin raw.1[j]), ∑ r ∈ capR raw.1 j,
        capU spinors conj raw j e.1 e.2 r * conj (capU spinors conj raw j e.1 e.2 r) := by
  rw [sum_validLists_drop _ hj]
  simp_rw [sum_validLists_drop _ hj]
  unfold pairs capR capU
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Finset.sum_product]

/-- **The squared norm after the cap** is the squared norm of the contraction `Σ_e U (e, e)`. -/
theorem normSq_succ (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size)
    {j : ℕ} (hj : j < raw.1.length) :
    ∑ X ∈ Factor.validLists (raw.1.drop (j + 1)), ∑ Y ∈ Factor.validLists (raw.1.drop (j + 1)),
        normU spinors conj raw (j + 1) X Y * conj (normU spinors conj raw (j + 1) X Y) =
      ∑ r ∈ capR raw.1 j, (∑ e ∈ Finset.range (S.spin raw.1[j]), capU spinors conj raw j e e r) *
        conj (∑ e ∈ Finset.range (S.spin raw.1[j]), capU spinors conj raw j e e r) := by
  unfold capR capU
  rw [Finset.sum_product]
  simp only [normU_succ spinors conj raw hj]

/-- **The kernel identity of the cap rule** (Theorem 15.22: for the Gram kernel the two norm
diagrams for `z, z′` are taken before the next contraction, and the two retained bundles are exchanged
between the copies according to `Tr(M_z M_{z′})`). For homogeneous spinors and two valid inputs on words of
equal length with the same site at `j`, the kernel test is the trace of the product of the two
reduced operators on the site `j`. -/
def KernelIdentityStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (spinors : SpinorList L S) (conj : L.K →+* L.K),
    (∀ z, conj (conj z) = z) → Doubling.Homogeneous spinors →
    ∀ {raw raw' : RawProductPair S spinors.size}, OverlapValid spinors raw → OverlapValid spinors raw' →
    ∀ {j : ℕ} (hj : j < raw.1.length), raw'.1.length = raw.1.length → raw'.1[j]? = raw.1[j]? →
      overlapValue (twistSpinors spinors) conj (kernRaw spinors raw raw' j) =
        ∑ e ∈ pairs (S.spin raw.1[j]), ∑ f ∈ pairs (S.spin raw.1[j]),
          kernM spinors conj raw j e f * kernM spinors conj raw' j f e

end Tests

end SymPlGH.Evaluation.Odd.Overlap
