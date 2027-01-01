module

public import SymPlGH.Even.Direct.TransportNatural
public import SymPlGH.Even.Direct.VariantTable

/-!
# The transports are natural for the packed code of the variants

Lemma 14.24 (the transport equation on `P X M`: on the `M`
side the code passages are both `c_(σ_X P, A_s)`, on the `N` side both `c_(P, A_s)`).

If every letter transport satisfies the local square of Lemma 14.24 at every label, with the currents of
permutation one (`LocalSquares`), the letter transports are natural for the packed code (`packed_step`), so the
transport label is a natural state for it through every word based at the source one (`packed_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.PackedCodes

open SymPlGH.Record.Direct SymPlGH.Record.Direct.TransportLabel

variable {R K : Type} [DecidableEq R] [Field K] {n m : ℕ}
variable (e : (R × Fin n) ≃ Fin m) (s : Letter → Equiv.Perm R) (h : R → Blocks K)
variable (dim : ℕ → ℕ) (L : List ℕ)
variable [Fintype R]
variable (tr : Letter → ℕ → ℕ) (β : Letter → ℕ → ℕ → ℕ → ℕ → ℕ → K)
  (path : ℕ → ℕ × ℕ)

/-- **The local squares of the letter transports** (for Lemma 14.13): every transport `β_(x,M)` is zero or reads two
currents of permutation one and satisfies the square of the passage of the copy `r` through `x M` and `N x`, the copy
`s x r` on the current after the letter. -/
def LocalSquares : Prop :=
  ∀ x : Letter, x.1 ∈ L → ∀ M ∈ L,
    (∀ v w b a, β x M v w b a = 0) ∨
    (s (M,false) = 1 ∧ s (tr x M,false) = 1 ∧
     ∀ (r : R) (i j : Fin n) (v w b a : ℕ),
       v < dim (tr x M) → w < dim x.1 → b < dim x.1 → a < dim M →
       ∑ p : Fin (dim (tr x M)), ∑ q : Fin (dim x.1),
         (∑ k : Fin n, h r (tr x M,false) k i v p * h r x j k w q) * β x M p q b a =
       ∑ q : Fin (dim x.1), ∑ p : Fin (dim M), β x M v w q p *
         ∑ k : Fin n, h r x k i q b * h (s x r) (M,false) j k p a)

/-- **The letter transports are natural for the packed code** (for Lemma 14.13). -/
theorem packed_step (sq : LocalSquares (n := n) s h dim L tr β) :
    StepNatural dim tr β m (packed e s h) (fun _ M => packed e s h (M,false))
      path {x | x ∈ L} := by
  intro x hx M hM i j hi hj v w b a hv hw hb ha
  rcases sq x hx M hM with zero | ⟨sm,sn,law⟩
  · simp [zero]
  obtain ⟨r,p,rfl⟩ := index_cases e i hi
  obtain ⟨t,q,rfl⟩ := index_cases e j hj
  simp only [packed_two, sm, sn, Equiv.Perm.one_apply]
  by_cases ht : t = s x r
  · simpa [ht] using law r p q v w b a hv hw hb ha
  · simp [ht]

/-- **The transport label is a natural state for the packed code** (Lemma 14.24, the variant branch of
the word field): through every word based at the source one. -/
theorem packed_transport [StarRing K] (H : ∀ r, MagicBlocks dim L n (h r))
    (inv : ∀ x : Letter, x.1 ∈ L → s (x.1,!x.2) = (s x)⁻¹)
    (mate : ∀ (x : Letter), x.1 ∈ L → ∀ r j i a b,
      h (s x r) (x.1,!x.2) j i a b = h r x i j b a)
    (sq : LocalSquares (n := n) s h dim L tr β)
    (closed : ∀ x M, M ∈ L → tr x M ∈ L)
    (X : Word) (M : ℕ) (hX : ∀ a ∈ X, a.1 ∈ L) (hM : M ∈ L) (based : PathChain path 1 X) :
    IsNaturalState dim m (packed e s h) (transportWord X M (trW tr X M))
      (transportLabelEntry dim tr β (transportWord X M (trW tr X M))) :=
  isNaturalState_transportLabelEntry dim tr β m (packed e s h)
    (fun _ M => packed e s h (M,false)) path L
    (packed_magic e s h dim L H) (packed_mate e s h L inv mate)
    (packed_step e s h dim L tr β path sq) closed (by intros; rfl) X M hX hM based

end SymPlGH.Record.Direct.PackedCodes
