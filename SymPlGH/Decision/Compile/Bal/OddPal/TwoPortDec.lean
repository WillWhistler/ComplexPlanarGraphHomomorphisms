module

public import SymPlGH.Decision.Compile.Bal.OrdPal.RepSem
public import SymPlGH.Decision.ReplicaDatum.TwoPort
public import SymPlGH.Decision.ReplicaDatum.MixedTwoPort
public import SymPlGH.Decision.Compile.Bal.OrdPal.ReplicaTables

/-!
# The native decoding of the odd branch from two-port reads of the replica

Theorem 44.4 (every vector of the certified space is in the span of native diagrams at the given boundary,
since `A` there is ambient, each column is a restricted actual map up to scale evaluated at the unit of its
line, and the unit and its adjoint, the free presentations and the decoding are native on the ambient legs),
with Lemma 41.2 (the replica tables are the mixed replicas `R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))` of the
original tables; the numbering of the colours:
`R_{λ∘ρ}(f)(x_{ρ(1)},…,x_{ρ(d)}) = R_λ(f)(x_1,…,x_d)`: two charts writing a tuple in opposite orders differ by
reversing the embeddings together with the digits on every wire).

The test positions number a tuple of pairs of colours with position `0` most significant (`posRep`), the colours of
the replica datum with digit `0` least significant (`repPair`, through `finFunctionFinEquiv`): the two numberings
differ by the reversal `ρ` of the positions. The replica datum carries the digit exponents `λ ∘ ρ` in its own order
(`MixedReplicaOver D₀ D (λ ∘ ρ)`), and the reindexing `mixedReplica_rev` identifies its reading at the reversed tuple
with the mixed replica at `λ`: this is the only reversal between the two numberings.

A flat matrix is a **two-port read** of the replica `D` when, at the positions `posRep` of the tuples `W` of pairs of
colours, it reads a nonzero multiple of the tensor of a two-port gadget of `D` at the replica colours of the reversed
tuple `W ∘ ρ` (`IsTwoPortRead`). Every two-port read lies in the span of the mixed replica reads at `λ` of the native
two-port tables of the original `D₀` (`mem_span_of_isTwoPortRead`, by `MixedReplicaOver.twoPort_replica` and
`mixedReplica_rev`); so the native decoding of the odd branch (`OddNativeDec`) follows as soon as the decoded values
of the maps from the words of the leaves to the tested word lie in the span of the two-port reads
(`oddNativeDec_of_twoPortReads`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Replica
open SymPlGH.Decision.ReplicaDatum SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData ResidueBoundaryGadget)

section Reads

variable {q₀ q : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}

/-- **The replica colours of a tuple of pairs of colours**, the first digit least significant. -/
def repPair {d : ℕ} (hq : q₀ ^ d = q) (W : Fin d → Fin q₀ × Fin q₀) : Fin q × Fin q :=
  (Fin.cast hq (finFunctionFinEquiv fun i => (W i).1), Fin.cast hq (finFunctionFinEquiv fun i => (W i).2))

/-- **A two-port read of the replica**: at the tuples `W` of pairs of colours, at their positions `posRep` (position
`0` most significant), the flat matrix reads a nonzero multiple of the complex tensor of a two-port gadget of `D` at
the replica colours of the reversed tuple. -/
def IsTwoPortRead [NeZero q₀] (D : FramedProductData P₀ R₀) {d : ℕ} (hq : q₀ ^ d = q) (v : FM) : Prop :=
  ∃ (w : Fin 2 → Bool) (H : ResidueBoundaryGadget D.residuePalette w) (κ : ℂ), κ ≠ 0 ∧
    ∀ W : Fin d → Fin q₀ × Fin q₀, posReadAt (posRep d q₀) v W =
      κ * D.presentation.field.complexEmbedding (H.tensor
        ![.inl (repPair hq fun i => W (Fin.rev i)).1, .inl (repPair hq fun i => W (Fin.rev i)).2])

/-- **Every two-port read lies in the span of the mixed replica reads of the native two-port tables** of the
original (Lemma 41.2: the replica table is the mixed replica of the original table), for a replica datum with
the digit exponents `λ ∘ ρ` in its own order. -/
theorem mem_span_of_isTwoPortRead [NeZero q₀] {D₀ : FramedProductData Po Ro} {D : FramedProductData P₀ R₀}
    {N d : ℕ} {lam : Fin d → ℕ} {hq : q₀ ^ d = q}
    (rep : MixedReplicaOver D₀ D (fun i => lam (Fin.rev i)) hq) (hP : RootsAt D₀.presentation N)
    (hcop : ∀ i, (lam i).Coprime N) (hpos : ∀ i, 0 < lam i) (hd : 0 < d) {v : FM}
    (hv : IsTwoPortRead D hq v) :
    v ∈ Submodule.span ℂ (mixedReads N lam (posRep d q₀) (twoPortNative D₀)) := by
  obtain ⟨w, H, κ, hκ, hread⟩ := hv
  obtain ⟨G, g, hg, hG⟩ := rep.twoPort_replica hP (fun i => hcop _) (fun i => hpos _) hd H
  refine mem_span_mixedReads_of_smul (twoPort_fieldRep G hg) hκ (funext fun W => ?_)
  rw [hread W, Pi.smul_apply, smul_eq_mul, repPair, hG]
  congr 1
  exact mixedReplica_rev lam g W

end Reads

section Corner

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D' : Bool → C) {z : C} (hz : 𝟙 z = 0)

end Corner

end SymPlGH.Decision.Compile.Bal.OddPal
