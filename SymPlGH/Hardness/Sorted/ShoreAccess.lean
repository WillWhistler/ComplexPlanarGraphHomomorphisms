module

public import SymPlGH.Hardness.Sorted.ShoreMachines
public import SymPlGH.Hardness.Ordinary.BlockRestriction
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.HolantDrawnBalance
public import PlanarHom.MaterializedFieldListMachines

/-!
# Access of piecewise labels from a typed language

If every label of a binary palette reads, on each pair of shores, as zero, the
identity, a label of a typed language placed on that pair, or a Hadamard power
of such a label, and its nonzero entries follow a permutation of the shores,
then plane graphs over the palette reduce to the typed language: the graph is
split into its connected components (by the component query), each
component is sent to its at most two typed queries (`queries`), and the
answers are summed per component and multiplied
(`binaryPaletteAccessOn_of_typed`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.ShoreRewrite

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.GraphComponentCode SymPlGH.Reduction.Exact PlanarCounting.Statement
open scoped Classical

variable {h a b q : ℕ}

/-- **Access of a piecewise palette from a typed language.** -/
theorem binaryPaletteAccessOn_of_typed (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (tag : Fin q → Fin 2)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (N : Fin a → Matrix (Fin q) (Fin q) F.K)
    (D : Fin 2 → Set (Fin q)) (hD : D = shoreDomains tag)
    (B : Fin a → Fin 2 → Fin 2 → Prop) (T : Fin 0 → Fin 2 → Prop)
    (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (spec : KindSpec tag M N kind)
    (policy : ∀ j s t i, (kind j s t = .placed i ∨ ∃ p, kind j s t = .power i p) → B i s t)
    (π : Fin b → Equiv.Perm (Fin 2)) (shores : ∀ j x y, M j x y ≠ 0 → tag y = π j (tag x))
    (access : DomainProductQuery F.planarHomBasis N (fun i : Fin 0 => i.elim0) (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value host))
    (good : MixedCode → Prop) (planar : ∀ g, good g → g.PlanarValid b 0)
    (closed : ∀ g c, good g → c ∈ components g → good c) :
    SymPlGH.Hardness.Ordinary.BinaryPaletteAccessOn good host F M := by
  let Fe := numberFieldEncoding F.planarHomBasis
  let goodC := fun g => good g ∧ (support g).Connected ∧ 0 < g.vertices
  let evalM := totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => (1 : F.K))
  let evalN := totalEvaluation N (extendedUnaries (fun i : Fin 0 => i.elim0) D) (fun _ => (1 : F.K))
  have split := SymPlGH.Hardness.Ordinary.BlockRestriction.componentFiniteQueryOn
    F.planarHomBasis M good planar closed
  have batch := sourceCertifiedBatchFiniteQuery MixedCode.encoding MixedCode.encoding Fe Fe goodC
    (EncodedGraph B T) evalM evalN (queries kind π) (fun _ answers => answers.sum)
    (fp_queries kind π)
    ((PairProjectionMachines.fp_snd MixedCode.encoding Fe.list).comp (MaterializedFieldListMachines.fp_sum F.planarHomBasis))
    (fun g hg c hc => queries_encoded kind π B policy T (planar g hg.1) c hc)
    (fun g hg => by
      have hv := (planar g hg.1).1
      have conn : ∀ v < g.vertices, Reach g.edges 0 v := fun v hv' =>
        (support_reachable_iff g hv ⟨0, hg.2.2⟩ ⟨v, hv'⟩).mp (hg.2.1.preconnected _ _)
      simp only [evalM, evalN, hD]
      rw [totalEvaluation_valid _ _ _ _ hv,
        evaluate_eq_sum_queries kind π tag M N spec shores g hv hg.2.2 conn])
  exact ⟨access.comp (batch.comp split)⟩

end SymPlGH.Hardness.Sorted.ShoreRewrite
