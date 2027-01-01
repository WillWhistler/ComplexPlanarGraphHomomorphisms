module

public import SymPlGH.Hardness.Ordinary.AccessNeutral
public import SymPlGH.Hardness.Sorted.ShoreMachines
public import SymPlGH.Hardness.Sorted.ShorePlanar

/-!
# The identity is insertable (Lemma 18.1, used in Section 31.6)

A plane graph over a list of binary labels with the identity appended has the
value of the graph with its identity edges contracted, which is plane and
carries labels of the list only. So the plane graphs over the list with the
identity appended are evaluated by one query to the plane graphs over the
list.

* `evaluate_extTables_contract`: contraction keeps the value;
* `binaryPaletteAccessOn_extTables`: the identity added to a list with access
  to all of its plane graphs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SeveralArguments

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.ShoreRewrite
open scoped Classical

variable {b : ℕ} {C : Type} [Fintype C]

/-- **Contraction of the identity edges keeps the value.** -/
theorem evaluate_extTables_contract {R : Type} [CommSemiring R] (N : Fin b → Matrix C C R)
    (g : MixedCode) (hg : g.Valid (b + 1) 0) :
    g.evaluate hg (extTables N) (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) =
      (contract b g).evaluate (contract_valid hg) N (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) := by
  have key := restricted_contract (fun _ : C => (0 : Fin 2)) N g hg (fun _ => 0) (fun _ _ _ => rfl)
  have allowed : ∀ {V : Type} (σ : V → C),
      Allowed (shoreDomains (fun _ : C => (0 : Fin 2))) (fun _ : V => (0 : Fin 2)) σ :=
    fun _ _ => rfl
  unfold evaluateRestricted at key
  unfold MixedCode.evaluate
  simp only [allowed, ↓reduceIte] at key
  exact key

/-- Plane graphs over all labels, the promise of an insertable list. -/
abbrev AllPlane (b : ℕ) (g : MixedCode) : Prop := g.PlanarValid b 0

/-- **The identity is insertable**: a list with access for all its plane
graphs keeps it with the identity appended. -/
theorem binaryPaletteAccessOn_extTables {h : ℕ} (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (access : BinaryPaletteAccessOn (AllPlane b) host F M) :
    BinaryPaletteAccessOn (AllPlane (b + 1)) host F (extTables M) := by
  obtain ⟨query⟩ := access
  let field := numberFieldEncoding F.planarHomBasis
  have hqueries : FP encoding encoding.list (fun g : MixedCode => [contract b g]) :=
    ((fp_contract (a := b)).pair (fp_const encoding encoding.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons encoding)
  have hrecover : FP (encoding.prod field.list) field (fun pair : MixedCode × List F.K => pair.2.sum) :=
    (fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum F.planarHomBasis)
  have reduce : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (AllPlane (b + 1)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (AllPlane b))
      field.toFinEncoding field.toFinEncoding
      (fun g : {g // AllPlane (b + 1) g} =>
        totalEvaluation (extTables M) (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g // AllPlane b g} =>
        totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val) := by
    apply sourceCertifiedBatchFiniteQuery encoding encoding field field (AllPlane (b + 1)) (AllPlane b)
      (totalEvaluation (extTables M) (fun l : Fin 0 => l.elim0) (fun _ => 1))
      (totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1))
      (fun g => [contract b g]) (fun _ answers => answers.sum) hqueries hrecover
    · intro g hg q hq
      rw [List.mem_singleton.mp hq]
      exact contract_planarValid hg
    · intro g hg
      simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
      rw [totalEvaluation_valid _ _ _ _ hg.1, totalEvaluation_valid _ _ _ _ (contract_valid hg.1)]
      exact (evaluate_extTables_contract M g hg.1).symm
  exact ⟨query.comp reduce⟩

end SymPlGH.Paper.SeveralArguments
