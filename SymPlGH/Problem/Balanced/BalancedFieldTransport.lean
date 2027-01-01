module

public import SymPlGH.Problem.Balanced.BalancedIndexedGadgetQuery
public import SymPlGH.Problem.Source.SourceDomainFieldBatch

/-!
# Exact field transport for balanced graph queries

The graph and its charge certificate are used unchanged across a
fixed field embedding. The answer is converted by its finite
rational coordinate map, or by a left inverse on the embedded
value space.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity.PairProjectionMachines PlanarHom.FixedFieldEncodingTransport
open SymPlGH.Reduction.Exact
open scoped Classical

variable {C K L : Type} [Fintype C] [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
variable {d e a b : ℕ}

/-- Balanced graph queries transported between two fields. -/
abbrev BalancedFieldQuery (bK : Module.Basis (Fin d) ℚ K) (bL : Module.Basis (Fin e) ℚ L)
    (M : Fin a → Matrix C C K) (N : Fin b → Matrix C C L)
    (charge : Fin a → ℤ) (charge' : Fin b → ℤ) :=
  StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge'))
    (numberFieldEncoding bK).toFinEncoding (numberFieldEncoding bL).toFinEncoding
    (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
    (fun g : {g // BalancedPlaneValid charge' g} => totalEvaluation N Fin.elim0 (fun _ => 1) g.val)

theorem map_balancedValue (φ : K →ₐ[ℚ] L) (M : Fin b → Matrix C C K) (g : MixedCode)
    (charge : Fin b → ℤ) (good : BalancedPlaneValid charge g) :
    φ (totalEvaluation M Fin.elim0 (fun _ => 1) g) =
      totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1) g := by
  have valid := good.choose.1
  rw [totalEvaluation_valid M Fin.elim0 (fun _ => 1) g valid,
    totalEvaluation_valid (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1) g valid]
  have noUnaries : (fun (i : Fin 0) (x : C) =>
      φ.toRingHom ((Fin.elim0 : Fin 0 → C → K) i x)) = Fin.elim0 :=
    funext fun i => i.elim0
  have mapped := map_evaluate φ.toRingHom g valid M (Fin.elim0 : Fin 0 → C → K) (fun _ => 1)
  rw [noUnaries] at mapped
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_one] using mapped

/-- The query reduction along a field homomorphism. -/
def balancedFieldMapStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K) (bL : Module.Basis (Fin e) ℚ L) (φ : K →ₐ[ℚ] L)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) :
    BalancedFieldQuery bL bK (fun i x y => φ (M i x y)) M charge charge := by
  let input := numberFieldEncoding bK
  apply sourceCertifiedBatchFiniteQuery encoding encoding (numberFieldEncoding bL) input
    (BalancedPlaneValid charge) (BalancedPlaneValid charge)
    (totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1))
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun _ answers => φ answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    (((fp_snd encoding input.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum bK)).comp
      (fp_fieldEmbedding bK bL φ))
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    exact hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    exact map_balancedValue φ M g charge hg

/-- The query reduction descending along a field homomorphism. -/
def balancedFieldDescentStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K) (bL : Module.Basis (Fin e) ℚ L) (φ : K →ₐ[ℚ] L)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) :
    BalancedFieldQuery bK bL M (fun i x y => φ (M i x y)) charge charge := by
  let input := numberFieldEncoding bL
  let retraction := exists_fp_leftInverse bK bL φ.toLinearMap φ.injective
  let recover := Classical.choose retraction
  have hr := Classical.choose_spec retraction
  apply sourceCertifiedBatchFiniteQuery encoding encoding (numberFieldEncoding bK) input
    (BalancedPlaneValid charge) (BalancedPlaneValid charge)
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun _ answers => recover answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    (((fp_snd encoding input.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum bL)).comp hr.2)
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    exact hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero,
      ← map_balancedValue φ M g charge hg]
    exact hr.1 _

end PlanarHom.Complexity.MixedCode
