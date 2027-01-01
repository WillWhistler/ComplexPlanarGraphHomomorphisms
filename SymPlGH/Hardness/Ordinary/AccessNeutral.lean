module

public import SymPlGH.Hardness.Ordinary.BlockRestriction

/-!
# Access of a neutral palette under either balance

When every label has charge zero, both balance promises reduce to plane
validity, so access under the undirected balance gives access under the
directed balance; on the cube alphabet this is the access
`Sorted.PaletteAccess` consumed by the frame theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Classical

variable {h b : ℕ} {C : Type} [Fintype C]

/-- Access on a promise gives access on any stronger promise. -/
theorem binaryPaletteAccessOn_mono (good good' : MixedCode → Prop) (stronger : ∀ g, good' g → good g)
    (host : Presentation h) (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K)
    (access : BinaryPaletteAccessOn good host F M) : BinaryPaletteAccessOn good' host F M := by
  obtain ⟨query⟩ := access
  let field := numberFieldEncoding F.planarHomBasis
  have restrict : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good')
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
      field.toFinEncoding field.toFinEncoding
      (fun g : {g // good' g} => totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g // good g} => totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val) := by
    apply sourceCertifiedBatchFiniteQuery encoding encoding field field good' good
      (totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1))
      (totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1))
      (fun g => [g]) (fun _ answers => answers.sum)
      (PlanarHom.FisherCodeMachines.fp_singleton encoding)
      ((PlanarHom.Complexity.PairProjectionMachines.fp_snd encoding field.list).comp
        (PlanarHom.MaterializedFieldListMachines.fp_sum F.planarHomBasis))
    · intro g hg q hq
      rw [List.mem_singleton.mp hq]
      exact stronger g hg
    · intro g _
      simp
  exact ⟨query.comp restrict⟩

/-- With all charges zero, every directed balanced plane graph is
undirected balanced. -/
theorem undirectedPlaneValid_of_balanced_zero (charge : Fin b → ℤ) (zero : ∀ l, charge l = 0)
    (g : MixedCode) (hg : BalancedPlaneValid charge g) : UndirectedPlaneValid charge g := by
  refine ⟨hg.choose, fun v => ?_⟩
  unfold undirectedTally
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
  have : encodedEdgeCharge charge e = 0 := by
    unfold encodedEdgeCharge
    split_ifs
    · exact zero _
    · rfl
  simp [this]

/-- **A neutral palette with undirected access has directed access.** -/
theorem binaryPaletteAccess_of_U_zero (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (zero : ∀ l, charge l = 0)
    (access : BinaryPaletteAccessU host F M charge) : BinaryPaletteAccess host F M charge :=
  binaryPaletteAccessOn_mono _ _ (undirectedPlaneValid_of_balanced_zero charge zero) host F M access

/-- On the cube alphabet: the access consumed by the frame theorem. -/
theorem paletteAccess_of_U_zero {d : ℕ} (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (PlanarHom.Boolean.Cube d) (PlanarHom.Boolean.Cube d) F.K)
    (charge : Fin b → ℤ) (zero : ∀ l, charge l = 0) (access : BinaryPaletteAccessU host F M charge) :
    Sorted.PaletteAccess host F M charge :=
  binaryPaletteAccess_of_U_zero host F M charge zero access

end SymPlGH.Hardness.Ordinary
