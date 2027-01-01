module

public import SymPlGH.Hardness.Ordinary.PaletteCompression
public import PlanarHom.MixedRelabelSemantics

/-!
# Sub-palettes of a palette with access

Section 32: a plane graph over a sub-family of the
labels of a palette is a plane graph over the palette, with its edges
relabelled and the same value, so a sub-palette of a palette with access
has access (`binaryPaletteAccessOn_sub`). For undirected balanced
palettes the charges restrict and the undirected tallies are unchanged
(`binaryPaletteAccessU_sub`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLabelLookupMachines
open SymPlGH.Reduction.Exact
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {dimension b b' : ℕ}

/-- One query relabelling the edges of a graph over a sub-family. -/
def relabelOnStructuredFiniteQuery {C : Type} [Fintype C]
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) (ι : Fin b' → Fin b)
    (good' good : MixedCode → Prop) (planar : ∀ g, good' g → g.PlanarValid b' 0)
    (keep : ∀ g, good' g → good (g.relabelBinary (finTable ι))) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good')
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // good' g} =>
        totalEvaluation (M ∘ ι) (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (fun g : {g // good g} =>
        totalEvaluation M (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  have hqueries : FP encoding encoding.list (fun g : MixedCode => [g.relabelBinary (finTable ι)]) :=
    ((fp_relabelBinary (finTable ι)).pair (fp_const encoding encoding.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons encoding)
  have hrecover : FP (encoding.prod field.list) field (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field good' good
    (totalEvaluation (M ∘ ι) (fun u : Fin 0 => u.elim0) (fun _ => 1))
    (totalEvaluation M (fun u : Fin 0 => u.elim0) (fun _ => 1))
    (fun g => [g.relabelBinary (finTable ι)]) (fun _ answers => answers.sum) hqueries hrecover
  · intro g hg query member
    obtain rfl := List.mem_singleton.mp member
    exact keep _ hg
  · intro g hg
    have valid := (planar g hg).1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ (relabelBinary_valid _ valid (lookup_finTable_lt ι)),
      totalEvaluation_valid _ _ _ _ valid]
    exact evaluate_relabelBinary g valid ι M _ _

variable {h : ℕ}

/-- **Sub-palettes have access**, for promises kept by relabelling. -/
theorem binaryPaletteAccessOn_sub (good' good : MixedCode → Prop)
    (planar : ∀ g, good' g → g.PlanarValid b' 0)
    (host : Presentation h) (F : ExactFieldPresentation) {C : Type} [Fintype C]
    (M : Fin b → Matrix C C F.K) (ι : Fin b' → Fin b)
    (keep : ∀ g, good' g → good (g.relabelBinary (finTable ι)))
    (access : BinaryPaletteAccessOn good host F M) : BinaryPaletteAccessOn good' host F (M ∘ ι) := by
  obtain ⟨query⟩ := access
  exact ⟨query.comp (relabelOnStructuredFiniteQuery F.planarHomBasis M ι good' good planar keep)⟩

/-- Relabelling keeps the undirected tallies with restricted charges. -/
theorem undirectedPlaneValid_relabel (charge : Fin b → ℤ) (ι : Fin b' → Fin b) (g : MixedCode)
    (hg : UndirectedPlaneValid (charge ∘ ι) g) :
    UndirectedPlaneValid charge (g.relabelBinary (finTable ι)) := by
  refine ⟨relabelBinary_planar _ hg.1 (lookup_finTable_lt ι), fun v => ?_⟩
  have h0 := hg.2 v
  unfold undirectedTally at h0 ⊢
  simp only [relabelBinary, List.map_map]
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun e he => ?_)) h0
  have hl := (hg.1.1.1 e he).2.2
  have read : encodedEdgeCharge charge (e.1, e.2.1, lookup (finTable ι) e.2.2) =
      encodedEdgeCharge (charge ∘ ι) e := by
    have lt := lookup_finTable_lt ι e.2.2 hl
    simp only [encodedEdgeCharge, lt, hl, ↓reduceDIte, Function.comp_apply]
    congr 1
    exact Fin.ext (lookup_finTable ι ⟨e.2.2, hl⟩)
  simp only [Function.comp_apply, read]

/-- **Sub-palettes of undirected balanced palettes have access**, with
the restricted charges. -/
theorem binaryPaletteAccessU_sub (host : Presentation h) (F : ExactFieldPresentation) {C : Type}
    [Fintype C] (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (ι : Fin b' → Fin b)
    (access : BinaryPaletteAccessU host F M charge) :
    BinaryPaletteAccessU host F (M ∘ ι) (charge ∘ ι) :=
  binaryPaletteAccessOn_sub (UndirectedPlaneValid (charge ∘ ι)) (UndirectedPlaneValid charge)
    (fun _ hg => by exact hg.1) host F M ι (undirectedPlaneValid_relabel charge ι) access

end SymPlGH.Hardness.Ordinary
