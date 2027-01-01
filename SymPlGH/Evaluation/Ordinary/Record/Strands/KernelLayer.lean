module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LastStep
public import SymPlGH.Evaluation.Ordinary.Record.StrandWidth
public import SymPlGH.Evaluation.Ordinary.Record.StrandLayout

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernels of the layer caps

Lemma 17.26 (the partial trace `M_z(u,v) = Σ_{l,r} t(l,u,r) conj(t(l,v,r))` over the
outer words), Lemma 17.24. Before the cap of the `j`-th layer the state is the layered program of the
first `j` layers with the bent later layers inserted; the block of the cap is the input word of the layer in
the layered program followed by the bent input of the layer. So the reduced operator on the block is, up to
the squared norms of the bent layers after the `j`-th, the product of the reduced operator of the layered
program on the input word and the reduced operator of the bent layer on its bent input
(`redOpW_layerStart`), and the kernel of the layer cap is the product of the squared norms of the later bent
layers at the two tuples and of the comparison values of the template of the first `j` layers on the input
word and of the bent layer on its bent input (`stepKernelL_layer`, `stepKernelL_mem_of_tests`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

open Ribbon (layersOut layersProg_range blocksProg_range)

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (σ : K →+* K)

end Strand

namespace Ribbon

open Strand PlanarCounting.Statement
open scoped Matrix

section Templates

variable {m R D : ℕ} [NeZero R] [NeZero D] [NeZero m]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tab : Fin R → Config D → Fin m × ZMod 2) (σ : L.K →+* L.K)
  (hid : T idLetter = 1)
include hid

end Templates

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
