module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKernelMem
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopReadings

/-!
# The prefix tests of a type Q record through the loop average

See Lemmas 17.24, 17.26 and 17.27: one loop around the whole comparison gives $|J_0|^{-1}\operatorname{Tr}(M_z M_w)$,
and each average is a single physical loop divided by $\dim V$.

The summed norm of a prefix of a type Q record is the sum over the exterior labels of the test of the prefix
(`qNormL_eq_sum_test`), and the trace kernel of its reduced operators the sum over the exterior labels of the four-copy
comparison (`qTraceKernel_eq_sum`). Each is one closed expression over atoms with labelled frames and their reflected
copies, so with the loop average at the label `x₀` (`sum_mem_scaled_of_loop`) each is a scaled fibre reading at `x₀`
(`qNormL_mem_loop`, `qTraceKernel_mem_loop`). The loop average is a fact of the fibre with its code, the same for both
types; no hypothesis on closed values at different labels enters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Members

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (cfg : ConfigRule N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] {P : SymPlGH.Statement.Presentation D} {κ : P.K →+* ℂ}
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd] (s : Fin Tb.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : P.K →+* P.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) s) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) s) ((withReaders Tb.signature).input a.1)) P.K)

include hσ in
/-- **The summed norm of a prefix of a type Q record is a scaled fibre reading at one exterior
label** (Lemmas 17.24 and 17.26), from labelled frames with reflections of the blocks, through the
loop average at that label. -/
theorem qNormL_mem_loop {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)
    {S₀ : Set (RefAtom (withReaders Tb.signature))}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (FA : AtomFramesL Φ C σ' P κ e s σ S₀ kt Mo Wf)
    (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    (hS : ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0), a ∈ S₀) :
    (fun t : Fin kt → Fin D => qNormL ρ cfg s σ (qKerL (N := N) s Mo) groups j t) ∈
      (readingFamily C P κ e x₀ O hO).scaled.functions kt := by
  set E := decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0 with hE
  rw [funext fun t => qNormL_eq_sum_test ρ cfg s σ hσ Mo groups j eb hb t]
  refine sum_mem_scaled_of_loop hO (FA.reflect hO) (.comp (PExpr.embedR E) (PExpr.reflectR E)) (fun y hy => ?_)
    x₀ hL
  simp only [PExpr.atoms, List.mem_append, atoms_embedR, List.mem_map] at hy
  rcases hy with ⟨a, ha, rfl⟩ | hy
  · exact hS a ha
  · obtain ⟨a, ha, rfl⟩ := atoms_reflectR E y hy
    exact hS a ha

end Members

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
