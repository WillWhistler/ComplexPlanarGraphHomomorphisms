module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGroupStep
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapMembers

/-!
# The trace kernels of the prefixes of a type Q record as fibre readings

See Lemma 17.26: one loop around the whole comparison gives $|J_0|^{-1}\operatorname{Tr}(M_z
M_w)$. This is the required positive kernel; the family consists of the readings of
the original planar templates with their exposed code legs and the norm and kernel templates (Lemmas 12.7 and 17.24).

The kernels of the labelled atoms are the list kernels of blocks of the atoms with references, their labelled
references forgotten (`qKerL`); they read the tags of their references when the blocks do (`readsRefs_qKerL`), and the
decorated prefix has the list kernel of the prefix with references (`lkval_prefix_forget_q`). With labelled frames with
reflections of these blocks and of the pure cups over graded supports, projecting onto the supports, and closed fibre
values of the frames independent of the exterior label Lemma 17.27, the trace kernel of the reduced operators of a
prefix is the four-copy comparison summed over the exterior labels, a scaled fibre reading at one label
(`qTraceKernel_eq_sum`, `qTraceKernel_mem`).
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

section Kernels

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Type} [CommRing K] {D kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders T.signature),
    Path Λ ((withReaders T.signature).input a.1) → Path Λ ((withReaders T.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) K)

/-- **The kernels of the labelled atoms**: the list kernels of the blocks of the atoms with references. -/
def qKerL (z : Fin kt → Fin D) (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) :
    List Λ → List Λ → List (Fin sd) → List (Fin sd) → K :=
  lkerL s (Mo z (forgetL a))

/-- The kernels read the tags of their references when the blocks do. -/
theorem readsRefs_qKerL [NeZero D]
    (hMo : ∀ (z z' : Fin kt → Fin D) (a : RefAtomL (withReaders T.signature) (1 + 2 * N)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) → Mo z (forgetL a) = Mo z' (forgetL a)) :
    ReadsRefs (qKerL (N := N) s Mo) := fun z z' a h => by
  unfold qKerL
  rw [hMo z z' a h]

/-- **The decorated prefix has the list kernel of the prefix with references.** -/
theorem lkval_prefix_forget_q (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    (t : Fin kt → Fin D) :
    PExpr.lkval s (qKerL (N := N) s Mo t)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) =
      PExpr.lkval s (fun a => lkerL s (Mo t a)) (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0) := by
  have h := lkval_decorateL_forget s (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
    (fun a => lkerL s (Mo t a)) (prefixExpr ρ eb) 0 0 (prefix_readerRefs ρ cfg groups j eb hb)
  rw [show (fun i => (compiledRefsL ρ cfg groups i).1) = compiledRefs ρ cfg groups from
    funext fun i => compiledRefsL_fst ρ cfg groups i] at h
  exact h

end Kernels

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
/-- **The summed norm of a prefix is the sum over the exterior labels of the test of the prefix with references**: the
prefix followed by its reflected copy. -/
theorem qNormL_eq_sum_test (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    (t : Fin kt → Fin D) :
    qNormL ρ cfg s σ (qKerL (N := N) s Mo) groups j t =
      ∑ x : J₀, lvalB (matRL σ (Mo t))
        (.comp (PExpr.embedR (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        (atLabel x, ()) (atLabel x, ()) := by
  set E := decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0 with hE
  rw [qNormL_eq_trace ρ cfg s σ (qKerL (N := N) s Mo) groups j eb hb [] (w.map ρ.letter) [] (by simp) t,
    stateCoefAll_congr s _ E (lkval_prefix_forget_q ρ cfg s Mo groups j eb hb t) [] (w.map ρ.letter) [],
    redOpK_stateCoefAll s σ _ E [] (w.map ρ.letter) [] (by simp), Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← normSq_eq_trace s σ _ (by simp : w.map ρ.letter = [] ++ (w.map ρ.letter ++ [])) E x,
    lvalB_testR σ (Mo t) E x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hconv : ∀ y, lvalB (Mo t) E (q, y) (atLabel x, ()) =
      PExpr.lkval s (fun a => lkerL s (Mo t a)) E (List.ofFn q) (toListS s _ y) [x] [] := fun y => by
    rw [lvalB_eq_lkval s (Mo t) (fun a => lkerL s (Mo t a))
      (fun a p q y x => (lkerL_ofFn s (Mo t a) p q y x).symm) E q y (atLabel x) (), ofFn_atLabel]
    rfl
  simp only [hconv]
  exact (sum_toListS s _ (fun l => σ (PExpr.lkval s (fun a => lkerL s (Mo t a)) E (List.ofFn q) l [x]
    []) * PExpr.lkval s (fun a => lkerL s (Mo t a)) E (List.ofFn q) l [x] [])).symm

end Members

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
