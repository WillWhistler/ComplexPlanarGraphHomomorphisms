module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKernelLoop
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCompareReadingW

/-!
# The trace kernels of the prefixes of a type Q record with signed pure cups

See Lemma 17.26 (type Q: the cup of `A` carries the sign of the bit in the gauged frame): the paired changes of basis
cancel, and one loop around the whole comparison gives $|J_0|^{-1}\operatorname{Tr}(M_z
M_w)$. This is the required positive kernel (Lemma 17.24).

With labelled frames with reflections of the blocks and of the signed pure cups (`pureCupMatLW`, weights with
`σ(w) * w = 1`), the trace kernel `Tr(M_z M_w)` of the reduced operators of a prefix is the four-copy comparison summed
over the exterior labels (`qTraceKernel_eq_sumW`), and through the loop average a scaled fibre reading at one label
(`qTraceKernel_mem_loopW`). The kernel is the same trace of the same reduced operators as with the pure cups.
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
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → P.K)
  (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1)
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) s) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) s) ((withReaders Tb.signature).input a.1)) P.K)

include hσ hw in
open Classical in
/-- **The trace kernel of the reduced operators of a prefix is the four-copy comparison with signed pure cups summed
over the exterior labels** (Lemma 17.26), when the weights satisfy `σ(w) * w = 1` and the state of the
second copy vanishes off the conditions of the pure cups; the latter holds by labelled frames projecting onto the
graded supports (`compare_supp_of_framesW`). -/
theorem qTraceKernel_eq_sumW
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι' →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
    {S : Set (BentAtom Tb N)}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn crd s sp))
    (R : AtomRelL Φ C σ' P κ e s S kt
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1))) Wf)
    (groups : List (Group N W)) (j : ℕ) (l um r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ um ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ um ++ r, eb⟩)
    (hS : ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0), Sum.inl a ∈ S)
    (t : Fin (kt + kt) → Fin D) :
    (redOpK σ (stateCoefAll s (qKerL (N := N) s Mo (fun i => t (Fin.castAdd kt i)))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)
        (l.map ρ.letter) (um.map ρ.letter) (r.map ρ.letter)) *
      redOpK σ (stateCoefAll s (qKerL (N := N) s Mo (fun i => t (Fin.natAdd kt i)))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)
        (l.map ρ.letter) (um.map ρ.letter) (r.map ρ.letter))).trace =
      ∑ x : J₀, lvalB (matRL σ (fun c : CmpAtom Tb N =>
        sumMatL (Mo (halfTuple c.1 t)) (fun y p q => pureCupMatLW ρ s hsd sp crd w y (p 0) (q 1)) c.2))
        (cmpE ρ l um r (PExpr.embedL (inp' := fun x => inpB (Sum.inr x))
          (out' := fun x => outB ρ (Sum.inr x)) (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        (atLabel x, ()) (atLabel x, ()) := by
  set E := decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0 with hE
  set Q : PExpr (BentAtom Tb N) inpB (outB ρ) [] ((l ++ um ++ r).map ρ.letter) := PExpr.embedL E with hQ
  have hQS : ∀ a ∈ PExpr.atoms Q, a ∈ S := by
    intro a ha
    rw [hQ, atoms_embedL, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact hS a' ha'
  have hk : ∀ t' : Fin kt → Fin D,
      PExpr.lkval s (qKerL (N := N) s Mo t')
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) =
      PExpr.lkval s (refCupKerLW ρ s hsd sp crd w (Mo t')) Q := fun t' => by
    rw [lkval_prefix_forget_q ρ cfg s Mo groups j eb hb t', hQ, lkval_embedL]
    congr 1
  rw [stateCoefAll_congr s _ Q (hk _), stateCoefAll_congr s _ Q (hk _)]
  exact (sum_compareL_eq_traceW ρ s hsd sp crd σ w Mo hσ hw l um r Q t
    (fun pl pu pr cl cu cr y hne => compare_supp_of_framesW ρ s hsd sp crd w hspDual hP R l um r Q hQS
      (halfTuple true t) pl pu pr cl cu cr y hne)).symm

include hσ hw in
/-- **The trace kernel of the reduced operators of a prefix of a type Q record with signed pure cups is a scaled fibre
reading at one exterior label** (Lemmas 17.24 and 17.26), from
labelled frames with reflections of the blocks and of the signed pure cups projecting onto the graded supports,
through the loop average at that label, when the weights satisfy `σ(w) * w = 1`. -/
theorem qTraceKernel_mem_loopW {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι' →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
    {S : Set (BentAtom Tb N)}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn crd s sp))
    (FB : AtomFramesL Φ C σ' P κ e s σ S kt
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1))) Wf)
    (hcupS : ∀ x, Sum.inr x ∈ S)
    (groups : List (Group N W)) (j : ℕ) (l um r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ um ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ um ++ r, eb⟩)
    (hS : ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0), Sum.inl a ∈ S) :
    (fun t : Fin (kt + kt) → Fin D =>
      (redOpK σ (stateCoefAll s (qKerL (N := N) s Mo (fun i => t (Fin.castAdd kt i)))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)
          (l.map ρ.letter) (um.map ρ.letter) (r.map ρ.letter)) *
        redOpK σ (stateCoefAll s (qKerL (N := N) s Mo (fun i => t (Fin.natAdd kt i)))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)
          (l.map ρ.letter) (um.map ρ.letter) (r.map ρ.letter))).trace) ∈
      (readingFamily C P κ e x₀ O hO).scaled.functions (kt + kt) := by
  set Q : PExpr (BentAtom Tb N) inpB (outB ρ) [] ((l ++ um ++ r).map ρ.letter) :=
    PExpr.embedL (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0) with hQ
  have hQS : ∀ a ∈ PExpr.atoms Q, a ∈ S := by
    intro a ha
    rw [hQ, atoms_embedL, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact hS a' ha'
  rw [funext fun t => qTraceKernel_eq_sumW ρ cfg s hsd sp crd σ hσ w hw Mo hspDual hP FB.toAtomRelL groups j l um r eb
    hb hS t]
  refine sum_mem_scaled_of_loop hO (FB.copies.reflect hO) _ (fun y hy => ?_) x₀ hL
  obtain ⟨c, hy | hy, h2⟩ := atoms_cmpE ρ l um r _ y hy <;> subst hy <;>
  · show c.2 ∈ S
    rcases h2 with h2 | ⟨z, h2⟩
    · exact hQS _ h2
    · rw [h2]
      exact hcupS z

end Members

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
