module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGroupKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapSteps
public import SymPlGH.Evaluation.Ordinary.Record.Q.QWitnessPositive

@[expose] public section

attribute [local simp] Function.swap

/-!
# A group step of the prefix witness for kernels reading their references

See Lemmas 12.8 and 17.26: each subsequent group is one step on consecutive letters; closing against the mirror gives
$|J_0|^{-1}\operatorname{Tr} M_z$, and after the step $|J_0|^{-1}\operatorname{Tr}(P_{\kappa(z)} M_z
P_{\kappa(z)}^*)$.

For kernels `F` of the labelled atoms of the compiled expression, the summed norm of the prefix of the first `j` groups
is the sum over the exterior labels of the squared norm of the labelled state of the decorated prefix (`qNormL`). It
is the trace of the reduced operator of the prefix on every split of its word (`qNormL_eq_trace`), and after a group the
trace of `P A P*` with `P` the matrix of the decorated group (`qNormL_succ_eq_trace`). For kernels reading the tags of
their references the matrix of the group depends only on the key of the group, so a group step is a positive step of
the Q record (`qPositiveStep_group`) once its kernel is a member of the family and its Q templates decide the kernel
and the next norm.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record Strand LabelProp

namespace Ribbon

section Norms

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Type} [CommRing K] (σ : K →+* K) {D kt : ℕ}
  (F : (Fin kt → Fin D) → RefAtomL (withReaders T.signature) (1 + 2 * N) → List Λ → List Λ → List (Fin sd) →
    List (Fin sd) → K)

/-- **The summed norm of the prefix of the first `j` groups**: the sum over the exterior labels of the squared norm of
the labelled state of the decorated prefix, when its layers build. -/
def qNormL (groups : List (Group N W)) (j : ℕ) (z : Fin kt → Fin D) : K :=
  match buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) with
  | some ⟨w, e⟩ => ∑ x : Λ, ∑ L : Fin ((w.map ρ.letter).length + 1) → Λ, ∑ X : Fin (strandLen s (w.map ρ.letter)) →
      Fin sd, σ (PExpr.lkval s (F z) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
        (prefixExpr ρ e) 0 0) (List.ofFn L) (List.ofFn X) [x] []) *
      PExpr.lkval s (F z) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
        (prefixExpr ρ e) 0 0) (List.ofFn L) (List.ofFn X) [x] []
  | none => 0

/-- **The summed norm is the trace of the reduced operator** of the decorated prefix on every split of its word. -/
theorem qNormL_eq_trace (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (Lw U R : List (Fin T.letters)) (hLUR : w.map ρ.letter = Lw ++ (U ++ R)) (z : Fin kt → Fin D) :
    qNormL ρ cfg s σ F groups j z = (redOpK σ (stateCoefAll s (F z) (decorateL (compiledRefsL ρ cfg groups)
      (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) Lw U R)).trace := by
  unfold qNormL
  rw [hb]
  rw [redOpK_stateCoefAll s σ _ _ _ _ _ (by rw [hLUR]; simp only [List.length_append]), Matrix.trace_sum]
  exact Finset.sum_congr rfl fun x _ => normSq_eq_trace s σ (F z) hLUR _ x

/-- **The summed norm after a group** is the trace of the matrix of the decorated group, the reduced operator of the
prefix before it on the input word of its role, and the adjoint of the matrix. -/
theorem qNormL_succ_eq_trace (groups : List (Group N W)) (j : ℕ) (g : Group N W) (hg : groups[j]? = some g)
    {w w' : List (CompiledLetter N)} (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (hrG : runLayers ρ.words w (g.layers ρ.words) = some w')
    (gl : Expr T.signature (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter))
    (e' : Expr T.signature ([CompiledLetter.even].map ρ.letter)
      ((w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length)).map ρ.letter))
    (hgl : (g.atZero.layers ρ.words).foldl (buildStep ρ g.role.input) (some ⟨g.role.input, Expr.id _⟩) =
      some ⟨g.role.output ρ.words, gl⟩)
    (he' : buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) =
      some ⟨w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length), e'⟩)
    (z : Fin kt → Fin D) :
    qNormL ρ cfg s σ F groups (j + 1) z =
      (pathMat s (PExpr.lkval s (F z) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
          (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)))
          (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter) *
        redOpK σ (stateCoefAll s (F z) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ e) 0 0) ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
          ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)) *
        ((pathMat s (PExpr.lkval s (F z) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
          (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)))
          (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter)).map σ)ᵀ).trace := by
  have hLUR' : (w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length)).map ρ.letter =
      (w.take g.posOf).map ρ.letter ++ ((g.role.output ρ.words).map ρ.letter ++
        (w.drop (g.posOf + g.role.input.length)).map ρ.letter) := by
    simp only [List.map_append, List.append_assoc]
  rw [qNormL_eq_trace ρ cfg s σ F groups (j + 1) e' he' _ _ _ hLUR' z,
    redOpK_of_stepAt σ (stepAt_prefix_group_of ρ s (F z) (compiledRefsL ρ cfg groups)
      (compiledReaderRefsL ρ cfg groups) groups j g hg e hb hrG gl e' hgl he') (endsPres_lkval _)]

end Norms

section GroupStep

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] (σ : L.K →+* L.K)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D)) (κ : L.K →+* ℂ) {kt : ℕ}
  (F : (Fin kt → Fin D) → RefAtomL (withReaders T.signature) (1 + 2 * N) → List Λ → List Λ → List (Fin sd) →
    List (Fin sd) → L.K)

/-- **A group step is a positive step of the Q record** (Lemmas 12.8 and 17.26), for kernels reading the tags of their
references: the key of the step is the key of the group, its kernel `Tr(A_a A_b)` of the reduced operators of the
prefix before the group on the input word of its role is the image of a member of the scaled family, and its Q
templates decide that kernel and the next summed norm. -/
theorem qPositiveStep_group (hκσ : ∀ x, κ (σ x) = star (κ x)) (hF : ReadsRefs F) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (e : QCapStepL m R nA nC Bq)
    (he : e.1 = groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)) (r : ℕ)
    (hr : D ^ e.1.length * Fintype.card (PathIdx Λ s sd (g.role.input.map ρ.letter)) ≤ r)
    (hk : ∀ (w : List (CompiledLetter N)) (e₀ : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e₀⟩ →
      ∃ ker : (Fin (kt + kt) → Fin D) → L.K, ker ∈ family.scaled.functions (kt + kt) ∧
        (∀ a b, ker (Fin.append a b) =
          (redOpK σ (stateCoefAll s (F a) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
              (prefixExpr ρ e₀) 0 0) ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
              ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)) *
            redOpK σ (stateCoefAll s (F b) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
              (prefixExpr ρ e₀) 0 0) ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
              ((w.drop (g.posOf + g.role.input.length)).map ρ.letter))).trace) ∧
        ∀ a b, qNormL ρ cfg s σ F groups j a ≠ 0 → qNormL ρ cfg s σ F groups j b ≠ 0 →
          keyOf (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)) a =
            keyOf (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)) b →
          (qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) e.2.1 ≠ 0 ↔
            ker (Fin.append a b) ≠ 0))
    (htest : ∀ a, qNormL ρ cfg s σ F groups j a ≠ 0 →
      (qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn a) e.2.2 ≠ 0 ↔
        qNormL ρ cfg s σ F groups (j + 1) a ≠ 0)) :
    QPositiveStep codeLetter L par Tab bq tabP qBitL family κ e (qNormL ρ cfg s σ F groups j)
      (qNormL ρ cfg s σ F groups (j + 1)) r := by
  classical
  obtain ⟨w, w', hrA, hrG⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e₀, hb⟩ := buildLayers_of_run ρ [.even] w _ hrA
  obtain ⟨gl, e', hgl, he', -⟩ := stepAt_prefix_group ρ s (F (fun _ => (0 : Fin D))) (compiledRefsL ρ cfg groups)
    (compiledReaderRefsL ρ cfg groups) groups j g hg e₀ hb hrG
  obtain ⟨-, hw⟩ := Group.split_of_run ρ.words g hrG
  have hLUR : w.map ρ.letter = (w.take g.posOf).map ρ.letter ++ (g.role.input.map ρ.letter ++
      (w.drop (g.posOf + g.role.input.length)).map ρ.letter) := by
    conv_lhs => rw [hw]
    simp only [List.map_append, List.append_assoc]
  obtain ⟨ker, hker, hkerA, hcmp⟩ := hk w e₀ hb
  refine qPositiveStep_of_redOp codeLetter L par Tab bq tabP qBitL family κ σ hκσ e
    (fun z => stateCoefAll s (F z) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
      (prefixExpr ρ e₀) 0 0) ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
      ((w.drop (g.posOf + g.role.input.length)).map ρ.letter))
    (fun z => pathMat s (PExpr.lkval s (F z) (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
      gl (0 + couponCount (rootExpr ρ) + couponCount e₀) (0 + tagCount (rootExpr ρ) + tagCount e₀)))
      (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter)) ?_ _ _
    (fun z => qNormL_eq_trace ρ cfg s σ F groups j e₀ hb _ _ _ hLUR z)
    (fun z => qNormL_succ_eq_trace ρ cfg s σ F groups j g hg e₀ hb hrG gl e' hgl he' z)
    ker hker hkerA r hr (fun a b ha hb' hk => (hcmp a b ha hb' (he ▸ hk)).trans (by rw [hkerA])) htest
  intro a b hkey
  rw [lkval_group_eq_of_key_reads ρ cfg s hF a b groups j g hg e₀ hb gl hgl
    (he ▸ (keyOf_eq_iff e.1 a b).mp hkey)]

end GroupStep

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
