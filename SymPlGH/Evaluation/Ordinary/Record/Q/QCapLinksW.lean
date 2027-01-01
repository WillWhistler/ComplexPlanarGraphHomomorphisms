module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpLinks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKernelLoopW

@[expose] public section

attribute [local simp] Function.swap

/-!
# The links of the prefix witness of a type Q record with signed pure cups

Section 17 (Clifford summands; in the gauged frame the cup of `A` carries the sign of the bit),
Lemmas 17.26, 17.24 and 17.27.

The links of the prefix witness of a Q record with the cups of the letters read by the signed pure cups
(`pureCupMatLW` with weights `wc`, `σ(wc) * wc = 1`): the trace kernel of a group step is a scaled reading decided by
its comparison template (`qLinks_hk_ofW`), the comparison template decides the four-copy comparison when it reads the
labelled four-copy expression of codes with the signed pure cups (`qLinks_hcmp_readsW`), and the links assemble from
the frames, the loop average, the record and the template readings (`qCapLinks_ofW`, `qCapLinks_printedW`,
`qCapLinks_readsW`). The kernels are the traces `Tr(M_z M_w)` of the reduced operators of the forgotten blocks, as with
the pure cups.
-/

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

section HkW

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] {κ : L.K →+* ℂ}
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (wc : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
  (hwc : ∀ x l m y, σ (wc x l m y) * wc x l m y = 1)
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nA nC nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

include hσ hwc in
open Classical in
/-- **The trace kernel of a group step is a scaled fibre reading decided by its comparison template** (the field `hk`
of `QCapLinks` at one group), through the loop average, when the summed Q value of the comparison template is the
four-copy comparison of the prefix on `L U R`, with `U` the input of the group, summed over the exterior labels at the
pairs of tuples with equal keys. -/
theorem qLinks_hk_ofW {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι' →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {S : Set (BentAtom Tb N)}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn crd (sOf ρ) sp))
    (FB : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ S kt
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc x (p 0) (q 1))) Wf)
    (hcupS : ∀ x, Sum.inr x ∈ S)
    (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ)
    (cmpTj : QTemplateL m R nA nC Bq)
    (hS : ∀ (l um r : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ um ++ r).map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ um ++ r, eb⟩ →
      ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0), Sum.inl a ∈ S)
    (g : Group N W) (hg : groups[j]? = some g)
    (hval : ∀ (l r : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin kt → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b →
      qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) cmpTj =
        ∑ x : J₀, lvalB (matRL σ (fun c : CmpAtom Tb N =>
          sumMatL (Mo (halfTuple c.1 (Fin.append a b)))
            (fun y p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc y (p 0) (q 1)) c.2))
          (cmpE ρ l g.role.input r (PExpr.embedL (inp' := fun x => inpB (Sum.inr x))
            (out' := fun x => outB ρ (Sum.inr x)) (decorate (compiledRefs ρ (stdConfig ρ.words) groups)
              (prefixExpr ρ eb) 0 0)))
          (atLabel x, ()) (atLabel x, ()))
    (w : List (CompiledLetter N))
    (e₀ : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e₀⟩) :
    ∃ ker : (Fin (kt + kt) → Fin D) → L.K,
      ker ∈ (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO).scaled.functions (kt + kt) ∧
      (∀ a b, ker (Fin.append a b) =
        (redOpK σ (stateCoefAll (sOf ρ) (qKerL (N := N) (sOf ρ) Mo a)
            (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e₀) 0 0)
            ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
            ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)) *
          redOpK σ (stateCoefAll (sOf ρ) (qKerL (N := N) (sOf ρ) Mo b)
            (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e₀) 0 0)
            ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
            ((w.drop (g.posOf + g.role.input.length)).map ρ.letter))).trace) ∧
      ∀ a b, qNormL ρ (stdConfig ρ.words) (sOf ρ) σ (qKerL (N := N) (sOf ρ) Mo) groups j a ≠ 0 →
        qNormL ρ (stdConfig ρ.words) (sOf ρ) σ (qKerL (N := N) (sOf ρ) Mo) groups j b ≠ 0 →
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
          keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b →
        (qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) cmpTj ≠ 0 ↔
          ker (Fin.append a b) ≠ 0) := by
  classical
  obtain ⟨w₁, w', hrA, hrG⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e₁, hb₁⟩ := buildLayers_of_run ρ [.even] w₁ _ hrA
  have hw₁ : w = w₁ := by
    rw [hb] at hb₁
    exact congrArg Sigma.fst (Option.some.inj hb₁)
  subst hw₁
  obtain ⟨hle, hw⟩ := Group.split_of_run ρ.words g hrG
  have hlen : (w.take g.posOf).length = g.posOf := by rw [List.length_take]; omega
  generalize hr : w.drop (g.posOf + g.role.input.length) = r at hw ⊢
  generalize hl : w.take g.posOf = l at hw hlen ⊢
  subst hw
  refine ⟨_, qTraceKernel_mem_loopW ρ (stdConfig ρ.words) (sOf ρ) hsd sp crd σ hσ wc hwc Mo hO x₀ hL hspDual hP FB hcupS
    groups j l g.role.input r e₀ hb (hS l g.role.input r e₀ hb), fun a b => ?_, fun a b _ _ hk => ?_⟩
  · have h1 : (fun i => Fin.append a b (Fin.castAdd kt i)) = a := funext fun i => Fin.append_left a b i
    have h2 : (fun i => Fin.append a b (Fin.natAdd kt i)) = b := funext fun i => Fin.append_right a b i
    rw [h1, h2]
    rfl
  · rw [hval l r e₀ hb hlen a b hk, qTraceKernel_eq_sumW (P := L.toMatrixValuePresentation D) ρ (stdConfig ρ.words)
      (sOf ρ) hsd sp crd σ hσ wc hwc Mo hspDual hP FB.toAtomRelL groups j l g.role.input r e₀ hb
      (hS l g.role.input r e₀ hb) (Fin.append a b)]
    rfl

end HkW


section OfW

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] (κ : L.K →+* ℂ)
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (wc : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
  (hwc : ∀ x l m y, σ (wc x l m y) * wc x l m y = 1)
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nA nC nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (eJ : J₀ ≃ Fin nJ)

include hσ hwc in
/-- **The links of the prefix witness of a Q record** (Section 17): from labelled frames with
reflections of the blocks on the compiled atoms and of the blocks with the signed pure cups on the compiled atoms
and every signed pure cup, projecting onto the graded supports, the loop average at one exterior label, the record the average of the
closed values, the comparison templates deciding the four-copy comparisons on equal keys and the other templates
reading their expressions with the blocks of the forgotten atoms. -/
theorem qCapLinks_ofW {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι' →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn crd (sOf ρ) sp)) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (FA : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} kt Mo Wf)
    (FB : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ (qBentSet ρ groups) kt
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc x (p 0) (q 1))) Wf)
    (cmpT testT : ℕ → QTemplateL m R nA nC Bq) (cmp0 cmpLast testLast : QTemplateL m R nA nC Bq)
    (record : (Fin kt → Fin D) → L.K)
    (havg : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ → ∀ z,
        κ (record z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (Mo z) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
            (atLabel x, ()) (atLabel x, ())))
    -- the comparison templates decide the four-copy comparisons on equal keys
    (hcmp : ∀ j (g : Group N W), groups[j]? = some g → ∀ (l r : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin kt → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b →
      qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) (cmpT j) =
        ∑ x : J₀, lvalB (matRL σ (fun c : CmpAtom Tb N =>
          sumMatL (Mo (halfTuple c.1 (Fin.append a b)))
            (fun y p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc y (p 0) (q 1)) c.2))
          (cmpE ρ l g.role.input r (PExpr.embedL (inp' := fun x => inpB (Sum.inr x))
            (out' := fun x => outB ρ (Sum.inr x)) (decorate (compiledRefs ρ (stdConfig ρ.words) groups)
              (prefixExpr ρ eb) 0 0)))
          (atLabel x, ()) (atLabel x, ()))
    -- the test templates read the tests of the next prefixes
    (htest : ∀ j (w : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab bq tabP qBitL eJ (List.ofFn a, List.ofFn a) (testT j)
        (matRL σ (fun c => Mo a (forgetL c)))
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))))
    -- the empty first comparison has the Q value one
    (hcmp0 : ∀ (a b : Fin kt → Fin D) (i : Fin nJ),
      qValueL codeLetter L par Tab bq tabP qBitL i (List.ofFn a, List.ofFn b) cmp0 = 1)
    -- the last comparison template reads the copies of the closed expression
    (hcmpL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a b : Fin kt → Fin D, QReads codeLetter L par Tab bq tabP qBitL eJ (List.ofFn a, List.ofFn b) cmpLast
        (matRL σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo (cond c.1 b a) (forgetL c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))))
    -- the last test template reads the closed expression
    (htestL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab bq tabP qBitL eJ (List.ofFn a, List.ofFn a) testLast
        (fun c => Mo a (forgetL c))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0)) :
    QCapLinks ρ σ codeLetter par Tab bq tabP qBitL
      (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO) (qKerL (N := N) (sOf ρ) Mo) groups cmpT testT
      cmp0 cmpLast testLast record := by
  have hJ : Nonempty J₀ := ⟨x₀⟩
  refine ⟨fun j _ _ => ?_, fun j _ _ g hg w e₀ hb => ?_, fun j _ _ a => ?_, fun a b => ?_, ?_, fun a b => ?_,
    fun a => ?_, fun z => ?_, ?_⟩
  · obtain ⟨w, eb, hb⟩ := build_take_of_run ρ groups hrun j
    exact qNormL_mem_loop (P := L.toMatrixValuePresentation D) ρ (stdConfig ρ.words) (sOf ρ) σ hσ Mo hO x₀ hL FA
      groups j eb hb (fun a ha => atoms_prefixExpr_sub ρ (stdConfig ρ.words) groups hrun j eb hb a ha)
  · exact qLinks_hk_ofW ρ hsd sp crd σ hσ wc hwc Mo codeLetter par Tab bq tabP qBitL hO x₀ hL hspDual hP FB
      (qBentSet_cup ρ groups) groups hrun j (cmpT j) (qBentSet_prefix ρ groups hrun j) g hg (hcmp j g hg) w e₀ hb
  · exact qLinks_htest_reads ρ σ hσ Mo codeLetter par Tab bq tabP qBitL eJ groups hrun j (testT j) (htest j) a
  · exact qValueSumL_ne_zero_of_one codeLetter L par Tab bq tabP qBitL κ (Fin.pos (eJ x₀)) _ cmp0 (hcmp0 a b)
  · exact qLinks_hKl_of ρ σ Mo hO x₀ hL FA groups hrun (qLastAtoms_mem ρ groups hrun)
  · exact qLinks_hcmpL_reads ρ σ Mo codeLetter par Tab bq tabP qBitL eJ groups hrun cmpLast hcmpL a b
  · exact qLinks_htestL_reads ρ Mo codeLetter par Tab bq tabP qBitL eJ κ hJ groups hrun testLast record havg htestL a
  · exact qLinks_hrec_of ρ Mo groups hrun record havg hJ z
  · exact qLinks_hrecP_of ρ Mo groups hrun record havg hO x₀ hL σ FA (qLastAtoms_mem ρ groups hrun)

section PrintedW

variable [NeZero Tb.letters] (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

include hσ hwc hs in
/-- **The links of the prefix witness of a Q record for the printed templates** (Section 17): the
comparison and test templates of the coded layers of the groups, the empty first comparison and the last comparison
and last test templates, when the comparison templates decide the four-copy comparisons on equal keys, the empty
template has the Q value one, and the test and last templates, the Q templates of the tests of the prefixes, of the
copies of the closed expression and of the closed expression, read these expressions with the blocks of the forgotten
atoms. -/
theorem qCapLinks_printedW {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι' →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn crd (sOf ρ) sp)) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (FA : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} kt Mo Wf)
    (FB : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ (qBentSet ρ groups) kt
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc x (p 0) (q 1))) Wf)
    (record : (Fin kt → Fin D) → L.K)
    (havg : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ → ∀ z,
        κ (record z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (Mo z) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
            (atLabel x, ()) (atLabel x, ())))
    (hcmp : ∀ j (g : Group N W), groups[j]? = some g → ∀ (l r : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin kt → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b →
      qValueSumL codeLetter L par Tab _ tabQ qBitQ (List.ofFn a, List.ofFn b) (qCmpTOf ρ s nb qT groups j) =
        ∑ x : J₀, lvalB (matRL σ (fun c : CmpAtom Tb N =>
          sumMatL (Mo (halfTuple c.1 (Fin.append a b)))
            (fun y p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc y (p 0) (q 1)) c.2))
          (cmpE ρ l g.role.input r (PExpr.embedL (inp' := fun x => inpB (Sum.inr x))
            (out' := fun x => outB ρ (Sum.inr x)) (decorate (compiledRefs ρ (stdConfig ρ.words) groups)
              (prefixExpr ρ eb) 0 0)))
          (atLabel x, ()) (atLabel x, ()))
    (htest : ∀ j (w : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn a)
        (qTemplateOf nb s (fun c => qAtomQC qT (qTestOc c)) qTestOc
          (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
            (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
              (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))))
        (matRL σ (fun c => Mo a (forgetL c)))
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))))
    (hcmp0 : ∀ (a b : Fin kt → Fin D) (i : Fin nJ),
      qValueL codeLetter L par Tab _ tabQ qBitQ i (List.ofFn a, List.ofFn b) (qTmpl ρ s nb qT []) = 1)
    (hcmpL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a b : Fin kt → Fin D, QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn b)
        (qTemplateOf nb s (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
          (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
            (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
              (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))))
        (matRL σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo (cond c.1 b a) (forgetL c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))))
    (htestL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn a)
        (qTemplateOf nb s (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _))
          (fun c => (false, qLiftAtom c))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ eb) 0 0))
        (fun c => Mo a (forgetL c))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0)) :
    QCapLinks ρ σ codeLetter par Tab _ tabQ qBitQ
      (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO) (qKerL (N := N) (sOf ρ) Mo) groups
      (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups) (qTmpl ρ s nb qT [])
      (qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s groups groups.length)))
      (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s groups groups.length))) record := by
  refine qCapLinks_ofW ρ κ hsd sp crd σ hσ wc hwc Mo codeLetter par Tab _ tabQ qBitQ eJ hO x₀ hL hspDual hP groups
    hrun FA FB
    _ _ _ _ _ record havg hcmp (fun j w eb hb a => ?_) hcmp0 (fun eb hb a b => ?_) (fun eb hb a => ?_)
  · rw [qTestTOf_eq ρ s nb hs qT groups j eb hb]
    exact htest j w eb hb a
  · rw [qCmpLast_eq ρ s nb hs qT groups eb hb]
    exact hcmpL eb hb a b
  · rw [qTestLast_eq ρ s nb hs qT groups eb hb]
    exact htestL eb hb a

end PrintedW

end OfW


section LinkW

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) [NeZero Tb.letters] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {D : ℕ} [NeZero D] {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (wc : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (eJ : J₀ ≃ Fin nJ) (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (blkQ : (Fin kt → Fin D) → (Fin kt → Fin D) →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Path J₀ (qInpQ ρ o) →
      Path J₀ (qOutQ ρ o) → Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) (qOutQ ρ o))
        (WordIdx (strandDim (d := sd) (sOf ρ)) (qInpQ ρ o)) L.K)

include hσ hs hsdT in
/-- **The comparison template of a group decides the four-copy comparison on equal keys** (the hypothesis `hcmp` of
`qCapLinks_printedW` at one group; Lemma 17.26), when it reads the labelled four-copy expression of codes
with blocks of the codes not reading the label references: the reflected codes with the conjugate transposed blocks,
the cups of the letters with the blocks of the signed pure cups, the codes of the atoms of the first copy with the
blocks of the forgotten atoms at the first tuple and those of the second copy at the second tuple. -/
theorem qLinks_hcmp_readsW (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (a b : Fin kt → Fin D)
    (hsw : ∀ o, HEq (lvalB (blkQ a b) (.atom (qSwap o))) ((lvalB (blkQ a b) (.atom o))ᵀ.map σ))
    (hcupQ : ∀ ctx rest (x : CompiledLetter N × LabRef (1 + 2 * N)),
      HEq (lvalB (blkQ a b) (.atom (qCupCode ρ false ctx rest x)))
        (lvalB (fun (y : CompiledLetter N) (p : Path J₀ (inpB (Sum.inr y : BentAtom Tb N)))
            (q : Path J₀ (outB ρ (Sum.inr y : BentAtom Tb N))) =>
              pureCupMatLW ρ (sOf ρ) hsd sp crd wc y (p 0) (q 1))
          (PExpr.atom (inp := fun y => inpB (Sum.inr y : BentAtom Tb N)) (out := fun y => outB ρ (Sum.inr y)) x.1)))
    (hcoupF : ∀ c : RefAtomL (withReaders Tb.signature) (1 + 2 * N),
      HEq (lvalB (blkQ a b) (.atom (qCouponCode (T := Tb) (qWhichAtom false) c)))
        (lvalB (fun c' => Mo a (forgetL c'))
          (PExpr.atom (inp := fun c' : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
            (withReaders Tb.signature).input c'.1) (out := fun c' => (withReaders Tb.signature).output c'.1) c)))
    (hcoupT : ∀ ctx (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N)),
      HEq (lvalB (blkQ a b) (.atom (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c)))
        (lvalB (fun c' => Mo b (forgetL c'))
          (PExpr.atom (inp := fun c' : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
            (withReaders Tb.signature).input c'.1) (out := fun c' => (withReaders Tb.signature).output c'.1) c)))
    (l r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩)
    (hlen : l.length = g.posOf)
    (hread : QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn b)
      (qCmpTOf ρ s nb qT groups j) (blkQ a b)
      (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).take
          g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ eb) 0 0)))) :
    qValueSumL codeLetter L par Tab _ tabQ qBitQ (List.ofFn a, List.ofFn b) (qCmpTOf ρ s nb qT groups j) =
      ∑ x : J₀, lvalB (matRL σ (fun c : CmpAtom Tb N =>
        sumMatL (Mo (halfTuple c.1 (Fin.append a b)))
          (fun y p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc y (p 0) (q 1)) c.2))
        (cmpE ρ l g.role.input r (PExpr.embedL (inp' := fun x => inpB (Sum.inr x))
          (out' := fun x => outB ρ (Sum.inr x)) (decorate (compiledRefs ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ eb) 0 0)))
        (atLabel x, ()) (atLabel x, ()) := by
  set ls := (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1 with hls
  set M : ∀ c : CmpAtom Tb N, Path J₀ (inpC c) → Path J₀ (outC ρ c) →
      Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) (outC ρ c)) (WordIdx (strandDim (d := sd) (sOf ρ)) (inpC c)) L.K :=
    fun c => sumMatL (Mo (halfTuple c.1 (Fin.append a b)))
      (fun y p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc y (p 0) (q 1)) c.2 with hM
  have hta : halfTuple false (Fin.append a b) = a := funext fun i => Fin.append_left a b i
  have htb : halfTuple true (Fin.append a b) = b := funext fun i => Fin.append_right a b i
  obtain ⟨w₁, w', hrA, -⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e₁, hb₁⟩ := buildLayers_of_run ρ [.even] w₁ _ hrA
  have hw₁ : l ++ g.role.input ++ r = w₁ := by
    rw [hb] at hb₁
    exact congrArg Sigma.fst (Option.some.inj hb₁)
  have hr : runLayers ρ.words [.even] ((groups.take j).flatMap (Group.layers ρ.words)) =
      some (l ++ g.role.input ++ r) := by
    rw [hw₁]; exact hrA
  have hsplit := qLegXs_split (l ++ g.role.input ++ r) ls g.posOf g.role.input.length
  set Lx := (qLegXs (l ++ g.role.input ++ r) ls).take g.posOf with hLx
  set Ux := ((qLegXs (l ++ g.role.input ++ r) ls).drop g.posOf).take g.role.input.length with hUx
  set r' := (l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length) with hr'
  have hL : Lx.map Prod.fst = l := by
    rw [hLx, List.map_take, map_fst_qLegXs, List.append_assoc, List.take_left' hlen]
  have hU : Ux.map Prod.fst = g.role.input := by
    rw [hUx, List.map_take, List.map_drop, map_fst_qLegXs, List.append_assoc, List.drop_left' hlen,
      List.take_left' rfl]
  have hR : r' = r := by
    rw [hr', ← hlen]
    exact List.drop_left' (by simp)
  set dec := decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0 with hdec
  set decL := decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
    (prefixExpr ρ eb) 0 0 with hdecL
  set Pc := castP rfl (congrArg (List.map ρ.letter) hsplit) decL with hPc
  set Q : PExpr (BentAtom Tb N) inpB (outB ρ) [] ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r').map ρ.letter) :=
    castP rfl (congrArg (List.map ρ.letter) hsplit) (PExpr.embedL (inp' := fun x => inpB (Sum.inr x))
      (out' := fun x => outB ρ (Sum.inr x)) dec) with hQ
  have hforget := fun t => lvalB_prefix_forget ρ (stdConfig ρ.words) (Mo t) groups j eb hb
  have hcopy : ∀ (bb : Bool) (gc : Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N) →
      Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N)) (hgc : ∀ c, (gc c).1 = c.1),
      (∀ c, HEq (lvalB (blkQ a b) (.atom (qCouponCode (T := Tb) gc c)))
        (lvalB (fun c' => Mo (cond bb b a) (forgetL c'))
          (PExpr.atom (inp := fun c' : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
            (withReaders Tb.signature).input c'.1) (out := fun c' => (withReaders Tb.signature).output c'.1) c))) →
      lvalB (blkQ a b) (qCopyE ρ gc hgc Pc) = lvalB (fun c => M (bb, c)) Q := by
    intro bb gc hgc hat
    refine (lvalB_mapAtomsG (fun c' => Mo (cond bb b a) (forgetL c')) (blkQ a b) (qCouponCode (T := Tb) gc)
      (qInpQ_coupon ρ gc hgc) (qOutQ_coupon ρ gc hgc)
      (fun c => eq_of_heq ((lvalB_castP_heq (blkQ a b) _ _ _).trans (hat c))) Pc).trans ?_
    refine eq_of_heq ((lvalB_castP_heq _ _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq _ _ _ _).symm))
    refine heq_of_eq ((hforget (cond bb b a)).trans (Eq.trans ?_ (lvalB_embedL _ dec).symm))
    cases bb
    · show _ = lvalB (Mo (halfTuple false (Fin.append a b))) dec
      rw [hta]; rfl
    · show _ = lvalB (Mo (halfTuple true (Fin.append a b))) dec
      rw [htb]; rfl
  have hval := lvalB_qCmpExpr ρ σ hσ (blkQ a b) M hsw (fun ctx rest x => hcupQ ctx rest x) Lx Ux r' Pc Q
    (hcopy false _ _ hcoupF) (fun ctx => hcopy true _ _ (hcoupT ctx))
  rw [qCmpTOf_eq ρ s nb hs hsdT qT groups j g hg hr eb hb] at hread ⊢
  rw [qValueSumL_of_reads codeLetter L par Tab _ tabQ qBitQ eJ _ _ hread]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hval]
  exact congrFun (congrFun (lvalB_cmpE_heq ρ (matRL σ M) hL hU hR (castP_heq _ _ _)) _) _

end LinkW


section ReadsW

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] (κ : L.K →+* ℂ)
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (wc : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
  (hwc : ∀ x l m y, σ (wc x l m y) * wc x l m y = 1)
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nA nC nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (eJ : J₀ ≃ Fin nJ)

variable [NeZero Tb.letters] (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))

include hσ hwc hs hsdT in
/-- **The links of the prefix witness of a Q record from the readings of its printed templates**
(Lemmas 17.26, 17.24 and 17.27): from the frames, the loop average and the average of the closed
values, when every printed template reads
its expression: the comparison templates the labelled four-copy expressions of codes (on equal keys) with blocks of
the codes not reading the label references, the test and last templates their expressions with the blocks of the
forgotten atoms, and the empty template has the Q value one. -/
theorem qCapLinks_readsW {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι' →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn crd (sOf ρ) sp)) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (FA : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} kt Mo Wf)
    (FB : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ (qBentSet ρ groups) kt
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatLW ρ (sOf ρ) hsd sp crd wc x (p 0) (q 1))) Wf)
    (record : (Fin kt → Fin D) → L.K)
    (havg : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ → ∀ z,
        κ (record z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (Mo z) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
            (atLabel x, ()) (atLabel x, ())))
    (blkQ : (Fin kt → Fin D) → (Fin kt → Fin D) →
      ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Path J₀ (qInpQ ρ o) →
        Path J₀ (qOutQ ρ o) → Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) (qOutQ ρ o))
          (WordIdx (strandDim (d := sd) (sOf ρ)) (qInpQ ρ o)) L.K)
    (hsw : ∀ a b o, HEq (lvalB (blkQ a b) (.atom (qSwap o))) ((lvalB (blkQ a b) (.atom o))ᵀ.map σ))
    (hcupQ : ∀ a b ctx rest (x : CompiledLetter N × LabRef (1 + 2 * N)),
      HEq (lvalB (blkQ a b) (.atom (qCupCode ρ false ctx rest x)))
        (lvalB (fun (y : CompiledLetter N) (p : Path J₀ (inpB (Sum.inr y : BentAtom Tb N)))
            (q : Path J₀ (outB ρ (Sum.inr y : BentAtom Tb N))) =>
              pureCupMatLW ρ (sOf ρ) hsd sp crd wc y (p 0) (q 1))
          (PExpr.atom (inp := fun y => inpB (Sum.inr y : BentAtom Tb N)) (out := fun y => outB ρ (Sum.inr y)) x.1)))
    (hcoupF : ∀ a b (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N)),
      HEq (lvalB (blkQ a b) (.atom (qCouponCode (T := Tb) (qWhichAtom false) c)))
        (lvalB (fun c' => Mo a (forgetL c'))
          (PExpr.atom (inp := fun c' : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
            (withReaders Tb.signature).input c'.1) (out := fun c' => (withReaders Tb.signature).output c'.1) c)))
    (hcoupT : ∀ a b ctx (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N)),
      HEq (lvalB (blkQ a b) (.atom (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c)))
        (lvalB (fun c' => Mo b (forgetL c'))
          (PExpr.atom (inp := fun c' : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
            (withReaders Tb.signature).input c'.1) (out := fun c' => (withReaders Tb.signature).output c'.1) c)))
    (hcmpR : ∀ j (g : Group N W), groups[j]? = some g → ∀ (l r : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin kt → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b →
      QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn b) (qCmpTOf ρ s nb qT groups j) (blkQ a b)
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).take
            g.posOf)
          (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).drop g.posOf).take
            g.role.input.length)
          ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
          (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
            (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
              (prefixExpr ρ eb) 0 0))))
    (htest : ∀ j (w : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn a)
        (qTemplateOf nb s (fun c => qAtomQC qT (qTestOc c)) qTestOc
          (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
            (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
              (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))))
        (matRL σ (fun c => Mo a (forgetL c)))
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))))
    (hcmp0 : ∀ (a b : Fin kt → Fin D) (i : Fin nJ),
      qValueL codeLetter L par Tab _ tabQ qBitQ i (List.ofFn a, List.ofFn b) (qTmpl ρ s nb qT []) = 1)
    (hcmpL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a b : Fin kt → Fin D, QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn b)
        (qTemplateOf nb s (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
          (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
            (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
              (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))))
        (matRL σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo (cond c.1 b a) (forgetL c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))))
    (htestL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab _ tabQ qBitQ eJ (List.ofFn a, List.ofFn a)
        (qTemplateOf nb s (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _))
          (fun c => (false, qLiftAtom c))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ eb) 0 0))
        (fun c => Mo a (forgetL c))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0)) :
    QCapLinks ρ σ codeLetter par Tab _ tabQ qBitQ
      (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO) (qKerL (N := N) (sOf ρ) Mo) groups
      (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups) (qTmpl ρ s nb qT [])
      (qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s groups groups.length)))
      (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s groups groups.length))) record :=
  qCapLinks_printedW ρ κ hsd sp crd σ hσ wc hwc Mo codeLetter par Tab eJ s nb hs qT tabQ qBitQ hO x₀ hL hspDual hP
    groups hrun
    FA FB record havg (fun j g hg l r eb hb hlen a b hk => qLinks_hcmp_readsW ρ hsd sp crd σ hσ wc Mo codeLetter par Tab
      eJ s nb hs hsdT qT tabQ qBitQ blkQ groups hrun j g hg a b (hsw a b) (hcupQ a b) (hcoupF a b) (hcoupT a b) l r eb
      hb hlen (hcmpR j g hg l r eb hb hlen a b hk)) htest hcmp0 hcmpL htestL

end ReadsW

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
