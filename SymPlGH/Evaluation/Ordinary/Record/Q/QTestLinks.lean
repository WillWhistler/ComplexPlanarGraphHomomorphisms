module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapRecord
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpTemplate

/-!
# The value links of the tests and of the last step of a type Q record

See Lemmas 17.27 and 17.26.

The Q value of a template **reads** an expression with blocks (`QReads`) when at every exterior label it is the
labelled evaluation of the expression there; Lemma 17.27 evaluates the printed templates this way, with the blocks
of the labelled atoms at the propagated labels (`qValueL_eq_lvalB_of_skel`). The printed templates of the tests and of
the last step are the Q templates of expressions of labelled atoms (`qTestTOf_eq`, `qTestLast_eq`, `qCmpLast_eq`,
`qCmp0_eq`). When they read these expressions with the blocks of the forgotten atoms:

* the labelled references are forgotten in the labelled evaluation (`lvalB_prefix_forget`,
  `lvalB_prefix_testL_forget`, `lvalB_prefix_copiesL_forget`);
* the test template of a group decides the next summed norm (`qLinks_htest_reads`);
* the last comparison template is the inner product of the vectors of closed values (`qValueSumL_cmpLast`), so it
  decides it (`qLinks_hcmpL_reads`);
* the last test template is the sum of the closed values, so it decides the record, the average of the closed values
  (`qLinks_htestL_reads`).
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

/-! ## Reading an expression -/

section Reads

variable {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : PlanarCounting.Statement.ExactFieldPresentation) {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2)
  (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K) {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] (eJ : Λ ≃ Fin nJ)

/-- **The Q value of a template reads a closed expression with blocks** at a pair of tuples: at every exterior label
it is the labelled evaluation of the expression there Lemma 17.27. -/
def QReads (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq) {n : ℕ} {A : Type}
    {inp out : A → List (Fin n)} {dim : Fin n → ℕ}
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K)
    (e : PExpr A inp out [] []) : Prop :=
  ∀ x, qValueL codeLetter L par Tab bq tabP qBitL (eJ x) z t = lvalB blk e (atLabel x, ()) (atLabel x, ())

/-- The value sum of a template is the value of the expression it reads. -/
theorem qValueSumL_of_reads (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq) {n : ℕ} {A : Type}
    {inp out : A → List (Fin n)} {dim : Fin n → ℕ}
    {blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K}
    {e : PExpr A inp out [] []} (h : QReads codeLetter L par Tab bq tabP qBitL eJ z t blk e) :
    qValueSumL codeLetter L par Tab bq tabP qBitL z t = ∑ x : Λ, lvalB blk e (atLabel x, ()) (atLabel x, ()) :=
  qValueSumL_eq_sum_lvalB codeLetter L par Tab bq tabP qBitL eJ z t blk e h

end Reads

/-! ## Forgetting the labelled references -/

section Prefix

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) (cfg : ConfigRule N W) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Type} [CommRing K]
  {dim : Fin Tb.letters → ℕ}

/-- **The decorated prefix with labelled references, over blocks of the forgotten atoms,** has the labelled
evaluation of the decorated prefix. -/
theorem lvalB_prefix_forget
    (B : ∀ a : RefAtom (withReaders Tb.signature), Path Λ ((withReaders Tb.signature).input a.1) →
      Path Λ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dim ((withReaders Tb.signature).output a.1)) (WordIdx dim ((withReaders Tb.signature).input a.1))
        K)
    (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩) :
    lvalB (fun a => B (forgetL a))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) =
      lvalB B (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0) := by
  have h := lvalB_decorateL_forget (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) B
    (prefixExpr ρ eb) 0 0 (prefix_readerRefs ρ cfg groups j eb hb)
  rw [show (fun i => (compiledRefsL ρ cfg groups i).1) = compiledRefs ρ cfg groups from
    funext fun i => compiledRefsL_fst ρ cfg groups i] at h
  exact h

/-- The block value of the prefix test with forgotten labels. -/
theorem lvalB_prefix_testL_forget (σ : K →+* K)
    (B : ∀ a : RefAtom (withReaders Tb.signature), Path Λ ((withReaders Tb.signature).input a.1) →
      Path Λ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dim ((withReaders Tb.signature).output a.1)) (WordIdx dim ((withReaders Tb.signature).input a.1))
        K)
    (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩) :
    lvalB (matRL σ (fun a => B (forgetL a)))
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
            (prefixExpr ρ eb) 0 0))) =
      lvalB (matRL σ B) (.comp (PExpr.embedR (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0))
        (PExpr.reflectR (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0))) := by
  have h := lvalB_prefix_forget ρ cfg B groups j eb hb
  show lvalB _ (PExpr.reflectR _) * lvalB _ (PExpr.embedR _) = lvalB _ (PExpr.reflectR _) * lvalB _ (PExpr.embedR _)
  rw [lvalB_reflectR σ B, lvalB_embedR σ B, ← h]
  exact congrArg₂ (· * ·) (lvalB_reflectR σ _ _) (lvalB_embedR σ _ _)

/-- The block value of the prefix copies with forgotten labels. -/
theorem lvalB_prefix_copiesL_forget (σ : K →+* K)
    (B : Bool → ∀ a : RefAtom (withReaders Tb.signature), Path Λ ((withReaders Tb.signature).input a.1) →
      Path Λ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dim ((withReaders Tb.signature).output a.1)) (WordIdx dim ((withReaders Tb.signature).input a.1))
        K)
    (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩) :
    lvalB (matRL σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => B c.1 (forgetL c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ cfg groups)
          (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ cfg groups)
            (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))) =
      lvalB (matRL σ (fun c : Bool × RefAtom (withReaders Tb.signature) => B c.1 c.2))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0)))) := by
  have ht := lvalB_prefix_forget ρ cfg (B true) groups j eb hb
  have hf := lvalB_prefix_forget ρ cfg (B false) groups j eb hb
  have hc : ∀ b, lvalB (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => B c.1 (forgetL c.2))
      (PExpr.copyAt b (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
        (prefixExpr ρ eb) 0 0)) = lvalB (fun a => B b (forgetL a))
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) :=
    fun b => lvalB_copyAt (inp := fun a : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
      (withReaders Tb.signature).input (forgetL a).1)
      (out := fun a => (withReaders Tb.signature).output (forgetL a).1) b _ _
  have hc' : ∀ b, lvalB (fun c : Bool × RefAtom (withReaders Tb.signature) => B c.1 c.2)
      (PExpr.copyAt b (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0)) =
      lvalB (B b) (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ eb) 0 0) := fun b =>
    lvalB_copyAt (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
      (out := fun a => (withReaders Tb.signature).output a.1) b _ _
  show lvalB _ (PExpr.reflectR _) * lvalB _ (PExpr.embedR _) = lvalB _ (PExpr.reflectR _) * lvalB _ (PExpr.embedR _)
  rw [lvalB_reflectR σ (fun c : Bool × RefAtom (withReaders Tb.signature) => B c.1 c.2),
    lvalB_embedR σ (fun c : Bool × RefAtom (withReaders Tb.signature) => B c.1 c.2), hc', hc', ← ht, ← hf, ← hc, ← hc]
  exact congrArg₂ (· * ·) (lvalB_reflectR σ _ _) (lvalB_embedR σ _ _)

end Prefix

/-! ## The links of the tests and of the last step -/

section Links

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {D : ℕ} [NeZero D] {sd : ℕ} [NeZero sd] (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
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

include hσ in
/-- **A norm template reading the test of the next prefix decides the next summed norm** (the field `htest` of
`QCapLinks` at one group), when it reads the decorated prefix with labelled references followed by its reflected copy
with the blocks of the forgotten atoms. -/
theorem qLinks_htest_reads (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ)
    (testTj : QTemplateL m R nA nC Bq)
    (hread : ∀ (w : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab bq tabP qBitL eJ (List.ofFn a, List.ofFn a) testTj
        (matRL σ (fun c => Mo a (forgetL c)))
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))))
    (a : Fin kt → Fin D) :
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn a) testTj ≠ 0 ↔
      qNormL ρ (stdConfig ρ.words) (sOf ρ) σ (qKerL (N := N) (sOf ρ) Mo) groups (j + 1) a ≠ 0 :=
  qLinks_htest_of ρ σ hσ Mo codeLetter par Tab bq tabP qBitL groups hrun j testTj (fun w eb hb a =>
    (qValueSumL_of_reads codeLetter L par Tab bq tabP qBitL eJ _ testTj (hread w eb hb a)).trans
      (Finset.sum_congr rfl fun _ _ => congrFun (congrFun
        (lvalB_prefix_testL_forget ρ (stdConfig ρ.words) σ (Mo a) groups (j + 1) eb hb) _) _)) a

/-- **The last comparison template reading the copies of the closed expression is the inner product of the vectors
of closed values**, when it reads the copy of the decorated expression of all the groups with labelled references
reading the second tuple composed with the reflected copy reading the first, with the blocks of the forgotten
atoms. -/
theorem qValueSumL_cmpLast (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (cmpLast : QTemplateL m R nA nC Bq)
    (hread : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a b : Fin kt → Fin D, QReads codeLetter L par Tab bq tabP qBitL eJ (List.ofFn a, List.ofFn b) cmpLast
        (matRL σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo (cond c.1 b a) (forgetL c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))))
    (a b : Fin kt → Fin D) :
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) cmpLast =
      ∑ x, σ (qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups a x) *
        qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups b x := by
  obtain ⟨eb, hb, hval⟩ := qLastVal_eq_lvalB ρ Mo groups hrun
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]; exact hb
  rw [qValueSumL_of_reads codeLetter L par Tab bq tabP qBitL eJ _ cmpLast (hread eb hb a b)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lvalB_prefix_copiesL_forget ρ (stdConfig ρ.words) σ (fun c => Mo (cond c b a)) groups groups.length eb hb',
    lvalB_copies_closed σ (fun c y => Mo (cond c b a) y), hval a x, hval b x]
  rfl

/-- **The last comparison template decides the inner product of the vectors of closed values** (the field `hcmpL` of
`QCapLinks`). -/
theorem qLinks_hcmpL_reads (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (cmpLast : QTemplateL m R nA nC Bq)
    (hread : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a b : Fin kt → Fin D, QReads codeLetter L par Tab bq tabP qBitL eJ (List.ofFn a, List.ofFn b) cmpLast
        (matRL σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo (cond c.1 b a) (forgetL c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))))
    (a b : Fin kt → Fin D) :
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) cmpLast ≠ 0 ↔
      ∑ x, σ (qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups a x) *
        qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups b x ≠ 0 := by
  rw [qValueSumL_cmpLast ρ σ Mo codeLetter par Tab bq tabP qBitL eJ groups hrun cmpLast hread a b]

/-- **The last test template decides the record** (the field `htestL` of `QCapLinks`), when it reads the decorated
expression of all the groups with labelled references with the blocks of the forgotten atoms and the record is the
average over the exterior labels of the closed values. -/
theorem qLinks_htestL_reads (κ : L.K →+* ℂ) (hJ : Nonempty J₀) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (testLast : QTemplateL m R nA nC Bq) (record : (Fin kt → Fin D) → L.K)
    (havg : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ → ∀ z,
        κ (record z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (Mo z) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
            (atLabel x, ()) (atLabel x, ())))
    (hread : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a : Fin kt → Fin D, QReads codeLetter L par Tab bq tabP qBitL eJ (List.ofFn a, List.ofFn a) testLast
        (fun c => Mo a (forgetL c))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0))
    (a : Fin kt → Fin D) :
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn a) testLast ≠ 0 ↔ record a ≠ 0 := by
  obtain ⟨eb, hb⟩ := buildLayers_of_run ρ [.even] [] _ hrun
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]; exact hb
  rw [qValueSumL_of_reads codeLetter L par Tab bq tabP qBitL eJ _ testLast (hread eb hb a),
    lvalB_prefix_forget ρ (stdConfig ρ.words) (Mo a) groups groups.length eb hb']
  exact (ne_zero_iff_of_avg κ _ Fintype.card_pos _ _ (havg eb hb a)).symm

end Links

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
