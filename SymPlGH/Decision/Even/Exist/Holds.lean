module

public import SymPlGH.Decision.Even.Exist.WordChecks
public import SymPlGH.Decision.Even.Exist.Interval
public import SymPlGH.Decision.Even.Exist.Scalar

/-!
# The augmented sentence of an even certificate from its laws

In the existence half of Theorem 42.2 the finite tests of a certificate of the even case hold because every map of
the construction is native, the tested space lies in the native span at the two marks, and the actual tree spaces
supply the lists of the sentence. The augmented sentence of an
even certificate holds (`holds_of_laws`) when, at its matrices:

* the word laws hold (`WordLaws`: names as block targets, native blocks and generators, isometric
  decompositions, Schur's lemma at the names) and the queries are the coherence diagrams (`queriesOf`);
* the interval laws hold (`IntervalLaws`: native pieces and blocks, the replica test on native maps of the mark
  leg);
* the reference is `ℂ` with literal identity actions in old slots (`ScalarRef`), with no symmetric letters, maps
  `b` or symmetric generators;
* the further identities of the shape hold at every filling of the lists by native vectors.

The lists are the spaces `WN` of the native class, the word data are read from the slots of the augmented shape
(the slot model), and the further identities, the closure identities and the test identities are those of
`evenAug_holds_of_spans`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even SymPlGH.Decision.Even.Cert
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {sz : ELtr → ℕ} {N : NClass sz} {nN : ℕ}

/-- An old slot of the augmented shape holds the old matrix. -/
theorem aug_mat_fill_old {v : Key → ℕ → FM} {a : ℕ → ℕ → ℂ} {k : ℕ} (hk : k < s.mats.length) :
    (evenAug s lay).mat (fillA s lay A v a) k = s.mat A k := by
  rw [Shape.mat, Shape.mat, evenAug_rows_old s lay hk, evenAug_cols_old s lay hk, fill_old hk]

/-- Every `0 × 0` box is the `0 × 0` identity. -/
alias fbox_zero_zero := SymPlGH.Decision.Even.Cert.fbox_zero_dim

/-- **The reference of the augmented shape is `ℂ`** when the action slots of the shape are old slots. -/
theorem scalarRef_aug (hs : ScalarRef s A)
    (hact : ∀ c ≤ s.dims.length, s.actLIdx c 0 < s.mats.length ∧ s.actRIdx c 0 < s.mats.length)
    (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ) : ScalarRef (evenAug s lay) (fillA s lay A v a) := by
  have hbig : ∀ c, ¬ c ≤ s.dims.length → s.cdim c = 0 := by
    intro c hc
    have hc0 : c ≠ 0 := by omega
    simp only [Shape.cdim, hc0, ↓reduceIte, Shape.dim]
    exact List.getD_eq_default _ _ (by omega)
  refine ⟨hs.kdim, fun c => ?_, fun c => ?_⟩
  · rw [evenAug_cdim, evenAug_actLIdx]
    by_cases hc : c ≤ s.dims.length
    · rw [aug_mat_fill_old (hact c hc).1]
      exact hs.actL c
    · rw [hbig c hc, fbox_zero_zero]
  · rw [evenAug_cdim, evenAug_actRIdx]
    by_cases hc : c ≤ s.dims.length
    · rw [aug_mat_fill_old (hact c hc).2]
      exact hs.actR c
    · rw [hbig c hc, fbox_zero_zero]

/-- **The word laws of the augmented shape** from the word laws of the shape, its blocks and generators in old
slots. -/
theorem WordLaws.aug (hw : WordLaws s A N nN) (hidx : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length)
    (hgen : ∀ g ∈ s.catGens, g.2.2 < s.mats.length) (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ) :
    WordLaws (evenAug s lay) (fillA s lay A v a) N nN where
  szRem := hw.szRem
  nN_le := hw.nN_le
  blockWord := hw.blockWord
  blockTgt := hw.blockTgt
  blockSize c hc l hl e he := by
    rw [evenAug_rows_old s lay (hidx _ _ e he), evenAug_cols_old s lay (hidx _ _ e he)]
    exact hw.blockSize c hc l hl e he
  blockN c hc l hl e he := by
    rw [aug_mat_fill_old (hidx _ _ e he)]
    exact hw.blockN c hc l hl e he
  iso c hc l hl := by
    refine Eq.trans ?_ (hw.iso c hc l hl)
    rw [evenAug_eblk]
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [aug_mat_fill_old (hidx _ _ e he)]
    rfl
  genCodes := hw.genCodes
  genSize g hg := by
    rw [evenAug_rows_old s lay (hgen g hg), evenAug_cols_old s lay (hgen g hg)]
    exact hw.genSize g hg
  genN g hg := by
    rw [aug_mat_fill_old (hgen g hg)]
    exact hw.genN g hg
  schur := hw.schur

/-- **The augmented sentence of an even certificate holds** (Theorem 42.2, existence) at matrices satisfying the word
laws, the interval laws and the further identities, with the reference `ℂ`. -/
theorem holds_of_laws (L : List ℝ) (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k)) (hl : s.Lits L A)
    (hI : IntervalLaws s lay A N nN) (hw : WordLaws s A N nN) (hgen : ∀ g ∈ s.catGens, g.2.2 < s.mats.length)
    (hs : ScalarRef s A)
    (hact : ∀ c ≤ s.dims.length, s.actLIdx c 0 < s.mats.length ∧ s.actRIdx c 0 < s.mats.length)
    (hbm : s.bmaps = []) (hsg : s.symGens = []) (hq : s.queries = queriesOf s.nrem s.catGens)
    (hex : ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), VecsIn N s lay nN v →
      ∀ e ∈ s.extra, PairHolds (evenAug s lay) (fillA s lay A v a) e) :
    ((evenAug s lay).compileV []).Holds (SymPlGH.Decision.RealTest.envOf L) := by
  refine evenAug_holds_of_spans L hI.ok hI.blockIdx hb hl (WN N lay nN) (wn_le_boxSub hI.sizes)
    (closed_of_intervalLaws hI) (tests_of_intervalLaws hI) ?_
  intro v a hv
  have hs' := scalarRef_aug (lay := lay) hs hact v a
  have ha := actionChecks_of_scalarRef hs'
  have hn : (evenAug s lay).nsym = 0 := hI.ok.nsym
  have hw' := hw.aug (lay := lay) hI.blockIdx hgen v a
  refine ⟨hex v a hv, ha, symChecks_of_nsym hn, Shape.slotModel ha, (Shape.slotModel ha).slotDt,
    Model.slotDt_matches (slotsRead_of_wordLaws ha hs' hn hbm hsg hw'), ?_⟩
  exact listedChecksAt_of_wordLaws ha hs' hn hbm hsg hq hw'

/-- **A witness of the augmented sentence** of a shape at the matrices `A`, with lists in the native spaces of the
class `N`: list vectors `v` in the spaces `WN` and coefficients `a` such that the filled matrices are boxed, have
the literal entries, satisfy every identity of the augmented shape, have the reference `ℂ`, pass the checks of the
slot model and satisfy the word laws; the matrices `A` satisfy the interval laws. -/
def EvenWitness (s : Shape) (lay : EvenLayout) (L : List ℝ) (A : ℕ → FM) (N : NClass sz) (nN : ℕ) : Prop :=
  IntervalLaws s lay A N nN ∧ ∃ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), VecsIn N s lay nN v ∧
    (∀ k, Boxed ((evenAug s lay).rows k) ((evenAug s lay).cols k) (fillA s lay A v a k)) ∧
    (evenAug s lay).Lits L (fillA s lay A v a) ∧ (evenAug s lay).Extra (fillA s lay A v a) ∧
    ScalarRef (evenAug s lay) (fillA s lay A v a) ∧
    ∃ ha : (evenAug s lay).ActionChecks (fillA s lay A v a), (evenAug s lay).SymChecks (fillA s lay A v a) ∧
      (Shape.slotModel ha).slotDt.Matches ∧ (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt ∧
      WordLaws (evenAug s lay) (fillA s lay A v a) N nN

/-- **A witness makes the augmented sentence true.** -/
theorem EvenWitness.holds {L : List ℝ} (h : EvenWitness s lay L A N nN) :
    ((evenAug s lay).compileV []).Holds (SymPlGH.Decision.RealTest.envOf L) := by
  obtain ⟨-, v, a, -, hb, hl, hex, -, ha, hsym, hD, hc, -⟩ := h
  exact Shape.compileV_of_listed (evenAug s lay) [] L hb hl hex ha hsym (Shape.slotModel ha) hD hc
    (fun t ht => absurd ht List.not_mem_nil)

/-- **The matrices that make the augmented sentence true, with their lists** (Theorem 42.2, existence): under the
hypotheses of `holds_of_laws`, the augmented sentence has a witness at the filled matrices, with lists in the native
spaces `WN`. -/
theorem witness_of_laws (L : List ℝ) (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k)) (hl : s.Lits L A)
    (hI : IntervalLaws s lay A N nN) (hw : WordLaws s A N nN) (hgen : ∀ g ∈ s.catGens, g.2.2 < s.mats.length)
    (hs : ScalarRef s A)
    (hact : ∀ c ≤ s.dims.length, s.actLIdx c 0 < s.mats.length ∧ s.actRIdx c 0 < s.mats.length)
    (hbm : s.bmaps = []) (hsg : s.symGens = []) (hq : s.queries = queriesOf s.nrem s.catGens)
    (hex : ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), VecsIn N s lay nN v →
      ∀ e ∈ s.extra, PairHolds (evenAug s lay) (fillA s lay A v a) e) :
    EvenWitness s lay L A N nN := by
  obtain ⟨v, a, hv, hb', hl', hex', -⟩ := evenAug_witness_of_spans L hI.ok hI.blockIdx hb hl (WN N lay nN)
    (wn_le_boxSub hI.sizes) (closed_of_intervalLaws hI) (tests_of_intervalLaws hI) (B := fun _ _ => True)
    (fun v a hv => ⟨hex v a hv, trivial⟩)
  have hs' := scalarRef_aug (lay := lay) hs hact v a
  have ha := actionChecks_of_scalarRef hs'
  have hn : (evenAug s lay).nsym = 0 := hI.ok.nsym
  have hw' := hw.aug (lay := lay) hI.blockIdx hgen v a
  exact ⟨hI, v, a, hv, hb', hl', hex', hs', ha, symChecks_of_nsym hn,
    Model.slotDt_matches (slotsRead_of_wordLaws ha hs' hn hbm hsg hw'),
    listedChecksAt_of_wordLaws ha hs' hn hbm hsg hq hw', hw'⟩

end SymPlGH.Decision.Even.Exist
