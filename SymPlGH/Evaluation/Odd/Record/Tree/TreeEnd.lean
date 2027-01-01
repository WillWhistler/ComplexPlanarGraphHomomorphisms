module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSource
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalLast

/-!
# The support after the tree of a record expression

Lemmas 12.7, 12.8 and 15.23.

The cap order of the local steps of the tree of a record expression `m ; c` (`treeRule`) starts where the first keyed
operator is nonzero, which does not depend on the tuple: before the first step nothing is read and the partial tree
is the identity (`treeRule_tree_iff`). After the check at the root the support is the set of tuples of legs decoding,
on the positions of the root label, of `m` and of the top label of `c`, labels with the condition at the root at which
`m` does not kill some column of `L_h` (`TreeSupport`, `capSupport_treeRule_last_iff`): before the check the labels of
`m` are read (`rootPre_count_iff`), and the check reads the root label, the top label of `m` and the top label of `c`
(`rootKeyPos_count_iff`). This is the start of the local cap order (`capRuleL`): where the local operator before the
first cap is nonzero (`capMLoc_zero_ne_zero_iff`), and without caps the support of the block record
(`blockRecord_ne_zero_iff_treeSupport`); so the support after the tree is the start of the local cap order
(`capSupport_treeRule_last`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

/-- The identity in the middle factor leaves a state. -/
theorem midApply_one {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] (t : A × B × C → ℂ) :
    midApply (1 : Matrix B B ℂ) t = t := by
  funext p
  simp [midApply, Matrix.one_apply]

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}

variable (laws) in
/-- The identity of the empty word at the label `1` read in `ℂ` is the identity. -/
theorem capMaps_id_nil : R.capMaps laws (Expr.id (S := R.signature) []) (1 : R.Perms) = 1 := by
  simp only [capMaps]
  rw [R.atUnit_term_id laws, ite_eq_left rfl]
  exact Matrix.map_one _ (map_zero _) (map_one _)

section End

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- Labellings of a closed expression with the same codes at the positions of a list agree there. -/
theorem agreeAt_of_codeTuple {e : Expr R.signature [] []} {ℓ ℓ' : Expr.Labels R.Perms R.readerCount e}
    {S : List ℕ} (h : ∀ i : Fin (Expr.arity e), i.val ∈ S → Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e ℓ' i) :
    R.AgreeAt code hr e ℓ ℓ' S := by
  intro p hp
  by_cases hlt : p < Expr.arity e
  · have e1 : (Expr.encode code hr e ℓ).getD p (code 1) = Expr.codeTuple code hr e ℓ ⟨p, hlt⟩ :=
      R.getD_encode_eq_codeTuple code hr e ℓ ⟨p, hlt⟩
    have e2 : (Expr.encode code hr e ℓ').getD p (code 1) = Expr.codeTuple code hr e ℓ' ⟨p, hlt⟩ :=
      R.getD_encode_eq_codeTuple code hr e ℓ' ⟨p, hlt⟩
    rw [e1, e2]
    exact h ⟨p, hlt⟩ hp
  · rw [List.getD_eq_default _ _ (by rw [Expr.length_encode]; omega),
      List.getD_eq_default _ _ (by rw [Expr.length_encode]; omega)]

variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

open Bend

/-- **The cap order of the tree of a record expression** (Section 12): the cap order of its local steps, from
where the first keyed operator is nonzero. -/
def treeRule (hm : IsFlatTreeState m) : CapRuleData (R.legArity laws CL (Expr.comp m c)) q (R.treeBound CL) :=
  (R.treeSource code hr CL m c hm).rule (fun t => (R.rootData code hr CL m c).mLoc 0 t ≠ 0) fun _ _ => Iff.rfl

/-- **The start of the tree does not depend on the tuple**: before the first step nothing is read and the partial
tree is the identity, so the first keyed operator is nonzero exactly when there are labels and a nonzero column of
`L_h`. -/
theorem treeRule_tree_iff (hm : IsFlatTreeState m) (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    (R.treeRule code hr CL m c hm).tree t ↔
      Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)) ∧ ∃ s, R.rootStart s ≠ 0 := by
  have hstate : ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c),
      (R.rootData code hr CL m c).MK 0 ((R.rootData code hr CL m c).key 0 t) ℓ ≠ 0 ↔ ∃ s, R.rootStart s ≠ 0 := by
    intro ℓ
    change R.rootMKat m c laws (R.treeBound CL) 0 _ ((R.rootPart m c 0).lab ℓ) ≠ 0 ↔ _
    rw [R.rootMKat_ne_zero_iff m c laws _ _ (R.root_fit CL m c hm 0) (R.root_window m c laws hm (Nat.zero_le _))]
    exact exists_congr fun s => not_congr (R.treePart_zero_mulVec_eq_zero_iff laws hm ℓ.2.1 _)
  change (R.rootData code hr CL m c).mLoc 0 t ≠ 0 ↔ _
  rw [(R.rootData code hr CL m c).mLoc_ne_zero_iff 0 t]
  constructor
  · rintro ⟨ℓ, -, -, hM⟩
    exact ⟨⟨ℓ⟩, (hstate ℓ).mp hM⟩
  · rintro ⟨hn, hs⟩
    obtain ⟨ℓ, hℓ⟩ := (R.rootData code hr CL m c).labels_isSome (j := 0) (t := t) hn (Classical.choice hn)
      (fun i hi => absurd hi fun ⟨j', hj', _⟩ => Nat.not_lt_zero j' hj') (fun _ _ => rfl)
    exact ⟨ℓ, hℓ, trivial, (hstate ℓ).mpr hs⟩

/-- **The labels read before the check at the root** are those of `m`. -/
theorem rootPre_count_iff (hm : IsFlatTreeState m) (i : Fin (Expr.arity (Expr.comp m c))) :
    (∃ j' < R.treeStepCount m, R.RootKeyPos m c j' i) ↔ 1 ≤ i.val ∧ i.val ≤ Expr.arity m := by
  constructor
  · rintro ⟨j', hj', idx, hidx⟩
    rw [R.rootKeyList_of_lt m hj', List.getElem?_map] at hidx
    obtain ⟨p, hp, hpi⟩ := Option.map_eq_some_iff.mp hidx
    have hpi' : p + 1 = i.val := hpi
    have := R.treeKeyList_lt m j' p (List.mem_of_getElem? hp)
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨j', hj', hmem⟩ := R.treeKeyList_cover hm (i.val - 1) (by omega)
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem
    have hlt : idx < 8 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hidx).1 (R.length_treeKeyList_le hm j')
    refine ⟨j', hj', ⟨idx, hlt⟩, ?_⟩
    rw [R.rootKeyList_of_lt m hj', List.getElem?_map, hidx]
    exact congrArg some (show i.val - 1 + 1 = i.val by omega)

/-- **The key positions of the check at the root**: the root label, the top label of `m` and the top label of `c`. -/
theorem rootKeyPos_count_iff (i : Fin (Expr.arity (Expr.comp m c))) :
    R.RootKeyPos m c (R.treeStepCount m) i ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 1 + Expr.arity m := by
  unfold RootKeyPos
  rw [R.rootKeyList_of_ge m le_rfl]
  constructor
  · rintro ⟨idx, hidx⟩
    have := List.mem_of_getElem? hidx
    simpa using this
  · intro h
    have hmem : i.val ∈ [0, 1, 1 + Expr.arity m] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact h
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem
    have hlt : idx < 3 := by
      have := (List.getElem?_eq_some_iff.mp hidx).1
      simpa using this
    exact ⟨⟨idx, by omega⟩, hidx⟩

open Classical in
/-- **The map of the check at a key** kills a state exactly when the key is not that of labels with the condition at
the root, or the state is zero. -/
theorem rootCheck_midApply_eq_zero_iff (κ : TreeKeyT CL)
    (v : WordIdx R.letterDim (R.rootMove m c (R.treeStepCount m)).l ×
      (R.Reg × WordIdx R.letterDim (R.rootMove m c (R.treeStepCount m)).x) ×
        WordIdx R.letterDim (R.rootMove m c (R.treeStepCount m)).r → ℂ) :
    midApply (R.rootXmap code hr CL m c (R.treeStepCount m) κ) v = 0 ↔
      ((∃ h : ∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') = κ,
        R.rootCond m c (Classical.choose h)) → v = 0) := by
  unfold rootXmap
  revert v
  rw [R.rootMove_of_ge m c le_rfl]
  intro v
  by_cases hex : ∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') = κ
  · rw [dite_eq_left hex]
    dsimp only
    by_cases hc : R.rootCond m c (Classical.choose hex)
    · rw [ite_eq_left hc, R.capMaps_id_nil laws, midApply_one]
      exact ⟨fun h _ => h, fun h => h ⟨hex, hc⟩⟩
    · rw [ite_eq_right hc]
      exact ⟨fun _ ⟨_, hh⟩ => absurd hh hc, fun _ => by funext p; simp [midApply]⟩
  · rw [dite_eq_right hex]
    exact ⟨fun _ ⟨h, _⟩ => absurd h hex, fun _ => by funext p; simp [midApply]⟩

/-- **The test of the check at the root**: at a key and at labels it passes exactly when the key is that of labels
with the condition at the root and `m` does not kill some column of `L_h`. -/
theorem trace_rootCheck_ne_zero_iff (hm : IsFlatTreeState m) (κ : TreeKeyT CL)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    (R.rootMKat m c laws (R.treeBound CL) (R.treeStepCount m) κ ((R.rootPart m c (R.treeStepCount m)).lab ℓ) *
        R.rootG code hr CL m c (R.treeStepCount m)).trace ≠ 0 ↔
      (∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') = κ ∧ R.rootCond m c ℓ') ∧
        ∃ s, R.termX laws m ℓ.2.1 *ᵥ R.rootStart s ≠ 0 := by
  have hw := R.root_window m c laws hm (j := R.treeStepCount m) le_rfl
  have hP : ∀ s, R.rootPassed m c laws (R.treeStepCount m) ((R.rootPart m c (R.treeStepCount m)).lab ℓ) s = 0 ↔
      R.termX laws m ℓ.2.1 *ᵥ R.rootStart s = 0 := fun s => by
    rw [R.rootPassed_eq_zero_iff m c laws hw]
    show R.termX laws (R.treePart m (R.treeStepCount m)).P ((R.treePart m (R.treeStepCount m)).lab ℓ.2.1) *ᵥ
      R.rootStart s = 0 ↔ _
    rw [R.treePart_count]
    rfl
  have hK : (∃ h : ∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') = κ,
      R.rootCond m c (Classical.choose h)) ↔
      ∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') = κ ∧ R.rootCond m c ℓ' := by
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨_, Classical.choose_spec h, hc⟩
    · rintro ⟨ℓ', hk, hc⟩
      have h : ∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') = κ := ⟨ℓ', hk⟩
      refine ⟨h, ?_⟩
      have hA := R.agreeAt_of_rootKey_eq code hr CL m c hm _ ((Classical.choose_spec h).trans hk.symm)
      rw [R.rootKeyList_of_ge m le_rfl] at hA
      exact (R.rootCond_local m c code hr hA).mpr hc
  rw [Ne, R.trace_rootMKat_rootG_eq_zero_iff code hr CL m c κ (R.root_fit CL m c hm _)]
  simp only [R.rootCheck_midApply_eq_zero_iff code hr CL m c κ, hK, hP]
  constructor
  · intro h
    by_cases hk : ∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') = κ ∧ R.rootCond m c ℓ'
    · refine ⟨hk, ?_⟩
      by_contra hn
      exact h fun s _ => by
        by_contra hs
        exact hn ⟨s, hs⟩
    · exact absurd (fun s hk' => absurd hk' hk) h
  · rintro ⟨hk, s, hs⟩ h
    exact hs (h s hk)

/-- **The support of the tree of a record expression**: tuples of legs decoding, on the positions of the root label,
of `m` and of the top label of `c`, labels with the condition at the root at which `m` does not kill some column of
`L_h`. -/
def TreeSupport (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) : Prop :=
  ∃ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c),
    (∀ i : Fin (Expr.arity (Expr.comp m c)), i.val < Expr.arity m + 2 →
      CL.termBlocks code (Expr.comp m c) i (Expr.codeTuple code hr (Expr.comp m c) ℓ i) =
        some (blocksOf (CL.termWidth (Expr.comp m c)) t i)) ∧
    R.rootCond m c ℓ ∧ ∃ s, R.termX laws m ℓ.2.1 *ᵥ R.rootStart s ≠ 0

/-- **The support after the tree** (Section 12): after the check at the root the support of the cap order of the
tree is the support of the tree. -/
theorem capSupport_treeRule_last_iff (hm : IsFlatTreeState m)
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    capSupport (R.treeRule code hr CL m c hm).tree (R.treeRule code hr CL m c hm).pass (R.treeStepCount m + 1) t ↔
      R.TreeSupport code hr CL m c t := by
  rw [(R.treeRule code hr CL m c hm).survive (R.treeStepCount m) (Nat.lt_succ_self _) t]
  change ((R.rootData code hr CL m c).mLoc (R.treeStepCount m) t *
    (R.rootData code hr CL m c).G (R.treeStepCount m)).trace ≠ 0 ↔ _
  rw [(R.rootData code hr CL m c).trace_mLoc_G_ne_zero_iff]
  have e : ∀ ℓ, ((R.rootData code hr CL m c).MK (R.treeStepCount m)
      ((R.rootData code hr CL m c).key (R.treeStepCount m) t) ℓ *
        (R.rootData code hr CL m c).G (R.treeStepCount m)).trace ≠ 0 ↔
      (∃ ℓ', R.rootKey CL m c (R.treeStepCount m) (CL.legTuple code hr _ ℓ') =
          R.rootKey CL m c (R.treeStepCount m) t ∧ R.rootCond m c ℓ') ∧
        ∃ s, R.termX laws m ℓ.2.1 *ᵥ R.rootStart s ≠ 0 :=
    fun ℓ => R.trace_rootCheck_ne_zero_iff code hr CL m c hm _ ℓ
  simp only [e]
  have har := R.arity_pos m
  constructor
  · rintro ⟨ℓ, hℓ, -, ⟨ℓ', hk, hc'⟩, s, hs⟩
    obtain ⟨hn, hdec, -⟩ := (R.rootData code hr CL m c).labels_spec hℓ
    -- the blocks at the key positions of the check are those of `ℓ'`
    have hkdec : ∀ i : Fin (Expr.arity (Expr.comp m c)), (i.val = 0 ∨ i.val = 1 ∨ i.val = 1 + Expr.arity m) →
        CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ' i) = some (blocksOf (CL.termWidth _) t i) := by
      intro i hi
      rw [← (R.rootKey_eq_iff CL m c _ _ _).mp hk i ((R.rootKeyPos_count_iff m c i).mpr hi)]
      exact CL.decodes_legTuple code hr _ ℓ' i
    -- the blocks at the positions of `m` are those of `ℓ`
    have hpdec : ∀ i : Fin (Expr.arity (Expr.comp m c)), 1 ≤ i.val → i.val ≤ Expr.arity m →
        CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ i) = some (blocksOf (CL.termWidth _) t i) :=
      fun i h1 h2 => hdec i ((R.rootPre_count_iff m c hm i).mpr ⟨h1, h2⟩)
    obtain ⟨ℓm, hmix⟩ := exists_codeTuple_mix code hr (Expr.comp m c)
      (fun i => if i.val = 0 ∨ i.val = 1 + Expr.arity m then ℓ' else ℓ)
    have hmm : ∀ i : Fin (Expr.arity (Expr.comp m c)), 1 ≤ i.val → i.val ≤ Expr.arity m →
        Expr.codeTuple code hr _ ℓm i = Expr.codeTuple code hr _ ℓ i := fun i h1 h2 => by
      rw [hmix]
      simp only [show ¬ (i.val = 0 ∨ i.val = 1 + Expr.arity m) by omega, ↓reduceIte]
    have hm21 : ℓm.2.1 = ℓ.2.1 := by
      refine R.eq_of_agreeAt_range code hr m (R.agreeAt_comp_left code hr (fun p hp => List.mem_range.mp hp)
        (R.agreeAt_of_codeTuple code hr fun i hi => ?_))
      obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hi
      have hpi' : p + 1 = i.val := hpi
      have := List.mem_range.mp hp
      exact hmm i (by omega) (by omega)
    refine ⟨ℓm, fun i hi => ?_, ?_, s, by rw [hm21]; exact hs⟩
    · by_cases h0 : i.val = 0 ∨ i.val = 1 + Expr.arity m
      · rw [hmix]
        simp only [h0, ↓reduceIte]
        exact hkdec i (by omega)
      · rw [hmm i (by omega) (by omega)]
        exact hpdec i (by omega) (by omega)
    · refine (R.rootCond_local m c code hr (R.agreeAt_of_codeTuple code hr fun i hi => ?_)).mpr hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h0 | h1 | h1
      · rw [hmix]
        simp only [show i.val = 0 ∨ i.val = 1 + Expr.arity m from Or.inl h0, ↓reduceIte]
      · rw [hmm i (by omega) (by omega)]
        exact R.codeTuple_eq_of_blocks code hr CL i (hpdec i (by omega) (by omega)) (hkdec i (by omega))
      · rw [hmix]
        simp only [show i.val = 0 ∨ i.val = 1 + Expr.arity m from Or.inr h1, ↓reduceIte]
  · rintro ⟨ℓ₀, hdec, hc, s, hs⟩
    have hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)) := ⟨ℓ₀⟩
    obtain ⟨ℓ₁, hmix⟩ := exists_codeTuple_mix code hr (Expr.comp m c)
      (fun i => if 1 ≤ i.val ∧ i.val ≤ Expr.arity m then ℓ₀ else Classical.choice hn)
    obtain ⟨ℓ, hℓ⟩ := (R.rootData code hr CL m c).labels_isSome (j := R.treeStepCount m) (t := t) hn ℓ₁
      (fun i hi => by
        have h12 := (R.rootPre_count_iff m c hm i).mp hi
        rw [hmix]
        simp only [h12, and_self, ↓reduceIte]
        exact hdec i (by omega))
      (fun i hi => by
        have h12 : ¬ (1 ≤ i.val ∧ i.val ≤ Expr.arity m) := fun h => hi ((R.rootPre_count_iff m c hm i).mpr h)
        rw [hmix]
        simp only [h12, ↓reduceIte])
    obtain ⟨_, hdecℓ, -⟩ := (R.rootData code hr CL m c).labels_spec hℓ
    have hm21 : ℓ.2.1 = ℓ₀.2.1 := by
      refine R.eq_of_agreeAt_range code hr m (R.agreeAt_comp_left code hr (fun p hp => List.mem_range.mp hp)
        (R.agreeAt_of_codeTuple code hr fun i hi => ?_))
      obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hi
      have hpi' : p + 1 = i.val := hpi
      have := List.mem_range.mp hp
      exact R.codeTuple_eq_of_blocks code hr CL i (hdecℓ i ((R.rootPre_count_iff m c hm i).mpr ⟨by omega, by omega⟩))
        (hdec i (by omega))
    refine ⟨ℓ, hℓ, trivial, ⟨ℓ₀, ?_, hc⟩, s, by rw [hm21]; exact hs⟩
    refine (R.rootKey_eq_iff CL m c _ _ _).mpr fun i hi => ?_
    have h3 := (R.rootKeyPos_count_iff m c i).mp hi
    have e1 := CL.decodes_legTuple code hr _ ℓ₀ i
    rw [hdec i (by omega)] at e1
    exact (Option.some.inj e1).symm

/-- **With caps, the support of the tree is where the local operator before the first cap is nonzero**: the prefix
before the first cap is the root label, the labels of `m` and the top label of `c`. -/
theorem capMLoc_zero_ne_zero_iff (hc : IsCapSystem c) (h0 : 0 < R.capCount c)
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    R.capMLoc code hr CL (Expr.comp m c) 0 t ≠ 0 ↔ R.TreeSupport code hr CL m c t := by
  have hoff : R.spineOffset c 0 = 0 := R.spineOffset_zero c
  have hpre : R.capPre (Expr.comp m c) 0 = Expr.arity m + 2 := by
    show 1 + Expr.arity m + R.spineOffset c 0 + 1 = _
    rw [hoff]
    omega
  have htopc : ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c),
      (Expr.encode code hr _ ℓ).getD (1 + Expr.arity m + R.spineOffset c 0) (code 1) = code 1 ↔
        R.topLabel c ℓ.2.2 = 1 := by
    intro ℓ
    rw [hoff, R.encode_comp_getD_shift code hr m c ℓ 0, R.getD_encode_zero code hr]
    exact ⟨fun h => code.injective h, fun h => by rw [h]⟩
  have hnz : ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (x : R.Reg × WordIdx R.letterDim [] → L.K),
      R.spineNZ laws (Expr.comp m c) ℓ x 1 ↔
        (R.topLabel c ℓ.2.2 * R.topLabel m ℓ.2.1 = ℓ.1 ∧ R.termX laws m ℓ.2.1 *ᵥ x ≠ 0) := by
    cases hc with
    | done => simp [capCount] at h0
    | cap _ _ _ _ =>
      intro ℓ x
      show R.spineNext laws m _ ℓ x ≠ 0 ↔ _
      unfold spineNext LayerCond
      split_ifs with h
      · exact ⟨fun h' => ⟨h.1, h'⟩, fun h' => h'.2⟩
      · exact ⟨fun h' => absurd rfl h', fun h' => absurd ⟨h'.1, trivial⟩ h⟩
  rw [R.capMLoc_ne_zero_iff code hr CL m hc 0 h0 t]
  constructor
  · rintro ⟨ℓ, hℓ, h1, htop, s, hs⟩
    obtain ⟨-, hdec, -⟩ := R.capLabels_spec code hr CL hℓ
    have h1' := (htopc ℓ).mp h1
    obtain ⟨hcond, hst⟩ := (hnz ℓ _).mp hs
    refine ⟨ℓ, fun i hi => hdec i (by rw [hpre]; exact hi), ⟨htop, h1', ?_⟩, s, hst⟩
    rw [h1', one_mul] at hcond
    exact hcond.trans htop
  · rintro ⟨ℓ₀, hdec, hc0, s, hs⟩
    have hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)) := ⟨ℓ₀⟩
    obtain ⟨ℓ₁, hmix⟩ := exists_codeTuple_mix code hr (Expr.comp m c)
      (fun i => if i.val < Expr.arity m + 2 then ℓ₀ else Classical.choice hn)
    obtain ⟨ℓ, hℓ⟩ := R.capLabels_isSome code hr CL (j := 0) (t := t) hn ℓ₁
      (fun i hi => by
        rw [hpre] at hi
        rw [hmix]
        simp only [hi, ↓reduceIte]
        exact hdec i hi)
      (fun i hi => by
        rw [hpre] at hi
        rw [hmix]
        simp only [show ¬ (i.val < Expr.arity m + 2) by omega, ↓reduceIte])
    obtain ⟨_, hdecℓ, -⟩ := R.capLabels_spec code hr CL hℓ
    have hA : R.AgreeAt code hr (Expr.comp m c) ℓ ℓ₀ (List.range (Expr.arity m + 2)) :=
      R.agreeAt_of_codeTuple code hr fun i hi => R.codeTuple_eq_of_blocks code hr CL i
        (hdecℓ i (by rw [hpre]; exact List.mem_range.mp hi)) (hdec i (List.mem_range.mp hi))
    have har := R.arity_pos m
    obtain ⟨g0, g1, g2⟩ := (R.rootCond_local m c code hr (ℓ := ℓ) (ℓ' := ℓ₀) fun p hp => hA p (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [List.mem_range]
      omega)).mpr hc0
    have hm21 : ℓ.2.1 = ℓ₀.2.1 := R.eq_of_agreeAt_range code hr m
      (R.agreeAt_comp_left code hr (fun p hp => List.mem_range.mp hp) fun p hp => hA p (by
        obtain ⟨a, ha, hpa⟩ := List.mem_map.mp hp
        have hpa' : a + 1 = p := hpa
        have := List.mem_range.mp ha
        rw [List.mem_range]
        omega))
    refine ⟨ℓ, hℓ, (htopc ℓ).mpr g1, g0, s, (hnz ℓ _).mpr ⟨?_, by rw [hm21]; exact hs⟩⟩
    rw [g1, g2, one_mul]
    exact g0.symm

/-- **Without caps, the support of the tree is the support of the block record** (Section 15): the record at the
root label `1` is nonzero exactly when its value does not kill some column of `L_h`. -/
theorem blockRecord_ne_zero_iff_treeSupport (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    (hc : IsCapSystem c) (h0 : R.capCount c = 0) (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    blockRecord (CL.termWidth (Expr.comp m c)) (CL.termBlocks code (Expr.comp m c))
        (Expr.tupleRecord code (R.recordOf laws (Expr.comp m c))) t ≠ 0 ↔
      R.TreeSupport code hr CL m c t := by
  cases hc with
  | cap _ _ _ _ => simp [capCount] at h0
  | done =>
    rw [R.blockRecord_record_ne_zero_iff code hr CL]
    have hterm : ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m (Expr.id (S := R.signature) [])))
        (x : R.Reg × WordIdx R.letterDim [] → L.K),
        R.termX laws (Expr.comp m (Expr.id [])) ℓ *ᵥ x ≠ 0 ↔
          (ℓ.2.2 * R.topLabel m ℓ.2.1 = ℓ.1 ∧ (1 : R.Perms) = ℓ.2.2 ∧ R.termX laws m ℓ.2.1 *ᵥ x ≠ 0) := by
      intro ℓ x
      rw [R.atUnit_term_comp laws, R.atUnit_term_id laws]
      by_cases h1 : R.topLabel (Expr.id (S := R.signature) []) ℓ.2.2 * R.topLabel m ℓ.2.1 = ℓ.1
      · by_cases h2 : (1 : R.Perms) = ℓ.2.2
        · rw [ite_eq_left h1, ite_eq_left h2, Matrix.one_mul]
          exact ⟨fun h => ⟨h1, h2, h⟩, fun h => h.2.2⟩
        · rw [ite_eq_left h1, ite_eq_right h2, Matrix.zero_mul, Matrix.zero_mulVec]
          exact ⟨fun h => absurd rfl h, fun h => absurd h.2.1 h2⟩
      · rw [ite_eq_right h1, Matrix.zero_mulVec]
        exact ⟨fun h => absurd rfl h, fun h => absurd h.1 h1⟩
    constructor
    · rintro ⟨ℓ, hdec, hrec⟩
      have hcons : R.Consistent laws _ ℓ := by
        by_contra hn
        exact hrec (R.recordOf_eq_zero_of_not_consistent laws _ ℓ hn)
      have htop : ℓ.1 = 1 := hcons.2
      obtain ⟨r, hr'⟩ := (R.recordOf_ne_zero_iff_state hRS hself _ ℓ hcons.2).mp hrec
      obtain ⟨h1, h2, h3⟩ := (hterm ℓ _).mp hr'
      refine ⟨ℓ, fun i _ => hdec i, ⟨htop, h2.symm, ?_⟩, r, h3⟩
      rw [← h2, one_mul] at h1
      exact h1.trans htop
    · rintro ⟨ℓ₀, hdec, ⟨g0, g1, g2⟩, s, hs⟩
      have g1' : ℓ₀.2.2 = 1 := g1
      refine ⟨ℓ₀, fun i => hdec i (by have := i.isLt; simp only [Expr.arity] at this; omega), ?_⟩
      refine (R.recordOf_ne_zero_iff_state hRS hself _ ℓ₀ g0).mpr ⟨s, (hterm ℓ₀ _).mpr ⟨?_, g1'.symm, hs⟩⟩
      rw [g1', g2, one_mul, g0]

/-- **The support after the tree is the start of the local cap order** (Lemmas 12.7, 12.8 and 15.23):
where the local operator before the first cap is nonzero, and without caps the support of the block record. -/
theorem capSupport_treeRule_last (hm : IsFlatTreeState m) (hc : IsCapSystem c) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) :
    capSupport (R.treeRule code hr CL m c hm).tree (R.treeRule code hr CL m c hm).pass (R.treeStepCount m + 1) =
      fun t => if R.capSteps (Expr.comp m c) = 0 then
        blockRecord (CL.termWidth (Expr.comp m c)) (CL.termBlocks code (Expr.comp m c))
          (Expr.tupleRecord code (R.recordOf laws (Expr.comp m c))) t ≠ 0
      else R.capMLoc code hr CL (Expr.comp m c) 0 t ≠ 0 := by
  funext t
  apply propext
  rw [R.capSupport_treeRule_last_iff code hr CL m c hm t]
  have hcount : R.capSteps (Expr.comp m c) = R.capCount c := by simp [capSteps, capCount]
  by_cases h0 : R.capCount c = 0
  · rw [ite_eq_left (hcount.trans h0)]
    exact (R.blockRecord_ne_zero_iff_treeSupport code hr CL m c hRS hself hc h0 t).symm
  · rw [ite_eq_right (by rw [hcount]; exact h0)]
    exact (R.capMLoc_zero_ne_zero_iff code hr CL m c hc (Nat.pos_of_ne_zero h0) t).symm

end End

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
