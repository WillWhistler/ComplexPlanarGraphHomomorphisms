module

public import SymPlGH.Even.Direct.DecoFramesFree
public import SymPlGH.Even.Direct.TerminalFrames

/-!
# The members of the terminal datum carry only entering frames

In the decorated replay of the terminal datum every member of every segment, relative to a node, carries only frames
of entering runs of the node that are not reset runs (`memFramesEnter_terminal`): an entering segment of a port is the
frame of its run or the unit at a reset read, a leaving segment of an owner and a segment of its recipe carry the frame
of the anchor of their cut strand (`frames_leaving`, `frames_ownerVal`), the frame of an entering port end that is not
a reset read (`anchor_enterRun`), and every other member is the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Terminal

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The anchor of an entering port end that is no reset read is an entering run of the node that is not reset**,
at its index among the runs of the ports. -/
theorem anchor_enterRun (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) {a : (ℕ × ℕ) × Bool} (hmem : a ∈ Expr.tgtEnds p.1.1 r)
    (hout : Expr.endOut (ownerLab listOne tsrc p v) a = false)
    (hread : resetPlace listOne tsrc rail NT p v ((Expr.tgtEnds p.1.1 r).idxOf a) = false) :
    ∃ (k' : ℕ) (q' : ℕ × Bool) (i' : ℕ) (s' : ℕ × Bool × Bool × ℕ), v.2[k']? = some q' ∧
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q')[i']? = some s' ∧
      s'.2.2.1 = false ∧ ¬ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetRun NT p q' i' ∧
      (Expr.tgtEnds p.1.1 r).idxOf a = ((v.2.take k').map fun q =>
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q).length).sum + i' := by
  have hP := length_portSegs_terminal (rail := rail) hF X carries hC hv hr
  have hJlt : (Expr.tgtEnds p.1.1 r).idxOf a < (Expr.tgtEnds p.1.1 r).length := List.idxOf_lt_length_of_mem hmem
  have hJt : (Expr.tgtEnds p.1.1 r).idxOf a < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hJlt
  obtain ⟨k', i', q', hq', hi', hJeq⟩ := exists_runIndex _ v.2 _ (hP ▸ hJt)
  obtain ⟨s', hs'⟩ : ∃ s', ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q')[i']? =
      some s' := ⟨_, List.getElem?_eq_getElem hi'⟩
  have hPs' : (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p))[
      (Expr.tgtEnds p.1.1 r).idxOf a]? = some s' := by
    rw [hJeq]
    exact getElem?_flatMap_runIndex _ v.2 k' i' q' hq' hs'
  obtain ⟨⟨x', b'⟩, hxb'⟩ : ∃ xb, (r.tgtPos p.1.1)[(Expr.tgtEnds p.1.1 r).idxOf a]? = some xb :=
    ⟨_, List.getElem?_eq_getElem hJt⟩
  have haJ : a = (x', !b') := by
    have h2 := tgtEnds_getElem? hxb'
    rw [List.getElem?_eq_getElem hJlt, List.getElem_idxOf] at h2
    exact Option.some.inj h2
  obtain ⟨-, hs'2⟩ := portSeg_key hF X carries hC hv hr hxb' hPs'
  have hlab : (Expr.labOf (ownerLab listOne tsrc p v) x').2.2 = b' := by
    have h : ((Expr.labOf (ownerLab listOne tsrc p v) x').2.2 == !b') = false := by
      rw [haJ] at hout
      exact hout
    revert h
    cases (Expr.labOf (ownerLab listOne tsrc p v) x').2.2 <;> cases b' <;> simp
  refine ⟨k', q', i', s', hq', hs', ?_, ?_, hJeq⟩
  · rw [hs'2, letterKey_dir p v r x', hlab]
    cases b' <;> rfl
  · intro hrd
    have h :=
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags_getD NT p q' i').mpr ⟨hi', hrd⟩
    rw [← resetPlace_run NT hq' hi', ← hJeq] at h
    rw [h] at hread
    exact Bool.noConfusion hread

/-- **The members of the terminal datum carry only frames of entering runs of their node that are not reset runs.** -/
theorem memFramesEnter_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) :
    ∀ v ∈ p.1.2.2, MemFramesEnter NT (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p) p v := by
  intro v hv s j hj
  -- an anchor frame is an entering run that is not reset
  have hanc : ∀ r, v.1 = .inr r → ∀ a, j ∈ (anchorValue listOne tsrc rail NT p v r a).frames →
      ∃ (k : ℕ) (q : ℕ × Bool) (i : ℕ) (s' : ℕ × Bool × Bool × ℕ), v.2[k]? = some q ∧
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s' ∧
        s'.2.2.1 = false ∧ ¬ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetRun NT p q i ∧
        j = ((v.2.take k).map fun q =>
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q).length).sum + i := by
    intro r hr a ha
    obtain ⟨hmem, hout, hread, rfl⟩ := frames_anchorValue ha
    exact anchor_enterRun hF X carries hC hv hr hmem hout hread
  by_cases h1 : s ∈ v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)
  · obtain ⟨q, hqm, hsq⟩ := List.mem_flatMap.mp h1
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hqm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hsq
    by_cases h2 : s.2.2.1 = true
    · obtain ⟨l, hl⟩ | ⟨r, hr⟩ : (∃ l, v.1 = .inl l) ∨ ∃ r, v.1 = .inr r := by
        rcases v.1 with l | r
        · exact .inl ⟨l, rfl⟩
        · exact .inr ⟨r, rfl⟩
      · have hm : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s = .one := by
          show derivedMem NT _ p v s = _
          unfold derivedMem
          simp only [show s ∈ v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p)
            p) (wrapperAddr p)) from h1, h2, ↓reduceIte, hl]
        rw [hm] at hj
        simp [AccTerm.frames] at hj
      · exact hanc r hr _ (frames_leaving hF X carries hC hports hv hr hk hi h2 j hj)
    · have h2' : s.2.2.1 = false := by simpa using h2
      have hJ := List.idxOf_lt_length_of_mem h1
      obtain ⟨k', i', q', hq', hi', hJeq⟩ := exists_runIndex _ v.2 _ hJ
      have hs' : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q')[i']? = some s := by
        have e1 := getElem?_flatMap_runIndex _ v.2 k' i' q' hq' (List.getElem?_eq_getElem hi')
        rw [← hJeq, List.getElem?_eq_getElem hJ, List.getElem_idxOf] at e1
        rw [List.getElem?_eq_getElem hi', Option.some.inj e1]
      by_cases h3 : ResetAt NT (fun _ => terminalDatum listOne tsrc rail NT p) p v s
      · have hm : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s = .one := by
          show derivedMem NT _ p v s = _
          unfold derivedMem
          simp only [show s ∈ v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p)
            p) (wrapperAddr p)) from h1, h2, ↓reduceIte, Bool.false_eq_true, h3]
        rw [hm] at hj
        simp [AccTerm.frames] at hj
      · have hm : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s =
            .frame ((v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).idxOf
              s) := by
          show derivedMem NT _ p v s = _
          unfold derivedMem
          simp only [show s ∈ v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p)
            p) (wrapperAddr p)) from h1, h2, ↓reduceIte, Bool.false_eq_true, h3]
          rfl
        rw [hm] at hj
        simp only [AccTerm.frames, List.mem_singleton] at hj
        exact ⟨k', q', i', s, hq', hs', h2', fun hrs => h3 ⟨k', q', i', hq', hs',
          (resetRun_derivedBase NT _ _ q' i').mpr hrs⟩, hj.trans hJeq⟩
  · have hm : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s =
        terminalMem listOne tsrc rail NT p v s := by
      show derivedMem NT _ p v s = _
      unfold derivedMem
      simp only [show s ∉ v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p)
        p) (wrapperAddr p)) from h1, ↓reduceIte]
      rfl
    rw [hm] at hj
    obtain ⟨l, hl⟩ | ⟨r, hr⟩ : (∃ l, v.1 = .inl l) ∨ ∃ r, v.1 = .inr r := by
      rcases v.1 with l | r
      · exact .inl ⟨l, rfl⟩
      · exact .inr ⟨r, rfl⟩
    · unfold terminalMem at hj
      simp only [hl, AccTerm.frames, List.not_mem_nil] at hj
    · rw [terminalMem_owner p hr s] at hj
      exact hanc r hr _ (frames_ownerVal _ v r _ j hj)

end Terminal

end SymPlGH.Record.Direct
