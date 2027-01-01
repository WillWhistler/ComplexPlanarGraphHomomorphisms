module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunEnds
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFormGather
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateShape
public import SymPlGH.Paper.Section14RecordPlusRunsSimAssoc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp

/-!
# The runs of a map applied to a part without letters of the program (Lemma 14.23, `A rotation, and the stored forms`)

The form of an emitted vector is that node itself, read as a map `D` applied to its base vectors: the node is
`B ; D`, with `B` the base vectors. When the displacement letters `N` of `D` are closed along its runs, contain its
source and none of its target, have two end points and one start on each run (`RunsShape`), and contain no letter of
an occurrence of a node of the program, and `B` has no occurrence of a node of the program, the runs of `D` follow
those of `B ; D` (`formRunsX_applied`): every letter of `D` stands at its place moved past `B`, and so do its joins,
markers and occurrences; the displacement letters of the node are the letters of `B` and those of `D` moved past it.

When `D` starts with a gathering map `G` (a local tensor with a marker on each leg) followed by any `M`, up to the
bracketing, its displacement letters are those of the input runs of `G`: each runs from its source place to its
marker, with its source place as start (`formRunsX_gatherApplied`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The displacement letters of a node `B ; D`**: the letters of `B` (its `L` leaves), and those of `D` moved past
it. -/
def applyNewC (L : ℕ) (N : ℕ × ℕ → Prop) (x : ℕ × ℕ) : Prop := x.1 < L ∨ (L ≤ x.1 ∧ N (unshiftL L x))

/-- **The runs of a map follow those of the map applied to a part without letters of the program** (see the head of
the file). -/
theorem formRunsX_applied {r : Record} {B D : CExpr P.R.signature} {N : ℕ × ℕ → Prop}
    (hNj : ∀ x y, JoinsAt (Cat.plusProgram r.program) D 0 x y → (N x ↔ N y))
    (hNs : ∀ vb ∈ runSrc (Cat.plusProgram r.program) D 0, N vb.1)
    (hNt : ∀ vb ∈ runTgt (Cat.plusProgram r.program) D 0, ¬ N vb.1)
    (hS : RunsShape (Cat.plusProgram r.program) D N
      (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2))
    (hocc : ∀ q p x, q < r.program.length →
      OccLetter (Cat.plusProgram r.program) D (Cat.flatAddr r.program q) p x → ¬ N x)
    (hBocc : ∀ q, q < r.program.length → 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ∀ β, ¬ OccAt (Cat.plusProgram r.program) B (Cat.flatAddr r.program q) β)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hsh : ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (.comp B D) (Cat.flatAddr r.program q) p x) :
    FormRunsX Cat K r D (.comp B D) (shiftL (leafCount B)) (unshiftL (leafCount B))
      (fun _ β => shiftB (leafCount B) β) (fun _ β => unshiftB (leafCount B) β) N (applyNewC (leafCount B) N) := by
  set W := Cat.plusProgram r.program with hW
  set L := leafCount B with hL
  have newD : ∀ {x y : ℕ × ℕ}, LinkedAt W D 0 x y → (N x ↔ N y) := fun h => eqvGen_closed_iff hNj h
  have tgtE : runTgt W (.comp B D) 0 = (runTgt W D 0).map (shiftLB L) := by
    show runTgt W D (0 + L) = _; rw [runTgt_zero_add]
  have gLt : ∀ {kk : ℕ} {x : ℕ × ℕ} {a : Bool}, (runTgt W B 0)[kk]? = some (x, a) → x.1 < L := by
    intro kk x a h
    have := letterAt_range (runTgt_letter (ws := W) B 0 _ (List.mem_of_getElem? h))
    simpa using this.2
  -- the joins of the node keep its displacement letters
  have joinC : ∀ x y, JoinsAt W (.comp B D) 0 x y → (applyNewC L N x ↔ applyNewC L N y) := by
    intro x y h
    rcases joinsAt_comp0 B D h with ⟨hx, hy, -⟩ | ⟨hx, hy, h⟩ | ⟨kk, a, b, y₀, hx, hy, rfl⟩
    · exact iff_of_true (.inl hx) (.inl hy)
    · have := newD (Relation.EqvGen.rel _ _ h)
      unfold applyNewC
      constructor
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact .inr ⟨hy, this.mp h⟩
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact .inr ⟨hx, this.mpr h⟩
    · refine iff_of_true (.inl (gLt hx)) (.inr ⟨by simp only [shiftL]; omega, ?_⟩)
      rw [unshiftL_shiftL]; exact hNs _ (List.mem_of_getElem? hy)
  have linkC : ∀ {x y}, LinkedAt W (.comp B D) 0 x y → (applyNewC L N x ↔ applyNewC L N y) :=
    fun h => eqvGen_closed_iff joinC h
  have gB : ∀ q, q < r.program.length → 0 < (W.word (Cat.flatAddr r.program q)).length → ∀ {β : OccBlock},
      OccAt W (.comp B D) (Cat.flatAddr r.program q) β →
        L ≤ β.leaf ∧ OccAt W D (Cat.flatAddr r.program q) (unshiftB L β) := by
    intro q hq hp β h
    rcases occAt_comp0' h with ⟨-, h⟩ | h
    · exact absurd h (hBocc q hq hp β)
    · exact h
  refine ⟨fun x y h hx => (newD h).mp hx, fun x y h hx => (linkC h).mp hx, ?_, ?_, ?_, hS.ends, hS.start, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- newSrc
    rintro x ⟨b, hb⟩
    exact hNs _ hb
  · -- newTgtM
    exact hNt
  · -- newTgtC
    intro vb h
    rw [tgtE] at h
    obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
    rintro (h | ⟨-, h⟩)
    · simp only [shiftLB, shiftL] at h; omega
    · rw [show (shiftLB L vb₀).1 = shiftL L vb₀.1 from rfl, unshiftL_shiftL] at h
      exact hNt _ h0 h
  · -- letter
    intro x hx hn
    refine ⟨letterAt_comp.mpr (.inr ?_), ?_⟩
    · rw [Nat.zero_add]; exact (letterAt_offset W D L x).mpr hx
    · rintro (h | ⟨-, h⟩)
      · simp only [shiftL] at h; omega
      · rw [unshiftL_shiftL] at h; exact hn h
  · -- join
    intro a b φ h hn
    rcases joinsAt_comp0 B D ⟨φ, h⟩ with ⟨ha, -, -⟩ | ⟨-, -, h⟩ | ⟨kk, _, _, _, hx, -, -⟩
    · exact absurd (.inl ha) hn
    · exact Relation.EqvGen.rel _ _ h
    · exact absurd (.inl (gLt hx)) hn
  · -- join'
    exact fun a b φ h _ => linkedAt_comp_right0 (Relation.EqvGen.rel _ _ ⟨φ, h⟩)
  · -- bf
    intro x _ _
    rw [unshiftL_shiftL]; exact Relation.EqvGen.refl _
  · -- tgt
    rw [tgtE, List.map_map]; rfl
  · -- tgtFwd
    exact fun vb _ => unshiftL_shiftL _ _
  · -- marker
    intro e he _
    refine ⟨(e.1 + L, e.2), ?_, rfl, ?_, rfl, rfl, rfl⟩
    · exact mem_markers_comp.mpr (.inr ⟨e, he, rfl⟩)
    · simp only [unshiftL, Prod.mk.injEq, and_true]; omega
  · -- marker'
    intro e₀ he hn
    rcases mem_markers_comp.mp he with he | ⟨e, he', rfl⟩
    · exact absurd (.inl (markers_lt he)) hn
    · refine ⟨e, he', fun h => hn (.inr ⟨by simp only; omega, ?_⟩), rfl, ?_⟩
      · have e1 : unshiftL L (e.1 + leafCount B, 0) = (e.1, 0) := by
          simp only [unshiftL, Prod.mk.injEq, and_true]; omega
        rw [e1]; exact h
      · simp only [unshiftL, Prod.mk.injEq, and_true]; omega
  · -- occ
    intro q p x hq _ h
    exact ⟨hocc q p x hq.1 h, _, occLetter_comp_right0 h, Relation.EqvGen.refl _⟩
  · -- sharedNoOcc
    exact fun q p x hq h => hsh q hq p _ (occLetter_comp_right0 h)
  · -- block
    exact fun q _ _ β h => occAt_comp_right0 h
  · -- step
    intro q hq hs β β' hβ hβ' hst
    have hp := hpos q hq hs
    rcases chainStep_comp0_cases B D hp hst with ⟨h1, -, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact absurd (gB q hq hp hβ).1 (by omega)
    · exact Relation.EqvGen.rel _ _ ⟨(gB q hq hp hβ).2, (gB q hq hp hβ').2, h⟩
    · obtain ⟨kk, a, b, hx, -⟩ := h 0 hp
      have := gLt hx
      rw [blockLetter_fst] at this
      exact absurd (gB q hq hp hβ).1 (by omega)
  · -- backFwd
    intro q _ _ β _
    rw [unshiftB_shiftB]; exact Relation.EqvGen.refl _
  · -- tgtBlock
    intro q hq hs β ks hβ hks
    have hp := hpos q hq hs
    obtain ⟨hl, hβ'⟩ := gB q hq hp hβ
    refine ⟨unshiftB L β, hβ', fun p hp' => ?_, Relation.EqvGen.refl _⟩
    obtain ⟨a, ha⟩ := hks p hp'
    rw [tgtE, List.getElem?_map] at ha
    cases hk : (runTgt W D 0)[ks p]? with
    | none => rw [hk] at ha; cases ha
    | some vb =>
      rw [hk] at ha
      simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at ha
      refine ⟨a, ?_⟩
      rw [blockLetter_unshift, ← ha.1, unshiftL_shiftL, ← ha.2]

/-- **The runs of a map starting with a gathering map follow those of the map applied to a part without letters of
the program** (see the head of the file): the displacement letters are those of the input runs of the gathering
map. -/
theorem formRunsX_gatherApplied {r : Record} {G M D B : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape (Cat.plusProgram r.program) G nI nO oO cO) (hD : SameRuns (Cat.plusProgram r.program) (.comp G M) D)
    (hGocc : ∀ q p x, q < r.program.length → ¬ OccLetter (Cat.plusProgram r.program) G (Cat.flatAddr r.program q) p x)
    (hBocc : ∀ q, q < r.program.length → 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ∀ β, ¬ OccAt (Cat.plusProgram r.program) B (Cat.flatAddr r.program q) β)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hsh : ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (.comp B D) (Cat.flatAddr r.program q) p x) :
    FormRunsX Cat K r D (.comp B D) (shiftL (leafCount B)) (unshiftL (leafCount B))
      (fun _ β => shiftB (leafCount B) β) (fun _ β => unshiftB (leafCount B) β)
      (fun x => ∃ j < nI, LinkedAt (Cat.plusProgram r.program) (.comp G M) 0 x (j, 0))
      (applyNewC (leafCount B) (fun x => ∃ j < nI, LinkedAt (Cat.plusProgram r.program) (.comp G M) 0 x (j, 0))) := by
  set W := Cat.plusProgram r.program with hW
  set N : ℕ × ℕ → Prop := fun x => ∃ j < nI, LinkedAt W (.comp G M) 0 x (j, 0) with hN
  have hJ : JoinsAt W D 0 = JoinsAt W (.comp G M) 0 := hD.joinsAt
  have hNlt : ∀ {x : ℕ × ℕ}, N x → x.1 < leafCount G := by
    rintro x ⟨j, hj, h⟩
    exact ((hG.linkedI hj).mp h.symm').1
  refine formRunsX_applied ?_ ?_ ?_ ?_ ?_ hBocc hpos hsh
  · intro x y h
    rw [hJ] at h
    have hl : LinkedAt W (.comp G M) 0 x y := Relation.EqvGen.rel _ _ h
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hl.symm'.trans' hx⟩, fun ⟨j, hj, hy⟩ => ⟨j, hj, hl.trans' hy⟩⟩
  · intro vb hvb
    rw [hD.src] at hvb
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
    have hkl : k < nI := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      rw [show runSrc W (.comp G M) 0 = runSrc W G 0 from rfl, hG.srcLen] at this; exact this
    have e := hG.src k hkl
    rw [show runSrc W (.comp G M) 0 = runSrc W G 0 from rfl, e] at hk
    cases hk
    exact ⟨k, hkl, Relation.EqvGen.refl _⟩
  · intro vb hvb hn
    rw [hD.tgt] at hvb
    have hx := hNlt hn
    rw [show runTgt W (.comp G M) 0 = runTgt W M (0 + leafCount G) from rfl, runTgt_zero_add] at hvb
    obtain ⟨vb₀, -, rfl⟩ := List.mem_map.mp hvb
    simp only [shiftLB, shiftL] at hx; omega
  · refine RunsShape.congr_a hD ⟨fun x _ hn => ?_, fun x _ hn => ?_⟩
    · obtain ⟨j, hj, h⟩ := hn
      exact (hG.endsI (M := M) hj).of_linked h
    · obtain ⟨j, hj, h⟩ := hn
      exact (hG.startI (M := M) (st := fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1
        (legOfCode c).2.2) hj).of_linked h
  · intro q p x hq hx hn
    have hx' : OccLetter W (.comp G M) (Cat.flatAddr r.program q) p x := by rw [← hD.occLetter]; exact hx
    rcases occLetter_comp0 hx' with ⟨-, h⟩ | ⟨hl, -⟩
    · exact hGocc q p x hq h
    · have := hNlt hn; omega

/-- **The input runs of a gathering map alone have two end points and one start**: its marker and its source place,
the source place starting. -/
theorem GatherShape.runsShapeIn {W : WordProgram} {G : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape W G nI nO oO cO) (st : ℕ → Bool) :
    RunsShape W G (fun x => ∃ j < nI, LinkedAt W G 0 x (j, 0)) st := by
  have mk : ∀ {j : ℕ}, j < nI → ∀ e ∈ markers G, LinkedAt W G 0 (j, 0) (e.1, 0) → e.1 = j := by
    intro j hj e he hl
    rcases hG.marks e he with ⟨i, hi, h⟩ | ⟨i, hi, h, -⟩
    · rw [h] at hl ⊢; exact (hG.sepI j hj i hi hl).symm
    · rw [h] at hl; exact absurd (hl.trans' (hG.linkO i hi).symm') (hG.sepIO j hj i hi)
  have sr : ∀ {j : ℕ}, j < nI → ∀ {a : ℕ × ℕ} {b : Bool}, (a, b) ∈ runSrc W G 0 → LinkedAt W G 0 (j, 0) a →
      a = (j, 0) := by
    intro j hj a b ha hl
    obtain ⟨k, hk, rfl, -⟩ := mem_src_index ha
    have hk' : k < nI := by rw [← hG.srcLen]; exact hk
    rw [hG.srcLetter_eq hk'] at hl ⊢
    rw [hG.sepI j hj k hk' hl]
  refine ⟨fun x _ hn => ?_, fun x _ hn => ?_⟩
  · obtain ⟨j, hj, hx⟩ := hn
    obtain ⟨e, he, h1⟩ := hG.mkI j hj
    refine ⟨.marker j, .src j, by simp, ⟨e, he, h1⟩, (show j < (runSrc W G 0).length by rw [hG.srcLen]; exact hj),
      hx, by rw [runEndPt_letter_src, hG.srcLetter_eq hj]; exact hx, fun c hc hl => ?_⟩
    rcases c with o | k
    · obtain ⟨e', he', rfl⟩ := hc
      exact .inl (by rw [mk hj e' he' (hx.symm'.trans' hl)])
    · have hk : k < nI := by have : k < (runSrc W G 0).length := hc; rw [hG.srcLen] at this; exact this
      rw [runEndPt_letter_src, hG.srcLetter_eq hk] at hl
      exact .inr (by rw [hG.sepI j hj k hk (hx.symm'.trans' hl)])
  · obtain ⟨j, hj, hx⟩ := hn
    have hcand : (∃ e ∈ markers G, (j, 0) = (e.1, 0) ∧ st e.2.1 = true) ∨ SrcStart W G st (j, 0) := by
      by_cases hm : ∃ e ∈ markers G, (j, 0) = (e.1, 0) ∧ st e.2.1 = true
      · exact .inl hm
      · refine .inr ⟨List.mem_of_getElem? (hG.src j hj), fun e he hs hle => hm ⟨e, he, ?_, hs⟩⟩
        rw [mk hj e he hle]
    refine ⟨(j, 0), ⟨hcand, hx⟩, fun a ⟨ha, hl⟩ => ?_⟩
    rcases ha with ⟨e, he, rfl, -⟩ | ⟨ha, -⟩
    · rw [mk hj e he (hx.symm'.trans' hl)]
    · exact sr hj ha (hx.symm'.trans' hl)

/-- **The runs of a gathering map follow those of the gathering map applied to a part without letters of the
program**: its displacement letters are those of its input runs. -/
theorem formRunsX_gatherApplied₀ {r : Record} {G D B : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape (Cat.plusProgram r.program) G nI nO oO cO) (hD : SameRuns (Cat.plusProgram r.program) G D)
    (hGocc : ∀ q p x, q < r.program.length → ¬ OccLetter (Cat.plusProgram r.program) G (Cat.flatAddr r.program q) p x)
    (hBocc : ∀ q, q < r.program.length → 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ∀ β, ¬ OccAt (Cat.plusProgram r.program) B (Cat.flatAddr r.program q) β)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hsh : ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (.comp B D) (Cat.flatAddr r.program q) p x) :
    FormRunsX Cat K r D (.comp B D) (shiftL (leafCount B)) (unshiftL (leafCount B))
      (fun _ β => shiftB (leafCount B) β) (fun _ β => unshiftB (leafCount B) β)
      (fun x => ∃ j < nI, LinkedAt (Cat.plusProgram r.program) G 0 x (j, 0))
      (applyNewC (leafCount B) (fun x => ∃ j < nI, LinkedAt (Cat.plusProgram r.program) G 0 x (j, 0))) := by
  set W := Cat.plusProgram r.program with hW
  have hJ : JoinsAt W D 0 = JoinsAt W G 0 := hD.joinsAt
  refine formRunsX_applied ?_ ?_ ?_ (RunsShape.congr_a hD (hG.runsShapeIn _)) ?_ hBocc hpos hsh
  · intro x y h
    rw [hJ] at h
    have hl : LinkedAt W G 0 x y := Relation.EqvGen.rel _ _ h
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hl.symm'.trans' hx⟩, fun ⟨j, hj, hy⟩ => ⟨j, hj, hl.trans' hy⟩⟩
  · intro vb hvb
    rw [hD.src] at hvb
    obtain ⟨k, hk, he, -⟩ := mem_src_index hvb
    have hk' : k < nI := by rw [← hG.srcLen]; exact hk
    exact ⟨k, hk', by rw [he, hG.srcLetter_eq hk']; exact Relation.EqvGen.refl _⟩
  · intro vb hvb ⟨j, hj, hl⟩
    rw [hD.tgt] at hvb
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
    have hkl : k < nO := by rw [← hG.tgtLen]; exact (List.getElem?_eq_some_iff.mp hk).1
    have ht : vb.1 = tgtLetter W G k := by
      exact (tgt_of_getElem? (W := W) (E := G) (k := k) (y := vb.1) (b := vb.2) hk).2
    rw [ht] at hl
    exact hG.sepIO j hj k hkl hl.symm'
  · intro q p x hq hx _
    rw [hD.occLetter] at hx
    exact hGocc q p x hq hx

/-- **The runs of a map starting with a gathering map beside a part without source follow those of the map applied
to a part without letters of the program**: the map is `(G ⊗ C) ; Q` with `G` a gathering map and `C` without source
letters; its displacement letters are those of the input runs of `G`, which stay in `G`. -/
theorem formRunsX_gatherTensorApplied {r : Record} {G C Q B : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape (Cat.plusProgram r.program) G nI nO oO cO) (hCs : runSrc (Cat.plusProgram r.program) C 0 = [])
    (hGocc : ∀ q p x, q < r.program.length → ¬ OccLetter (Cat.plusProgram r.program) G (Cat.flatAddr r.program q) p x)
    (hBocc : ∀ q, q < r.program.length → 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ∀ β, ¬ OccAt (Cat.plusProgram r.program) B (Cat.flatAddr r.program q) β)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hsh : ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (.comp B (.comp (.tensor G C) Q)) (Cat.flatAddr r.program q) p x) :
    FormRunsX Cat K r (.comp (.tensor G C) Q) (.comp B (.comp (.tensor G C) Q)) (shiftL (leafCount B))
      (unshiftL (leafCount B)) (fun _ β => shiftB (leafCount B) β) (fun _ β => unshiftB (leafCount B) β)
      (fun x => ∃ j < nI, LinkedAt (Cat.plusProgram r.program) (.comp (.tensor G C) Q) 0 x (j, 0))
      (applyNewC (leafCount B)
        (fun x => ∃ j < nI, LinkedAt (Cat.plusProgram r.program) (.comp (.tensor G C) Q) 0 x (j, 0))) := by
  set W := Cat.plusProgram r.program with hW
  set A : CExpr P.R.signature := .tensor G C with hA
  set D : CExpr P.R.signature := .comp A Q with hD
  set st : ℕ → Bool := fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2 with hst
  have lA : leafCount A = leafCount G + leafCount C := rfl
  have eSrc : runSrc W D 0 = runSrc W G 0 := by
    show runSrc W G 0 ++ runSrc W C (0 + leafCount G) = _
    rw [runSrc_shift, hCs]; simp
  -- the runs of the input letters stay in `G`
  have linkIn : ∀ {j : ℕ}, j < nI → ∀ {w : ℕ × ℕ}, LinkedAt W D 0 (j, 0) w →
      w.1 < leafCount G ∧ LinkedAt W G 0 (j, 0) w := by
    intro j hj w h
    refine (eqvGen_closed (fun z => z.1 < leafCount G ∧ LinkedAt W G 0 (j, 0) z) ?_ ?_ h).mp
      ⟨hG.src_lt hj, Relation.EqvGen.refl _⟩
    · intro c d hcd ⟨hc, hc'⟩
      rcases joinsAt_comp0 A Q hcd with ⟨-, -, hj'⟩ | ⟨h1, -, -⟩ | ⟨k, α, β, y₀, hx', -, rfl⟩
      · rcases joinsAt_tensor0 G C hj' with ⟨-, hd, hjG⟩ | ⟨h1, -, -⟩
        · exact ⟨hd, hc'.trans' (Relation.EqvGen.rel _ _ hjG)⟩
        · omega
      · omega
      · have hx'' : (runTgt W G 0 ++ runTgt W C (0 + leafCount G))[k]? = some (c, α) := hx'
        by_cases hk : k < (runTgt W G 0).length
        · rw [List.getElem?_append_left hk] at hx''
          obtain ⟨-, rfl⟩ := tgt_of_getElem? hx''
          exact absurd hc' (hG.sepIO j hj k (by rw [← hG.tgtLen]; exact hk))
        · rw [List.getElem?_append_right (by omega)] at hx''
          have := letterAt_range (runTgt_letter (ws := W) C _ _ (List.mem_of_getElem? hx''))
          simp only at this; omega
    · intro c d hcd ⟨hd, hd'⟩
      rcases joinsAt_comp0 A Q hcd with ⟨-, -, hj'⟩ | ⟨-, h2, -⟩ | ⟨k, α, β, y₀, -, -, rfl⟩
      · rcases joinsAt_tensor0 G C hj' with ⟨hc, -, hjG⟩ | ⟨-, h2, -⟩
        · exact ⟨hc, hd'.trans' (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hjG))⟩
        · omega
      · omega
      · simp [shiftL] at hd; omega
  set N : ℕ × ℕ → Prop := fun x => ∃ j < nI, LinkedAt W D 0 x (j, 0) with hN
  have Nin : ∀ {x : ℕ × ℕ}, N x → x.1 < leafCount G ∧ ∃ j < nI, LinkedAt W G 0 x (j, 0) := by
    rintro x ⟨j, hj, h⟩
    obtain ⟨h1, h2⟩ := linkIn hj h.symm'
    exact ⟨h1, j, hj, h2.symm'⟩
  -- the markers of `D` in the part of `G`
  have mkG : ∀ e ∈ markers D, e.1 < leafCount G → e ∈ markers G := by
    intro e he hl
    rcases mem_markers_comp.mp he with he | ⟨e', -, rfl⟩
    · rw [hA, markers_tensor] at he
      rcases List.mem_append.mp he with he | he
      · exact he
      · obtain ⟨e', -, rfl⟩ := List.mem_map.mp he; simp only at hl; omega
    · simp only [lA] at hl; omega
  have mkD : ∀ e ∈ markers G, e ∈ markers D := fun e he =>
    mem_markers_comp.mpr (.inl (by rw [hA, markers_tensor]; exact List.mem_append_left _ he))
  have vG : ∀ {c : RunEndPt}, c.Valid W G → c.Valid W D ∧ c.letter W D = c.letter W G := by
    intro c hc
    rcases c with o | k
    · obtain ⟨e, he, rfl⟩ := hc; exact ⟨⟨e, mkD e he, rfl⟩, rfl⟩
    · refine ⟨by show k < (runSrc W D 0).length; rw [eSrc]; exact hc, ?_⟩
      show ((runSrc W D 0).getD k ((0, 0), false)).1 = ((runSrc W G 0).getD k ((0, 0), false)).1
      rw [eSrc]
  have vD : ∀ {j : ℕ}, j < nI → ∀ {c : RunEndPt}, c.Valid W D → LinkedAt W D 0 (j, 0) (c.letter W D) →
      c.Valid W G ∧ c.letter W D = c.letter W G := by
    intro j hj c hc hl
    rcases c with o | k
    · obtain ⟨e, he, rfl⟩ := hc
      have := (linkIn hj hl).1
      exact ⟨⟨e, mkG e he this, rfl⟩, rfl⟩
    · have hk : k < (runSrc W G 0).length := by rw [← eSrc]; exact hc
      exact ⟨hk, (vG (c := .src k) hk).2⟩
  have sG : ∀ {j : ℕ}, j < nI → ∀ {a : ℕ × ℕ}, LinkedAt W D 0 (j, 0) a →
      (SrcStart W D st a ↔ SrcStart W G st a) := by
    intro j hj a ha
    unfold SrcStart; rw [eSrc]
    refine and_congr_right fun _ => ⟨fun h e he hs hle => h e (mkD e he) hs
      (show LinkedAt W D 0 a (e.1, 0) from LinkedAt.comp_left (LinkedAt.tensor_left hle)), fun h e he hs hle => ?_⟩
    have hle' : LinkedAt W D 0 (j, 0) (e.1, 0) := ha.trans' hle
    obtain ⟨hl, h2⟩ := linkIn hj hle'
    exact h e (mkG e he hl) hs ((linkIn hj ha).2.symm'.trans' h2)
  have RG := hG.runsShapeIn st
  have lift : ∀ {x y : ℕ × ℕ}, LinkedAt W G 0 x y → LinkedAt W D 0 x y := fun h =>
    LinkedAt.comp_left (LinkedAt.tensor_left h)
  refine formRunsX_applied ?_ ?_ ?_ ⟨fun x _ hn => ?_, fun x _ hn => ?_⟩ ?_ hBocc hpos hsh
  · intro x y h
    have hl : LinkedAt W D 0 x y := Relation.EqvGen.rel _ _ h
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hl.symm'.trans' hx⟩, fun ⟨j, hj, hy⟩ => ⟨j, hj, hl.trans' hy⟩⟩
  · intro vb hvb
    rw [eSrc] at hvb
    obtain ⟨k, hk, he, -⟩ := mem_src_index hvb
    have hk' : k < nI := by rw [← hG.srcLen]; exact hk
    exact ⟨k, hk', by rw [he, hG.srcLetter_eq hk']; exact Relation.EqvGen.refl _⟩
  · intro vb hvb hn
    have hx := (Nin hn).1
    rw [show runTgt W D 0 = runTgt W Q (0 + leafCount A) from rfl, runTgt_zero_add] at hvb
    obtain ⟨vb₀, -, rfl⟩ := List.mem_map.mp hvb
    simp only [shiftLB, shiftL, lA] at hx; omega
  · obtain ⟨j, hj, hx⟩ := hn
    have hjl : LetterAt W G 0 (j, 0) := by
      have := srcLetter_letter (W := W) (E := G) (k := j) (by rw [hG.srcLen]; exact hj)
      rwa [hG.srcLetter_eq hj] at this
    obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := RG.ends (j, 0) hjl ⟨j, hj, Relation.EqvGen.refl _⟩
    refine ⟨a, b, hab, (vG ha).1, (vG hb).1, by rw [(vG ha).2]; exact hx.trans' (lift hla),
      by rw [(vG hb).2]; exact hx.trans' (lift hlb), fun c hc hlc => ?_⟩
    have hl : LinkedAt W D 0 (j, 0) (c.letter W D) := hx.symm'.trans' hlc
    obtain ⟨hcG, hce⟩ := vD hj hc hl
    rw [hce] at hl
    exact hu c hcG ((linkIn hj hl).2)
  · obtain ⟨j, hj, hx⟩ := hn
    have hjl : LetterAt W G 0 (j, 0) := by
      have := srcLetter_letter (W := W) (E := G) (k := j) (by rw [hG.srcLen]; exact hj)
      rwa [hG.srcLetter_eq hj] at this
    obtain ⟨a, ⟨ha, hla⟩, hu⟩ := RG.start (j, 0) hjl ⟨j, hj, Relation.EqvGen.refl _⟩
    have hla' : LinkedAt W D 0 (j, 0) a := lift hla
    refine ⟨a, ⟨?_, hx.trans' hla'⟩, fun a' ⟨ha', hla''⟩ => ?_⟩
    · rcases ha with ⟨e, he, rfl, hs⟩ | h
      · exact .inl ⟨e, mkD e he, rfl, hs⟩
      · exact .inr ((sG hj hla').mpr h)
    · have hl : LinkedAt W D 0 (j, 0) a' := hx.symm'.trans' hla''
      obtain ⟨hreg, hlG⟩ := linkIn hj hl
      refine hu a' ⟨?_, hlG⟩
      rcases ha' with ⟨e, he, rfl, hs⟩ | h
      · exact .inl ⟨e, mkG e he hreg, rfl, hs⟩
      · exact .inr ((sG hj hl).mp h)
  · intro q p x hq hx hn
    have hreg := (Nin hn).1
    rcases occLetter_comp0 hx with ⟨-, h⟩ | ⟨hl, -⟩
    · rcases occLetter_tensor0 h with ⟨-, h'⟩ | ⟨hl', -⟩
      · exact hGocc q p x hq h'
      · omega
    · simp only [lA] at hl; omega

end SymPlGH.Paper.Section14Record
