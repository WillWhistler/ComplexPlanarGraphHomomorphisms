module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStringOccs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsNoOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPieceCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceOccs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivNewPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2MovedItems

/-!
# A placed cup of a written string (Lemma 14.40)

Let the node `Y` of the new crossing be a string written on the program at the interval `[lo, hi)`, with the
invariant of the writing of its pieces (`StrInv`), the pieces being the nodes of the moved items or duals of them
written in the interval, and let the diagram of the record not use the interval (`Record.NoOcc`). Then the nodes of
the interval count as new for the placed cup (the delay `Record.strDelay`), and the placed cup has all its hypotheses
(`Record.cupString_hyps`): the covers of the ports of the pieces from the moved items (`Record.pieces_coverC`,
`Record.pieces_movedCup`), the occurrences in `Y` from those in the pieces (`StrInv.occ_Y`, `StrInv.occ_pieces`,
`StrInv.occ_new_unique`), the shared leaves from what `Y` reaches, and the new nodes occurring nowhere else.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The nodes of the interval `[lo, hi)` counted as new against a program of length `n`. -/
def strDelay (lo hi n : ℕ) (q : ℕ) : ℕ := if lo ≤ q ∧ q < hi then n else 0

theorem strDelay_old {lo hi n q : ℕ} (hq : q < n) (h : q + strDelay lo hi n q < n) : ¬ (lo ≤ q ∧ q < hi) := by
  intro hm; unfold strDelay at h; rw [if_pos hm] at h; omega

theorem strDelay_new {lo hi n q : ℕ} (hq : q < n) (h : n ≤ q + strDelay lo hi n q) : lo ≤ q ∧ q < hi := by
  by_contra hm; unfold strDelay at h; rw [if_neg hm] at h; omega

theorem strDelay_out {lo hi n q : ℕ} (hq : q < n) (h : ¬ (lo ≤ q ∧ q < hi)) : q + strDelay lo hi n q < n := by
  unfold strDelay; rw [if_neg h]; omega

section Str

variable {r : Record} {fa fW : ℕ} {Pre Rest Pw Mv Qw : List RItem} {c' K₀ Y : ℕ} {s : List Item × List Item}
  {pn C : List ℕ} {lo hi : ℕ} {w' ws₀ : WordProgram}

/-- **A placed cup of a written string has the hypotheses of a placed cup with its crossing.** -/
theorem Record.cupString_hyps (F : Record.WrapFacts Cat K r) (hF : Cat.FlatCat)
    (hne : fa ≠ fW) (hfa : fa < r.faces.length) (hfW : fW < r.faces.length)
    (hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ Rest)
    (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw)
    (hlegs : r.exprLegs K (Record.faceContent r fa) = some ([], s.1 ++ s.2))
    (hA : Cat.pLen r.program (Cat.ports r.program s.1) = (Record.itemSlots Cat r Pre).length)
    (htag : Record.nodeTagged Cat K r c' = Cat.chainE r.program (Record.nodeTagged Cat K r (Record.faceContent r fa))
      (Cat.cupDatas r.program s pn pn.length))
    (hcrK : ∀ p, (K₀, p) ∉ Record.crossingItems r) (hrdK : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r)
    (hitK : ∀ it ∈ r.allItems, it.key ≠ K₀) (hinvK : K₀ ∉ (Record.crossingInvs r).map Prod.fst)
    (hw' : ∃ more, r.program = w' ++ more) (hhi : w'.length = hi) (hlohi : lo ≤ hi)
    {off : ℕ → ℕ} (I : StrInv Cat r.program lo (w', Y) pn C off)
    (hlen : pn.length = Mv.length)
    (hpc : ∀ j (hj : j < Mv.length), PieceOf r.program (pn[j]'(by omega)) (Mv[j]).node
      (Record.sideDual r (Mv[j]).key (Mv[j]).sideCode))
    (hdual : ∀ j (hj : j < Mv.length), (pn[j]'(by omega)) ≠ (Mv[j]).node →
      lo ≤ pn[j]'(by omega) ∧ pn[j]'(by omega) < hi)
    (hMv : ∀ it ∈ Mv, it.node < lo)
    (hitem : ∀ it ∈ Mv, (∀ b, it.side = some b → (it.key, it.node) ∈ Record.crossingItems r) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ Record.readoutItems r))
    (hkey : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p = p')
    (hreach : ∀ q, ProgReach r.program Y q → (lo ≤ q ∧ q < hi) ∨ ∃ it ∈ Mv, ProgReach r.program it.node q)
    (hnotLetter : ∀ q, lo ≤ q → q < hi → ∀ c o, r.program.getD q .empty ≠ .letter c o)
    (hno : Record.NoOcc Cat K r lo hi)
    (hcrN : ∀ x ∈ Record.crossingItems r, x.2 < lo) (hrdN : ∀ x ∈ Record.readoutItems r, x.2.1 < lo)
    (hws₀ : ws₀.length = lo) (htgt : ∀ it ∈ s.1 ++ s.2, it.InProgram ws₀) :
    Record.CupWrapHyps Cat K r fa fW Pre Rest Pw Mv Qw c' K₀ Y s pn (strDelay lo hi r.program.length) := by
  set n := r.program.length with hn
  have hB := F.backward
  obtain ⟨more, hmore⟩ := hw'
  have hhin : hi ≤ n := by rw [hn, hmore, List.length_append]; omega
  have hY : Y < n := by have := I.acc; simp only at this; omega
  have hpl : ∀ j (hj : j < Mv.length), (pn[j]'(by omega)) < n := by
    intro j hj
    rcases hpc j hj with ⟨e, -⟩ | ⟨-, h, -⟩
    · rw [e]; have := hMv _ (List.getElem_mem hj); omega
    · exact h
  -- the letters of the pieces
  have hplen : ∀ j (hj : j < Mv.length),
      Cat.plen r.program (Cat.flatAddr r.program (pn[j]'(by omega)), false) = Record.itemLen Cat r (Mv[j]).node := by
    intro j hj
    have hx : (Mv[j]).node < n := by have := hMv _ (List.getElem_mem hj); omega
    rcases hpc j hj with ⟨e, -⟩ | ⟨hxp, hp, hd, -⟩
    · rw [e, plen_eq, itemLen_eq_qLen hx]
    · have hdi : r.program[pn[j]'(by omega)] = .dual (Mv[j]).node := by
        rw [List.getD_eq_getElem _ _ hp] at hd; exact hd
      rw [plen_eq, Cat.word_flatAddr _ _ hp, itemLen_eq_qLen hx, Cat.word_flatAddr _ _ hx,
        word_dual _ _ hp _ hxp hdi]
      have := length_flatW_dualWord (Cat := Cat) (r.program.word (Mv[j]).node)
      unfold PlusCatalogue.flatW at this; exact this
  have hLY : Record.itemLen Cat r Y = Cat.pLen r.program (Cat.ports r.program (fwdItems pn)) := by
    rw [ports_fwdItems_piecePorts, ← I.plen, plen_eq, itemLen_eq_qLen hY]
  have hLM : (Record.itemSlots Cat r Mv).length = Record.itemLen Cat r Y := by
    rw [hLY, ports_fwdItems_piecePorts]
    have key : ∀ k ≤ Mv.length, Cat.pLen r.program (piecePorts Cat r.program (pn.take k)) =
        ((Mv.take k).flatMap (slotG Cat r)).length := by
      intro k hk
      induction k with
      | zero => simp [piecePorts, PlusCatalogue.pLen]
      | succ k ih =>
        have hk' : k < Mv.length := by omega
        rw [take_succ_getD' pn k 0 (by omega), pLen_piecePorts_snoc, ih (by omega),
          take_succ_getD' Mv k ⟨0, none, 0⟩ hk', List.flatMap_append, List.length_append, List.flatMap_singleton,
          length_slotG, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk', hplen k hk']
    have := key Mv.length le_rfl
    rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl] at this
    rw [this]; rfl
  -- the old and the new nodes
  have hold_ne : ∀ q, q < n → q + strDelay lo hi n q < n → ∀ j (hj : j < Mv.length),
      (pn[j]'(by omega)) ≠ (Mv[j]).node → q ≠ pn[j]'(by omega) := by
    intro q hq hO j hj hne' he
    exact strDelay_old hq hO (by rw [he]; exact hdual j hj hne')
  have hnd := faceReading_nodup_of_keyed F.keyed hfW
  rw [hrW] at hnd
  have hfresh : ∀ j (hj : j < Mv.length) j' (hj' : j' < Mv.length), (pn[j']'(by omega)) ≠ (Mv[j']).node →
      (Mv[j]).node < pn[j']'(by omega) := by
    intro j hj j' hj' hne'
    have := hMv _ (List.getElem_mem hj)
    have := (hdual j' hj' hne').1
    omega
  have hMvn : ∀ it ∈ Mv, it.node < n := fun it hit => by have := hMv it hit; omega
  refine ⟨hne, hfa, hfW, hrA, hrW, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- the cover of the ports of the pieces
    intro q hO
    have hq : q < n := by omega
    rw [← hLM]
    exact Record.pieces_coverC hF hB hlen hpc hMvn hrW hitem hq (hold_ne q hq hO) _
  · -- a side at the moved letters
    intro q hq hpos κ c sd m hso hm
    rw [← hLM] at hm
    exact Record.pieces_movedCup hF hB hlen hpc hMvn hrW hnd hkey hitem hfresh hq hpos m hso hm
  · -- an occurrence in a piece is one in `Y`
    intro q hq L₀ w R₀ kd' hW hk
    rw [ports_fwdItems_piecePorts] at hW
    exact I.occ_Y hq hW hk
  · -- an old occurrence in `Y` is one in a piece
    intro q hO kd hk
    have hq : q < n := by omega
    have hout := strDelay_old hq hO
    by_cases hql : q < lo
    · rw [ports_fwdItems_piecePorts]
      exact I.occ_pieces hq hql hk
    · exfalso
      have hqhi : hi ≤ q := by omega
      have hlt : Cat.flatAddr r.program Y < Cat.flatAddr r.program q :=
        (hF r.program hB Y hY q hq).2.2 (by have := I.acc; simp only at this; omega)
      rw [portOccs_of_lt _ hlt] at hk
      exact List.not_mem_nil hk
  · -- the shared leaves
    intro q _
    refine Record.cupWrap_shared hne hfa hfW hrA hrW (fun q' hr hl => ?_) q
    rcases hreach q' hr with hm | ⟨it, hit, h⟩
    · obtain ⟨c, o, e⟩ := hl
      exact absurd e (hnotLetter q' hm.1 hm.2 c o)
    · refine ⟨it.node, ?_, h⟩
      rw [mem_itemNodes]
      refine .inl (List.mem_map_of_mem ?_)
      have hm : it ∈ Record.faceReading (r.faces.getD fW ([], [], 0)) := by rw [hrW]; simp [hit]
      rw [List.getD_eq_getElem _ _ hfW] at hm
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hfW, (faceReading_mem_iff _ _).mp hm⟩
  · -- the letters are old
    rintro q ⟨c, o, e⟩
    have hq : q < n := by
      by_contra h
      rw [List.getD_eq_default _ _ (by omega)] at e
      cases e
    refine strDelay_out hq fun hm => hnotLetter q hm.1 hm.2 c o e
  · -- the new nodes occur in no content
    intro f hf q hnew hq hpos B
    have hm := strDelay_new hq hnew
    exact hno.occ hm.1 hm.2 hpos hf B
  · -- the new nodes occur in no port of the old target
    intro q hnew hq w hw
    have hm := strDelay_new hq hnew
    exact portOccs_ports_new hF hB hq hm.1 hws₀ htgt w hw
  · -- the new nodes occur at no side
    intro q hnew hq κ c kd h
    have hm := strDelay_new hq hnew
    refine sideOcc_new hF hB rfl hq hm.1 (fun p' hp' => ?_) h
    rcases hp' with hp' | ⟨e, hp'⟩
    · exact hcrN _ hp'
    · exact hrdN _ hp'
  · -- a new node occurs in `Y` at most once
    intro q hnew hq kd hk kd' hk'
    have hm := strDelay_new hq hnew
    exact I.occ_new_unique hF hB (by simp only; omega) hq hm.1 hk hk'

end Str

end SymPlGH.Paper.Section14Record
