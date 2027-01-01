module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceRunLabels
public import SymPlGH.Paper.Section14RecordPlusRunsOccPos
public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# An occurrence of a node carries the leaf letters of the node

On a program of leaves and duals, an occurrence of the node `q` in the port of a node `p'` of the program, letter by
letter, reads the leaf letters of `q` (`trace_occ`): the node `q` occurs in its own port only as a whole and in the
port of a dual only through the node of the dual. A leaf of an expression on ports of the expansion carries the leaf
letter of each occurrence it holds (`leafLab_occ`): the empty node and the leaf of a letter hold no occurrence of a
node of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem occPos_lt_entrance {L M : ℕ} {kd : ℕ × Bool} {p : ℕ} (h : kd.1 + L ≤ M) (hp : p < L) : occPos L kd p < M := by
  unfold occPos; split <;> omega

theorem occPos_flip {L M : ℕ} {kd : ℕ × Bool} {p : ℕ} (h : kd.1 + L ≤ M) (hp : p < L) :
    M - 1 - occPos L (M - kd.1 - L, !kd.2) p = occPos L kd p := by
  unfold occPos; cases kd.2 <;> simp <;> omega

theorem portOccs_true_flip (ws : WordProgram) (Q P' : ℕ) :
    portOccs ws Q (P', true) = (portOccs ws Q (P', false)).map fun kd =>
      ((ws.word P').length - kd.1 - (ws.word Q).length, !kd.2) := by
  simp [portOccs]

section Program

variable {ws : WordProgram} (hB : Backward ws) (hP : ProgramOfLeaves ws) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)

theorem length_word_flatAddr {q : ℕ} (hq : q < ws.length) :
    ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length = Cat.flatLen ws q := by
  rw [Cat.word_flatAddr ws q hq]; rfl

theorem tracePL_true (P' j : ℕ) :
    tracePL Cat ws (P', true) j = tracePL Cat ws (P', false) ((portWordAt (Cat.plusProgram ws) (P', false)).length - 1 - j) := by
  simp [tracePL, symPortLab]

include hB hFC in
/-- **A node occurs in its own port only as a whole.** -/
theorem self_occ {q : ℕ} (hq : q < ws.length) (hL : 0 < Cat.flatLen ws q) {kd : ℕ × Bool}
    (h : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws q, false)) : kd = (0, false) := by
  have h0 : ((0 : ℕ), false) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws q, false) := by
    simp [portOccs, subOcc]
  have hlen := length_word_flatAddr (Cat := Cat) hq
  have hin := portOccs_inside _ _ kd h
  simp only [hlen] at hin
  by_contra hne
  have := portOccs_disjoint (ws := Cat.plusProgram ws) _ (by rw [hlen]; exact hL) _ kd (0, false) h h0 hne
  simp only [hlen] at this
  omega

include hB hP hFC hFR in
/-- **An occurrence of a node in a forward port of the program reads the leaf letters of the node.** -/
theorem trace_occ_false {q : ℕ} (hq : q < ws.length) {p : ℕ} (hp : p < Cat.flatLen ws q) :
    ∀ p', p' < ws.length → ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p', false),
      tracePL Cat ws (Cat.flatAddr ws p', false) (occPos (Cat.flatLen ws q) kd p) = Cat.traceLeaf ws (q + 1) q p := by
  have hinj := flatAddr_inj hFC hB
  have hlq := length_word_flatAddr (Cat := Cat) hq
  intro p'
  induction p' using Nat.strong_induction_on with
  | _ p' ih =>
    intro hp' kd hkd
    by_cases hpq : p' = q
    · subst hpq
      have := self_occ hB hFC hq (by omega) hkd
      subst this
      simp [tracePL, symPortLab, occPos, traceN_flatAddr hinj hq]
    · have hreach : ProgReach ws p' q := by
        by_contra hr
        rw [hFR ws hB p' q hp' hq hr false] at hkd
        simp at hkd
      rcases hP p' hp' with ⟨c, o, hc⟩ | ⟨a, ha, hd⟩
      · have hg : ws.getD p' .empty = .letter c o := by rw [List.getD_eq_getElem _ _ hp', hc]
        have := (progReach_leaf_iff (fun a b h => by rw [hg] at h; cases h) (fun a h => by rw [hg] at h; cases h)).mp
          hreach
        exact absurd this.symm hpq
      · have hg : ws.getD p' .empty = .dual a := by rw [List.getD_eq_getElem _ _ hp', hd]
        have hal : a < ws.length := by omega
        have e := (hFC ws hB p' hp' q hq).2.1 a hg
        rw [e, if_neg hpq, List.nil_append, portOccs_true_flip] at hkd
        obtain ⟨kd0, hkd0, rfl⟩ := List.mem_map.mp hkd
        have hla := length_word_flatAddr (Cat := Cat) hal
        have hin := portOccs_inside _ _ kd0 hkd0
        simp only [hla, hlq] at hin
        have ihx := ih a ha hal kd0 hkd0
        have htd : ∀ j, Cat.traceLeaf ws (p' + 1) p' j = Cat.traceLeaf ws (a + 1) a (Cat.flatLen ws a - 1 - j) := by
          intro j
          rw [PlusCatalogue.traceLeaf, hg]
          simp only [if_pos ha]
          exact traceLeaf_fuel Cat ws a p' (by omega) _
        simp only [tracePL, symPortLab, Bool.false_eq_true, if_false] at ihx ⊢
        rw [traceN_flatAddr hinj hp', htd, hla, hlq, occPos_flip hin hp]
        rw [traceN_flatAddr hinj hal] at ihx
        exact ihx

include hB hP hFC hFR in
/-- **An occurrence of a node in a port of the program reads the leaf letters of the node.** -/
theorem trace_occ {q : ℕ} (hq : q < ws.length) {p : ℕ} (hp : p < Cat.flatLen ws q) {p' : ℕ} (hp' : p' < ws.length)
    (b : Bool) {kd : ℕ × Bool} (hkd : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p', b)) :
    tracePL Cat ws (Cat.flatAddr ws p', b) (occPos (Cat.flatLen ws q) kd p) = Cat.traceLeaf ws (q + 1) q p := by
  cases b
  · exact trace_occ_false hB hP hFC hFR hq hp p' hp' kd hkd
  · rw [portOccs_true_flip] at hkd
    obtain ⟨kd0, hkd0, rfl⟩ := List.mem_map.mp hkd
    have hla := length_word_flatAddr (Cat := Cat) hp'
    have hlq := length_word_flatAddr (Cat := Cat) hq
    have hin := portOccs_inside _ _ kd0 hkd0
    simp only [hla, hlq] at hin
    rw [tracePL_true, show (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p', false)).length = Cat.flatLen ws p' from
      by simp [portWordAt, hla], hla, hlq, occPos_flip hin hp]
    exact trace_occ_false hB hP hFC hFR hq hp p' hp' kd0 hkd0

end Program

section Leaves

variable {ws : WordProgram}

/-- The empty node holds no occurrence of a node of the program. -/
theorem portOccs_empty {Q : ℕ} (hQ : 0 < ((Cat.plusProgram ws).word Q).length) (b : Bool) :
    portOccs (Cat.plusProgram ws) Q (Cat.emptyAddr ws, b) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro kd hkd
  have := portOccs_bound _ Q _ kd hkd
  have hz : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, b)).length = 0 := by
    cases b <;> simp [portWordAt, Cat.word_emptyAddr ws, WordNode.dualWord]
  omega

/-- The leaf of a letter holds no occurrence of a flattened node. -/
theorem portOccs_leaf {a : Letter} (ha : a ∈ Cat.letters) {X : ℕ} (hX : X < Cat.n0 ws) (b : Bool) :
    portOccs (Cat.plusProgram ws) X (Cat.leafAddr ws a, b) = [] := by
  have hlg := leaf_gt_n0 (Cat := Cat) (ws := ws) a
  simp only [portOccs, List.map_eq_nil_iff]
  exact subOcc_of_letter ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ ha)⟩ (by omega) _

theorem portOccs_portOK {q : ℕ} (hq : q < ws.length) (hL : 0 < Cat.flatLen ws q) {w : ℕ × Bool}
    (hw : PortOK Cat ws w) {kd : ℕ × Bool} (hkd : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w) :
    ∃ p' < ws.length, w.1 = Cat.flatAddr ws p' := by
  obtain ⟨P', b⟩ := w
  rcases hw with h | h | ⟨a, ha, h⟩
  · simp only at h; subst h
    rw [portOccs_empty (by rw [length_word_flatAddr hq]; exact hL)] at hkd; simp at hkd
  · exact h
  · simp only at h; subst h
    rw [portOccs_leaf ha (Cat.flatAddr_lt ws q hq)] at hkd; simp at hkd

variable {mk : ℕ → Option (ℕ × ℕ)} {none₀ : Option (ℕ × ℕ)}

/-- **The leaf letters of an occurrence in a leaf on ports of the expansion.** -/
theorem leafLab_occ (hB : Backward ws) (hP : ProgramOfLeaves ws) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    {c : CExpr P.R.signature} (hc : LeavesOK Cat ws c) {q p : ℕ} (hq : q < ws.length) {x : ℕ × ℕ}
    (hx : OccLetter (Cat.plusProgram ws) c (Cat.flatAddr ws q) p x) :
    leafLab (lfOf c) (tracePL Cat ws) mk none₀ x = Cat.traceLeaf ws (q + 1) q p ∧
      RunLetter (Cat.plusProgram ws) c x := by
  obtain ⟨hp, ⟨o, d⟩, he, bp, hbp, kd, hkd, rfl⟩ := hx
  have hlq := length_word_flatAddr (Cat := Cat) hq
  rw [hlq] at hp
  have hlf : lfOf c o = some d := agreeLf_lfOf c (o, d) he
  have hok : LeafOK Cat ws d := hc 0 (o, d) he
  have hpos : (if kd.2 then kd.1 + ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length - 1 - p else kd.1 + p) =
      occPos (Cat.flatLen ws q) kd p := by rw [hlq]; rfl
  have hbd := portOccs_bound _ _ _ kd hkd
  rw [hlq] at hbd
  have hplt := occPos_lt_entrance hbd hp
  have port : ∀ w, PortOK Cat ws w → kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w →
      tracePL Cat ws w (occPos (Cat.flatLen ws q) kd p) = Cat.traceLeaf ws (q + 1) q p := by
    intro w hw hk
    obtain ⟨p', hp', hw1⟩ := portOccs_portOK hq (by omega) hw hk
    obtain ⟨P', b⟩ := w
    simp only at hw1; subst hw1
    exact trace_occ hB hP hFC hFR hq hp hp' b hk
  rw [hpos]
  cases d with
  | identity w =>
    have hb : bp = (0, w) := by simpa [leafPorts] using hbp
    subst hb
    simp only [Nat.zero_add] at hplt ⊢
    refine ⟨by simp only [leafLab, hlf]; exact port w hok hkd, ⟨_, he, rfl, Or.inl ?_⟩⟩
    simp [runSrc, lettersAt, hplt]
  | cup w =>
    have hb : bp = (0, w) := by simpa [leafPorts] using hbp
    subst hb
    simp only [Nat.zero_add] at hplt ⊢
    refine ⟨by simp only [leafLab, hlf]; exact port w hok hkd, ⟨_, he, rfl, Or.inr ?_⟩⟩
    simp [runTgt, lettersAt, hplt]
  | cap w =>
    have hb : bp = (0, w) := by simpa [leafPorts] using hbp
    subst hb
    simp only [Nat.zero_add] at hplt ⊢
    refine ⟨by simp only [leafLab, hlf]; exact port w hok hkd, ⟨_, he, rfl, Or.inl ?_⟩⟩
    simp [runSrc, lettersAt, hplt]
  | table l s t =>
    obtain ⟨⟨a, ha, hsa⟩, ⟨a', ha', hta⟩⟩ := hok
    simp only [leafPorts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbp
    exfalso
    rcases hbp with rfl | rfl
    · obtain ⟨P', b⟩ := s; simp only at hsa; subst hsa
      rw [portOccs_leaf ha (Cat.flatAddr_lt ws q hq)] at hkd; simp at hkd
    · obtain ⟨P', b⟩ := t; simp only at hta; subst hta
      rw [portOccs_leaf ha' (Cat.flatAddr_lt ws q hq)] at hkd; simp at hkd
  | _ => simp [leafPorts] at hbp

end Leaves

end SymPlGH.Paper.Section14Record
