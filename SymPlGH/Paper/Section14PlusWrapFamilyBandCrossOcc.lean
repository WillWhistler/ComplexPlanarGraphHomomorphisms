module

public import SymPlGH.Paper.Section14DecorationsRecordStarts
public import SymPlGH.Paper.Section14DecorationsRecordNames
public import SymPlGH.Paper.Section14RecordPlusRunsStarts

/-!
# Lemma 14.36: the letters of an occurrence of a node inside the port of a cup

An occurrence `(k, d)` of the node `Q` in the word of the node `P` carries the letters of `Q` in order, read as duals
and reversed when `d` (`subOcc_getElem?`); in a port, the letters of the port from `k` on are those of the port word
of `Q` on the side `d` (`portOccs_getElem?`). An occurrence on the path of a node in the ribbon diagram of a closed
record is an occurrence of the node in `D⁺` (`occAt_of_mem_path`); at the leaf of a cup it is an occurrence in the
port of the cup, starting at the port (`occAt_cup_portOccs`), so the letters of the port of the cup from its offset on
are those of the port word of the node on the side of the occurrence (`occAt_cup_getElem?`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Decorations

/-! ## The letters of an occurrence -/

/-- The letter of a word read on the side `d`: its dual when `d`. -/
theorem dualWord_getElem?_map (W : Word) (m : ℕ) (hm : m < W.length) :
    (WordNode.dualWord W)[m]? = (W[W.length - 1 - m]?).map dualLetter := by
  simp only [WordNode.dualWord, List.getElem?_map, List.getElem?_reverse (show m < W.length from hm)]

/-- **The letters of an occurrence of a node in the word of a node**: at the occurrence `(k, d)` of `Q` in the word
of `P`, the letter `p` of `Q` stands at `k + p`, or at `k + |Q| - 1 - p` as its dual when `d`. -/
theorem subOcc_getElem? (ws : WordProgram) (Q : ℕ) : ∀ (fuel P : ℕ) (kd : ℕ × Bool), kd ∈ subOcc ws Q fuel P →
    ∀ p < (ws.word Q).length,
      (ws.word P)[kd.1 + (if kd.2 then (ws.word Q).length - 1 - p else p)]? =
        ((ws.word Q)[p]?).map (fun x => if kd.2 then dualLetter x else x)
  | 0, _, _, h => by simp [subOcc] at h
  | fuel + 1, P, kd, h => by
    intro p hp
    have hw := word_eq_readBefore ws P
    simp only [subOcc, List.mem_append] at h
    rcases h with h | h
    · split at h
      · subst P; simp at h; subst h; simp
      · simp at h
    · cases hn : ws.getD P .empty with
      | empty => rw [hn] at h; simp at h
      | letter c o => rw [hn] at h; simp at h
      | cat a b =>
        rw [hn] at h hw
        simp only [WordNode.read] at hw
        dsimp only at h
        by_cases ha : a < P <;> by_cases hb : b < P <;>
          simp only [ha, hb, ↓reduceIte, List.mem_append, List.not_mem_nil, List.mem_map,
            List.append_nil, List.nil_append] at h hw
        · rcases h with h | ⟨kd', hkd', rfl⟩
          · have hin := subOcc_inside (ws := ws) Q fuel a kd h
            rw [hw, List.getElem?_append_left (by split <;> omega)]
            exact subOcc_getElem? ws Q fuel a kd h p hp
          · have hin := subOcc_inside (ws := ws) Q fuel b kd' hkd'
            have ih := subOcc_getElem? ws Q fuel b kd' hkd' p hp
            rw [hw, List.getElem?_append_right (by split <;> omega)]
            simp only at ih ⊢
            rw [show kd'.1 + (ws.word a).length + (if kd'.2 then (ws.word Q).length - 1 - p else p) -
              (ws.word a).length = kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - p else p) by split <;> omega]
            exact ih
        · rw [hw]
          exact subOcc_getElem? ws Q fuel a kd h p hp
        · obtain ⟨kd', hkd', rfl⟩ := h
          have ih := subOcc_getElem? ws Q fuel b kd' hkd' p hp
          rw [hw]
          simpa using ih
      | dual a =>
        rw [hn] at h hw
        simp only [WordNode.read] at hw
        dsimp only at h
        split_ifs at h with ha
        · obtain ⟨kd', hkd', rfl⟩ := List.mem_map.mp h
          have hin := subOcc_inside (ws := ws) Q fuel a kd' hkd'
          rw [hw, ite_eq_left_of_eq_true _ _ (eq_true ha)]
          have hlt : (ws.word a).length - kd'.1 - (ws.word Q).length +
              (if (!kd'.2) = true then (ws.word Q).length - 1 - p else p) < (ws.word a).length := by
            cases kd'.2 <;> simp <;> omega
          rw [dualWord_getElem?_map _ _ hlt]
          have e : (ws.word a).length - 1 - ((ws.word a).length - kd'.1 - (ws.word Q).length +
              (if (!kd'.2) = true then (ws.word Q).length - 1 - p else p)) =
              kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - p else p) := by
            cases kd'.2 <;> simp <;> omega
          rw [e, subOcc_getElem? ws Q fuel a kd' hkd' p hp]
          cases (ws.word Q)[p]? with
          | none => rfl
          | some x => cases kd'.2 <;> simp [dualLetter]
        · simp at h

/-- **The letters of an occurrence of a node in a port**: at the occurrence `(k, d)` of `Q` in the port `w`, the
letters of the port from `k` on are the letters of the port word of `Q` on the side `d`. -/
theorem portOccs_getElem? (ws : WordProgram) (Q : ℕ) (w : ℕ × Bool) (kd : ℕ × Bool) (h : kd ∈ portOccs ws Q w) :
    ∀ m < (ws.word Q).length, (portWordAt ws w)[kd.1 + m]? = (portWordAt ws (Q, kd.2))[m]? := by
  intro m hm
  simp only [portOccs, List.mem_map] at h
  obtain ⟨kd', hkd', rfl⟩ := h
  have hin := subOcc_inside (ws := ws) Q _ _ kd' hkd'
  unfold portWordAt
  cases hw : w.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := subOcc_getElem? ws Q _ _ kd' hkd' (if kd'.2 then (ws.word Q).length - 1 - m else m)
      (by split <;> omega)
    rw [show kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - (if kd'.2 then (ws.word Q).length - 1 - m else m)
      else (if kd'.2 then (ws.word Q).length - 1 - m else m)) = kd'.1 + m by split <;> omega] at ih
    rw [ih]
    cases hk : kd'.2
    · simp
    · simp only [↓reduceIte]
      rw [dualWord_getElem?_map _ _ hm]
  · simp only [↓reduceIte]
    have hlt : (ws.word w.1).length - kd'.1 - (ws.word Q).length + m < (ws.word w.1).length := by omega
    rw [dualWord_getElem?_map _ _ hlt]
    have ih := subOcc_getElem? ws Q _ _ kd' hkd' (if kd'.2 then m else (ws.word Q).length - 1 - m)
      (by split <;> omega)
    rw [show kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - (if kd'.2 then m else (ws.word Q).length - 1 - m)
      else (if kd'.2 then m else (ws.word Q).length - 1 - m)) =
        (ws.word w.1).length - 1 - ((ws.word w.1).length - kd'.1 - (ws.word Q).length + m) by split <;> omega] at ih
    rw [ih]
    cases hk : kd'.2
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [dualWord_getElem?_map _ _ hm]
      cases (ws.word Q)[(ws.word Q).length - 1 - m]? <;> rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_map]
      cases (ws.word Q)[m]? with
      | none => rfl
      | some x => simp [dualLetter]

/-! ## The occurrences on the paths of the ribbon diagram -/

section Path

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **An occurrence on the path of a node is an occurrence of the node in `D⁺`** (Lemma 14.40, in a closed record). -/
theorem occAt_of_mem_path (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) {X : ℕ} {x : Occ}
    (hx : x ∈ (Record.ribbonDiagram Cat K r).path X) :
    OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X (Record.occOf Cat K r x) := by
  obtain ⟨hX, hL, C, hC, hm⟩ := occOf_mem_pathOf hx
  exact (((Record.chainOfF_spec htr hcov hc hinv hflat hX hL).1 C hC).cover _).mpr hm

/-- **An occurrence at the leaf of a cup** is an occurrence in the port of the cup, at its first letter. -/
theorem occAt_cup_portOccs {ws : WordProgram} {c : CExpr P.R.signature} {X : ℕ} {B : OccBlock} {q : ℕ × Bool}
    (hB : OccAt ws c X B) (hcup : (B.leaf, CExpr.cup q) ∈ leavesFrom c 0) :
    B.port = 0 ∧ (B.off, B.rev) ∈ portOccs ws X q := by
  obtain ⟨e, he, he1, bp, hbp, hbp1, hkd⟩ := hB
  have hee : e = (B.leaf, CExpr.cup q) := leavesFrom_eq_of_fst he hcup he1
  subst hee
  simp only [leafPorts, List.mem_singleton] at hbp
  subst hbp
  exact ⟨hbp1.symm, hkd⟩

/-- **The letters of an occurrence at the leaf of a cup**: the letters of the port of the cup from the offset of the
occurrence on are those of the port word of the node on the side of the occurrence, and the occurrence lies inside
the port word of the cup. -/
theorem occAt_cup_getElem? {ws : WordProgram} {c : CExpr P.R.signature} {X : ℕ} {B : OccBlock} {q : ℕ × Bool}
    (hB : OccAt ws c X B) (hcup : (B.leaf, CExpr.cup q) ∈ leavesFrom c 0) :
    B.port = 0 ∧ B.off + (ws.word X).length ≤ (portWordAt ws q).length ∧
      ∀ m < (ws.word X).length, (portWordAt ws q)[B.off + m]? = (portWordAt ws (X, B.rev))[m]? := by
  obtain ⟨h0, hk⟩ := occAt_cup_portOccs hB hcup
  exact ⟨h0, portOccs_bound ws X q _ hk, portOccs_getElem? ws X q _ hk⟩

end Path

end SymPlGH.Paper.Section14Record
