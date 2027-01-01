module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksDown

/-!
# The chains of a content composed with identities on ports (Lemma 14.40, (R3); Lemma 14.39(d))

Let the content of the face `fa` of a record `r` be replaced by a node whose expansion is the old content `X`
composed with the identities on a list of ports `Ws` (`Record.regroupRec`). The reading of `fa` is a list of items
with the ports `Record.readPorts` (the node of each item, read as its side reads it). When every occurrence of an old
node in a port of `Ws` is an occurrence in a port of the reading at the same places of the letters, and, for the old
nodes that occur in `X`, conversely, the new record has the chains of the old one (`Record.regroup_chains_of_ports`):
an occurrence in an identity goes to the side of the reading at its place, by one step of the new diagram; a step of
the old content of `fa` to a side of its reading becomes a band at the composite into an identity followed by a step
of the identity to that side. Every new occurrence of an old node lies on the run of an old occurrence at the image of
its letter (`Record.regroup_leafOcc_of_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat) in
/-- **The ports of the reading of a face**: the node of each item, read as its side reads it. -/
def Record.readPorts (r : Record) (f : ℕ) : List (ℕ × Bool) :=
  (Record.faceReading (r.faces.getD f ([], [], 0))).map fun it =>
    (Cat.flatAddr r.program it.node, Record.sideDual r it.key it.sideCode)

/-! ## The letters of a reading -/

section Slots

variable {r : Record}

theorem pLen_cons_rg (ws : WordProgram) (w : ℕ × Bool) (R : List (ℕ × Bool)) :
    Cat.pLen ws (w :: R) = Cat.plen ws w + Cat.pLen ws R := by
  simp [PlusCatalogue.pLen]

theorem pLen_nil_rg (ws : WordProgram) : Cat.pLen ws [] = 0 := by simp [PlusCatalogue.pLen]

/-- **The letter of a reading at a place of its ports.** -/
theorem readSlots_at (pt : RItem → ℕ × Bool) : ∀ (its : List RItem),
    (∀ it ∈ its, Cat.plen r.program (pt it) = Record.itemLen Cat r it.node) →
    ∀ (i : ℕ) (hi : i < its.length) (m : ℕ), m < Record.itemLen Cat r (its[i]).node →
    (its.flatMap fun it => (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k))[
      Cat.pLen r.program ((its.map pt).take i) + m]? = some ((its[i]).key, (its[i]).sideCode, m)
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | it :: rest, hpt, 0, _, m, hm => by
      simp only [List.flatMap_cons, List.map_cons, List.take_zero, pLen_nil_rg, Nat.zero_add,
        List.getElem_cons_zero] at hm ⊢
      rw [List.getElem?_append_left (by simpa using hm)]
      simp [hm]
  | it :: rest, hpt, i + 1, hi, m, hm => by
      have ih := readSlots_at pt rest (fun x hx => hpt x (List.mem_cons_of_mem _ hx)) i (by simpa using hi) m
        (by simpa using hm)
      simp only [List.flatMap_cons, List.map_cons, List.take_succ_cons, pLen_cons_rg,
        List.getElem_cons_succ] at ih ⊢
      rw [hpt it List.mem_cons_self, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show Record.itemLen Cat r it.node + Cat.pLen r.program (List.take i (List.map pt rest)) + m -
        Record.itemLen Cat r it.node = Cat.pLen r.program (List.take i (List.map pt rest)) + m by omega]
      exact ih

/-- **The place of a letter of a reading**: at an item, at a place of the ports. -/
theorem readSlots_inv (pt : RItem → ℕ × Bool) : ∀ (its : List RItem),
    (∀ it ∈ its, Cat.plen r.program (pt it) = Record.itemLen Cat r it.node) →
    ∀ (j κ c k : ℕ),
    (its.flatMap fun it => (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k))[j]? =
      some (κ, c, k) →
    ∃ i, ∃ hi : i < its.length, (its[i]).key = κ ∧ (its[i]).sideCode = c ∧ k < Record.itemLen Cat r (its[i]).node ∧
      j = Cat.pLen r.program ((its.map pt).take i) + k
  | [], _, j, κ, c, k, h => by simp at h
  | it :: rest, hpt, j, κ, c, k, h => by
      simp only [List.flatMap_cons] at h
      by_cases hj : j < Record.itemLen Cat r it.node
      · rw [List.getElem?_append_left (by simpa using hj)] at h
        simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨0, by simp, rfl, rfl, by simpa using hj, by simp [pLen_nil_rg]⟩
      · rw [List.getElem?_append_right (by simp; omega)] at h
        simp only [List.length_map, List.length_range] at h
        obtain ⟨i, hi, h1, h2, h3, h4⟩ := readSlots_inv pt rest (fun x hx => hpt x (List.mem_cons_of_mem _ hx)) _ κ c k h
        refine ⟨i + 1, by simpa using hi, by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
        simp only [List.map_cons, List.take_succ_cons, pLen_cons_rg]
        rw [hpt it List.mem_cons_self]
        omega

end Slots

/-! ## The identities on a list of ports -/

section Ids

theorem idPorts_leaf_mem (ws : WordProgram) : ∀ (Ws : List (ℕ × Bool)) (o i : ℕ) (hi : i < Ws.length),
    (o + i, CExpr.identity Ws[i]) ∈ leavesFrom (Cat.idPorts ws Ws) o
  | [], _, _, hi => absurd hi (by simp)
  | [w], o, 0, _ => by simp [PlusCatalogue.idPorts, leavesFrom]
  | [w], o, i + 1, hi => absurd hi (by simp)
  | w :: v :: ps, o, 0, _ => by
      simp [PlusCatalogue.idPorts, leavesFrom]
  | w :: v :: ps, o, i + 1, hi => by
      have ih := idPorts_leaf_mem ws (v :: ps) (o + 1) i (by simpa using hi)
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_append, leafCount]
      right
      rw [show o + (i + 1) = o + 1 + i by omega]
      simpa using ih

theorem idPorts_leaf_inv (ws : WordProgram) : ∀ (Ws : List (ℕ × Bool)) (o : ℕ), Ws ≠ [] →
    ∀ e ∈ leavesFrom (Cat.idPorts ws Ws) o, ∃ i, ∃ hi : i < Ws.length, e = (o + i, CExpr.identity Ws[i])
  | [], _, h, _, _ => absurd rfl h
  | [w], o, _, e, he => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
      exact ⟨0, by simp, by simpa using he⟩
  | w :: v :: ps, o, _, e, he => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_append, List.mem_singleton, leafCount] at he
      rcases he with rfl | he
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨i, hi, rfl⟩ := idPorts_leaf_inv ws (v :: ps) (o + 1) (List.cons_ne_nil _ _) e he
        exact ⟨i + 1, by simpa using hi, by simp; omega⟩

/-- **The letter of the source of the identities at a place of the ports.** -/
theorem idPorts_src_at (ws : WordProgram) : ∀ (Ws : List (ℕ × Bool)) (o i : ℕ) (hi : i < Ws.length) (m : ℕ),
    m < Cat.plen ws Ws[i] →
    (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Ws) o)[Cat.pLen ws (Ws.take i) + m]? = some ((o + i, m), false)
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | [w], o, 0, _, m, hm => by
      simp only [PlusCatalogue.idPorts, runSrc, List.take_zero, pLen_nil_rg, Nat.zero_add, lettersAt_getElem?]
      simp only [PlusCatalogue.plen, List.getElem_cons_zero] at hm
      simp [hm]
  | [w], o, i + 1, hi, _, _ => absurd hi (by simp)
  | w :: v :: ps, o, 0, _, m, hm => by
      simp only [PlusCatalogue.idPorts, runSrc, List.take_zero, pLen_nil_rg, Nat.zero_add]
      simp only [PlusCatalogue.plen, List.getElem_cons_zero] at hm
      rw [List.getElem?_append_left (by simp [lettersAt]; exact hm), lettersAt_getElem?]
      simp [hm]
  | w :: v :: ps, o, i + 1, hi, m, hm => by
      have ih := idPorts_src_at ws (v :: ps) (o + 1) i (by simpa using hi) m (by simpa using hm)
      simp only [PlusCatalogue.idPorts, runSrc, List.take_succ_cons, pLen_cons_rg, leafCount]
      rw [List.getElem?_append_right (by simp [lettersAt, PlusCatalogue.plen]; omega)]
      simp only [lettersAt, List.length_map, List.length_range]
      rw [show Cat.plen ws w + Cat.pLen ws (List.take i (v :: ps)) + m - (portWordAt (Cat.plusProgram ws) w).length =
        Cat.pLen ws (List.take i (v :: ps)) + m by simp only [PlusCatalogue.plen]; omega]
      rw [ih]
      simp; omega

theorem idPorts_tgt_at (ws : WordProgram) (Ws : List (ℕ × Bool)) (o i : ℕ) (hi : i < Ws.length) (m : ℕ)
    (hm : m < Cat.plen ws Ws[i]) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws Ws) o)[Cat.pLen ws (Ws.take i) + m]? = some ((o + i, m), false) := by
  rw [← PlusCatalogue.runSrc_idPorts]; exact idPorts_src_at ws Ws o i hi m hm

end Ids

/-! ## The content composed with identities -/

section Chains

variable {r : Record} {fa cn : ℕ} {Ws : List (ℕ × Bool)}

theorem regroupRec_faces_length : (r.regroupRec fa cn).faces.length = r.faces.length := by
  simp [Record.regroupRec]

theorem regroupRec_tag_self (hfa : fa < r.faces.length)
    (htag : Record.nodeTagged Cat K r cn = .comp (Record.tagF Cat K r fa) (Cat.idPorts r.program Ws)) :
    Record.tagF Cat K (r.regroupRec fa cn) fa = .comp (Record.tagF Cat K r fa) (Cat.idPorts r.program Ws) := by
  show Record.nodeTagged Cat K (r.regroupRec fa cn) (Record.faceContent (r.regroupRec fa cn) fa) = _
  rw [Record.regroupRec_content_self hfa]; exact htag

theorem regroupRec_tag_ne {f : ℕ} (hf : f ≠ fa) :
    Record.tagF Cat K (r.regroupRec fa cn) f = Record.tagF Cat K r f := by
  show Record.nodeTagged Cat K (r.regroupRec fa cn) (Record.faceContent (r.regroupRec fa cn) f) = _
  rw [Record.regroupRec_content_ne hf]; rfl

theorem regroup_joinSS {κ c k κ' c' k' : ℕ} (h : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) :
    Record.WJoin Cat K (r.regroupRec fa cn) (.side κ c k) (.side κ' c' k') := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rcases h2 with h | ⟨p, d, hp, h3, h4, h5⟩
  · exact .inl h
  · exact .inr ⟨p, d, hp, h3, h4, by rw [Record.regroupRec_readoutPairs]; exact h5⟩

/-- The ports of the reading of a face read the letters of the reading item by item. -/
theorem readPorts_plen
    (hItems : ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)), it.node < r.program.length) :
    ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)),
      Cat.plen r.program (Cat.flatAddr r.program it.node, Record.sideDual r it.key it.sideCode) =
        Record.itemLen Cat r it.node := by
  intro it hit
  rw [plen_eq Cat r.program, itemLen_eq_qLen (hItems it hit)]

theorem list_split_rg {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi]

theorem list_split_inv {α : Type} {l L R : List α} {w : α} (h : l = L ++ w :: R) :
    ∃ hi : L.length < l.length, l[L.length] = w ∧ L = l.take L.length := by
  subst h; simp

/-- **An item of the reading carries its occurrences as a side of the diagram.** -/
theorem regroup_item_block
    (hItems : ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)), it.node < r.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems r ∧ it.sideCode < 2) ∨
        (∃ d, (it.key, it.node, d) ∈ Record.readoutItems r ∧ it.sideCode = 2)))
    {q : ℕ} {it : RItem} (hit : it ∈ Record.faceReading (r.faces.getD fa ([], [], 0))) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program it.node, Record.sideDual r it.key it.sideCode)) :
    Record.WBlockAt Cat K r q (.side it.key it.sideCode kd.1 kd.2) := by
  obtain ⟨-, h⟩ := hItems it hit
  refine ⟨?_, it.node, ?_, by simpa using hk⟩
  · rcases h with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
    · exact .inl ⟨_, h1, h2⟩
    · exact .inr ⟨_, d, h1, h2⟩
  · rcases h with ⟨h1, -⟩ | ⟨d, h1, -⟩
    · exact .inl h1
    · exact .inr ⟨d, h1⟩

theorem occPos_lt_of_mem {ws : WordProgram} {Q : ℕ} {w kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) {p : ℕ} (hp : p < Cat.qLen ws Q) :
    Cat.occPos ws Q kd p < Cat.plen ws w := by
  have := occ_le Cat ws hk
  unfold PlusCatalogue.occPos; split <;> omega

variable (hfa : fa < r.faces.length)
  (htag : Record.nodeTagged Cat K r cn = .comp (Record.tagF Cat K r fa) (Cat.idPorts r.program Ws))
include hfa htag

/-- **An old occurrence is an occurrence of the new record.** -/
theorem regroup_block_fwd {q : ℕ} {B : WBlock} (h : Record.WBlockAt Cat K r q B) :
    Record.WBlockAt Cat K (r.regroupRec fa cn) q B := by
  cases B with
  | content f X =>
    obtain ⟨hf, ho⟩ := h
    refine ⟨by rw [regroupRec_faces_length]; exact hf, ?_⟩
    by_cases hff : f = fa
    · subst hff
      show OccAt _ (Record.tagF Cat K (r.regroupRec f cn) f) _ _
      rw [regroupRec_tag_self hfa htag]
      obtain ⟨e, he, h1⟩ := ho
      exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact .inl he, h1⟩
    · show OccAt _ (Record.tagF Cat K (r.regroupRec fa cn) f) _ _
      rw [regroupRec_tag_ne hff]; exact ho
  | side κ c off rev => exact h

/-- **An occurrence of the new record goes back to an old one**, chained to it: an occurrence in an identity to the
side of the reading at its place. -/
theorem regroup_block_back (hWs : Ws ≠ [])
    (hItems : ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)), it.node < r.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems r ∧ it.sideCode < 2) ∨
        (∃ d, (it.key, it.node, d) ∈ Record.readoutItems r ∧ it.sideCode = 2)))
    {q : ℕ} (hq : q < r.program.length)
    (hQR : PortMap Cat r.program (Cat.flatAddr r.program q) Ws (Record.readPorts Cat r fa)) {B : WBlock}
    (hB : Record.WBlockAt Cat K (r.regroupRec fa cn) q B) :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K (r.regroupRec fa cn) q B B₀ := by
  cases B with
  | side κ c off rev => exact ⟨.side κ c off rev, hB, Relation.EqvGen.refl _⟩
  | content f X' =>
    obtain ⟨hf, ho⟩ := hB
    rw [regroupRec_faces_length] at hf
    by_cases hff : f = fa
    · subst hff
      have ho' : OccAt (Cat.plusProgram r.program) (.comp (Record.tagF Cat K r f) (Cat.idPorts r.program Ws))
          (Cat.flatAddr r.program q) X' := by
        rw [← regroupRec_tag_self hfa htag]; exact ho
      obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := ho'
      simp only [leavesFrom, List.mem_append, Nat.zero_add] at he
      rcases he with he | he
      · exact ⟨.content f X', ⟨hf, e, he, h1, bp, hbp, h2, hkd⟩, Relation.EqvGen.refl _⟩
      · obtain ⟨i, hi, rfl⟩ := idPorts_leaf_inv r.program Ws _ hWs e he
        simp only [leafPorts, List.mem_singleton] at hbp
        subst hbp
        simp only at h1 h2 hkd
        obtain ⟨L₁, w₁, R₁, kd₁, hRP, hkd₁, hpos⟩ :=
          hQR (Ws.take i) Ws[i] (Ws.drop (i + 1)) _ (list_split_rg Ws i hi) hkd
        obtain ⟨hi', hw₁, hL₁⟩ := list_split_inv hRP
        have hlen : (Record.readPorts Cat r f).length =
            (Record.faceReading (r.faces.getD f ([], [], 0))).length := by simp [Record.readPorts]
        have hi'' : L₁.length < (Record.faceReading (r.faces.getD f ([], [], 0))).length := by
          rw [← hlen]; exact hi'
        have hmem : (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length] ∈
            Record.faceReading (r.faces.getD f ([], [], 0)) := List.getElem_mem _
        have hw : w₁ = (Cat.flatAddr r.program (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].node,
            Record.sideDual r (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].key
              (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].sideCode) := by
          rw [← hw₁]; simp [Record.readPorts]
        rw [hw] at hkd₁
        have hblk := regroup_item_block (K := K) hItems hmem hkd₁
        refine ⟨_, hblk, Relation.EqvGen.rel _ _ ⟨⟨by rw [regroupRec_faces_length]; exact hf, ho⟩, hblk, ?_⟩⟩
        refine wStep_content_side (by rw [regroupRec_faces_length]; exact hf) fun p hp => ?_
        have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by
          have := itemLen_eq_qLen (Cat := Cat) (r := r) hq
          exact (show p < Record.itemLen Cat r q from hp).trans_eq this
        refine ⟨Cat.pLen r.program (Ws.take i) + Cat.occPos r.program (Cat.flatAddr r.program q) (X'.off, X'.rev) p,
          false, ?_, ?_⟩
        · show (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K (r.regroupRec f cn) f) 0)[_]? =
            some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X' p, false)
          rw [regroupRec_tag_self hfa htag]
          simp only [runTgt]
          rw [idPorts_tgt_at r.program Ws _ i hi _ (occPos_lt_of_mem hkd hp')]
          simp only [blockLetter]
          rw [← h1, ← h2]
          simp [PlusCatalogue.occPos]
        · rw [Record.regroupRec_slots hfa, ← hpos p hp']
          have hpt := readPorts_plen (Cat := Cat) (r := r) (fa := f) (fun it hit => (hItems it hit).1)
          have hs := readSlots_at (Cat := Cat) (r := r) (fun it => (Cat.flatAddr r.program it.node,
            Record.sideDual r it.key it.sideCode)) _ hpt L₁.length hi'' (Cat.occPos r.program (Cat.flatAddr r.program q) kd₁ p)
            (by rw [← hpt _ hmem]; exact occPos_lt_of_mem hkd₁ hp')
          have e1 : (Record.faceReading (r.faces.getD f ([], [], 0))).map (fun it => (Cat.flatAddr r.program it.node,
            Record.sideDual r it.key it.sideCode)) = Record.readPorts Cat r f := rfl
          rw [e1, ← hL₁] at hs
          unfold Record.readingSlots
          rw [hs, ← occPos_eq_cat' (itemLen_eq_qLen (Cat := Cat) (r := r) hq)]
          rfl
    · refine ⟨.content f X', ⟨hf, ?_⟩, Relation.EqvGen.refl _⟩
      have := ho
      rw [show Record.nodeTagged Cat K (r.regroupRec fa cn) (Record.faceContent (r.regroupRec fa cn) f) =
        Record.tagF Cat K r f from regroupRec_tag_ne hff] at this
      exact this

/-- **A step of the old content of `fa` to a side of its reading**: a band at the composite into the identity at its
place, then a step of the identity to the side. -/
theorem regroup_tgt_step
    (hItems : ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)), it.node < r.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems r ∧ it.sideCode < 2) ∨
        (∃ d, (it.key, it.node, d) ∈ Record.readoutItems r ∧ it.sideCode = 2)))
    (hnode : ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₁, d) ∈ Record.readoutItems r) →
      ((κ, p₂) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₂, d) ∈ Record.readoutItems r) → p₁ = p₂)
    (hkeyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ, (Record.readingSlots Cat r fa)[j]? = some (κ, c, k) → j = b + k)
    {q : ℕ} (hq : q < r.program.length)
    (h_rq : (∃ B, OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) (Cat.flatAddr r.program q) B) →
      PortMap Cat r.program (Cat.flatAddr r.program q) (Record.readPorts Cat r fa) Ws)
    {B : OccBlock} {κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K r q (.content fa B)) (hS : Record.WBlockAt Cat K r q (.side κ c off rev))
    (hst : Record.WStep Cat K r q (.content fa B) (.side κ c off rev)) :
    Record.WChainLinked Cat K (r.regroupRec fa cn) q (.content fa B) (.side κ c off rev) := by
  have hB' := regroup_block_fwd hfa htag hB
  have hS' := regroup_block_fwd (cn := cn) hfa htag hS
  by_cases hpos : Record.itemLen Cat r q = 0
  · exact Relation.EqvGen.rel _ _ ⟨hB', hS', fun p hp => absurd (show p < Record.itemLen Cat r q from hp) (by omega)⟩
  have hlenq := itemLen_eq_qLen (Cat := Cat) (r := r) hq
  set its := Record.faceReading (r.faces.getD fa ([], [], 0)) with hits
  set pt : RItem → ℕ × Bool := fun it => (Cat.flatAddr r.program it.node, Record.sideDual r it.key it.sideCode)
    with hptd
  have hpt := readPorts_plen (Cat := Cat) (r := r) (fa := fa) (fun it hit => (hItems it hit).1)
  have hRP : Record.readPorts Cat r fa = its.map pt := rfl
  have hsl : Record.readingSlots Cat r fa = its.flatMap fun it =>
      (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k) := rfl
  -- the place of each letter of the step
  have hjs : ∀ p < Record.itemLen Cat r q, ∃ (j : ℕ) (b : Bool), (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[j]? =
      some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p, b) ∧
      (Record.readingSlots Cat r fa)[j]? = some (κ, c, occPos (Record.itemLen Cat r q) (off, rev) p) := by
    intro p hp
    obtain ⟨-, j, b, h1, h2⟩ := hst p hp
    exact ⟨j, b, h1, by rw [h2]; rfl⟩
  obtain ⟨j₀, -, -, hs₀⟩ := hjs 0 (by omega)
  rw [hsl] at hs₀
  obtain ⟨i', hi', hk', hc', -, hj₀⟩ := readSlots_inv pt its hpt _ _ _ _ hs₀
  obtain ⟨b, hb⟩ := hkeyed κ c
  have hb₀ := hb _ _ (by rw [hsl]; exact hs₀)
  have hplace : ∀ p < Record.itemLen Cat r q, ∀ (j : ℕ) (b' : Bool), (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[j]? =
      some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p, b') →
      (Record.readingSlots Cat r fa)[j]? = some (κ, c, occPos (Record.itemLen Cat r q) (off, rev) p) →
      j = Cat.pLen r.program ((its.map pt).take i') + occPos (Record.itemLen Cat r q) (off, rev) p := by
    intro p _ j b' _ h2
    have := hb _ _ h2
    omega
  -- the node of the side
  have hmem : its[i'] ∈ its := List.getElem_mem _
  obtain ⟨-, p', hp', hocc⟩ := hS
  have hnd : p' = its[i'].node := by
    obtain ⟨-, h⟩ := hItems _ hmem
    refine hnode κ p' _ hp' ?_
    rw [← hk']
    rcases h with ⟨h1, -⟩ | ⟨d, h1, -⟩
    · exact .inl h1
    · exact .inr ⟨d, h1⟩
  rw [hnd, ← hk', ← hc'] at hocc
  -- the identity at the place of the side
  obtain ⟨L', w', R', kd', hWs', hkd', hposq⟩ := h_rq ⟨B, hB.2⟩ ((its.map pt).take i') (pt its[i'])
    ((its.map pt).drop (i' + 1)) (off, rev) (by
      rw [hRP]
      have := list_split_rg (its.map pt) i' (by simpa using hi')
      simpa using this) hocc
  obtain ⟨hiW, hwW, hLW⟩ := list_split_inv hWs'
  set X := Record.tagF Cat K r fa with hX
  let BQ : OccBlock := ⟨leafCount X + L'.length, 0, kd'.1, kd'.2⟩
  have hBQ : Record.WBlockAt Cat K (r.regroupRec fa cn) q (.content fa BQ) := by
    refine ⟨by rw [regroupRec_faces_length]; exact hfa, ?_⟩
    show OccAt _ (Record.tagF Cat K (r.regroupRec fa cn) fa) _ _
    rw [regroupRec_tag_self hfa htag]
    refine ⟨(0 + leafCount X + L'.length, .identity Ws[L'.length]), ?_, by simp [BQ], (0, Ws[L'.length]),
      by simp [leafPorts], rfl, by rw [hwW]; exact hkd'⟩
    simp only [leavesFrom, List.mem_append]
    exact .inr (idPorts_leaf_mem r.program Ws _ _ hiW)
  have hoc : ∀ p < Record.itemLen Cat r q, occPos (Record.itemLen Cat r q) (off, rev) p =
      Cat.occPos r.program (Cat.flatAddr r.program q) (off, rev) p := fun p _ => occPos_eq_cat' hlenq _ _
  have hqp : ∀ p, p < Cat.qLen r.program (Cat.flatAddr r.program q) → p < Record.itemLen Cat r q := fun p hp => by
    rw [hlenq]; exact hp
  refine Relation.EqvGen.trans (WBlock.content fa B) (WBlock.content fa BQ) (WBlock.side κ c off rev)
    (Relation.EqvGen.rel (WBlock.content fa B) (WBlock.content fa BQ) ⟨hB', hBQ, rfl, ?_⟩)
    (Relation.EqvGen.rel (WBlock.content fa BQ) (WBlock.side κ c off rev) ⟨hBQ, hS', ?_⟩)
  · -- the band at the composite
    show ChainStep _ (Record.tagF Cat K (r.regroupRec fa cn) fa) _ _ _
    rw [regroupRec_tag_self hfa htag]
    refine .inr ⟨_, _, List.mem_cons_self, fun p hp => ?_⟩
    obtain ⟨j, b', h1, h2⟩ := hjs p (hqp p hp)
    have hj := hplace p (hqp p hp) j b' h1 h2
    refine ⟨j, by rw [List.getElem?_map]; exact (congrArg (Option.map Prod.fst) h1).trans rfl, ?_⟩
    rw [hj, hoc p (hqp p hp), ← hposq p hp, List.getElem?_map]
    show Option.map Prod.fst (runSrc (Cat.plusProgram r.program) (Cat.idPorts r.program Ws) (0 + leafCount X))[_]? = _
    have key := idPorts_src_at r.program Ws (0 + leafCount X) _ hiW _ (by rw [hwW]; exact occPos_lt_of_mem hkd' hp)
    rw [← hLW] at key
    rw [key]
    simp [BQ, blockLetter, PlusCatalogue.occPos] <;> rfl
  · -- the step of the identity to the side
    intro p hp
    have hp1 : p < Record.itemLen Cat r q := hp
    obtain ⟨j, b', h1, h2⟩ := hjs p hp1
    have hj := hplace p hp1 j b' h1 h2
    refine ⟨by rw [regroupRec_faces_length]; exact hfa, j, false, ?_, ?_⟩
    · show (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K (r.regroupRec fa cn) fa) 0)[j]? = _
      rw [regroupRec_tag_self hfa htag]
      simp only [runTgt]
      have hp2 : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by
        simp only [PlusCatalogue.qLen]; rw [← hlenq]; exact hp1
      have key := idPorts_tgt_at r.program Ws (0 + leafCount X) _ hiW _
        (by rw [hwW]; exact occPos_lt_of_mem hkd' hp2)
      rw [← hLW] at key
      rw [hj, hoc p hp1, ← hposq p hp2, key]
      simp [BQ, blockLetter, PlusCatalogue.occPos] <;> rfl
    · show (Record.readingSlots Cat (r.regroupRec fa cn) fa)[j]? = _
      rw [Record.regroupRec_slots hfa, h2]
      rfl

/-- **Every step of the old diagram goes into a chain of the new one.** -/
theorem regroup_step_fwd
    (hItems : ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)), it.node < r.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems r ∧ it.sideCode < 2) ∨
        (∃ d, (it.key, it.node, d) ∈ Record.readoutItems r ∧ it.sideCode = 2)))
    (hnode : ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₁, d) ∈ Record.readoutItems r) →
      ((κ, p₂) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₂, d) ∈ Record.readoutItems r) → p₁ = p₂)
    (hkeyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ, (Record.readingSlots Cat r fa)[j]? = some (κ, c, k) → j = b + k)
    {q : ℕ} (hq : q < r.program.length)
    (h_rq : (∃ B, OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) (Cat.flatAddr r.program q) B) →
      PortMap Cat r.program (Cat.flatAddr r.program q) (Record.readPorts Cat r fa) Ws)
    {B B' : WBlock} (hB : Record.WBlockAt Cat K r q B) (hB' : Record.WBlockAt Cat K r q B')
    (hs : Record.WStep Cat K r q B B') : Record.WChainLinked Cat K (r.regroupRec fa cn) q B B' := by
  have f1 := regroup_block_fwd (cn := cn) hfa htag hB
  have f2 := regroup_block_fwd (cn := cn) hfa htag hB'
  cases B with
  | content f X₁ =>
    cases B' with
    | content f' X₂ =>
      obtain ⟨rfl, hc⟩ := hs
      refine Relation.EqvGen.rel _ _ ⟨f1, f2, rfl, ?_⟩
      show ChainStep _ (Record.tagF Cat K (r.regroupRec fa cn) f) _ _ _
      by_cases hff : f = fa
      · subst hff; rw [regroupRec_tag_self hfa htag]; exact chainStep_compLeft hc
      · rw [regroupRec_tag_ne hff]; exact hc
    | side κ c off rev =>
      by_cases hff : f = fa
      · subst hff; exact regroup_tgt_step hfa htag hItems hnode hkeyed hq h_rq hB hB' hs
      · refine Relation.EqvGen.rel _ _ ⟨f1, f2, fun p hp => ?_⟩
        obtain ⟨hf, j, b, h1, h2⟩ := hs p hp
        refine ⟨by rw [regroupRec_faces_length]; exact hf, j, b, ?_, ?_⟩
        · show (runTgt _ (Record.tagF Cat K (r.regroupRec fa cn) f) 0)[j]? = _
          rw [regroupRec_tag_ne hff]; exact h1
        · show (Record.readingSlots Cat (r.regroupRec fa cn) f)[j]? = _
          rw [Record.regroupRec_slots hfa]; exact h2
  | side κ c off rev =>
    cases B' with
    | content f' X₂ => exact hs.elim
    | side κ' c' off' rev' =>
      exact Relation.EqvGen.rel _ _ ⟨f1, f2, fun p hp => regroup_joinSS (hs p hp)⟩

/-- **The chains of a content composed with identities on ports** (see the head of the file): the old nodes `Old`
have the port relations; at any other node two occurrences of the new record are the same. -/
theorem Record.regroup_chains_of_ports {Old : ℕ → Prop} (hWs : Ws ≠ [])
    (hItems : ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)), it.node < r.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems r ∧ it.sideCode < 2) ∨
        (∃ d, (it.key, it.node, d) ∈ Record.readoutItems r ∧ it.sideCode = 2)))
    (hnode : ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₁, d) ∈ Record.readoutItems r) →
      ((κ, p₂) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₂, d) ∈ Record.readoutItems r) → p₁ = p₂)
    (hkeyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ, (Record.readingSlots Cat r fa)[j]? = some (κ, c, k) → j = b + k)
    (hnew : ∀ q < r.program.length, ¬ Old q → ∀ B B', Record.WBlockAt Cat K (r.regroupRec fa cn) q B →
      Record.WBlockAt Cat K (r.regroupRec fa cn) q B' → B = B')
    (hQR : ∀ q < r.program.length, Old q →
      PortMap Cat r.program (Cat.flatAddr r.program q) Ws (Record.readPorts Cat r fa))
    (h_rq : ∀ q < r.program.length, Old q →
      (∃ B, OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) (Cat.flatAddr r.program q) B) →
      PortMap Cat r.program (Cat.flatAddr r.program q) (Record.readPorts Cat r fa) Ws)
    (hr : PlusRunInvW Cat K r) : Record.WRibbonsChain Cat K (r.regroupRec fa cn) := by
  intro q hq hsh hex B B' hB hB'
  have hq' : q < r.program.length := hq
  by_cases hO : Old q
  · obtain ⟨B₀, hB₀, h1⟩ := regroup_block_back hfa htag hWs hItems hq' (hQR q hq' hO) hB
    obtain ⟨B₀', hB₀', h2⟩ := regroup_block_back hfa htag hWs hItems hq' (hQR q hq' hO) hB'
    obtain ⟨p, x, hx⟩ := hex
    have hold : ∃ p y, Record.WOcc Cat K r q p y := by
      cases x with
      | side κ c k => exact ⟨p, .side κ c k, hx⟩
      | content f z =>
        obtain ⟨hf, hl⟩ := hx
        obtain ⟨hp, X', hX', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hl
        obtain ⟨B₁, hB₁, -⟩ := regroup_block_back hfa htag hWs hItems hq' (hQR q hq' hO)
          (B := .content f X') ⟨hf, hX'⟩
        refine ⟨p, _, wOcc_of_wBlockAt Cat K hq' hB₁ ?_⟩
        rw [itemLen_eq_qLen hq']; exact hp
    have hsh' : ¬ Record.SharedLeaf K r q := fun h => hsh ((Record.regroupRec_shared hfa q).mpr h)
    have hs := hr.chains q hq' hsh' hold B₀ B₀' hB₀ hB₀'
    have hm : Record.WChainLinked Cat K (r.regroupRec fa cn) q B₀ B₀' := by
      clear h1 h2 hB₀ hB₀'
      induction hs with
      | rel a b hab =>
        exact regroup_step_fwd hfa htag hItems hnode hkeyed hq' (h_rq q hq' hO) hab.1 hab.2.1 hab.2.2
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.symm _ _ h2))
  · rw [hnew q hq' hO B B' hB hB']
    exact Relation.EqvGen.refl _

/-- **Every new occurrence of an old node lies on the run of an old occurrence at the image of its letter**
(see the head of the file). -/
theorem Record.regroup_leafOcc_of_ports {Old : ℕ → Prop} {K₀ : ℕ} (hWs : Ws ≠ [])
    (hItems : ∀ it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)), it.node < r.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems r ∧ it.sideCode < 2) ∨
        (∃ d, (it.key, it.node, d) ∈ Record.readoutItems r ∧ it.sideCode = 2)))
    (hOld : ∀ q, Old q → q < r.program.length)
    (hQR : ∀ q < r.program.length, Old q →
      PortMap Cat r.program (Cat.flatAddr r.program q) Ws (Record.readPorts Cat r fa))
    (htgt : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      (Record.readingSlots Cat r fa).length) :
    ∀ q, Old q → ∀ p x, Record.WOcc Cat K (r.regroupRec fa cn) q p x →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y
        (cupBack fa fa 0 0 K₀ (regroupTr (Cat.plusProgram r.program) (Record.tagF Cat K r fa)
          (Cat.idPorts r.program Ws)) [] (Record.tgtF Cat K r fa) x) := by
  intro q hO p x hx
  have hq := hOld q hO
  cases x with
  | side κ c k =>
    refine ⟨.side κ c k, hx, ?_⟩
    simp only [cupBack, Nat.not_lt_zero, and_false, ite_false]
    exact Relation.EqvGen.refl _
  | content f z =>
    obtain ⟨hf, hl⟩ := hx
    rw [regroupRec_faces_length] at hf
    by_cases hff : f = fa
    · subst hff
      have hl' : OccLetter (Cat.plusProgram r.program) (.comp (Record.tagF Cat K r f) (Cat.idPorts r.program Ws))
          (Cat.flatAddr r.program q) p z := by
        rw [← regroupRec_tag_self hfa htag]; exact hl
      simp only [cupBack, ite_true]
      obtain ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩ := hl'
      simp only [leavesFrom, List.mem_append, Nat.zero_add] at he
      rcases he with he | he
      · have hlt := leavesFrom_lt_rg _ 0 e he
        rw [regroup_old (by simpa using hlt)]
        exact ⟨.content f _, ⟨hf, hp, e, he, bp, hbp, kd, hkd, rfl⟩, Relation.EqvGen.refl _⟩
      · obtain ⟨i, hi, rfl⟩ := idPorts_leaf_inv r.program Ws _ hWs e he
        simp only [leafPorts, List.mem_singleton] at hbp
        subst hbp
        simp only at hkd ⊢
        have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := hp
        obtain ⟨L₁, w₁, R₁, kd₁, hRP, hkd₁, hpos⟩ :=
          hQR q hq hO (Ws.take i) Ws[i] (Ws.drop (i + 1)) _ (list_split_rg Ws i hi) hkd
        obtain ⟨hi', hw₁, hL₁⟩ := list_split_inv hRP
        have hlen : (Record.readPorts Cat r f).length =
            (Record.faceReading (r.faces.getD f ([], [], 0))).length := by simp [Record.readPorts]
        have hi'' : L₁.length < (Record.faceReading (r.faces.getD f ([], [], 0))).length := by
          rw [← hlen]; exact hi'
        have hmem : (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length] ∈
            Record.faceReading (r.faces.getD f ([], [], 0)) := List.getElem_mem _
        have hw : w₁ = (Cat.flatAddr r.program (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].node,
            Record.sideDual r (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].key
              (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].sideCode) := by
          rw [← hw₁]; simp [Record.readPorts]
        rw [hw] at hkd₁
        have hblk := regroup_item_block (K := K) hItems hmem hkd₁
        set j := Cat.pLen r.program (Ws.take i) + Cat.occPos r.program (Cat.flatAddr r.program q) kd p with hj
        -- the letter of the side at the place
        have hpt := readPorts_plen (Cat := Cat) (r := r) (fa := f) (fun it hit => (hItems it hit).1)
        have hs := readSlots_at (Cat := Cat) (r := r) (fun it => (Cat.flatAddr r.program it.node,
          Record.sideDual r it.key it.sideCode)) _ hpt L₁.length hi'' (Cat.occPos r.program (Cat.flatAddr r.program q) kd₁ p)
          (by rw [← hpt _ hmem]; exact occPos_lt_of_mem hkd₁ hp')
        have e1 : (Record.faceReading (r.faces.getD f ([], [], 0))).map (fun it => (Cat.flatAddr r.program it.node,
          Record.sideDual r it.key it.sideCode)) = Record.readPorts Cat r f := rfl
        rw [e1, ← hL₁, hpos p hp'] at hs
        have hslot : (Record.readingSlots Cat r f)[j]? = some
            ((Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].key,
              (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].sideCode,
              occPos (Record.itemLen Cat r q) kd₁ p) := by
          unfold Record.readingSlots; rw [hs, ← occPos_eq_cat' (itemLen_eq_qLen (Cat := Cat) (r := r) hq)]
        have hjlt : j < (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length := by
          rw [htgt]; exact (List.getElem?_eq_some_iff.mp hslot).1
        -- the image of the letter
        have hsrc := idPorts_src_at r.program Ws (leafCount (Record.tagF Cat K r f)) i hi _ (occPos_lt_of_mem hkd hp')
        have hnd := idPorts_src_nodup Cat r.program (Cat.plusProgram r.program) Ws (leafCount (Record.tagF Cat K r f))
        have hjs : j < ((runSrc (Cat.plusProgram r.program) (Cat.idPorts r.program Ws)
            (leafCount (Record.tagF Cat K r f))).map Prod.fst).length := by
          simpa using (List.getElem?_eq_some_iff.mp hsrc).1
        have hidx : ((runSrc (Cat.plusProgram r.program) (Cat.idPorts r.program Ws)
            (leafCount (Record.tagF Cat K r f))).map Prod.fst).idxOf
              (leafCount (Record.tagF Cat K r f) + i, Cat.occPos r.program (Cat.flatAddr r.program q) kd p) = j := by
          have e : (leafCount (Record.tagF Cat K r f) + i, Cat.occPos r.program (Cat.flatAddr r.program q) kd p) =
              ((runSrc (Cat.plusProgram r.program) (Cat.idPorts r.program Ws)
                (leafCount (Record.tagF Cat K r f))).map Prod.fst)[j]'hjs := by
            simp only [List.getElem_map]
            have := (List.getElem?_eq_some_iff.mp hsrc).2
            rw [this]
          rw [e, hnd.idxOf_getElem]
        have hz : (leafCount (Record.tagF Cat K r f) + i, 0 + if kd.2 then kd.1 + ((Cat.plusProgram r.program).word
            (Cat.flatAddr r.program q)).length - 1 - p else kd.1 + p) =
            (leafCount (Record.tagF Cat K r f) + i, Cat.occPos r.program (Cat.flatAddr r.program q) kd p) := by
          simp [PlusCatalogue.occPos]
        rw [hz]
        unfold regroupTr
        rw [ite_cond_eq_false _ _ (by simp), hidx, List.getD_eq_getElem _ _ (by simpa using hjlt)]
        simp only [cupBackT]
        obtain ⟨hc, p'', hp'', ho⟩ := hblk
        refine ⟨.side (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].key
            (Record.faceReading (r.faces.getD f ([], [], 0)))[L₁.length].sideCode
            (occPos (Record.itemLen Cat r q) kd₁ p),
          ⟨?_, hc, p'', hp'', (kd₁.1, kd₁.2), ho, by simp [occPos]⟩,
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel (WPos.content f _) (WPos.side _ _ _)
          ⟨hf, j, ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[j]'hjlt).2, ?_, hslot⟩)⟩
        · rw [itemLen_eq_qLen hq]; exact hp
        · simp
    · refine ⟨.content f z, ⟨hf, ?_⟩, ?_⟩
      · have := hl
        rw [show Record.nodeTagged Cat K (r.regroupRec fa cn) (Record.faceContent (r.regroupRec fa cn) f) =
          Record.tagF Cat K r f from regroupRec_tag_ne hff] at this
        exact this
      · simp only [cupBack, hff, ite_false]
        exact Relation.EqvGen.refl _

end Chains

/-! ## The runs -/

namespace Record

variable {r : Record} {fa c' : ℕ} {Q : CExpr P.R.signature}

/-- **A content composed with identities keeps the runs of the diagram**, given the chains of the new record and, for
the old nodes `Old` (the letter nodes among them), the old occurrences of the leaves. -/
theorem regroup_runLink_old {K₀ : ℕ} {Old : ℕ → Prop} (hfa : fa < r.faces.length)
    (htag : Record.nodeTagged Cat K r c' = .comp (Record.tagF Cat K r fa) Q)
    (hQs : runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)) =
      runTgt (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)))
    (hQj : ∀ x y φ, ¬ RunJoins (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa)) x y φ)
    (hQl : ∀ e ∈ leavesFrom Q (leafCount (Record.tagF Cat K r fa)), ∀ x,
      (x ∈ (runSrc (Cat.plusProgram r.program) e.2 e.1).map Prod.fst ∨
        x ∈ (runTgt (Cat.plusProgram r.program) e.2 e.1).map Prod.fst) →
      x ∈ (runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).map Prod.fst)
    (hQn : ((runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).map Prod.fst).Nodup)
    (hlen : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      (runSrc (Cat.plusProgram r.program) Q (leafCount (Record.tagF Cat K r fa))).length)
    (hQt : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t)
    (tgtLen : ∀ f < r.faces.length,
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems r) (hK₀r : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r)
    (hK₀s : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ K₀)
    (oldLeaf : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → Old q)
    (chains : PlusRunInvW Cat K r → Record.WRibbonsChain Cat K (r.regroupRec fa c'))
    (leafOcc : PlusRunInvW Cat K r → ∀ q, Old q → ∀ p x, Record.WOcc Cat K (r.regroupRec fa c') q p x →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y
        (cupBack fa fa 0 0 K₀ (regroupTr (Cat.plusProgram r.program) (Record.tagF Cat K r fa) Q) []
          (Record.tgtF Cat K r fa) x)) :
    Record.RunLink Cat K r (r.regroupRec fa c') := by
  have H := cupSub_regroup (K := K) hfa htag hQs hQj hQl hQn hlen hQt tgtLen hK₀c hK₀r hK₀s
  exact Record.RunLink.transfer fun hr => ⟨_, _, _, _, H.runTransfer hr (Old := Old) (chains hr)
    oldLeaf (fun _ _ hq => hq) (fun _ _ => rfl) (fun q _ => regroupRec_shared hfa q) (leafOcc hr)⟩

end Record

end SymPlGH.Paper.Section14Record
