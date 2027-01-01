module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFace
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The contents after the clearing of a vertex (proof of Theorem 14.10, `Clearing`; Lemma 14.23, `Boxes`)

The program of the clearing writes strings of the listed letters, none empty (`bare_progOK`). The reading of a face
after the clearing spells the atoms of its slots against the order of its darts (`face_atoms`); their old atoms read
its old reading, and their cups are the cups the clearing places in its content. So the content of every face, with
its cups placed, has the letters of its new reading (`clearVertex_contentWord`) and target items standing at the items
of its new reading (`clearVertex_contentItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped List

/-! ## The program of the clearing -/

/-- **A program of strings of the listed letters, none empty.** -/
def CvProgOK (letters : List ℕ) (ws : WordProgram) : Prop :=
  ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p) ∧ ws.word p ≠ []

theorem CvProgOK.snoc {letters : List ℕ} {ws : WordProgram} (h : CvProgOK letters ws) {n : WordNode ℕ ℕ}
    (hn : MagicBlocks.OnWord letters (n.read ws.word) ∧ n.read ws.word ≠ []) : CvProgOK letters (ws ++ [n]) := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  by_cases hp' : p < ws.length
  · rw [WordProgram.word_append ws _ hp']; exact h p hp'
  · obtain rfl : p = ws.length := by omega
    rw [Section14Record.word_snoc]; exact hn

theorem CvProgOK.dual {letters : List ℕ} {ws : WordProgram} (h : CvProgOK letters ws) {x : ℕ} (hx : x < ws.length) :
    CvProgOK letters (ws ++ [.dual x]) :=
  h.snoc ⟨MapClosure.onWord_dual (h x hx).1, by
    simpa [WordNode.read, WordNode.dualWord] using (h x hx).2⟩

theorem CvProgOK.cat {letters : List ℕ} {ws : WordProgram} (h : CvProgOK letters ws) {x y : ℕ} (hx : x < ws.length)
    (hy : y < ws.length) : CvProgOK letters (ws ++ [.cat x y]) :=
  h.snoc ⟨fun a ha => by
    simp only [WordNode.read, List.mem_append] at ha
    rcases ha with ha | ha
    · exact (h x hx).1 a ha
    · exact (h y hy).1 a ha, by simp [WordNode.read, (h x hx).2]⟩

theorem CvProgOK.pushNode {letters : List ℕ} {ws : WordProgram} (h : CvProgOK letters ws) (acc : Option ℕ) {p : ℕ}
    (inv : Bool) (hp : p < ws.length) (hacc : ∀ P, acc = some P → P < ws.length) :
    CvProgOK letters (Section14Record.pushNode ws acc p inv).2 := by
  rcases acc with _ | P <;> cases inv
  · exact h
  · exact h.dual hp
  · exact h.cat hp (hacc P rfl)
  · have h₁ := h.dual hp
    have := h₁.cat (x := ws.length) (y := P) (by simp) (by have := hacc P rfl; simp; omega)
    simpa [Section14Record.pushNode] using this

theorem CvProgOK.absorb {letters : List ℕ} {ws : WordProgram} (h : CvProgOK letters ws) {P z : ℕ} (hP : P < ws.length)
    (hz : z < ws.length) : CvProgOK letters (ws ++ absorbNodes ws P z false) := by
  have h₁ := h.dual hP
  have h₂ := h₁.cat (x := ws.length) (y := z) (by simp) (by simp; omega)
  have h₃ := h₂.cat (x := ws.length + 1) (y := P) (by simp) (by simp; omega)
  simpa [absorbNodes] using h₃

mutual
theorem RTree.bare_progOK {letters : List ℕ} : ∀ (t : RTree) (acc : Option ℕ) (s : BState), CvProgOK letters s.1 →
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    CvProgOK letters (t.bare acc s).2.1
  | .equality .nil, none, _, h, _, _, _ => h
  | .equality .nil, some _, _, h, _, _, _ => h
  | .equality (.cons t rest), acc, s, h, hB, hn, hacc => by
    rw [RTree.bare_equality_cons]; exact RForest.bare_progOK (.cons t rest) acc s h hB hn hacc
  | .crossing _ p inv c, acc, s, h, hB, hn, hacc => by
    obtain ⟨⟨more, hmore⟩, hB₁, hlt, -, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (Section14Record.pushNode s.1 acc p inv).2.length := by rw [hmore]; simp
    rw [RTree.bare_crossing]
    exact RTree.bare_progOK c _ ((Section14Record.pushNode s.1 acc p inv).2, s.2) (h.pushNode acc inv hn.1 hacc)
      hB₁ (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
  | .readout _ _ _ _, none, _, h, _, _, _ => h
  | .readout _ _ z _, some P, s, h, _, hn, hacc => by
    simpa [RTree.bare] using h.absorb (hacc P rfl) (show z < s.1.length from hn)
  | .corner _, none, _, h, _, _, _ => h
  | .corner _, some _, _, h, _, _, _ => h

theorem RForest.bare_progOK {letters : List ℕ} : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    CvProgOK letters s.1 → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    CvProgOK letters (cs.bare acc s).2.1
  | .nil, _, _, h, _, _, _ => h
  | .cons t rest, acc, s, h, hB, hn, hacc => by
    obtain ⟨hB₁, ⟨m₁, hm₁⟩, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    rw [RForest.bare_cons]
    exact RForest.bare_progOK rest acc _ (RTree.bare_progOK t acc s h hB hn.1 hacc) hB₁
      (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega)
end

/-! ## The cups of the cleared tree -/

theorem Cupped.gap_of_cupA : ∀ {A : List CAtom}, Cupped A → ∀ {P : ℕ}, CAtom.cupA P ∈ A → CAtom.gapM (some P) ∈ A
  | _, .nil, _, h => by simp at h
  | _, .old _ _ _ hc, P, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (hc.gap_of_cupA h)
  | _, .corner _ _ hc, P, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (hc.gap_of_cupA h)
  | _, .gapNone _ hc, P, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (hc.gap_of_cupA h)
  | _, .cup Q _ hc, P, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h
    · cases h; simp
    · cases h
    · cases h
    · simp [hc.gap_of_cupA h]

theorem TA.gap_of_gapM {ws : WordProgram} : ∀ {T : List CTok} {A : List CAtom}, TA ws T A →
    ∀ {g : Option ℕ}, CAtom.gapM g ∈ A → CTok.gap g ∈ T
  | _, _, .nil, _, h => by simp at h
  | _, _, .item it ch T A _ hl h₁, g, h => by
    rcases List.mem_append.mp h with h | h
    · exact absurd (hl _ h) (by simp [CAtom.IsLetter])
    · exact List.mem_cons_of_mem _ (h₁.gap_of_gapM h)
  | _, _, .corner c T A h₁, g, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (h₁.gap_of_gapM h)
  | _, _, .gap g' T A h₁, g, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h₁.gap_of_gapM h)

theorem toks_no_gap (c : RTree) (g : Option ℕ) : CTok.gap g ∉ c.toks := by
  intro h
  rw [RTree.toks_oatoms] at h
  obtain ⟨a, ha, he⟩ := List.mem_map.mp h
  have hk := RTree.oatoms_kept c a ha
  cases a <;> simp_all [atomTok, CAtom.kept]

theorem chainToks_gaps : ∀ (ch : List RTree) (gp : List (Option ℕ)) {g : Option ℕ}, CTok.gap g ∈ chainToks ch gp →
    g ∈ gp
  | [], _, _, h => by simp [chainToks] at h
  | [c], _, g, h => absurd h (by rw [chainToks]; exact toks_no_gap c g)
  | c :: c' :: cs, g' :: gs, g, h => by
    simp only [chainToks, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact absurd h (toks_no_gap c g)
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (chainToks_gaps (c' :: cs) gs h)
  | c :: c' :: cs, [], g, h => by
    simp only [chainToks, List.mem_append] at h
    rcases h with h | h
    · exact absurd h (toks_no_gap c g)
    · exact chainToks_gaps (c' :: cs) [] h

/-! ## The atoms of a face -/

/-- **The atoms of a face after the clearing**: those of its slots, against the order of its darts. -/
def Record.faceAtoms (r : Record) (x : ℕ) (secs : List (List CTok)) (secA : List (List CAtom))
    (f : List ℕ × List (List RItem) × ℕ) : List CAtom :=
  (faceSlots f).reverse.flatMap (r.slotAtoms x secs secA)

theorem length_itemWord_S (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  rw [itemWord_eq_S, length_itemWordS]

theorem cvItemsLetters_eq (ws : WordProgram) (L : List RItem) :
    itemsLetters ws L = (L.map fun it => (ws.word it.node).length).sum := rfl

section Face

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  {r'' : Record} (htr : r''.rtrees = (r.clearBase x ch gp ws).rtrees) (hp : r''.program = ws)
  {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))

theorem cvFlatMap_letters {r'' : Record} {ws : WordProgram} (hp : r''.program = ws) (L : List RItem) :
    (L.flatMap r''.itemWord).length = itemsLetters ws L := by
  induction L with
  | nil => rfl
  | cons it L ih =>
    simp only [List.flatMap_cons, List.length_append, ih, length_itemWord_S, hp]
    simp [itemsLetters, List.sum_cons]

include hs hS hd htr hp hm hx in
/-- **The atoms of a face**: its new reading spells them, the cups stand at their gaps, they have no corner, their old
atoms read its old reading item by item, and their cups are the cups the clearing places in its content. -/
theorem face_atoms {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (c : ℕ) :
    Spell ws r''.itemWord (Record.faceReading (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f, c))
        (r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f) ∧
      Cupped (r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f) ∧
      (∀ a ∈ r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f,
        a.isCorner = false) ∧
      List.Forall₂ (fun (a : CAtom) (it : RItem) => CAtom.word ws a = r.itemWord it)
        (cleanA (r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f))
        (Record.faceReading f) ∧
      atomCups ws (r.faceAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) f) 0 =
        clearFaceCups r ws x (splitCorners (chainToks ch gp)) f := by
  have hsl := fun q (hq : q ∈ (faceSlots f).reverse) => slot_atoms hs hS hd htr hp hm hx hf (List.mem_reverse.mp hq)
  have hread : Record.faceReading (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f, c) =
      (faceSlots f).reverse.flatMap fun q => clearEntry r x (splitCorners (chainToks ch gp)) q.1.1 q.1.2 q.2 := by
    simp [Record.faceReading, clearEntries, List.flatMap_def, List.map_reverse]
  have hold : Record.faceReading f = (faceSlots f).reverse.flatMap Prod.snd := by
    rw [Record.faceReading, ← faceSlots_snd (hS.facesNodup.2.2 f hf), List.flatMap_def, List.map_reverse]
  rw [hread, hold, clearFaceCups]
  unfold Record.faceAtoms
  generalize (faceSlots f).reverse = L at hsl ⊢
  induction L with
  | nil => exact ⟨.nil, .nil, by simp, by simp [cleanA], by simp [atomCups, runCups]⟩
  | cons q L ih =>
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hsl q List.mem_cons_self
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := ih fun q' hq' => hsl q' (List.mem_cons_of_mem _ hq')
    simp only [List.flatMap_cons]
    refine ⟨a₁.append b₁, a₂.append b₂, fun a ha => ?_, ?_, ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact a₃ a ha
      · exact b₃ a ha
    · rw [cleanA_append]; exact List.rel_append a₄ b₄
    · rw [atomCups_append, a₅, Nat.zero_add, ← Nat.zero_add (atomsWord ws _).length, b₂.atomCups_shift ws, b₅,
        runCups, a₁.atomsWord_eq, cvFlatMap_letters hp]
      congr 1
      exact List.map_congr_left fun c _ => by simp [Nat.add_comm]

end Face

end SymPlGH.Paper.Section14Record
