module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts

/-!
# An empty moved stretch, read on the record (proof of Theorem 14.10, `Clearing`)

Every hanging tree without corner leaves has a piece (`Record.StretchPieces`) when the trees are in normal form; the
clearing of a vertex whose tree is in normal form keeps this, its chains without corner leaf having a piece
(`clearVertex_stretchPieces`), and so do the passes and the relisting (`passAuto_stretchPieces`,
`relistAuto_stretchPieces`). For a record describing an unmarked state, with this property, the moved stretch of a corner `k` of
the state has an empty word exactly when the stretch of the record at `e k` is empty (`intervalWord_nil_iff`), and
then the stretch of the state is empty too (`fringes_nil_of_passFz`): a hanging tree in normal form without corner
leaves has a piece, and the strings of the program are not empty.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-! ## Hanging trees with pieces -/

/-- **Every hanging tree without corner leaves has a piece.** -/
def Record.StretchPieces (r : Record) : Prop :=
  ∀ s ∈ r.stretches, ∀ t ∈ s.2, t.2.cornerNames = [] → t.2.pieces ≠ []

theorem Record.TreesNormal.stretchPieces {r : Record} (hN : r.TreesNormal) : r.StretchPieces :=
  fun s hs t ht hc => RTree.pieces_ne_of_normal t.2 (hN.2 s hs t ht) hc

mutual
/-- **A chain of the clearing without corner leaf has a piece**, below a stack or when the tree has no empty equality
tensor. -/
theorem RTree.bare_pieces : ∀ (t : RTree) (acc : Option ℕ) (s : BState), (acc.isSome ∨ t.emptyEqs = 0) →
    ∀ c ∈ (t.bare acc s).1, c.cornerNames = [] → c.pieces ≠ []
  | .equality .nil, none, s, h => by simp [RTree.emptyEqs] at h
  | .equality .nil, some P, s, _ => by
    intro c hc _
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.pieces]
  | .equality (.cons t rest), acc, s, h => by
    have := RForest.bare_pieces (.cons t rest) acc s (by simpa only [RTree.emptyEqs] using h)
    simpa only [RTree.bare] using this
  | .crossing _ p inv c, acc, s, _ => by
    have := RTree.bare_pieces c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) (.inl rfl)
    simpa only [RTree.bare] using this
  | .readout _ _ _ _, none, s, _ => by
    intro c hc _
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.pieces]
  | .readout _ _ _ _, some P, s, _ => by
    intro c hc _
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.pieces]
  | .corner _, none, s, _ => by
    intro c hc hcn
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.cornerNames] at hcn
  | .corner _, some P, s, _ => by
    intro c hc _
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.pieces]

/-- The chains of a forest without corner leaf have pieces. -/
theorem RForest.bare_pieces : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), (acc.isSome ∨ cs.emptyEqs = 0) →
    ∀ c ∈ (cs.bare acc s).1, c.cornerNames = [] → c.pieces ≠ []
  | .nil, acc, s, _ => by simp [RForest.bare]
  | .cons t rest, acc, s, h => by
    rw [RForest.bare_cons]
    intro c hc
    have h₁ : acc.isSome ∨ t.emptyEqs = 0 := h.imp id fun h' => by simp only [RForest.emptyEqs] at h'; omega
    have h₂ : acc.isSome ∨ rest.emptyEqs = 0 := h.imp id fun h' => by simp only [RForest.emptyEqs] at h'; omega
    rcases List.mem_append.mp hc with hc | hc
    · exact RTree.bare_pieces t acc s h₁ c hc
    · exact RForest.bare_pieces rest acc _ h₂ c hc
end

/-- A tree of a looked-up stretch lies in a stretch of the list. -/
theorem lookup_getD_mem {ss : List (ℕ × List (Bool × RTree))} {i : ℕ} {t : Bool × RTree}
    (ht : t ∈ (ss.lookup i).getD []) : ∃ s₀ ∈ ss, t ∈ s₀.2 := by
  cases hl : ss.lookup i with
  | none => simp [hl] at ht
  | some l =>
    simp only [hl, Option.getD_some] at ht
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
    exact ⟨(i, l), by rw [e]; simp, ht⟩

/-- A tree of a stretch after appending lies in an old stretch or among the appended trees. -/
theorem appendStretch_mem {ss : List (ℕ × List (Bool × RTree))} {i : ℕ} {more : List (Bool × RTree)} :
    ∀ s ∈ appendStretch ss i more, ∀ t ∈ s.2, (∃ s₀ ∈ ss, t ∈ s₀.2) ∨ t ∈ more := by
  intro s hs t ht
  unfold appendStretch at hs
  split_ifs at hs with h₁ h₂
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    rw [List.getElem_modify] at ht
    split_ifs at ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact .inl ⟨_, List.getElem_mem (by simpa using hj), ht⟩
      · exact .inr ht
    · exact .inl ⟨_, List.getElem_mem (by simpa using hj), ht⟩
  · exact .inl ⟨s, hs, ht⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact .inl ⟨s, hs, ht⟩
    · simp only [List.mem_singleton] at hs
      subst hs
      exact .inr ht

/-- A tree of a stretch after a move lies in an old stretch. -/
theorem moveStretch_mem {ss : List (ℕ × List (Bool × RTree))} {src dst : ℕ} :
    ∀ s ∈ moveStretch ss src dst, ∀ t ∈ s.2, ∃ s₀ ∈ ss, t ∈ s₀.2 := by
  intro s hs t ht
  unfold moveStretch at hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    simp only at ht
    split_ifs at ht with h₁ h₂
    · simp at ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact ⟨s₀, hs₀, ht⟩
      · exact lookup_getD_mem ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact ⟨s₀, hs₀, ht⟩
      · simp at ht
  · split_ifs at hs
    · simp at hs
    · simp only [List.mem_singleton] at hs
      subst hs
      exact lookup_getD_mem ht

/-- **The clearing of a vertex whose tree is in normal form keeps the pieces of the hanging trees.** -/
theorem clearVertex_stretchPieces {r : Record} {x : ℕ} (hP : r.StretchPieces)
    (hhub : ∀ hi : r.hubIndex x < r.vertexTrees.length, (r.vertexTrees[r.hubIndex x]'hi).2.Normal) :
    (r.clearVertex x).StretchPieces := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; exact hP
  | some val =>
    obtain ⟨ρ, ch, gp, ws⟩ := val
    obtain ⟨hi, -, hch, -⟩ := Record.clearData_some hd
    obtain ⟨-, hst, -⟩ := Record.clearVertex_some hd
    intro s hs t ht hc
    rw [hst] at hs
    rcases appendStretch_mem s hs t ht with ⟨s₀, hs₀, ht₀⟩ | ht'
    · exact hP s₀ hs₀ t ht₀ hc
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht'
      have hg' : g ∈ ch := by
        rw [← List.takeWhile_append_dropWhile (p := fun t => t.cornerNames.isEmpty) (l := ch)]
        exact List.mem_append_left _ hg
      rw [hch] at hg'
      refine RTree.bare_pieces _ none _ (.inr ?_) g hg' hc
      rw [(rerootAt_counts _ _ _ _ _).2.2.2]
      exact (hhub hi).emptyEqs

/-- **The pass keeps the pieces of the hanging trees.** -/
theorem passRec_stretchPieces {r : Record} (k : ℕ) (hP : r.StretchPieces) : (r.passRec k).StretchPieces := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h]; exact hP
  · intro s hs t ht hc
    rw [passRec_stretches h] at hs
    obtain ⟨s₀, hs₀, ht₀⟩ := moveStretch_mem s hs t ht
    exact hP s₀ hs₀ t ht₀ hc

section Ops

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The pass at the face of `i`, either listing, keeps the pieces of the hanging trees.** -/
theorem passAuto_stretchPieces {r : Record} (k i : ℕ) (hP : r.StretchPieces) : (r.passAuto ops k i).StretchPieces := by
  unfold Record.passAuto
  split
  · exact passRec_stretchPieces k hP
  · exact passRec_stretchPieces (r := r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))) k hP

/-- **The relisting keeps the pieces of the hanging trees.** -/
theorem relistAuto_stretchPieces {r : Record} (fi j : ℕ) (hP : r.StretchPieces) :
    (r.relistAuto ops fi j).StretchPieces := by
  unfold Record.relistAuto
  split
  · exact hP
  · exact hP

end Ops

/-- A tree of a stretch of a record lies in a stretch of the list of stretches. -/
theorem stretchOf_mem_stretches {r : Record} {i : ℕ} {t : Bool × RTree} (ht : t ∈ r.stretchOf i) :
    ∃ s ∈ r.stretches, t ∈ s.2 := by
  unfold Record.stretchOf at ht
  cases hl : r.stretches.lookup i with
  | none => simp [hl] at ht
  | some l =>
    simp only [hl, Option.getD_some] at ht
    have hm : (i, l) ∈ r.stretches := by
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      rw [e]; simp
    exact ⟨(i, l), hm, ht⟩

/-- A piece below the program has a nonempty string. -/
theorem pieceWord_ne_nil {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {x : ℕ × Bool}
    (hx : x.1 < ws.length) : pieceWord ws x ≠ [] := by
  intro h
  have hl : (pieceWord ws x).length = (ws.word x.1).length := by
    obtain ⟨p, b⟩ := x
    cases b <;> simp [pieceWord, crossWord, length_dualWord']
  rw [h, List.length_nil, eq_comm, List.length_eq_zero_iff] at hl
  exact hne _ hx hl

section Stretch

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st)
include hD

/-- The stretch of the state at `L k` matches the stretch of the record at `e k`. -/
theorem stretch_forall₂ (k : Dt) :
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes (st.S.left k)) (r.passFz (e k).val) := by
  have h := hD.2.1.2.2.2.2.2.2.1 (st.S.left k)
  unfold Record.passFz Record.stretchOf
  rw [spot_L hD]
  exact h

/-- **An empty stretch of the record is an empty stretch of the state.** -/
theorem fringes_nil_of_passFz {k : Dt} (h : r.passFz (e k).val = []) : st.fringes (st.S.left k) = [] := by
  have h₂ := stretch_forall₂ hD k
  rw [h] at h₂
  exact List.forall₂_nil_right_iff.mp h₂

/-- **A nonempty stretch of the record has a nonempty word on the state**, when the hanging trees of the record are
without corner leaves have pieces. -/
theorem intervalWord_ne_of_passFz (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)
    (hP : r.StretchPieces) {k : Dt} (h : r.passFz (e k).val ≠ []) :
    intervalWord Kt (st.fringes (st.S.left k)) ≠ [] := by
  have hfr : ∀ f ∈ st.fringes (st.S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = st.legWord f.2.legs :=
    fun f hf => ⟨(hu.fringe_ok _ f hf).2.1, (hu.fringe_ok _ f hf).2.2.1⟩
  rw [spot_word_eq hD hS hfr]
  have h₂ := stretch_forall₂ hD k
  have hmem : ∀ g ∈ r.passFz (e k).val, g.2.cornerNames = [] → g.2.pieces ≠ [] := fun g hg => by
    obtain ⟨s, hs, hgs⟩ := stretchOf_mem_stretches hg
    exact hP s hs g hgs
  have hbelow := passPieces_below (k := (e k).val) hS
  obtain ⟨g, gs', hq⟩ := List.exists_cons_of_ne_nil h
  rw [hq] at h₂ hmem hbelow ⊢
  obtain ⟨f, fs, hfg, -, hfs⟩ := List.forall₂_cons_right_iff.mp h₂
  have hc : g.2.cornerNames = [] := by
    rw [← RTree.leaves_toCTree r.program nm, ← hfg.2.1.leaves]
    exact (hu.fringe_ok _ f (by rw [hfs]; exact List.mem_cons_self)).1
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
    (hmem g List.mem_cons_self hc)
  have hxI : x ∈ intervalPieces (g :: gs') := by
    simp only [intervalPieces, List.flatMap_cons, List.mem_append]
    exact Or.inl hx
  intro hw
  have hpw := pieceWord_ne_nil hS.wordsNonempty (hbelow x hxI)
  apply hpw
  have hsub : pieceWord r.program x ⊆ piecesWord r.program (intervalPieces (g :: gs')) := by
    intro a ha
    exact List.mem_flatMap.mpr ⟨x, hxI, ha⟩
  rw [hw] at hsub
  exact List.eq_nil_of_subset_nil hsub

/-- **The word of the moved stretch of the state is empty exactly when the stretch of the record is empty.** -/
theorem intervalWord_nil_iff (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)
    (hP : r.StretchPieces) (k : Dt) :
    intervalWord Kt (st.fringes (st.S.left k)) = [] ↔ r.passFz (e k).val = [] := by
  constructor
  · intro hw
    by_contra h
    exact intervalWord_ne_of_passFz hD hu hS hP h hw
  · intro h
    rw [fringes_nil_of_passFz hD h]
    rfl

end Stretch

end SymPlGH.Paper.Section14Record
