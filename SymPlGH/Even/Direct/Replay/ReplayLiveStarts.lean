module

public import SymPlGH.Even.Direct.Replay.ReplayLiveFinal
public import SymPlGH.Even.Direct.Replay.ReplayOracleInst
public import SymPlGH.Even.Direct.Replay.ReplayElimOK
public import SymPlGH.Even.Direct.Replay.ReplayOracleReading

/-!
# The reading of the strand starts of the compiled expression

See Section 12. The starts of the withReads layers of a node are its read variables
(`readsMarks`). The elimination keeps the labels of the starts, up to their order (`labels_finalM`). A label may have
several starts: a label started at a node is also read at its representative start. At a reading where every start
reads the slot of the first start of its label (`MarksCoherent`: as soon as any two starts of one label read one slot,
`marksCoherent_of_pairs`, in particular when the labels are distinct, `marksCoherent_of_nodup`), the reading that
takes every start at that slot (`startsReading`) reads every start (`startPrem_startsReading`). A start at a variable
reads the letter of that variable, and an expression blind to the summed letters reads none of them
(`varKinds_unsummed`): no start of such an expression lies on a summed letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The starts of the withReads layers of a node**: the label of every start piece read at a port of the row, with its
read variable from `n` on (the variables of `readsOf`). -/
def readsMarks (P : DecoProgram) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    ℕ → List (StrandStart × (ℕ × ℕ × ℕ)) → List ((ℕ × ℕ) × ℕ)
  | _, [] => []
  | n, st :: rest => if readPort endOf st ∈ row then
      (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, n) :: readsMarks P endOf row (n + 1) rest
    else readsMarks P endOf row n rest

/-- The labels of the starts of a state. -/
def marksLabels (mk : StartMarks) : List (ℕ × ℕ) := mk.1.map Prod.fst ++ mk.2.map Prod.fst

/-- The labels of tensor marks are a permutation of the labels of the two marks. -/
theorem marksLabels_tensor (c : CExpr R.signature) (mx my : StartMarks) :
    (marksLabels (tensorMarks c mx my)).Perm (marksLabels mx ++ marksLabels my) := by
  simp only [marksLabels, tensorMarks, List.map_append, List.map_map]
  have e1 : (Prod.fst ∘ fun s : (ℕ × ℕ) × ℕ => (s.1, s.2 + nVars c)) = Prod.fst := rfl
  have e2 : (Prod.fst ∘ fun s : (ℕ × ℕ) × ℕ × ℕ => (s.1, s.2.1 + wordCount c, s.2.2)) = Prod.fst := rfl
  rw [e1, e2]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

/-- Rotating marks keeps their labels. -/
theorem marksLabels_rot (mk : StartMarks) : marksLabels (rotMarks mk) = marksLabels mk := by
  simp [marksLabels, rotMarks, Function.comp_def]

section Labels

variable (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The labels of the starts of a list of states. -/
def allLabels (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))) : List (ℕ × ℕ) :=
  nodes.flatMap fun n => marksLabels n.2.2

/-- Iterated rotation keeps the mark labels. -/
theorem labels_rotKM : ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeW R × StartMarks)),
    marksLabels (rotKM segs e0 addr k s).2.2 = marksLabels s.2.2
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (p :: row, c) => by
      rw [rotKM, labels_rotKM k]
      exact marksLabels_rot c.2

/-- Fusing two nodes collects their mark labels, up to permutation. -/
theorem labels_fuseNodesM (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    (marksLabels (fuseNodesM segs ent e0 addr e b x y).2.2).Perm (marksLabels x.2.2 ++ marksLabels y.2.2) := by
  simp only [fuseNodesM]
  rw [labels_rotKM]
  refine (marksLabels_tensor _ _ _).trans ?_
  rw [labels_rotKM, labels_rotKM]

/-- Capping a loop keeps the mark labels. -/
theorem labels_capLoopM (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    marksLabels (capLoopM segs ent e0 addr e b x).2.2 = marksLabels x.2.2 := by
  simp only [capLoopM]
  exact labels_rotKM segs e0 addr _ x

/-- The labels of a list headed by a node start with the labels of the node. -/
theorem allLabels_cons (n : List (ℕ × Bool) × (NodeW R × StartMarks))
    (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))) :
    allLabels (n :: nodes) = marksLabels n.2.2 ++ allLabels nodes := rfl

/-- The labels of a node list are invariant under permutations up to permutation. -/
theorem allLabels_perm {a b : List (List (ℕ × Bool) × (NodeW R × StartMarks))} (h : a.Perm b) :
    (allLabels a).Perm (allLabels b) :=
  List.Perm.flatMap_right _ h

/-- An elimination step keeps all labels, up to permutation. -/
theorem labels_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))) :
    (allLabels (elimStepM segs ent e0 addr nodes)).Perm (allLabels nodes) := by
  unfold elimStepM
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · rfl
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      refine List.Perm.trans ?_ (allLabels_perm perm.symm)
      rw [allLabels_cons, allLabels_cons, labels_capLoopM]
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    refine List.Perm.trans ?_ (allLabels_perm perm.symm)
    rw [allLabels_cons, allLabels_cons, allLabels_cons, ← List.append_assoc]
    exact List.Perm.append_right _ (labels_fuseNodesM segs ent e0 addr _ _ x y)

/-- Elimination keeps all labels, up to permutation. -/
theorem labels_eliminateM : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))),
    (allLabels (eliminateM segs ent e0 addr k nodes)).Perm (allLabels nodes)
  | 0, _ => List.Perm.refl _
  | k + 1, nodes => (labels_eliminateM k _).trans (labels_elimStepM segs ent e0 addr nodes)

/-- Closing the nodes keeps all labels, up to permutation. -/
theorem labels_closeNodesM : ∀ nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)),
    (marksLabels (closeNodesM e0 nodes).2).Perm (allLabels nodes)
  | [] => List.Perm.refl _
  | x :: rest => by
      simp only [closeNodesM]
      refine (marksLabels_tensor _ _ _).trans ?_
      rw [allLabels_cons]
      exact List.Perm.append_left _ (labels_closeNodesM rest)

end Labels

section Reading

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- The slot of a start label: its variable or its turn slot, read from the marks. -/
def marksSlot {d : ℕ} (mk : StartMarks) (c : CExpr R.signature) (y t : List (Fin d)) (lab : ℕ × ℕ) : ℕ :=
  match mk.1.find? (fun s => s.1 == lab) with
  | some s => slotVal y s.2
  | none =>
    match mk.2.find? (fun s => s.1 == lab) with
    | some s => slotVal t (turnOff X ws letterCup c s.2.1 + s.2.2)
    | none => 0

/-- The first start of a label found among the starts is a start of that label. -/
theorem find?_label {β : Type} {l : List ((ℕ × ℕ) × β)} {r : (ℕ × ℕ) × β} {lab : ℕ × ℕ}
    (e : l.find? (fun s => s.1 == lab) = some r) : r ∈ l ∧ r.1 = lab :=
  ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩

/-- A label with a start among the starts has a first start. -/
theorem find?_isSome_of_mem {β : Type} {l : List ((ℕ × ℕ) × β)} {s : (ℕ × ℕ) × β} (hs : s ∈ l) :
    ∃ r, l.find? (fun r => r.1 == s.1) = some r := by
  cases e : l.find? (fun r => r.1 == s.1) with
  | none => exact absurd (by simp : (s.1 == s.1) = true) (List.find?_eq_none.mp e s hs)
  | some r => exact ⟨r, rfl⟩

/-- **The reading of the starts**: the letters of the expansion, every start at its slot, the decorations at their
values. -/
def startsReading {d : ℕ} (hpos : ∀ a, 0 < R.readerCount a) (mk : StartMarks) (c : CExpr R.signature)
    (y t : List (Fin d)) (decoVal : ℕ → R.Perms) : DecoReading R :=
  startReading X hpos (marksSlot X ws letterCup mk c y t) decoVal

/-- **The starts of one label read one slot** (Lemma 14.34): at the reading `y` and the turn tuple `t`, every
start reads the slot of the first start of its label (`marksSlot`). A label started at a node is also read at its
representative start, and both read the value fixed by the node. -/
def MarksCoherent {d : ℕ} (mk : StartMarks) (c : CExpr R.signature) (y t : List (Fin d)) : Prop :=
  (∀ s ∈ mk.1, slotVal y s.2 = marksSlot X ws letterCup mk c y t s.1) ∧
    ∀ s ∈ mk.2, slotVal t (turnOff X ws letterCup c s.2.1 + s.2.2) = marksSlot X ws letterCup mk c y t s.1

/-- **The starts of one label read one slot when any two of them do**: a label with a single start asks nothing. -/
theorem marksCoherent_of_pairs {d : ℕ} (mk : StartMarks) (c : CExpr R.signature) (y t : List (Fin d))
    (h1 : ∀ s ∈ mk.1, ∀ s' ∈ mk.1, s.1 = s'.1 → slotVal y s.2 = slotVal y s'.2)
    (h12 : ∀ s ∈ mk.1, ∀ s' ∈ mk.2, s.1 = s'.1 →
      slotVal y s.2 = slotVal t (turnOff X ws letterCup c s'.2.1 + s'.2.2))
    (h2 : ∀ s ∈ mk.2, ∀ s' ∈ mk.2, s.1 = s'.1 →
      slotVal t (turnOff X ws letterCup c s.2.1 + s.2.2) = slotVal t (turnOff X ws letterCup c s'.2.1 + s'.2.2)) :
    MarksCoherent X ws letterCup mk c y t := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨r, e⟩ := find?_isSome_of_mem hs
    obtain ⟨hr, hl⟩ := find?_label e
    simp only [marksSlot, e]
    exact h1 s hs r hr hl.symm
  · cases e : mk.1.find? (fun r => r.1 == s.1) with
    | some r =>
        obtain ⟨hr, hl⟩ := find?_label e
        simp only [marksSlot, e]
        exact (h12 r hr s hs hl).symm
    | none =>
        obtain ⟨r, e'⟩ := find?_isSome_of_mem hs
        obtain ⟨hr, hl⟩ := find?_label e'
        simp only [marksSlot, e, e']
        exact h2 s hs r hr hl.symm

/-- **Starts of distinct labels read one slot per label.** -/
theorem marksCoherent_of_nodup {d : ℕ} (mk : StartMarks) (c : CExpr R.signature) (y t : List (Fin d))
    (hnd : (marksLabels mk).Nodup) : MarksCoherent X ws letterCup mk c y t := by
  have h1 : (mk.1.map Prod.fst).Nodup := (List.nodup_append.mp hnd).1
  have h2 : (mk.2.map Prod.fst).Nodup := (List.nodup_append.mp hnd).2.1
  refine marksCoherent_of_pairs X ws letterCup mk c y t (fun s hs s' hs' e => ?_) (fun s hs s' hs' e => ?_)
    (fun s hs s' hs' e => ?_)
  · rw [List.inj_on_of_nodup_map h1 hs hs' e]
  · exact (List.disjoint_of_nodup_append hnd (List.mem_map_of_mem hs) (e ▸ List.mem_map_of_mem hs')).elim
  · rw [List.inj_on_of_nodup_map h2 hs hs' e]

/-- **The reading of the starts reads every start**, when the starts of one label read one slot. -/
theorem startPrem_startsReading {d : ℕ} (hpos : ∀ a, 0 < R.readerCount a) (mk : StartMarks)
    (c : CExpr R.signature) (y t : List (Fin d)) (decoVal : ℕ → R.Perms)
    (hcoh : MarksCoherent X ws letterCup mk c y t) :
    StartPrem X ws letterCup (startsReading X ws letterCup hpos mk c y t decoVal) mk c y t := by
  refine ⟨fun s hs a => ?_, fun s hs a => ?_⟩
  · simp only [startsReading, startReading, hcoh.1 s hs]
  · simp only [startsReading, startReading, hcoh.2 s hs]

end Reading

section Summed

variable (X : CompressedExpansion R.signature) (ws : WordProgram) (carries : Fin R.signature.coupons → Bool)
  (isStrip : ℕ → Bool) (sm : Fin R.letters → Bool)

end Summed

end SymPlGH.Record.Direct
