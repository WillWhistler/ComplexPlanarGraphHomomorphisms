module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryTraceP
public import SymPlGH.Paper.Section14PlusWrapShiftNodes
public import SymPlGH.Paper.Section14PlusWrapKeys

/-!
# The keys of a node from the keys of its children at the leaf zero (Lemma 14.36)

The keys of the entries of a node standing at the leaf `o` (`Record.wrapEs`) are those of its children at the leaf
zero, moved by the leaves of the children (`Record.childOff`) and put under the positions of their discs, with the own
keys of the node (`Record.keys_cup`, `Record.keys_juxt`, …). These are the rules of the fold that computes the keys of
all nodes at the leaf zero.

* `shiftK`: keys moved by a number of leaves; `Record.subKeys`: the keys of a child;
* `Record.keys_*`: the rule of each kind of node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- Keys moved by `u` leaves. -/
def shiftK (u : ℕ) (ks : List (List Step × OccKey)) : List (List Step × OccKey) :=
  ks.map fun e => (e.1, shiftWrapKey u e.2)

/-- Keys put under a prefix. -/
def prefK (p : List Step) (ks : List (List Step × OccKey)) : List (List Step × OccKey) :=
  ks.map fun e => (p ++ e.1, e.2)

theorem geomKeys_prefE (p : List Step) (es : List GeomEntry) : geomKeys (prefE p es) = prefK p (geomKeys es) := by
  simp [geomKeys, prefE, prefK]

theorem geomKeys_append (es fs : List GeomEntry) : geomKeys (es ++ fs) = geomKeys es ++ geomKeys fs := by
  simp [geomKeys]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The entries of a child at the leaf zero, none for a later node. -/
def Record.child0 (i a : ℕ) : List GeomEntry × List GeomEntry :=
  if a < i then Record.wrapEs Cat K r leg a 0 else ([], [])

/-- **The keys of a child**, standing at the leaf of its path: its keys at the leaf zero, moved. -/
theorem Record.subKeys (i a : ℕ) (p : List Step) (o : ℕ) :
    geomKeys (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([], [])).1 =
      shiftK (Record.childOff Cat K r i p o) (geomKeys (Record.child0 Cat K r leg i a).1) ∧
    geomKeys (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([], [])).2 =
      shiftK (Record.childOff Cat K r i p o) (geomKeys (Record.child0 Cat K r leg i a).2) := by
  unfold Record.child0
  split
  · have h := Record.wrapEs_key_program Cat K r leg a (Record.childOff Cat K r i p o)
    simp only [shiftWrapKeysP_run] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · simp [geomKeys, shiftK]

/-- The unfolding of the entries of a node in the expressions. -/
theorem Record.wrapEs_node {i o : ℕ} {E : ENode} (hE : r.exprs[i]? = some E) :
    ∃ hi : i < r.exprs.length, r.exprs[i] = E ∧ Record.wrapEs Cat K r leg i o = (by
      exact (Record.wrapEs Cat K r leg i o)) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  exact ⟨hi, he, rfl⟩

/-- **The rule of the cup of a node.** -/
theorem Record.keys_cup {i o p : ℕ} (hE : r.exprs[i]? = some (.cup p)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 = [([], ownKey (Cat.flatAddr r.program p, false) o)] ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = [([Step.tens_l], ownKey (Cat.flatAddr r.program p, false) o)] := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | rfl | trivial

/-- **The rule of a juxtaposition.** -/
theorem Record.keys_juxt {i o a b : ℕ} (hE : r.exprs[i]? = some (.juxt a b)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      prefK [Step.tens_l] (shiftK (Record.childOff Cat K r i [Step.tens_l] o) (geomKeys (Record.child0 Cat K r leg i a).1)) ++
      prefK [Step.tens_r, Step.tens_l]
        (shiftK (Record.childOff Cat K r i [Step.tens_r] o) (geomKeys (Record.child0 Cat K r leg i b).1)) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 =
      shiftK (Record.childOff Cat K r i [Step.tens_l] o) (geomKeys (Record.child0 Cat K r leg i a).2) ++
      prefK (tensRs (((Record.envParts Cat K r leg i a).body.map fun bd => bd.items.length).getD 0))
        (shiftK (Record.childOff Cat K r i [Step.tens_r] o) (geomKeys (Record.child0 Cat K r leg i b).2)) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite, geomKeys_append, geomKeys_prefE, (Record.subKeys Cat K r leg i _ _ o).1,
    (Record.subKeys Cat K r leg i _ _ o).2]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | rfl | trivial

/-- **The rule of a tensor product of maps.** -/
theorem Record.keys_mtensor {i o a b : ℕ} (hE : r.exprs[i]? = some (.mtensor a b)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      prefK [Step.tens_l] (shiftK (Record.childOff Cat K r i [Step.tens_l] o) (geomKeys (Record.child0 Cat K r leg i a).1)) ++
      prefK [Step.tens_r, Step.tens_l]
        (shiftK (Record.childOff Cat K r i [Step.tens_r] o) (geomKeys (Record.child0 Cat K r leg i b).1)) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 =
      shiftK (Record.childOff Cat K r i [Step.tens_l] o) (geomKeys (Record.child0 Cat K r leg i a).2) ++
      prefK (tensRs (((Record.envParts Cat K r leg i a).body.map fun bd => bd.items.length).getD 0))
        (shiftK (Record.childOff Cat K r i [Step.tens_r] o) (geomKeys (Record.child0 Cat K r leg i b).2)) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite, geomKeys_append, geomKeys_prefE, (Record.subKeys Cat K r leg i _ _ o).1,
    (Record.subKeys Cat K r leg i _ _ o).2]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | rfl | trivial

/-- **The rule of a node whose disc is one child's under a prefix** (a closing, a map applied, a bending), the
construction (C1) being the disc. -/
theorem Record.keys_close {i o a n p : ℕ} (hE : r.exprs[i]? = some (.close a n p)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      prefK [Step.compL] (shiftK (Record.childOff Cat K r i [Step.compL] o) (geomKeys (Record.child0 Cat K r leg i a).1)) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite, geomKeys_prefE, (Record.subKeys Cat K r leg i _ _ o).1]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | rfl | trivial

theorem Record.keys_apply {i o m a : ℕ} (hE : r.exprs[i]? = some (.apply m a)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      prefK [Step.compR] (shiftK (Record.childOff Cat K r i [Step.compR] o) (geomKeys (Record.child0 Cat K r leg i m).2)) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite, geomKeys_prefE, (Record.subKeys Cat K r leg i _ _ o).2]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | rfl | trivial

theorem Record.keys_bend {i o a n : ℕ} (hE : r.exprs[i]? = some (.bend a n)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      prefK [Step.compR, Step.tens_r, Step.tens_l]
        (shiftK (Record.childOff Cat K r i [Step.compR, Step.tens_r] o) (geomKeys (Record.child0 Cat K r leg i a).1)) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite, geomKeys_prefE, (Record.subKeys Cat K r leg i _ _ o).1]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | rfl | trivial

theorem Record.keys_scalar {i o c a : ℕ} (hE : r.exprs[i]? = some (.scalar c a)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      shiftK (Record.childOff Cat K r i [] o) (geomKeys (Record.child0 Cat K r leg i a).1) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 =
      shiftK (Record.childOff Cat K r i [] o) (geomKeys (Record.child0 Cat K r leg i a).2) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite]
  exact Record.subKeys Cat K r leg i a [] o

/-- **The rule of a rotation.** -/
theorem Record.keys_rotate {i o a k : ℕ} (hE : r.exprs[i]? = some (.rotate a k)) {c : List Item × List Item}
    (hc : ((r.exprLegs K a).bind fun la => splitItems r.program k la.2) = some c) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      prefK ([Step.compL] ++ p36WrapSteps c.1.length)
        (shiftK (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
          (geomKeys (Record.child0 Cat K r leg i a).1)) ++ geomKeys (rotateE Cat r.program c.1 o) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite]
  rw [hc]
  refine ⟨?_, by simp only [geomKeys_prefE]⟩
  simp only [geomKeys_append, geomKeys_prefE, (Record.subKeys Cat K r leg i _ _ o).1]

/-- **The rule of a placed cup**: the keys after the cups of the blocks, from the traces of the insertions. -/
theorem Record.keys_placeCup {i o p a n : ℕ} (hE : r.exprs[i]? = some (.placeCup p a n)) {c : List Item × List Item}
    (hc : ((r.exprLegs K a).bind fun la => splitItems r.program n la.2) = some c) {da : Disc Letter (Section14Composite.Piece P)}
    (hda : (Record.envParts Cat K r leg i a).disc = some da) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      insCupsK (cupTraces (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
          (cupBlocks Cat r.program p (Record.gapPlan Cat K r)))
        (wrapBlockKey Cat r (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) p false
          (wrapCuts (Cat.flatW (r.program.word p)).length 0
            (Record.gapPlan Cat K r ++ (Record.gapPlan Cat K r).map ((Cat.flatW (r.program.word p)).length + ·))))
        (shiftK (Record.childOff Cat K r i [Step.compL] o) (geomKeys (Record.child0 Cat K r leg i a).1)) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite, hc, hda, geomKeys_prefE, and_true]
  rw [← (Record.subKeys Cat K r leg i a [Step.compL] o).1]
  exact geomKeys_insCupsE _ _ _ _ _

/-- **The rule of the map of a detached tree.** -/
theorem Record.keys_detached {i o : ℕ} {t : RTree} {w : ℕ} (hE : r.exprs[i]? = some (.detached t w)) {m : Letter}
    (hm : (K.detached t r.program w).src = [m]) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      prefK [Step.compR, Step.tens_l] (geomKeys (Record.detTreeE Cat K r i (Cat.side m) t 2
        (o + (Cat.wl m).length + 10) (Record.gapPlan Cat K r))) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, hm, geomKeys_prefE, and_true]

open Classical in
/-- **The rule of a composite of two maps**: the disc of the first kept, or the composite. -/
theorem Record.keys_mcomp {i o a b : ℕ} (hE : r.exprs[i]? = some (.mcomp a b)) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      (match (Record.envParts Cat K r leg i a).disc, (Record.envParts Cat K r leg i b).port,
          (r.exprLegs K b).map Prod.snd with
        | some Δ, some t, some T =>
            if t.atoms = 0 ∧ GapsOK Cat r.program Δ T then
              shiftK (Record.childOff Cat K r i [Step.compL] o) (geomKeys (Record.child0 Cat K r leg i a).1)
            else prefK [Step.compR] (shiftK (Record.childOff Cat K r i [Step.compR] o)
              (geomKeys (Record.child0 Cat K r leg i b).2))
        | _, _, _ => prefK [Step.compR] (shiftK (Record.childOff Cat K r i [Step.compR] o)
              (geomKeys (Record.child0 Cat K r leg i b).2))) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite]
  refine ⟨?_, by simp only [geomKeys_prefE]⟩
  have hB := (Record.subKeys Cat K r leg i b [Step.compR] o).2
  rcases hA : (Record.envParts Cat K r leg i a).disc with _ | Δa <;>
    rcases hP : (Record.envParts Cat K r leg i b).port with _ | tb <;>
    rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only [] <;>
    first
    | (by_cases hcnd : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
       · simp only [if_pos hcnd]
         exact (Record.subKeys Cat K r leg i a [Step.compL] o).1
       · simp only [if_neg hcnd]
         rw [geomKeys_prefE, hB])
    | rw [geomKeys_prefE, hB]

theorem geomKeys_rotMapE (ws : WordProgram) {α β : Type} (oR : Option α) (oL : Option β) (c₁ : List Item) (base : ℕ)
    (es : List GeomEntry) :
    geomKeys (rotMapE Cat ws oR oL c₁ base es) = geomKeys (rotMapE Cat ws oR oL c₁ base []) ++
      prefK ([Step.compL] ++ inclPre oR ++ inclPre oL ++ p36WrapSteps (rotPorts Cat ws c₁).length ++ inclPre oL ++
        inclPre oR) (geomKeys es) := by
  simp only [rotMapE, geomKeys_append, geomKeys_prefE, List.append_nil]
  simp [geomKeys, prefE, prefK]

/-- **The rule of the map of a rotated form.** -/
theorem Record.keys_rotMap {i o tR tL j k : ℕ} (hE : r.exprs[i]? = some (.rotMap tR tL j k))
    {lR lL lJ cJ cR cL cLt cRt : List Item × List Item}
    (hR : r.exprLegs K tR = some lR) (hL : r.exprLegs K tL = some lL) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ)
    (hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL)
    (hcLt : splitItems r.program k lL.2 = some cLt) (hcRt : splitItems r.program k lR.2 = some cRt)
    {oR oL : Option (RotSide P)}
    (hoR : rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) = some oR)
    (hoL : rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) = some oL) :
    geomKeys (Record.wrapEs Cat K r leg i o).1 =
      geomKeys (rotMapE Cat r.program oR oL cJ.1 (o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length) []) ++
        prefK ([Step.compL] ++ inclPre oR ++ inclPre oL ++ p36WrapSteps (rotPorts Cat r.program cJ.1).length ++
          inclPre oL ++ inclPre oR)
          (shiftK (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
            (geomKeys (Record.child0 Cat K r leg i j).1)) ∧
    geomKeys (Record.wrapEs Cat K r leg i o).2 = prefK [Step.tens_l] (geomKeys (Record.wrapEs Cat K r leg i o).1) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he, dite_eq_ite, hR, hL, hJ, hcJ, hcR, hcL, hcLt, hcRt, hoR, hoL, geomKeys_prefE, and_true]
  rw [geomKeys_rotMapE, (Record.subKeys Cat K r leg i j _ o).1]

end SymPlGH.Paper.Section14Composite
