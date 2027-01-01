module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexHub
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvContent

/-!
# The atoms of a face after the clearing, with the stacks of the cups (Theorem 14.10, Lemma 14.23)

The atoms of a face after the clearing (`Record.faceAtoms`) carry, at each half of a cup, the near sides of the
crossings of its stack when they are read from the contour of the cleared tree with its stacks (`Record.hubTok`):
`Record.faceAtomsP`. Without the stacks they are the atoms of the face (`faceAtomsP_erase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The sectors of a list of atoms with stacks**: the atoms between consecutive corners. -/
def splitAP : List PAtom → List (List PAtom)
  | [] => [[]]
  | .corner _ :: rest => [] :: splitAP rest
  | a :: rest =>
    match splitAP rest with
    | s :: ss => (a :: s) :: ss
    | [] => [[a]]

theorem splitAP_erase : ∀ A : List PAtom, (splitAP A).map (List.map PAtom.erase) = splitAC (A.map PAtom.erase)
  | [] => rfl
  | .corner c :: rest => by
    simp only [splitAP, List.map_cons, PAtom.erase, splitAC, splitAP_erase rest, List.map_nil]
  | .old it inv :: rest => by
    have ih := splitAP_erase rest
    simp only [splitAP, List.map_cons, PAtom.erase, splitAC]
    rw [← ih]
    cases splitAP rest <;> rfl
  | .cupA P S :: rest => by
    have ih := splitAP_erase rest
    simp only [splitAP, List.map_cons, PAtom.erase, splitAC]
    rw [← ih]
    cases splitAP rest <;> rfl
  | .cupB P S :: rest => by
    have ih := splitAP_erase rest
    simp only [splitAP, List.map_cons, PAtom.erase, splitAC]
    rw [← ih]
    cases splitAP rest <;> rfl
  | .gapM g :: rest => by
    have ih := splitAP_erase rest
    simp only [splitAP, List.map_cons, PAtom.erase, splitAC]
    rw [← ih]
    cases splitAP rest <;> rfl

/-- **The atoms with stacks of a slot after the clearing**: its stretch items and the atoms of the sector `j` of the
cleared tree when its sector is the white corner `j` seen from `x`; its old items otherwise. -/
def Record.slotAtomsP (r : Record) (x : ℕ) (secs : List (List CTok)) (secP : List (List PAtom))
    (q : (ℕ × ℕ) × List RItem) : List PAtom :=
  match r.graph.sectorOf x secs.length (r.graph.R q.1.2) with
  | some j => (q.2.take (r.slotK q)).map (fun it => .old it (invR r.rtrees it.key)) ++ secP.getD j []
  | none => q.2.map fun it => .old it (invR r.rtrees it.key)

/-- **The atoms with stacks of a face after the clearing**: those of its slots, against the order of its darts. -/
def Record.faceAtomsP (r : Record) (x : ℕ) (secs : List (List CTok)) (secP : List (List PAtom))
    (f : List ℕ × List (List RItem) × ℕ) : List PAtom :=
  (faceSlots f).reverse.flatMap (r.slotAtomsP x secs secP)

theorem getD_map_nil {α β : Type} (g : List α → List β) (l : List (List α)) (j : ℕ) (h : g [] = []) :
    (l.map g).getD j [] = g (l.getD j []) := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega), h]

theorem slotAtomsP_erase (r : Record) (x : ℕ) (secs : List (List CTok)) (secP : List (List PAtom))
    (q : (ℕ × ℕ) × List RItem) :
    (r.slotAtomsP x secs secP q).map PAtom.erase = r.slotAtoms x secs (secP.map (List.map PAtom.erase)) q := by
  unfold Record.slotAtomsP Record.slotAtoms
  cases r.graph.sectorOf x secs.length (r.graph.R q.1.2) with
  | none => simp [PAtom.erase]
  | some j =>
    simp only [List.map_append, List.map_map]
    rw [getD_map_nil _ _ _ rfl]
    rfl

/-- **Without the stacks, the atoms of a face are the atoms of the clearing.** -/
theorem faceAtomsP_erase (r : Record) (x : ℕ) (secs : List (List CTok)) (secP : List (List PAtom))
    (f : List ℕ × List (List RItem) × ℕ) :
    (r.faceAtomsP x secs secP f).map PAtom.erase = r.faceAtoms x secs (secP.map (List.map PAtom.erase)) f := by
  unfold Record.faceAtomsP Record.faceAtoms
  rw [List.map_flatMap]
  exact List.flatMap_congr fun q _ => slotAtomsP_erase r x secs secP q

/-- **The sectors with stacks of the cleared tree, without the stacks**, are the sectors of the atoms of the
clearing. -/
theorem hub_splitAP_erase (r : Record) (x : ℕ) :
    (splitAP ((r.hubTok x).flatMap Prod.snd)).map (List.map PAtom.erase) =
      splitAC ((r.cvTree x).midA none r.cvState) := by
  have := RTree.ptoks_atoms [] [] [] none (r.cvTree x) r.cvState (fun _ => ⟨rfl, rfl⟩)
  rw [splitAP_erase, Record.hubTok, this]
  simp [RTree.midP_erase]

end SymPlGH.Paper.Section14Record
