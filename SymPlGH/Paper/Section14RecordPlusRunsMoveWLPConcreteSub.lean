module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteDead
public import SymPlGH.Paper.Section14RecordPlusRunsGrowSame
public import SymPlGH.Paper.Section14RecordPlusRunInv
public import SymPlGH.Paper.Section14RecordSubdivide

/-!
# The subdivision of an edge keeps the invariant of the expansion (Lemma 14.11, proof of Lemma 14.23)

The subdivision of the edge of a dart by two vertices of degree two (`Record.subdivide`) keeps the program, the
expressions and the forms; its faces read the items they read before, with empty item lists at the new darts
(`Record.faceReading_subFace_eq`), and its trees are those before with two empty equality tensors. So it has the same
diagram (`Record.subdivide_sameDiagram`) and keeps the invariant of the expansion and the cover of the faces
(`Record.subdivide_plusInv`, `Record.subdivide_faceCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The empty item lists at the new darts change no reading. -/
theorem Record.subItems_reverse_flatten (j : ℕ) :
    ∀ (xs : List ℕ) (ys : List (List RItem)), (Record.subItems j xs ys).reverse.flatten = ys.reverse.flatten
  | x :: xs, y :: ys => by
    unfold Record.subItems
    split
    · simp [Record.subItems_reverse_flatten j xs ys]
    · simp [Record.subItems_reverse_flatten j xs ys]
  | [], ys => by unfold Record.subItems; rfl
  | _ :: _, [] => by unfold Record.subItems; rfl

/-- **A face after the subdivision reads the items it read before.** -/
theorem Record.faceReading_subFace_eq (n j : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    Record.faceReading (Record.subFace n j f) = Record.faceReading f := by
  unfold Record.faceReading Record.subFace
  exact Record.subItems_reverse_flatten j _ _

variable (r : Record) (j c : ℕ)

theorem Record.subdivide_faceContent (f : ℕ) :
    Record.faceContent (r.subdivide j c) f = Record.faceContent r f := by
  unfold Record.faceContent
  show ((r.faces.map (Record.subFace r.graph.count j)).getD f ([], [], 0)).2.2 = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? <;> rfl

theorem Record.subdivide_faceReading (f : ℕ) :
    Record.faceReading ((r.subdivide j c).faces.getD f ([], [], 0)) =
      Record.faceReading (r.faces.getD f ([], [], 0)) := by
  show Record.faceReading ((r.faces.map (Record.subFace r.graph.count j)).getD f ([], [], 0)) = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? with
  | none => rfl
  | some g => exact Record.faceReading_subFace_eq _ _ g

theorem Record.subdivide_trees_flatMap {β : Type} (g : RTree → List β) (hg : g (.equality .nil) = []) :
    (r.subdivide j c).trees.flatMap g = r.trees.flatMap g := by
  simp [Record.trees_eq, Record.subdivide, List.flatMap_append, hg, List.flatMap_map, Function.comp_def]

theorem Record.subdivide_allItems (it : RItem) : it ∈ (r.subdivide j c).allItems ↔ it ∈ r.allItems := by
  have key : ∀ (t : Record), it ∈ t.allItems ↔ ∃ f < t.faces.length,
      it ∈ Record.faceReading (t.faces.getD f ([], [], 0)) := by
    intro t
    unfold Record.allItems
    constructor
    · intro h
      obtain ⟨F, hF, hit⟩ := List.mem_flatMap.mp h
      obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hF
      exact ⟨f, hf, by rw [List.getD_eq_getElem _ _ hf]; exact (faceReading_mem_iff _ _).mpr hit⟩
    · rintro ⟨f, hf, hit⟩
      rw [List.getD_eq_getElem _ _ hf] at hit
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (faceReading_mem_iff _ _).mp hit⟩
  rw [key, key, show (r.subdivide j c).faces.length = r.faces.length from List.length_map _]
  exact exists_congr fun f => and_congr Iff.rfl (by rw [Record.subdivide_faceReading])

theorem Record.subdivide_crossingItems : Record.crossingItems (r.subdivide j c) = Record.crossingItems r := by
  unfold Record.crossingItems
  exact Record.subdivide_trees_flatMap r j c _ (by simp [RTree.crossingsKN, RForest.crossingsKN])

theorem Record.subdivide_readoutItems : Record.readoutItems (r.subdivide j c) = Record.readoutItems r := by
  unfold Record.readoutItems
  exact Record.subdivide_trees_flatMap r j c _ (by simp [RTree.readoutsKND, RForest.readoutsKND])

theorem Record.subdivide_crossingInvs : Record.crossingInvs (r.subdivide j c) = Record.crossingInvs r := by
  unfold Record.crossingInvs
  exact Record.subdivide_trees_flatMap r j c _ (by simp [RTree.crossingsKI, RForest.crossingsKI])

/-- **The subdivision keeps the diagram.** -/
theorem Record.subdivide_sameDiagram : Record.SameDiagram Cat K r (r.subdivide j c) :=
  Record.sameDiagram_of_items rfl rfl (List.length_map _) (Record.subdivide_faceContent r j c)
    (Record.subdivide_faceReading r j c) (Record.subdivide_crossingItems r j c)
    (Record.subdivide_readoutItems r j c) (Record.subdivide_crossingInvs r j c)

theorem Record.subdivide_sharedLeaf (q : ℕ) : Record.SharedLeaf K (r.subdivide j c) q ↔ Record.SharedLeaf K r q := by
  refine sharedLeaf_congr (K := K) (r := r) (r' := r.subdivide j c) rfl rfl (fun p => ?_) q
  rw [mem_itemNodes, mem_itemNodes, Record.subdivide_crossingItems, Record.subdivide_readoutItems]
  simp only [List.mem_map, Record.subdivide_allItems]

/-- **The subdivision keeps the invariant of the expansion.** -/
theorem Record.subdivide_plusInv (hP : PlusInv Cat K r) : PlusInv Cat K (r.subdivide j c) :=
  ⟨(Record.subdivide_sameDiagram r j c).plusRunInvW hP.runs, hP.covered,
    formsRun_of_eq (r := r) (r' := r.subdivide j c) rfl rfl (List.length_map _) (Record.subdivide_faceContent r j c) rfl
      (Record.subdivide_sharedLeaf r j c) hP.forms⟩

/-- **The subdivision keeps the cover of the faces.** -/
theorem Record.subdivide_faceCover (hc : FaceCover Cat K r) : FaceCover Cat K (r.subdivide j c) :=
  (Record.subdivide_sameDiagram r j c).face_cover (fun f => by rw [Record.subdivide_faceContent]; rfl) hc

end SymPlGH.Paper.Section14Record
