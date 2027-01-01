module

public import SymPlGH.Paper.Section14RecordMoveM2FacesRun
public import SymPlGH.Paper.Section14RecordMoveM2FacesLegs
public import SymPlGH.Paper.Section14RecordMoveM2FacesLocate

/-!
# The items of the trees of a record (Lemma 14.23)

The items of the trees of a record (`Record.treeItems`) read the legs of the trees of the diagram
(`readingLegs_treeItems`); for a record that describes an unmarked state these legs are distinct, so the items are
distinct and located by their legs (`treeItems_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The items of the trees of a record. -/
def Record.treeItems (r : Record) : List RItem := r.rtrees.flatMap RTree.ritems

theorem readingLegs_treeItems (r : Record) (nm : Naming) (hfit : ∀ t ∈ r.rtrees, t.ReadoutsFit r.program) :
    readingLegs r.program nm r.treeItems = (r.ctrees nm).flatMap CTree.legs := by
  have e₁ : r.ctrees nm = r.rtrees.map fun t => t.toCTree r.program nm := by
    simp [Record.ctrees, Record.rtrees, List.map_flatMap, List.map_append, List.map_map, Function.comp_def]
  rw [e₁, List.flatMap_map]
  unfold Record.treeItems readingLegs
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun t ht => ?_
  exact RTree.readingLegs_ritems_fit r.program nm t (hfit t ht)

/-- A list whose items read distinct nonempty legs has no repetition. -/
theorem nodup_of_readingLegs (ws : WordProgram) (nm : Naming) :
    ∀ {T : List RItem}, (readingLegs ws nm T).Nodup → (∀ it ∈ T, ws.word it.node ≠ []) → T.Nodup
  | [], _, _ => List.nodup_nil
  | x :: T, hL, hw => by
    have hL' : (x.legs ws nm ++ readingLegs ws nm T).Nodup := by simpa [readingLegs] using hL
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_of_readingLegs ws nm (List.nodup_append.mp hL').2.1
      fun it hit => hw it (List.mem_cons_of_mem _ hit)⟩
    have hh := head_legs_ne ws nm x (hw x List.mem_cons_self)
    have hn : nm x.key x.sideCode 0 ∈ x.legs ws nm := List.mem_of_head? hh
    exact (List.nodup_append.mp hL').2.2 _ hn _ (List.mem_flatMap.mpr ⟨x, hx, hn⟩) rfl

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {st : OState Dt}

/-- **The items of the trees of a record of the run**: distinct, reading distinct legs, on nodes of the program with
nonempty strings. -/
theorem treeItems_facts (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st) :
    r.treeItems.Nodup ∧ (readingLegs r.program nm r.treeItems).Nodup ∧
      ∀ it ∈ r.treeItems, it.node < r.program.length ∧ r.program.word it.node ≠ [] := by
  have hfit : ∀ t ∈ r.rtrees, t.ReadoutsFit r.program := hI.fit
  have hnode : ∀ it ∈ r.treeItems, it.node < r.program.length := by
    intro it hit
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
    exact (RTree.mem_ritems t (hI.treesBelow t ht) it hit).2
  have hw : ∀ it ∈ r.treeItems, it.node < r.program.length ∧ r.program.word it.node ≠ [] :=
    fun it hit => ⟨hnode it hit, hI.wordsNonempty _ (hnode it hit)⟩
  have hL : (readingLegs r.program nm r.treeItems).Nodup := by
    rw [readingLegs_treeItems r nm hfit]
    exact hD.legs.nodup_iff.mp hu.legs_nodup
  exact ⟨nodup_of_readingLegs r.program nm hL fun it hit => (hw it hit).2, hL, hw⟩

end SymPlGH.Paper.Section14Record
