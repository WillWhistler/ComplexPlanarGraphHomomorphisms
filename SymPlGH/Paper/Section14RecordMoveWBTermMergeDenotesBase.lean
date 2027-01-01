module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeFacesAll

/-!
# The unshaded bigon on records: darts, trees and stretches after the merge (Theorem 14.10)

For a record describing the cleaned state before the merge, a record with the dart code `wbCode`, the trees and
stretches of `Record.mgBase` and a program extending the old one describes the darts, the vertex records and the
fringes of the cleaned state after the merge, with the darts numbered by rank (`merge_denotes_base`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- The vertex records of the cleaned state: marks stripped and ghosts removed. -/
theorem canonU_strip_verts (t : OState D) : (t.strip.canonU Kt).verts = t.verts.map cleanV := by
  show (t.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) = _
  rw [List.map_map]
  rfl

theorem mem_of_lookup_mg {β : Type} {k : ℕ} {L : β} : ∀ {l : List (ℕ × β)}, l.lookup k = some L →
    ∃ s ∈ l, s.2 = L
  | [], h => by simp [List.lookup] at h
  | a :: l, h => by
    simp only [List.lookup] at h
    split at h
    · exact ⟨a, List.mem_cons_self, by simpa using h⟩
    · obtain ⟨s, hs, hsL⟩ := mem_of_lookup_mg h
      exact ⟨s, List.mem_cons_of_mem _ hs, hsL⟩

section Base

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The darts, the vertex records and the fringes after the merge.** -/
theorem merge_denotes_base {K : RecordKit} {r r' : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    {ρ : Option (ℕ × ℕ × Bool)} (hD : DenotesE Kt K r nm e (st.strip.canonU Kt))
    (hshape : MergeShape r nm (e pl.d).val ρ pl.W pl.a pl.b)
    (hg : r'.graph = wbCode r.graph (e pl.d).val)
    (hvt : r'.vertexTrees = (r.mgBase (e pl.d).val ρ).vertexTrees)
    (hst : r'.stretches = (r.mgBase (e pl.d).val ρ).stretches)
    {more : WordProgram} (hprog : r'.program = r.program ++ more) (hB : Backward r.program)
    (hbv : ∀ w ∈ r'.vertexTrees, w.2.NodesBelow r.program.length)
    (hbs : ∀ s ∈ r'.stretches, ∀ g ∈ s.2, g.2.NodesBelow r.program.length) :
    ∃ e' : (move.cut st.C).Dart ≃ Fin r'.graph.count,
      (∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d).val) (e ((move.cut st.C).flag y))) ∧
      ((∀ y, (e' (((st.mgNext Kt move).strip.canonU Kt).S.left y)).val = r'.graph.left.getD (e' y) 0) ∧
      (∀ y, (e' (((st.mgNext Kt move).strip.canonU Kt).S.right y)).val = r'.graph.right.getD (e' y) 0) ∧
      (∀ y, ((st.mgNext Kt move).strip.canonU Kt).C.shore y = r'.graph.shore.getD (e' y) false) ∧
      (∀ y, ((st.mgNext Kt move).strip.canonU Kt).C.faceColour y = r'.graph.shaded.getD (e' y) false) ∧
      (∀ y, ((st.mgNext Kt move).strip.canonU Kt).black y = true →
        ((st.mgNext Kt move).strip.canonU Kt).cname y = r'.graph.cornerNames.getD (e' y) 0)) ∧
      (∃ vs : List (VRec (move.cut st.C).Dart), vs.Perm ((st.mgNext Kt move).strip.canonU Kt).verts ∧
        List.Forall₂ (fun (v : VRec (move.cut st.C).Dart) (w : ℕ × RTree) => (e' v.root).val = w.1 ∧
          CTree.Matches Kt (((st.mgNext Kt move).strip.canonU Kt).C.shore v.root) v.tree
            (w.2.toCTree r'.program nm)) vs r'.vertexTrees) ∧
      (∀ y, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
        CTree.Matches Kt f.1 f.2 (g.2.toCTree r'.program nm)) (((st.mgNext Kt move).strip.canonU Kt).fringes y)
          ((r'.stretches.lookup (e' y).val).getD [])) := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, -⟩, -⟩ := hD
  obtain ⟨e₀, he₀, hL₀, hR₀, hS₀, hC₀, hN₀⟩ := merge_darts inv dat move e hL hR hSh hC hN
  let e' : (move.cut st.C).Dart ≃ Fin r'.graph.count := e₀.trans (finCongr (by rw [hg]))
  have he' : ∀ y, (e' y).val = (e₀ y).val := fun y => rfl
  have htc : ∀ t : RTree, t.NodesBelow r.program.length → t.toCTree r'.program nm = t.toCTree r.program nm := by
    intro t ht
    rw [hprog]
    exact RTree.toCTree_append r.program more hB nm nm t ht fun _ _ _ _ => rfl
  refine ⟨e', fun y => by rw [he']; exact he₀ y, ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_⟩,
    ?_, fun y => ?_⟩
  · rw [he', he', hg]; exact hL₀ y
  · rw [he', he', hg]; exact hR₀ y
  · rw [he', hg]; exact hS₀ y
  · rw [he', hg]; exact hC₀ y
  · rw [he', hg]; exact hN₀ y hy
  · -- the vertex records
    rw [canonU_strip_verts] at hvp
    obtain ⟨vs', hp', hf'⟩ := merge_verts inv dat move hL hR hN hvp hvf hshape e₀ he₀
    refine ⟨vs', by rw [canonU_strip_verts]; exact hp', ?_⟩
    rw [hvt]
    refine forall₂_mono_mem hf' fun v _ w hw h => ⟨by rw [he']; exact h.1, ?_⟩
    rw [htc w.2 (hbv w (by rw [hvt]; exact hw))]
    exact h.2
  · -- the fringes
    have hkeep : ∀ y, ubKeep r.graph (e pl.d).val (e ((move.cut st.C).flag y)) = true := fun y =>
      (ubKeep_flag move r.graph e hL hR (Or.inl rfl) _).1 ⟨y, rfl⟩
    have hF : ∀ y, ((st.mgNext Kt move).strip.canonU Kt).fringes y =
        (st.strip.canonU Kt).fringes ((move.cut st.C).flag y) := fun y => by
      have h := congrArg Deco.fringes (merge_canon_deco inv dat move (Kt := Kt))
      exact congrFun h y
    have h := merge_fringes (ρ := ρ) e e₀ (move.cut st.C).flag he₀ hkeep hF hfr y
    rw [he', hst]
    refine forall₂_mono_mem h fun f _ g hg' hfg => ⟨hfg.1, ?_⟩
    obtain ⟨s, hs, hgs⟩ : ∃ s ∈ (r.mgBase (e pl.d).val ρ).stretches, g ∈ s.2 := by
      cases hl : ((r.mgBase (e pl.d).val ρ).stretches.lookup (e₀ y).val) with
      | none => rw [hl] at hg'; exact absurd hg' List.not_mem_nil
      | some L =>
        rw [hl] at hg'
        obtain ⟨s, hs, rfl⟩ := mem_of_lookup_mg hl
        exact ⟨s, hs, hg'⟩
    rw [htc g.2 (hbs s (by rw [hst]; exact hs) g hgs)]
    exact hfg.2

end Base

end SymPlGH.Paper.Section14Record
