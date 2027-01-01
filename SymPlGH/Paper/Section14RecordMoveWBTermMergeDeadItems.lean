module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDeadMerge

/-!
# The unshaded bigon on records: the items of the root crossing (Theorem 14.10)

The root crossing `ρ` of the vertex of `i` has its two items among the items of the trees, they are the only items
with its key, and the legs of every other item of the trees are none of their legs (`merge_root_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem eq_of_nodup_flatMap_dead {α β : Type} : ∀ {l : List α} {f : α → List β}, (l.flatMap f).Nodup → ∀ {a a' : α},
    a ∈ l → a' ∈ l → ∀ {x : β}, x ∈ f a → x ∈ f a' → a = a'
  | [], _, _, _, _, ha, _, _, _, _ => by simp at ha
  | b :: l, f, h, a, a', ha, ha', x, hx, hx' => by
    rw [List.flatMap_cons] at h
    have hd := List.disjoint_of_nodup_append h
    have h2 := (List.nodup_append.mp h).2.1
    rcases List.mem_cons.mp ha with h₁ | h₁ <;> rcases List.mem_cons.mp ha' with h₂ | h₂
    · rw [h₁, h₂]
    · subst h₁
      exact absurd (List.mem_flatMap.mpr ⟨a', h₂, hx'⟩) (hd hx)
    · subst h₂
      exact absurd (List.mem_flatMap.mpr ⟨a, h₁, hx⟩) (hd hx')
    · exact eq_of_nodup_flatMap_dead h2 h₁ h₂ hx hx'

/-- **The items of the root crossing.** -/
theorem merge_root_items {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r) {i : ℕ}
    {ρ : ℕ × ℕ × Bool} {W : Word} {a b : List ℕ} (hshape : MergeShape r nm i (some ρ) W a b)
    (hX : ∃ w ∈ r.vertexTrees, w.1 = i) :
    (⟨ρ.1, some false, ρ.2.1⟩ : RItem) ∈ r.treeItems ∧ (⟨ρ.1, some true, ρ.2.1⟩ : RItem) ∈ r.treeItems ∧
      (∀ it ∈ r.treeItems, it.key = ρ.1 → it = ⟨ρ.1, some false, ρ.2.1⟩ ∨ it = ⟨ρ.1, some true, ρ.2.1⟩) ∧
      ∀ it ∈ r.treeItems, it.key ≠ ρ.1 → ∀ n ∈ it.legs r.program nm,
        n ∉ (⟨ρ.1, some false, ρ.2.1⟩ : RItem).legs r.program nm ++ (⟨ρ.1, some true, ρ.2.1⟩ : RItem).legs r.program nm := by
  obtain ⟨w, hw, hw1⟩ := hX
  obtain ⟨body, -, -, hw2, -, -⟩ := hshape.treeX w hw hw1
  have hwt : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  have hw2' : w.2 = .crossing ρ.1 ρ.2.1 ρ.2.2 body := hw2
  set near : RItem := ⟨ρ.1, some false, ρ.2.1⟩ with hnear
  set far : RItem := ⟨ρ.1, some true, ρ.2.1⟩ with hfar
  have hmn : near ∈ w.2.ritems := by rw [hw2']; simp [RTree.ritems, hnear]
  have hmf : far ∈ w.2.ritems := by rw [hw2']; simp [RTree.ritems, hfar]
  have hn : near ∈ r.treeItems := List.mem_flatMap.mpr ⟨w.2, hwt, hmn⟩
  have hf : far ∈ r.treeItems := List.mem_flatMap.mpr ⟨w.2, hwt, hmf⟩
  have hkeys := hS.keysNodup
  have hκ : ρ.1 ∈ w.2.keys := by rw [hw2']; simp [RTree.keys]
  have honly : ∀ it ∈ r.treeItems, it.key = ρ.1 → it = near ∨ it = far := by
    intro it hit hk
    obtain ⟨T, hT, hitT⟩ := List.mem_flatMap.mp hit
    have hTw : T = w.2 := eq_of_nodup_flatMap_dead hkeys hT hwt (by rw [← hk]; exact RTree.ritems_key_mem T it hitT) hκ
    subst hTw
    have hnd : (w.2.keys).Nodup := by
      have := List.nodup_flatMap.mp hkeys
      exact this.1 _ hwt
    rw [hw2'] at hitT hnd
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hitT
    rcases hitT with h | h | h
    · exact .inl h
    · exfalso
      have hb := RTree.ritems_key_mem body it h
      rw [hk] at hb
      simp only [RTree.keys, List.nodup_cons] at hnd
      exact hnd.1 hb
    · exact .inr h
  obtain ⟨hTnd, hTL, -⟩ := treeItems_facts_stage hu hS hD
  refine ⟨hn, hf, honly, fun it hit hk n hnit hnG => ?_⟩
  have hne₁ : it ≠ near := fun h => hk (by rw [h])
  have hne₂ : it ≠ far := fun h => hk (by rw [h])
  have hpw := (List.nodup_flatMap.mp hTL).2
  have : Std.Symm (fun a b : RItem => List.Disjoint ((RItem.legs r.program nm) a) ((RItem.legs r.program nm) b)) :=
    ⟨fun _ _ h => h.symm⟩
  rcases List.mem_append.mp hnG with h | h
  · exact hpw.forall hit hn hne₁ hnit h
  · exact hpw.forall hit hf hne₂ hnit h

end SymPlGH.Paper.Section14Record
