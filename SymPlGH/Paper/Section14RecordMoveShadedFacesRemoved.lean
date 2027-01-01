module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesGhostStubs
public import SymPlGH.Paper.Section14RecordMoveCleanLegless
public import SymPlGH.Paper.Section14OpenUnmarkedCanonClean
public import SymPlGH.Paper.Section14RecordMoveM2InvKeys

/-!
# The legs that the cleaning removes (proof of Lemma 14.23)

Removing the dead strips of a tree removes exactly the names on their sides (`CTree.legs_perm_clearDead`); a tree
whose ghosts have no legs loses none (`CTree.pairSides_deadPairs_legless`). So when every tree of a state but the first
two has legless ghosts and no fringe tree along a black face is or holds a ghost, the cleaning removes from the legs
exactly the names on the sides of the dead strips of the first two trees (`OState.clean₃_removed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

mutual
theorem CTree.legs_dead : ∀ T : CTree, CTree.live T = false →
    (CTree.clearDead T).legs = [] ∧ T.legs.Perm (pairSides T.deadPairs)
  | .copy cs, h => by
    obtain ⟨h₁, h₂⟩ := CForest.legs_dead cs h
    exact ⟨by simpa [CTree.clearDead, CTree.legs] using h₁, by simpa [CTree.legs, CTree.deadPairs] using h₂⟩
  | .strip W a b c, h => by
    have hc : CTree.live c = false := h
    obtain ⟨-, h₂⟩ := CTree.legs_dead c hc
    refine ⟨by simp [CTree.clearDead, hc, CTree.legs, CForest.legs], ?_⟩
    simp only [CTree.legs, CTree.deadPairs, hc, Bool.false_eq_true, if_false, pairSides_append]
    refine perm_of_count fun x => ?_
    have := (List.perm_iff_count.mp h₂) x
    simp only [pairSides, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at this ⊢
    omega
  | .decoder _ _, h => by simp [CTree.live] at h
  | .leaf _, h => by simp [CTree.live] at h

theorem CForest.legs_dead : ∀ cs : CForest, CForest.live cs = false →
    (CForest.clearDead cs).legs = [] ∧ cs.legs.Perm (pairSides (CForest.deadPairs cs))
  | .nil, _ => ⟨rfl, by simp [CForest.legs, CForest.deadPairs, pairSides]⟩
  | .cons t rest, h => by
    simp only [CForest.live, Bool.or_eq_false_iff] at h
    obtain ⟨a₁, a₂⟩ := CTree.legs_dead t h.1
    obtain ⟨b₁, b₂⟩ := CForest.legs_dead rest h.2
    refine ⟨by simp [CForest.clearDead, CForest.legs, a₁, b₁], ?_⟩
    simp only [CForest.legs, CForest.deadPairs, pairSides_append]
    exact a₂.append b₂
end

mutual
/-- **Removing the dead strips of a tree removes the names on their sides.** -/
theorem CTree.legs_perm_clearDead : ∀ T : CTree, T.legs.Perm ((CTree.clearDead T).legs ++ pairSides T.deadPairs)
  | .copy cs => by
    simpa [CTree.clearDead, CTree.legs, CTree.deadPairs] using CForest.legs_perm_clearDead cs
  | .strip W a b c => by
    by_cases hc : CTree.live c = true
    · have ih := CTree.legs_perm_clearDead c
      simp only [CTree.clearDead, hc, if_true, CTree.legs, CTree.deadPairs, List.append_nil]
      refine perm_of_count fun x => ?_
      have := (List.perm_iff_count.mp ih) x
      simp only [List.count_append] at this ⊢
      omega
    · have hc' : CTree.live c = false := by simpa using hc
      obtain ⟨-, h₂⟩ := CTree.legs_dead c hc'
      simp only [CTree.clearDead, hc', Bool.false_eq_true, if_false, CTree.legs, CForest.legs, CTree.deadPairs,
        pairSides_append]
      refine perm_of_count fun x => ?_
      have := (List.perm_iff_count.mp h₂) x
      simp only [pairSides, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append,
        List.nil_append] at this ⊢
      omega
  | .decoder _ _ => by simp [CTree.clearDead, CTree.legs, CTree.deadPairs, pairSides]
  | .leaf _ => by simp [CTree.clearDead, CTree.legs, CTree.deadPairs, pairSides]

theorem CForest.legs_perm_clearDead : ∀ cs : CForest,
    cs.legs.Perm ((CForest.clearDead cs).legs ++ pairSides (CForest.deadPairs cs))
  | .nil => by simp [CForest.clearDead, CForest.legs, CForest.deadPairs, pairSides]
  | .cons t rest => by
    have h₁ := CTree.legs_perm_clearDead t
    have h₂ := CForest.legs_perm_clearDead rest
    simp only [CForest.clearDead, CForest.legs, CForest.deadPairs, pairSides_append]
    refine perm_of_count fun x => ?_
    have e₁ := (List.perm_iff_count.mp h₁) x
    have e₂ := (List.perm_iff_count.mp h₂) x
    simp only [List.count_append] at e₁ e₂ ⊢
    omega
end

mutual
theorem CTree.fades_of_not_live : ∀ {T : CTree}, CTree.live T = false → T.Fades
  | .copy cs, h => CForest.fades_of_not_live (cs := cs) h
  | .strip _ _ _ c, h => CTree.fades_of_not_live (T := c) h
  | .decoder _ _, h => by simp [CTree.live] at h
  | .leaf _, h => by simp [CTree.live] at h

theorem CForest.fades_of_not_live : ∀ {cs : CForest}, CForest.live cs = false → cs.FadesF
  | .nil, _ => trivial
  | .cons t rest, h => by
    simp only [CForest.live, Bool.or_eq_false_iff] at h
    exact ⟨CTree.fades_of_not_live h.1, CForest.fades_of_not_live h.2⟩
end

mutual
/-- **A tree whose ghosts have no legs has no names on the sides of its dead strips.** -/
theorem CTree.pairSides_deadPairs_legless : ∀ {T : CTree}, T.LeglessGhosts → pairSides T.deadPairs = []
  | .copy cs, h => CForest.pairSides_deadPairs_legless (cs := cs) h
  | .strip W a b c, h => by
    obtain ⟨h₁, h₂⟩ := h
    have ih := CTree.pairSides_deadPairs_legless h₂
    simp only [CTree.deadPairs, pairSides_append, ih, List.nil_append]
    by_cases hc : CTree.live c = true
    · simp [hc, pairSides]
    · have hc' : CTree.live c = false := by simpa using hc
      obtain ⟨ha, hb⟩ := h₁ (CTree.fades_of_not_live hc')
      simp [hc', pairSides, ha, hb]
  | .decoder _ _, _ => rfl
  | .leaf _, _ => rfl

theorem CForest.pairSides_deadPairs_legless : ∀ {cs : CForest}, cs.LeglessGhostsF →
    pairSides (CForest.deadPairs cs) = []
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.deadPairs, pairSides_append, CTree.pairSides_deadPairs_legless h.1,
      CForest.pairSides_deadPairs_legless h.2, List.nil_append]
end

section State

variable {D : Type} [Fintype D] [DecidableEq D]

theorem flatMap_perm_forall₂ {g : VRec D → List ℕ} : ∀ {vs us : List (VRec D)},
    List.Forall₂ (fun v u : VRec D => v.tree.legs.Perm (u.tree.legs ++ g v)) vs us →
    (vs.flatMap fun v => v.tree.legs).Perm ((us.flatMap fun u => u.tree.legs) ++ vs.flatMap g)
  | [], [], .nil => by simp
  | v :: vs, u :: us, .cons h hr => by
    have ih := flatMap_perm_forall₂ hr
    simp only [List.flatMap_cons]
    refine perm_of_count fun x => ?_
    have e₁ := (List.perm_iff_count.mp h) x
    have e₂ := (List.perm_iff_count.mp ih) x
    simp only [List.count_append] at e₁ e₂ ⊢
    omega

/-- **The legs that the cleaning removes** (proof of Lemma 14.23): when no fringe tree along a black face is or
holds a ghost, a leg of the state is removed by the cleaning exactly when it is a name on a side of a dead strip of a
vertex tree. -/
theorem OState.clean₃_removed_all {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D}
    (hp : st.pieces = [.face ds])
    (hfr : ∀ e ∈ st.blacks.flatten, ∀ f ∈ st.fringes e, f.2.hasGhost = false ∧ notGhostF f = true)
    {n : ℕ} (hn : n ∈ st.legs) :
    n ∉ (st.clean₃ Kt).legs ↔ n ∈ st.verts.flatMap fun v => pairSides v.tree.deadPairs := by
  have hu' := uinv_clean₃' hu hp
  obtain ⟨-, hb, hpc, -⟩ := clean₃_kept Kt st
  have hfv := final_verts_clean Kt st
  have hver : List.Forall₂ (fun v u : VRec D => v.tree.legs.Perm (u.tree.legs ++ pairSides v.tree.deadPairs))
      st.verts (st.clean₃ Kt).verts := by
    refine List.Forall₂.imp (fun v u h => ?_) hfv
    have e : u.tree.legs = (CTree.clearDead v.tree).legs := by
      rw [← CTree.legs_clean u.tree, h.2.2, CTree.legs_clean]
    rw [e]
    exact CTree.legs_perm_clearDead v.tree
  have hA := flatMap_perm_forall₂ hver
  have hB : (st.clean₃ Kt).blacks.flatten.flatMap (fun e => (st.clean₃ Kt).deco.fringeLegs e) =
      st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e := by
    rw [hb]
    refine List.flatMap_congr fun e he => ?_
    have hg : ∀ f ∈ st.fringes e, f.2.hasGhost = false := fun f hf => (hfr e he f hf).1
    have h₁ := clean₃_fringes Kt st e hg
    rw [if_pos he, List.filter_eq_self.mpr fun f hf => (hfr e he f hf).2] at h₁
    show ((st.clean₃ Kt).fringes e).flatMap _ = (st.fringes e).flatMap _
    rw [h₁]
  have hC : treePieces (st.clean₃ Kt).pieces = treePieces st.pieces := by rw [hpc]
  have hobj : st.objLegs.Perm ((st.clean₃ Kt).objLegs ++ st.verts.flatMap fun v => pairSides v.tree.deadPairs) := by
    unfold OState.objLegs
    rw [hB, hC]
    refine perm_of_count fun x => ?_
    have e₁ := (List.perm_iff_count.mp hA) x
    simp only [List.count_append] at e₁ ⊢
    omega
  have hnd : ((st.clean₃ Kt).objLegs ++ st.verts.flatMap fun v => pairSides v.tree.deadPairs).Nodup :=
    hobj.nodup_iff.mp (hu.legs_obj.nodup_iff.mpr hu.legs_nodup)
  have hn' : n ∈ (st.clean₃ Kt).objLegs ++ st.verts.flatMap fun v => pairSides v.tree.deadPairs :=
    hobj.mem_iff.mp (hu.legs_obj.mem_iff.mpr hn)
  have hl' : ∀ m, m ∈ (st.clean₃ Kt).legs ↔ m ∈ (st.clean₃ Kt).objLegs := fun m => hu'.legs_obj.mem_iff.symm
  rw [hl']
  constructor
  · intro h
    rcases List.mem_append.mp hn' with h' | h'
    · exact absurd h' h
    · exact h'
  · intro h h'
    exact List.disjoint_of_nodup_append hnd h' h

/-- **The legs that the cleaning removes, two trees with legged ghosts**: when every vertex tree but the first two
has legless ghosts, those removed are the names on the sides of the dead strips of the first two trees. -/
theorem OState.clean₃_removed {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D}
    (hp : st.pieces = [.face ds])
    (hfr : ∀ e ∈ st.blacks.flatten, ∀ f ∈ st.fringes e, f.2.hasGhost = false ∧ notGhostF f = true)
    {v₁ v₂ : VRec D} {rest : List (VRec D)} (hv : st.verts = v₁ :: v₂ :: rest)
    (hrest : ∀ v ∈ rest, v.tree.LeglessGhosts) {n : ℕ} (hn : n ∈ st.legs) :
    n ∉ (st.clean₃ Kt).legs ↔ n ∈ pairSides (v₁.tree.deadPairs ++ v₂.tree.deadPairs) := by
  rw [OState.clean₃_removed_all hu hp hfr hn, hv]
  have e : (rest.flatMap fun v => pairSides v.tree.deadPairs) = [] :=
    List.flatMap_eq_nil_iff.mpr fun v hv => CTree.pairSides_deadPairs_legless (hrest v hv)
  simp only [List.flatMap_cons, e, List.append_nil, pairSides_append]

end State

end SymPlGH.Paper.Section14Record