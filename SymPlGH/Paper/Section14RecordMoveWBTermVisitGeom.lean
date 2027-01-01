module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCoreFaces
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitBlocks

/-!
# The unshaded bigon on records: the visits along the host and the entries of a face (Theorem 14.10)

In the context of the visit, the host starts at the edge of `right d` (`VisitCtx.L_head`), and the visits of the record
in host order are those of the state: along each edge its hanging trees, then the corner at its end when the state
visits it (`VisitCtx.visitTagged_eq`). The entry of a dart `w` of a white face after the visit is the stretch of its
edge after the visit, the entering side of the visit of the corner at `w`, the old items without `κQ`, and the leaving
side of the visit of the corner two steps back around the vertex (`VisitCtx.visit_entry_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

/-- The face walk backwards: across the edge of the dart before around the vertex. -/
theorem facePerm_inv_apply (st : OState Dt) (w : Dt) : (facePerm st.S)⁻¹ w = st.S.right (st.S.left⁻¹ w) := by
  apply (facePerm st.S).injective
  show _ = st.S.left (st.S.right (st.S.right (st.S.left⁻¹ w)))
  rw [st.C.pairInvolutive]
  simp

/-- **The visits of the state along an edge `y` of the host**: its hanging trees, then the corner at its end when
it is visited, as visits of the record. -/
def stateGroup (st : OState Dt) (r : Record) (e : Dt ≃ Fin r.graph.count) (csd : Dt → Option (List ℕ × List ℕ))
    (y : Dt) : List Visit :=
  (List.range (st.fringes y).length).map (Visit.fringe (e y).val) ++
    (if (csd (st.S.right y)).isSome then [Visit.corner (e (st.S.right y)).val] else [])

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The host starts at the edge of `right d`.** -/
theorem L_head : pl.L[0]'c.vf.hostCycle.length_pos = t.S.right d := by
  have hc := c.vf.hostCycle
  have hlen := hc.length_pos
  have hg : pl.L[pl.L.length - 1]'(by omega) = t.S.right pl.q := by
    have hlast := c.vf.last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have := hc.getElem_add (pl.L.length - 1) (by omega) 1
  rw [pow_one, hg] at this
  simp only [show pl.L.length - 1 + 1 = pl.L.length by omega, Nat.mod_self] at this
  rw [← this, c.hq]
  show t.S.left (t.S.right (t.S.right (t.S.left⁻¹ (t.S.right d)))) = _
  rw [t.C.pairInvolutive]
  simp

/-- **The visits of the record in host order are those of the state.** -/
theorem visitTagged_eq : V.visitTagged r =
    pl.L.flatMap fun y => (stateGroup t r e pl.csd y).map fun z => ((e y).val, z) := by
  unfold WBVisitKeys.visitTagged
  rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi, List.flatMap_map]
  refine List.flatMap_congr fun y _ => ?_
  have hlen : (WBVisitKeys.stretch r (e y).val).length = (t.fringes y).length :=
    (c.den_fringes y).length_eq.symm
  have hv : V.visited r (e (t.S.right y)).val = (pl.csd (t.S.right y)).isSome :=
    Bool.eq_iff_iff.mpr (c.visited_iff' _)
  simp only [WBVisitKeys.fringeVisits, stateGroup, hlen, c.R_enum, hv]

/-- The dart number of the corner two steps back around the vertex, read through the enumeration. -/
theorem Linv_Linv (w : Dt) :
    r.graph.Linv (r.graph.R (e ((facePerm t.S)⁻¹ w)).val) = (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val := by
  rw [facePerm_inv_apply, c.R_enum, t.C.pairInvolutive, c.vLinv_enum]

/-- **The entry of a dart of a face after the visit**, split: the stretch after the visit, the entering side of the
visit of the corner at the dart, the old items without `κQ`, the leaving side of the visit of the corner two steps back
around the vertex. -/
theorem visit_entry_split (w : Dt) (its : List RItem) :
    V.entry r (e w).val (e ((facePerm t.S)⁻¹ w)).val its =
      V.stretchItemsAfter r (e (t.S.right w)).val ++
        (if (pl.csd w).isSome then [V.enterItem r (e w).val] else []) ++
        (its.drop (r.stretchItems (e (t.S.right w)).val).length).filter (fun it => it.key != V.kQ) ++
        (if (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome then
          [V.leaveItem r (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val] else []) := by
  unfold WBVisitKeys.entry WBVisitKeys.sectorX WBVisitKeys.sectorY
  have hR : r.graph.R (e ((facePerm t.S)⁻¹ w)).val = (e (t.S.left⁻¹ w)).val := by
    rw [facePerm_inv_apply, c.R_enum, t.C.pairInvolutive]
  have hL : r.graph.L (e (t.S.left⁻¹ w)).val = (e w).val := by rw [c.L_enum]; simp
  have hv₁ : V.visited r (e w).val = (pl.csd w).isSome := Bool.eq_iff_iff.mpr (c.visited_iff' w)
  have hv₂ : V.visited r (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val = (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome :=
    Bool.eq_iff_iff.mpr (c.visited_iff' _)
  rw [c.R_enum, hR, hL, c.vLinv_enum, hv₁, hv₂]

end VisitCtx

end Ctx

/-! ## The stretch after the visit, block by block -/

/-- The block of the `k`-th hanging tree after the visit: its entering side, its items, its leaving side. -/
def fringeBlock (κ : ℕ → ℕ) (P k : ℕ) (g : Bool × RTree) : List RItem :=
  ⟨κ k, some false, P⟩ :: (g.2.ritems ++ [⟨κ k, some true, P⟩])

/-- The blocks of the hanging trees from the `k`-th on. -/
def fringeBlocks (κ : ℕ → ℕ) (P : ℕ) : ℕ → List (Bool × RTree) → List RItem
  | _, [] => []
  | k, g :: gs => fringeBlock κ P k g ++ fringeBlocks κ P (k + 1) gs

theorem mapIdx_flatten_eq_blocks (κ : ℕ → ℕ) (P : ℕ) : ∀ (gs : List (Bool × RTree)) (k : ℕ),
    (gs.mapIdx fun j g => fringeBlock κ P (j + k) g).flatten = fringeBlocks κ P k gs
  | [], _ => rfl
  | g :: gs, k => by
    rw [List.mapIdx_cons, List.flatten_cons, fringeBlocks]
    congr 1
    · simp
    · rw [← mapIdx_flatten_eq_blocks κ P gs (k + 1)]
      congr 2
      funext j g'
      congr 1; omega

/-- The stretch of an edge of `F₁` after the visit is the join of the blocks of its hanging trees. -/
theorem stretchItemsAfter_eq_blocks (r : Record) (V : WBVisitKeys) {y : ℕ} (hy : y ∈ V.host r) :
    V.stretchItemsAfter r y = fringeBlocks (V.fringeKey r y) V.PQ 0 (WBVisitKeys.stretch r y) := by
  unfold WBVisitKeys.stretchItemsAfter
  rw [if_pos hy, ← mapIdx_flatten_eq_blocks]
  rfl

theorem fringeBlocks_head (κ : ℕ → ℕ) (P k : ℕ) (g : Bool × RTree) (gs : List (Bool × RTree)) :
    ∃ Z, fringeBlocks κ P k (g :: gs) = ⟨κ k, some false, P⟩ :: Z :=
  ⟨_, rfl⟩

theorem fringeBlocks_last (κ : ℕ → ℕ) (P : ℕ) : ∀ (gs : List (Bool × RTree)) (k : ℕ), gs ≠ [] →
    ∃ A, fringeBlocks κ P k gs = A ++ [⟨κ (k + gs.length - 1), some true, P⟩]
  | [], _, h => absurd rfl h
  | [g], k, _ => ⟨⟨κ k, some false, P⟩ :: g.2.ritems, by simp [fringeBlocks, fringeBlock]⟩
  | g :: g' :: gs, k, _ => by
    obtain ⟨A, hA⟩ := fringeBlocks_last κ P (g' :: gs) (k + 1) (List.cons_ne_nil _ _)
    refine ⟨fringeBlock κ P k g ++ A, ?_⟩
    rw [fringeBlocks, hA, show k + (g :: g' :: gs).length - 1 = k + 1 + (g' :: gs).length - 1 by
      simp only [List.length_cons]; omega]
    simp only [List.append_assoc]

/-- **The leaving side of a hanging tree is followed by the entering side of the next.** -/
theorem fringeBlocks_inner (κ : ℕ → ℕ) (P : ℕ) : ∀ (gs : List (Bool × RTree)) (k j : ℕ), j + 1 < gs.length →
    ∃ A Z, fringeBlocks κ P k gs = A ++ ⟨κ (k + j), some true, P⟩ :: ⟨κ (k + j + 1), some false, P⟩ :: Z
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | g :: g' :: gs, k, 0, _ => by
    refine ⟨⟨κ k, some false, P⟩ :: g.2.ritems, g'.2.ritems ++ [⟨κ (k + 1), some true, P⟩] ++
      fringeBlocks κ P (k + 2) gs, ?_⟩
    simp [fringeBlocks, fringeBlock, List.append_assoc]
  | g :: g' :: gs, k, j + 1, h => by
    obtain ⟨A, Z, hAZ⟩ := fringeBlocks_inner κ P (g' :: gs) (k + 1) j (by simp at h ⊢; omega)
    refine ⟨fringeBlock κ P k g ++ A, Z, ?_⟩
    rw [fringeBlocks, hAZ, show k + 1 + j = k + (j + 1) by omega]
    simp only [List.append_assoc]

theorem fringeBlocks_length_items (κ : ℕ → ℕ) (P : ℕ) : ∀ (gs : List (Bool × RTree)) (k : ℕ),
    gs = [] → fringeBlocks κ P k gs = []
  | [], _, _ => rfl
  | _ :: _, _, h => by cases h

end SymPlGH.Paper.Section14Record
