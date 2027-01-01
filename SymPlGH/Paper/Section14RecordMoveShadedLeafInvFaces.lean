module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvTrees
public import SymPlGH.Paper.Section14RecordMoveShadedLeafApplies
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordMoveShadedInvFacesShape
public import SymPlGH.Paper.Section14RecordMoveShadedFacesMatch
public import SymPlGH.Paper.Section14RecordMoveM2FacesOld
public import SymPlGH.Paper.Section14RecordNormRecEntries
public import SymPlGH.Paper.Section14RecordMoveShadedInvKeyed

/-!
# The shaded doubled leaf on records: the darts of the faces after the move (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon, the faces after the shaded doubled leaf are the faces of the record, renumbered, their
entries carried through the re-rooting and the steps of the normal forms (`Record.slFi`), but the face `W` across the
leaf, which is replaced by the merged face: its darts are those of `W` listed to end at `L d`, but the last two
(`Record.slDarts`), and its entries are the carried entries of these darts, the first with the graft of the hub and
the white corner of the hub appended, the sides of the removed crossings of the hub dropped (`Record.slMents'`;
`shadedLeafOp_faces`). In the final digon one face is left, with no dart.

A face of a record that describes an open state lists its darts along the walk of the faces
(`face_succ_of_denotes`). So `W`, listed to end at `L d`, ends with `R d, L d`, and away from the final digon it has a
third dart; no face holds a dart of the bigon (`SLFaceShape`, `slFaceShape_of_denotes`). Hence the darts of the faces
after the move are distinct surviving darts, renumbered by rank, each face with an entry for each of its darts
(`shadedLeafOp_facesNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The pieces of the merged face -/

section Pieces

variable (r : Record) (d : ℕ)

/-- The re-keying of the items by the re-rooting of the two ends. -/
def Record.slRR : RItem → RItem :=
  fun it => (it.reroot r.sbKeyBound (r.slParts d).vy.2).reroot r.sbKeyBound (r.slParts d).vx.2

/-- The graft at the hub. -/
def Record.slGh : RTree := if r.graph.slSide d then (r.slParts d).xg else (r.slParts d).yg

/-- The darts of the merged face, before the renumbering. -/
def Record.slDarts : List ℕ := (endAt r.program (r.slW d) (r.graph.L d)).1.dropLast.dropLast

/-- The first entry of the merged face, before the steps: the old entry with the graft of the hub and the white
corner of the hub appended. -/
def Record.slE₁ : List RItem := (r.slEn d).headD [] ++ (r.slGh d).ritems ++ r.slSegR d

/-- The entries of the merged face, through the re-rooting and the steps of the normal forms. -/
def Record.slMents : List (List RItem) :=
  (r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast).map fun e =>
    NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))

/-- The removed crossings of the hub. -/
def Record.slStubsH : List (ℕ × ℕ × Bool) := (r.slStubs d).filter fun x => decide (x.1 ∉ (r.slTu₀ d).keys)

/-- The entries of the merged face without the sides of the removed crossings of the hub. -/
def Record.slMents' : List (List RItem) :=
  (r.slMents d).map fun e => e.filter fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)

/-- A face other than `W` after the move: its darts renumbered and its entries carried. -/
def Record.slFi (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  renumberFace (ubKeep r.graph d)
    (f.1, f.2.1.map fun e => NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d)), f.2.2)

end Pieces

/-! ## The faces after the move -/

section Faces

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

/-- **The faces after the shaded doubled leaf**, away from the final digon. -/
theorem shadedLeafOp_faces (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) :
    ∃ c, r'.faces = r.faces.mapIdx fun i f => if i = Section14Record.faceOf r (r.graph.L d) then
      renumberFace (ubKeep r.graph d) (r.slDarts d, r.slMents' d, c) else r.slFi d f := by
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hfin
      rw [hf] at hfin; cases hfin
    · cases h
      exact ⟨_, rfl⟩

/-- **The faces after the shaded doubled leaf in the final digon.** -/
theorem shadedLeafOp_faces_final (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true) :
    ∃ c, r'.faces = [([], [], c)] := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨-, -, -, -, hfa⟩ | ⟨hf', -⟩
  · exact hfa
  · rw [hf] at hf'; cases hf'

end Faces

/-! ## Lists -/

theorem mem_mapIdx_sl {α β : Type} (g : ℕ → α → β) :
    ∀ (l : List α) {b : β}, b ∈ l.mapIdx g → ∃ (i : ℕ) (hi : i < l.length), b = g i l[i]
  | [], _, h => by simp at h
  | a :: l, b, h => by
    rw [List.mapIdx_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_mapIdx_sl (fun i => g (i + 1)) l h
      exact ⟨i + 1, by simp; omega, rfl⟩

theorem flatMap_mapIdx_sl {α γ : Type} (k : ℕ → ℕ) (p : γ → List ℕ) :
    ∀ (l : List α) (g : ℕ → α → γ) (q : ℕ → α → List ℕ), (∀ i a, p (g i a) = (q i a).map k) →
      (l.mapIdx g).flatMap p = ((l.mapIdx q).flatten).map k
  | [], _, _, _ => rfl
  | a :: l, g, q, h => by
    rw [List.mapIdx_cons, List.mapIdx_cons, List.flatMap_cons, List.flatten_cons, List.map_append, h,
      flatMap_mapIdx_sl k p l (fun i => g (i + 1)) (fun i => q (i + 1)) fun i a => h (i + 1) a]

theorem flatten_mapIdx_subperm_sl {α : Type} (s : α → List ℕ) :
    ∀ (l : List α) (q : ℕ → α → List ℕ), (∀ i (hi : i < l.length), (q i l[i]).Subperm (s l[i])) →
      (l.mapIdx q).flatten.Subperm (l.flatMap s)
  | [], _, _ => by simp
  | a :: l, q, h => by
    rw [List.mapIdx_cons, List.flatten_cons, List.flatMap_cons]
    exact (h 0 (by simp)).append
      (flatten_mapIdx_subperm_sl s l (fun i => q (i + 1)) fun i hi => h (i + 1) (by simp; omega))

theorem mem_flatten_mapIdx_sl {α : Type} (q : ℕ → α → List ℕ) (l : List α) {x : ℕ}
    (hx : x ∈ (l.mapIdx q).flatten) : ∃ (i : ℕ) (hi : i < l.length), x ∈ q i l[i] := by
  obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_mapIdx_sl q l hL
  exact ⟨i, hi, hxL⟩

/-- **A list along a walk, ending at `x`**, whose dart before `x` is the only dart of the list walked onto `x`, and in
which the dart after `x` is neither `x` nor `y`: it ends with `y, x` after a nonempty run. -/
theorem cycle_end_two (F : ℕ → ℕ) (rl : List ℕ)
    (hs : ∀ (i : ℕ) (hi : i < rl.length), F rl[i] = rl[(i + 1) % rl.length]'(Nat.mod_lt _ (by omega)))
    (hne : rl ≠ []) {x y : ℕ} (hlast : rl.getLastD 0 = x) (hinj : ∀ a ∈ rl, F a = x → a = y)
    (h0 : F x ≠ y) (h1 : F x ≠ x) : ∃ M : List ℕ, M ≠ [] ∧ rl = M ++ [y, x] := by
  have hn : 0 < rl.length := List.length_pos_of_ne_nil hne
  set n := rl.length with hnd
  have hl : rl[n - 1]'(by omega) = x := by
    rw [← hlast, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hn2 : 2 ≤ n := by
    by_contra hc
    have h1' : n = 1 := by omega
    have := hs 0 (by omega)
    have e1 : rl[(0 + 1) % rl.length]'(Nat.mod_lt _ (by omega)) = rl[0]'(by omega) := by
      congr 1; rw [← hnd, h1']
    have e0 : rl[0]'(by omega) = x := by rw [← hl]; congr 1; omega
    rw [e1, e0] at this
    exact h1 this
  have hy : rl[n - 2]'(by omega) = y := by
    refine hinj _ (List.getElem_mem _) ?_
    rw [hs (n - 2) (by omega)]
    rw [← hl]
    congr 1
    rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have h0' : rl[0]'(by omega) = F x := by
    rw [← hl, hs (n - 1) (by omega)]
    congr 1
    rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  have hn3 : 3 ≤ n := by
    by_contra hc
    have h2 : n = 2 := by omega
    apply h0
    rw [← h0', ← hy]
    congr 1
    omega
  refine ⟨rl.take (n - 2), ?_, ?_⟩
  · intro e
    have := congrArg List.length e
    simp only [List.length_take, List.length_nil] at this
    omega
  · conv_lhs => rw [← List.take_append_drop (n - 2) rl]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_cons, List.length_nil]; omega
    · intro i h₁ h₂
      simp only [List.length_cons, List.length_nil] at h₂
      rw [List.getElem_drop]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using hy
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        rw [← hl]
        congr 1
        omega

/-! ## The faces of a record along the walk of the faces -/

section Walk

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A face of the record is a cycle of the walk of the faces** of the state, read through the enumeration. -/
theorem face_dartsOf_cycle {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) (dartsOf e f.1) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, hom⟩, ws, hws, hF⟩, -⟩ := hd
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨-, j, t, hds, -⟩ := hom
    have hc := (hu.records.outerCycle ds₀ (by rw [hp]; exact List.mem_singleton_self _)).1
    rw [hds] at hc
    exact IsCycleList.of_rotate hc
  · obtain ⟨w, hw, hR⟩ := exists_forall₂_left_of_mem hF.flip f hf |>.imp fun w h => h
    obtain ⟨-, j, t, hds, -⟩ := hR
    have hc := (hu.records.whiteCycle w.ds (List.mem_map.mpr ⟨w, hws.mem_iff.mp hw, rfl⟩)).1
    rw [hds] at hc
    exact IsCycleList.of_rotate hc

/-- **A face of the record, listed from any of its darts, lists them along the walk of the faces.** -/
theorem face_succ_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (m : ℕ) :
    ∀ (i : ℕ) (hi : i < (f.1.rotate m).length), r.graph.F (f.1.rotate m)[i] =
      (f.1.rotate m)[(i + 1) % (f.1.rotate m).length]'(Nat.mod_lt _ (by omega)) := by
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hc := (face_dartsOf_cycle hd hu hf).rotate m
  have hv : ((dartsOf e f.1).rotate m).map (fun x => (e x).val) = f.1.rotate m := by
    rw [List.map_rotate, dartsOf_val_norm e f.1 hlt]
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hlen : ((dartsOf e f.1).rotate m).length = (f.1.rotate m).length := by rw [← hv, List.length_map]
  intro i hi
  have hi' : i < ((dartsOf e f.1).rotate m).length := by omega
  have e₁ : (f.1.rotate m)[i] = (e (((dartsOf e f.1).rotate m)[i]'hi')).val := by
    simp only [← hv, List.getElem_map]
  have e₂ : (f.1.rotate m)[(i + 1) % (f.1.rotate m).length]'(Nat.mod_lt _ (by omega)) =
      (e (((dartsOf e f.1).rotate m)[(i + 1) % ((dartsOf e f.1).rotate m).length]'(Nat.mod_lt _ (by omega)))).val := by
    simp only [← hv, List.getElem_map, List.length_map]
  rw [e₁, e₂, ← hF, hc.2.2 i hi']

end Walk

/-! ## The face `W` across the leaf -/

/-- **The face `W` across a shaded doubled leaf** that the record operation reads: a face of the record holding `L d`,
which listed to end at `L d` ends with `R d, L d` after a nonempty run; no face holds a dart of the bigon; and the
mate of the bigon's dart at the hub is `L d`. -/
structure SLFaceShape (r : Record) (d : ℕ) : Prop where
  W_lt : Section14Record.faceOf r (r.graph.L d) < r.faces.length
  W_mem : r.slW d ∈ r.faces
  L_mem : r.graph.L d ∈ (r.slW d).1
  ends : ∃ M : List ℕ, M ≠ [] ∧ (endAt r.program (r.slW d) (r.graph.L d)).1 = M ++ [r.graph.R d, r.graph.L d]
  bigon_out : ∀ f ∈ r.faces, d ∉ f.1 ∧ r.graph.F d ∉ f.1
  RF : r.graph.R (r.graph.F d) = r.graph.L d

section Shape

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The face `W` across a shaded doubled leaf where the move applies**, away from the final digon
(`SLFaceShape`). -/
theorem slFaceShape_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) : SLFaceShape r d := by
  obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  set zR := st.S.right y with hzR
  set zL := st.S.left y with hzL
  have hRd : (e zR).val = r.graph.R d := by rw [eR, hyd]
  have hLd : (e zL).val = r.graph.L d := by rw [eL, hyd]
  have hfz : SymPlGH.Decision.Even.Open.facePerm st.S zR = zL := by
    show st.S.left (st.S.right (st.S.right y)) = st.S.left y
    rw [hpair]
  have hwR : st.C.faceColour zR = false := by rw [st.C.colourAcrossEdge, hcol]; rfl
  have hwL : st.C.faceColour zL = false := by
    rw [← hfz, show SymPlGH.Decision.Even.Open.facePerm st.S zR = (st.S.left * st.S.right) zR from rfl, st.C.colourAtFace]; exact hwR
  obtain ⟨-, -, -, hLR, -⟩ := ha
  -- the bigon's darts
  have hFd : r.graph.F d = (e (SymPlGH.Decision.Even.Open.facePerm st.S y)).val := by rw [hF, hyd]
  have hshy : st.C.faceColour (SymPlGH.Decision.Even.Open.facePerm st.S y) = true := by
    rw [show SymPlGH.Decision.Even.Open.facePerm st.S y = (st.S.left * st.S.right) y from rfl, st.C.colourAtFace]; exact hcol
  -- the face of `L d`
  have mL := white_mem_face hd hu hwL
  rw [hLd] at mL
  obtain ⟨hWm, hLm⟩ := faceOf_mem mL
  replace hWm : r.slW d ∈ r.faces := hWm
  replace hLm : r.graph.L d ∈ (r.slW d).1 := hLm
  have hWlt := faceOf_lt mL
  have hndW : (r.slW d).1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 _ hWm
  -- the dart after `L d` on the walk
  have hFL : r.graph.F (r.graph.L d) = (e (SymPlGH.Decision.Even.Open.facePerm st.S zL)).val := by rw [hF, hLd]
  have hFLR : SymPlGH.Decision.Even.Open.facePerm st.S zL ≠ zR := by
    intro h
    have : r.graph.F (r.graph.L d) = r.graph.R d := by rw [hFL, h, hRd]
    have hfin' : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := by
      rw [hLR]; exact this
    unfold DartCode.slFinal at hfin
    simp [hfin'] at hfin
  have hFLL : SymPlGH.Decision.Even.Open.facePerm st.S zL ≠ zL := by
    intro h
    obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := leaf_darts_distinct (st := st) hy.1
    have h1 : st.S.left (st.S.right (st.S.left y)) = st.S.left y := h
    have h2 : st.S.right (st.S.left y) = y := st.S.left.injective h1
    have h3 : st.S.right (st.S.right (st.S.left y)) = st.S.right y := congrArg st.S.right h2
    rw [hpair] at h3
    exact d₄ h3
  refine ⟨hWlt, hWm, hLm, ?_, ?_, ?_⟩
  · -- the listing of `W` to end at `L d`
    set rl := (endAt r.program (r.slW d) (r.graph.L d)).1 with hrl
    have hrl' : rl = (r.slW d).1.rotate ((r.slW d).1.idxOf (r.graph.L d) + 1) := rfl
    have hidx : (r.slW d).1.idxOf (r.graph.L d) < (r.slW d).1.length := List.idxOf_lt_length_of_mem hLm
    have hs : ∀ (i : ℕ) (hi : i < rl.length), r.graph.F rl[i] =
        rl[(i + 1) % rl.length]'(Nat.mod_lt _ (by omega)) :=
      face_succ_of_denotes hd hu hI hWm ((r.slW d).1.idxOf (r.graph.L d) + 1)
    have hne : rl ≠ [] := by
      rw [hrl']; intro h; rw [List.rotate_eq_nil_iff] at h; rw [h] at hLm; cases hLm
    have hlast : rl.getLastD 0 = r.graph.L d := by
      rw [hrl', getLastD_rotate_succ_sb _ _ hidx, List.getElem_idxOf]
    refine cycle_end_two r.graph.F rl hs hne hlast (fun a ha' hFa => ?_) ?_ ?_
    · have hac : a < r.graph.count := hI.facesNodup.2.1 _ hWm a (by rw [hrl'] at ha'; exact List.mem_rotate.mp ha')
      obtain ⟨z, rfl⟩ : ∃ z : Dt, (e z).val = a := ⟨e.symm ⟨a, hac⟩, by simp⟩
      rw [← hF, ← hLd, ← hfz] at hFa
      rw [← hRd]
      exact congrArg (fun z => (e z).val) ((SymPlGH.Decision.Even.Open.facePerm st.S).injective (hinj _ _ hFa))
    · rw [hFL, ← hRd]; exact fun h => hFLR (hinj _ _ h)
    · rw [hFL, ← hLd]; exact fun h => hFLL (hinj _ _ h)
  · intro f hf
    obtain ⟨L, -, hmem, hwhite⟩ := face_white_of_denotes hd hu hf
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [← hyd] at hx
      have := hwhite y ((hmem y).mpr hx); rw [hcol] at this; cases this
    · rw [hFd] at hx
      have := hwhite _ ((hmem _).mpr hx); rw [hshy] at this; cases this
  · rw [hFd, ← eR, ← hLd]
    show (e (st.S.right (st.S.left (st.S.right y)))).val = (e (st.S.left y)).val
    rw [hy.2.2.1, hpair]

end Shape

/-! ## The darts after the move -/

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {r : Record} {d : ℕ}

theorem slW_eq_getElem (h : SLFaceShape r d) : r.slW d = r.faces[Section14Record.faceOf r (r.graph.L d)]'h.W_lt := by
  unfold Record.slW; rw [List.getD_eq_getElem _ _ h.W_lt]

/-- The darts of the merged face are the run of `W` before `R d, L d`. -/
theorem slDarts_eq {M : List ℕ}
    (hM : (endAt r.program (r.slW d) (r.graph.L d)).1 = M ++ [r.graph.R d, r.graph.L d]) : r.slDarts d = M := by
  unfold Record.slDarts
  rw [hM, show M ++ [r.graph.R d, r.graph.L d] = (M ++ [r.graph.R d]) ++ [r.graph.L d] by simp,
    List.dropLast_concat, List.dropLast_concat]

section Shape

variable (hI : RunInv K r) (h : SLFaceShape r d)
include hI h

/-- **The darts of the faces after the move, before the renumbering**: distinct surviving darts. -/
theorem sl_pre_darts :
    ((r.faces.mapIdx fun i f => if i = Section14Record.faceOf r (r.graph.L d) then r.slDarts d else f.1).flatten).Nodup ∧
    ∀ x ∈ (r.faces.mapIdx fun i f => if i = Section14Record.faceOf r (r.graph.L d) then r.slDarts d else f.1).flatten,
      ubKeep r.graph d x = true ∧ x < r.graph.count := by
  obtain ⟨M, -, hM⟩ := h.ends
  have hD := slDarts_eq hM
  have hnd := hI.facesNodup.1
  have hndW : (r.slW d).1.Nodup := (List.nodup_flatMap.mp hnd).1 _ h.W_mem
  have hrot : (endAt r.program (r.slW d) (r.graph.L d)).1.Perm (r.slW d).1 := List.rotate_perm _ _
  have hndG : (M ++ [r.graph.R d, r.graph.L d]).Nodup := by rw [← hM]; exact hrot.nodup_iff.mpr hndW
  have hMsub : M.Subperm (r.slW d).1 := by
    refine List.Subperm.trans ?_ (hM ▸ hrot).subperm
    exact (List.sublist_append_left _ _).subperm
  have hRW : r.graph.R d ∈ (r.slW d).1 := hrot.subset (by rw [hM]; simp)
  have hsub := flatten_mapIdx_subperm_sl Prod.fst r.faces
    (fun i f => if i = Section14Record.faceOf r (r.graph.L d) then r.slDarts d else f.1) (fun i hi => by
      split
      · rename_i hi'
        subst hi'
        rw [hD, ← slW_eq_getElem h]; exact hMsub
      · exact List.Subperm.refl _)
  refine ⟨subperm_nodup hsub hnd, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_flatten_mapIdx_sl _ r.faces hx
  have hmem : r.faces[i] ∈ r.faces := List.getElem_mem hi
  have huq : ∀ {a b y : ℕ}, a < r.faces.length → b < r.faces.length → y ∈ (r.faces.getD a ([], [], 0)).1 →
      y ∈ (r.faces.getD b ([], [], 0)).1 → a = b := fun ha hb h1 h2 =>
    sb_face_idx_unique (ds := Prod.fst) hnd ([], [], 0) ha hb h1 h2
  have hW' : r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0) = r.slW d := rfl
  have hgi : r.faces.getD i ([], [], 0) = r.faces[i] := List.getD_eq_getElem _ _ hi
  have hRF := h.RF
  split at hxi
  · rename_i hi'
    subst hi'
    rw [hD] at hxi
    have hxW : x ∈ (r.slW d).1 := hMsub.subset hxi
    have hxR : x ≠ r.graph.R d := fun e => by
      rw [e] at hxi
      exact (List.nodup_append.mp hndG).2.2 _ hxi _ (by simp) rfl
    have hxL : x ≠ r.graph.L d := fun e => by
      rw [e] at hxi
      exact (List.nodup_append.mp hndG).2.2 _ hxi _ (by simp) rfl
    refine ⟨?_, hI.facesNodup.2.1 _ h.W_mem x hxW⟩
    rw [ubKeep_iff, hRF]
    exact ⟨fun e => (h.bigon_out _ h.W_mem).1 (e ▸ hxW), fun e => (h.bigon_out _ h.W_mem).2 (e ▸ hxW), hxR, hxL⟩
  · rename_i hne
    refine ⟨?_, hI.facesNodup.2.1 _ hmem x hxi⟩
    rw [ubKeep_iff, hRF]
    refine ⟨fun e => (h.bigon_out _ hmem).1 (e ▸ hxi), fun e => (h.bigon_out _ hmem).2 (e ▸ hxi), fun e => hne ?_,
      fun e => hne ?_⟩
    · exact huq (y := r.graph.R d) hi h.W_lt (by rw [hgi, ← e]; exact hxi) (by rw [hW']; exact hRW)
    · exact huq (y := r.graph.L d) hi h.W_lt (by rw [hgi, ← e]; exact hxi) (by rw [hW']; exact h.L_mem)

/-- **The merged face has an entry for each of its darts.** -/
theorem slMents'_length : (r.slMents' d).length = (r.slDarts d).length := by
  obtain ⟨M, hM0, hM⟩ := h.ends
  rw [slDarts_eq hM]
  have hl := hI.facesNodup.2.2 _ h.W_mem
  have hg : (endAt r.program (r.slW d) (r.graph.L d)).1.length = M.length + 2 := by rw [hM]; simp
  have hM1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM0
  simp only [endAt, List.length_rotate] at hg
  simp only [Record.slMents', Record.slMents, Record.slEn, endAt, List.length_map, List.length_cons,
    List.length_dropLast, List.length_drop, List.length_rotate]
  omega

end Shape

end Record

section Nodup

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

/-- **The darts of the faces after the shaded doubled leaf** are distinct surviving darts, renumbered by rank, each
face with an entry for each of its darts. -/
theorem shadedLeafOp_facesNodup (hI : RunInv K r) (h : shadedLeafOpAt ops test scale r d = some r')
    (hFS : r.graph.slFinal d = false → SLFaceShape r d) :
    (r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
      ∀ f ∈ r'.faces, f.2.1.length = f.1.length := by
  obtain ⟨-, hg, -, -, -⟩ := shadedLeafOp_some ops test scale h
  cases hfin : r.graph.slFinal d
  · have hS := hFS hfin
    obtain ⟨c, hfa⟩ := shadedLeafOp_faces ops test scale h hfin
    obtain ⟨hnd, hk⟩ := Record.sl_pre_darts hI hS
    have hflat : r'.faces.flatMap Prod.fst =
        ((r.faces.mapIdx fun i f => if i = Section14Record.faceOf r (r.graph.L d) then r.slDarts d else f.1).flatten).map
          (rankBelow (ubKeep r.graph d)) := by
      rw [hfa]
      refine flatMap_mapIdx_sl _ _ _ _ _ fun i a => ?_
      split <;> rfl
    refine ⟨?_, fun f hf i hi => ?_, fun f hf => ?_⟩
    · rw [hflat]
      exact hnd.map_on fun x hx y hy hxy => rankBelow_injective _ (hk x hx).1 (hk y hy).1 hxy
    · have hi' : i ∈ r'.faces.flatMap Prod.fst := List.mem_flatMap.mpr ⟨f, hf, hi⟩
      rw [hflat] at hi'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi'
      rw [hg]
      exact rankBelow_lt _ (hk x hx).2 (hk x hx).1
    · rw [hfa] at hf
      obtain ⟨j, hj, rfl⟩ := mem_mapIdx_sl _ r.faces hf
      split
      · simp only [renumberFace, List.length_map]
        exact Record.slMents'_length hI hS
      · simp only [Record.slFi, renumberFace, List.length_map]
        exact hI.facesNodup.2.2 _ (List.getElem_mem hj)
  · obtain ⟨c, hfa⟩ := shadedLeafOp_faces_final ops test scale h hfin
    rw [hfa]
    simp

end Nodup

end SymPlGH.Paper.Section14Record
