module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Move
public import SymPlGH.Paper.Section14RecordMoveM2FacesRun
public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage

/-!
# The contraction reads the rotated record as its view (Lemma 14.8)

The contraction reads a face only through its surviving darts in order, the items of each dart and its content, and
it finds the face of `ra` by membership. So rotating the list of darts of a face, when the darts moved to the front
are removed by the contraction, gives the same record (`m2Core_rotDarts_any`), also when the face is that of `ra`.

When the content of the white face around `z` was rotated (`m2Wrap`), the darts of that face from `R (L z)` on are
`R (L z)` and `z` only (`M2Run.white_drop`): the face walk passes from `R (L z)` to `z` and on to `L b`, and `L b`
comes before `R (L z)` in the list. Both are removed by the contraction, and the rotation of the content keeps the
darts and the entries of every face; so the contraction reads the rotated record as its view (`m2ViewAgree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation SymPlGH.Paper.Section14OpenUnmarked

/-! ## The first face with a property, after one face is changed -/

/-- **The first face with a property after the face `i` is changed** by `g`, which keeps the property: the same
face, or the changed face `i`. -/
theorem find?_modify_cases {α : Type} (p : α → Bool) (g : α → α) (hg : ∀ x, p (g x) = p x) :
    ∀ (l : List α) (i : ℕ), ((l.modify i g).find? p = none ∧ l.find? p = none) ∨
      ∃ x, l.find? p = some x ∧ ((l.modify i g).find? p = some x ∨
        (∃ hi : i < l.length, x = l[i] ∧ (l.modify i g).find? p = some (g x)))
  | [], _ => Or.inl ⟨by simp, rfl⟩
  | a :: l, 0 => by
    simp only [List.modify_zero_cons, List.find?_cons, hg]
    cases hpa : p a
    · cases h : l.find? p with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some x => exact Or.inr ⟨x, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨a, rfl, Or.inr ⟨by simp, rfl, rfl⟩⟩
  | a :: l, i + 1 => by
    simp only [List.modify_succ_cons, List.find?_cons]
    cases hpa : p a
    · rcases find?_modify_cases p g hg l i with ⟨h₁, h₂⟩ | ⟨x, hx, h | ⟨hi, hxe, h⟩⟩
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨x, hx, Or.inl h⟩
      · exact Or.inr ⟨x, hx, Or.inr ⟨by simpa using hi, by simpa using hxe, h⟩⟩
    · exact Or.inr ⟨a, rfl, Or.inl rfl⟩

/-! ## The contraction on a rotated list of darts -/

/-- **The contraction reads the rotated list of darts of a face as the list itself**, when the darts moved to the
front are removed by the contraction; the face may be the face of `ra`. -/
theorem m2Core_rotDarts_any (r : Record) (d fi k : ℕ) (hfi : fi < r.faces.length) (hnd : (r.faces[fi]).1.Nodup)
    (hlen : (r.faces[fi]).2.1.length = (r.faces[fi]).1.length) (hk : k ≤ (r.faces[fi]).1.length)
    (hdrop : ∀ i ∈ (r.faces[fi]).1.drop k, r.graph.m2Keep (r.m2z d) i = false) :
    m2Core (r.rotDarts fi k) d = m2Core r d := by
  have hkb := keyBound_rotDarts r fi k
  have hfilt : ∀ (keep : ℕ → Bool), (∀ i ∈ (r.faces[fi]).1.drop k, keep i = false) →
      ((r.faces[fi]).1.rotate k).filter keep = (r.faces[fi]).1.filter keep := by
    intro keep hkeep
    have h0 : (List.drop k (r.faces[fi]).1).filter keep = [] :=
      List.filter_eq_nil_iff.mpr (fun i hi => by simp [hkeep i hi])
    rw [List.rotate_eq_drop_append_take hk, List.filter_append, h0]
    conv_rhs => rw [← List.take_append_drop k (r.faces[fi]).1, List.filter_append, h0]
    simp
  have e1 : (r.rotDarts fi k).m2z d = r.m2z d := rfl
  have e2 : (r.rotDarts fi k).rerootAt = r.rerootAt := rfl
  have e3 : (r.rotDarts fi k).m2Interval = r.m2Interval := rfl
  have e4 : (r.rotDarts fi k).stretchItems = r.stretchItems := rfl
  have e5 : (r.rotDarts fi k).atVertex = r.atVertex := rfl
  have e6 : (r.rotDarts fi k).stretchOf = r.stretchOf := rfl
  have e7 : (r.rotDarts fi k).faces = r.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2) := rfl
  have p1 : (r.rotDarts fi k).graph = r.graph := rfl
  have p2 : (r.rotDarts fi k).program = r.program := rfl
  have p3 : (r.rotDarts fi k).vertexTrees = r.vertexTrees := rfl
  have p4 : (r.rotDarts fi k).exprs = r.exprs := rfl
  have p5 : (r.rotDarts fi k).forms = r.forms := rfl
  have p6 : (r.rotDarts fi k).q = r.q := rfl
  unfold m2Core
  simp only [hkb, e1, e2, e3, e4, e5, e6, e7, p1, p2, p3, p4, p5, p6]
  rw [map_modify_of _ _ _ _ hfi ?_]
  · rcases find?_modify_cases (fun f : List ℕ × List (List RItem) × ℕ => decide (r.graph.m2ra (r.m2z d) ∈ f.1))
      (fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2)) (fun x => by simp [List.mem_rotate]) r.faces fi with
      h | ⟨x, hx, h | ⟨hi, hxe, h⟩⟩
    · rw [h.1, h.2]
    · rw [h, hx]
    · rw [h, hx]
      subst hxe
      simp only [Option.getD_some, faceItems_rotate _ hnd hlen, hfilt _ hdrop]
  · simp only [List.mem_rotate, faceItems_rotate _ hnd hlen, hfilt _ hdrop]

/-! ## The darts of the white face from `R (L z)` on -/

theorem dartsOf_vals {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) : ∀ (l : List ℕ), (∀ i ∈ l, i < m) →
    (dartsOf e l).map (fun x => (e x).val) = l
  | [], _ => rfl
  | i :: l, h => by
    have hi : i < m := h i List.mem_cons_self
    have ih := dartsOf_vals e l fun j hj => h j (List.mem_cons_of_mem _ hj)
    unfold dartsOf at ih ⊢
    simp only [List.filterMap_cons, hi, ↓reduceDIte, List.map_cons, ih, Equiv.apply_symm_apply]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The darts of the white face around `z` from `R (L z)` on are `R (L z)` and `z`**, when the content of that face
is rotated (`m2Wrap`): the face walk goes from `R (L z)` to `z` and on to `L b`, which comes before `R (L z)`. -/
theorem M2Run.white_drop (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hw : r.m2Wrap d = true) :
    ∀ i ∈ (r.m2White d).1.drop ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))),
      i = r.m2z d ∨ i = r.graph.R (r.graph.L (r.m2z d)) := by
  have hW : r.m2White d ∈ r.faces := m2White_mem hw
  have hw' := hw
  simp only [Record.m2Wrap, decide_eq_true_eq] at hw'
  obtain ⟨-, hrc, hlt, -⟩ := hw'
  set l := (r.m2White d).1 with hl
  have hnd : l.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 _ hW
  have hcnt : ∀ i ∈ l, i < r.graph.count := hI.facesNodup.2.1 _ hW
  obtain ⟨ds, Rm, rd, hm, hcyc, -⟩ := R.face_matched hu hW
  obtain ⟨-, j, t, hds, -⟩ := hm
  set cl := dartsOf R.e l with hcl0
  have hcc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) cl := by rw [hds] at hcyc; exact IsCycleList.of_rotate_old hcyc
  have hmap : cl.map (fun x => (R.e x).val) = l := dartsOf_vals R.e l hcnt
  have hcl : cl.length = l.length := by rw [← hmap, List.length_map]
  have val : ∀ m (hm : m < cl.length), (R.e cl[m]).val = l[m]'(by omega) := by
    intro m hm
    have h1 := List.getElem_of_eq hmap (by rw [List.length_map]; exact hm)
    rw [List.getElem_map] at h1
    exact h1
  have key : ∀ m (hm : m < cl.length) (w : Dt), (R.e w).val = l[m]'(by omega) → cl[m] = w := by
    intro m hm w hw
    apply R.e.injective
    apply Fin.ext
    rw [hw, val m hm]
  have walks := M2At.face_walks st.C R.move
  have hrcv : (R.e (st.S.right (st.S.left R.x₀))).val = r.graph.R (r.graph.L (r.m2z d)) := by
    rw [R.hR, R.hL, R.hx]; rfl
  have hlbv : (R.e (st.S.left (st.S.right R.x₀))).val = r.graph.L (r.graph.R (r.m2z d)) := by
    rw [R.hL, R.hR, R.hx]; rfl
  have hn : 0 < cl.length := List.length_pos_of_ne_nil hcc.1
  set i := l.idxOf (r.graph.R (r.graph.L (r.m2z d))) with hi
  have hil : i < l.length := List.idxOf_lt_length_iff.mpr hrc
  have hli : l[i] = r.graph.R (r.graph.L (r.m2z d)) := List.getElem_idxOf hil
  have c0 : cl[i]'(by omega) = st.S.right (st.S.left R.x₀) := key i (by omega) _ (by rw [hrcv, hli])
  have h1lt : (i + 1) % cl.length < cl.length := Nat.mod_lt _ hn
  have c1 : cl[(i + 1) % cl.length] = R.x₀ := by
    have := hcc.2.2 i (by omega)
    rw [c0, walks.2.2.1] at this
    exact this.symm
  have h2lt : ((i + 1) % cl.length + 1) % cl.length < cl.length := Nat.mod_lt _ hn
  have c2 : cl[((i + 1) % cl.length + 1) % cl.length] = st.S.left (st.S.right R.x₀) := by
    have := hcc.2.2 ((i + 1) % cl.length) h1lt
    rw [c1, walks.2.2.2] at this
    exact this.symm
  have hlb : l.idxOf (r.graph.L (r.graph.R (r.m2z d))) = ((i + 1) % cl.length + 1) % cl.length := by
    have e := val _ h2lt
    rw [c2, hlbv] at e
    rw [e]
    exact List.Nodup.idxOf_getElem hnd _ _
  rw [hlb] at hlt
  intro y hy
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
  rw [List.length_drop] at hs
  rw [List.getElem_drop]
  rcases Nat.lt_or_ge s 2 with h2 | h2
  · rcases Nat.lt_or_ge s 1 with h1 | h1
    · have : s = 0 := by omega
      subst this
      right; simpa using hli
    · have hs1 : s = 1 := by omega
      subst hs1
      left
      have hm : (i + 1) % cl.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have e := val _ h1lt
      rw [c1, R.hx] at e
      rw [e]
      simp only [hm]
  · exfalso
    have hm : (i + 1) % cl.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (i + 1 + 1) % cl.length = i + 1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm, hm2] at hlt
    omega

/-! ## The rotation of a content keeps the darts and the entries -/

/-- **The rotation of the content of a face keeps the darts, the entries of every face and the dart code.** -/
theorem rotFace_darts {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi p k : ℕ) :
    (r.rotFace ops fi p k).graph = r.graph ∧
      (r.rotFace ops fi p k).faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1)) := by
  unfold Record.rotFace
  split
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    show (r.faces.modify fi fun f => (f.1, f.2.1, _)).map _ = _
    by_cases hfi : fi < r.faces.length
    · exact map_modify_of _ _ _ _ hfi rfl
    · rw [List.modify_eq_self (by omega)]

section View

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The contraction reads the rotated record as its view.** -/
theorem m2ViewAgree : M2ViewAgree Kt K letters decs PM ops := by
  intro Dt _ _ st r nm d facts
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts
  unfold Record.m2RotView
  split_ifs with hw
  · set r₁ := m2RotStage ops r d with hr₁
    have he : r₁ = ({ r with program := (r.m2RotDual d).2 } : Record).rotFace ops (r.m2WhiteIdx d)
        (r.m2RotDual d).1 ((r.m2RotDual d).2.word (r.m2RotDual d).1).length := by
      rw [hr₁]; unfold m2RotStage; simp only [hw, ↓reduceIte]
    obtain ⟨hg, hf⟩ := rotFace_darts ops ({ r with program := (r.m2RotDual d).2 } : Record) (r.m2WhiteIdx d)
      (r.m2RotDual d).1 ((r.m2RotDual d).2.word (r.m2RotDual d).1).length
    rw [← he] at hg hf
    change r₁.faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1)) at hf
    change r₁.graph = r.graph at hg
    obtain ⟨hfi, hget⟩ := m2White_get hw
    have hW : r.faces[r.m2WhiteIdx d] = r.m2White d := by
      rw [List.getElem?_eq_getElem hfi] at hget; exact Option.some.inj hget
    have hlen₁ : r₁.faces.length = r.faces.length := by
      rw [← List.length_map (f := fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1)), hf, List.length_map]
    have hfi₁ : r.m2WhiteIdx d < r₁.faces.length := by rw [hlen₁]; exact hfi
    have hpair : ((r₁.faces[r.m2WhiteIdx d]).1, (r₁.faces[r.m2WhiteIdx d]).2.1) =
        ((r.m2White d).1, (r.m2White d).2.1) := by
      have h1 := List.getElem_of_eq hf (by rw [List.length_map]; exact hfi₁)
      rw [List.getElem_map, List.getElem_map] at h1
      rw [h1, hW]
    simp only [Prod.mk.injEq] at hpair
    have hWm : r.m2White d ∈ r.faces := m2White_mem hw
    have hz : r₁.m2z d = r.m2z d := by unfold Record.m2z; rw [hg]
    symm
    refine m2Core_rotDarts_any r₁ d (r.m2WhiteIdx d) _ hfi₁ ?_ ?_ ?_ ?_
    · rw [hpair.1]; exact (List.nodup_flatMap.mp hI.facesNodup.1).1 _ hWm
    · rw [hpair.1, hpair.2]; exact hI.facesNodup.2.2 _ hWm
    · rw [hpair.1]; exact List.idxOf_le_length
    · rw [hpair.1, hg, hz]
      intro i hi
      rcases R.white_drop hu hI hw i hi with rfl | rfl <;> simp [DartCode.m2Keep]
  · unfold m2RotStage; simp only [hw, Bool.false_eq_true, ↓reduceIte]

end View

end SymPlGH.Paper.Section14Record
