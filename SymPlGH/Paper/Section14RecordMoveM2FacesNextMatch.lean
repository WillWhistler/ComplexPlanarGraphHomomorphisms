module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNextLists
public import SymPlGH.Paper.Section14RecordMoveCleanLegless

/-!
# The entries of a white face after the contraction, assembled (Lemma 14.8)

For a white face of the state matched by a face of the record, its image after the contraction, in any state that
keeps the face data of the state after the contraction (`OState.FacesKept`), reads at every dart of the record's face
after the move, with the dart before it, the legs of the entry of the record after the move; and it is listed by
those darts from some dart (`M2Run.next_white_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- A list of legs read as items. -/
theorem eq_map_inl_itemLegs : ∀ {l : List SymPlGH.Decision.Even.Open.Item}, (∀ x ∈ l, ∃ n, x = Sum.inl n) →
    l = (itemLegs l).map Sum.inl
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨n, rfl⟩ := h x List.mem_cons_self
    have ih := eq_map_inl_itemLegs (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons] at ih ⊢
    exact congrArg _ ih

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The entries and the list of the image of a white face after the contraction.** -/
theorem M2Run.next_white_core (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    (hlive : r.m2Tx d ≠ .equality .nil)
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = R.ys.length)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hmov : readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) R.yf R.ys)
      (intervalItems (r.m2Fz d)) = R.yf)
    (hps0 : intervalPieces (r.m2Fz d) = [] → R.ys = [] ∧ r.m2OldLegs nm d = [])
    {m : ℕ} (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {t : OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hK : OState.FacesKept R.next t)
    (hS : t.S = R.next.S)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : WRec Dt} (hw : w ∈ st.whites)
    (hm : FaceMatch K r nm R.e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) :
    List.Forall₂ (fun (ww : _ × _) (its : List RItem) => t.frame.dc.entry ww.1 ww.2 =
        (readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      ((dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).zip
        ((dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate
          ((dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map
            (rankBelow (r.graph.m2Keep (r.m2z d))))).length - 1)))
      ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (r.m2FaceE d f)) ∧
    ∃ j, (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds =
      (dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j := by
  set keep := r.graph.m2Keep (r.m2z d) with hkeep
  set F := (f.1.filter keep).map (rankBelow keep) with hF
  set flag := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag with hflag
  have hcw := hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)
  obtain ⟨j, -, hds, -⟩ := hm.2
  have hlt : ∀ i ∈ f.1, i < r.graph.count := hI.facesNodup.2.1 f hf
  obtain ⟨j', hj'⟩ := R.white_ds e' he' ⟨j, hds⟩ hcw.1 hlt
  refine ⟨?_, j', hj'⟩
  have hu' := (R.next_spec hu laws).1
  have hw' : m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w ∈ R.next.whites := by
    show _ ∈ (((st.liftAt R.c).m2Norm R.x₀).m2Next Kt R.x₀ R.move₁ R.yf R.ys).strip.whites
    rw [m2_whites_strip]; exact List.mem_map_of_mem hw
  have hcw' := hu'.records.whiteCycle _ (List.mem_map_of_mem hw')
  rw [hj'] at hcw'
  have hL := IsCycleList.of_rotate_old hcw'.1
  have hFm : ∀ i ∈ F, i < m := by
    intro i hi
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hi₀f, hk⟩ := List.mem_filter.mp hi₀
    have hm2 := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
    obtain ⟨y, hy⟩ := (hm2 (R.e.symm ⟨i₀, hlt i₀ hi₀f⟩)).2 (by simp only [Equiv.apply_symm_apply]; rw [R.hx]; exact hk)
    have := he' y
    rw [hy, Equiv.apply_symm_apply] at this
    rw [← this]; exact (e' y).isLt
  rw [forall₂_entries_iff hL]
  refine ⟨by rw [List.length_map, dartsOf_length e' F hFm, hF, List.length_map], fun k hk hk' => ?_⟩
  set y := (dartsOf e' F)[k] with hy
  have hyv : (e' y).val = F[k]'(by rw [← dartsOf_length e' F hFm]; exact hk) := dartsOf_getElem e' F hFm k hk
  have hkf : k < (f.1.filter keep).length := by
    have := dartsOf_length e' F hFm
    rw [hF, List.length_map] at this
    rw [← this]; exact hk
  set i := (f.1.filter keep)[k] with hi
  have hiF : F[k]'(by rw [← dartsOf_length e' F hFm]; exact hk) = rankBelow keep i := by simp [hF, hi]
  have hifk := List.getElem_mem (l := f.1.filter keep) hkf
  rw [← hi] at hifk
  obtain ⟨hif, hik⟩ := List.mem_filter.mp hifk
  -- the record dart of `y` is `i`
  have hyi : (R.e (flag y)).val = i := by
    have h1 := he' y
    rw [hyv, hiF] at h1
    have hky : keep (R.e (flag y)).val = true := by
      have hm2 := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
      have := (hm2 (flag y)).1 ⟨y, rfl⟩
      rw [hkeep, ← R.hx]; exact this
    exact rankBelow_injective keep hky hik h1.symm
  have hits : ((f.1.filter keep).map (r.m2FaceE d f))[k]'hk' = r.m2FaceE d f i := by simp [hi]
  rw [hits]
  -- the dart is white
  have hwhite : st.C.faceColour (flag y) = false := by
    have hmem : flag y ∈ w.ds := by
      rw [hds, List.mem_rotate, mem_dartsOf]; rw [hyi]; exact hif
    exact hcw.2 _ hmem
  have hlegs := R.next_dart_legs hu hI hD hlive hYs hYo hmov hps0 hf y hwhite (by rw [hyi]; exact hif)
  rw [hyi] at hlegs
  rw [← hlegs]
  -- the entry of the kept state reads legs only
  have hentry : t.frame.dc.entry y ((facePerm R.next.S)⁻¹ y) = R.next.deco.entry y ((facePerm R.next.S)⁻¹ y) := by
    show (t.deco.fringeLegs (t.deco.right y)).map Sum.inl ++ t.deco.seg (t.deco.right _) =
      (R.next.deco.fringeLegs (R.next.deco.right y)).map Sum.inl ++ R.next.deco.seg (R.next.deco.right _)
    have hr : t.deco.right = R.next.deco.right := by
      show (⇑t.S.right : _ → _) = ⇑R.next.S.right
      rw [hS]
    rw [hr, hK.fringeLegs]
    show _ ++ t.seg _ = _ ++ R.next.seg _
    rw [hK.seg]
  rw [hentry]
  apply eq_map_inl_itemLegs
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
  · refine hu'.seg_legs _ ?_ x hx
    show R.next.C.faceColour (R.next.S.left (R.next.S.right ((facePerm R.next.S)⁻¹ y))) = false
    have : R.next.S.left (R.next.S.right ((facePerm R.next.S)⁻¹ y)) = y := by
      show facePerm R.next.S ((facePerm R.next.S)⁻¹ y) = y; simp
    rw [this]
    exact ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y).trans hwhite

end SymPlGH.Paper.Section14Record
