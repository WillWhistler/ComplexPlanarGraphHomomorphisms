module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadState
public import SymPlGH.Paper.Section14RecordMoveM2NextFacesGen

/-!
# The entries of the cleaned state after the contraction at a leg that ends nowhere (Lemma 14.8)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, the cleaned state after the
contraction reads at every surviving white dart, with the dart before it, the legs of the entry of the record after
the core of the contraction (`M2Run.dead_dart_legs`): away from `ra` the entry of the state after the contraction,
which reads no leg of the strip, and at `ra` that entry without the strip legs reversed and the old legs of the
interval. So the faces of the record after the core are read dart by dart (`M2Run.dead_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The reading of a list of darts** is the list of the entries of its darts, each with the dart before it, read
backwards. -/
theorem Deco.reading_eq_entries {E : Type} (dc : Deco E) (L : List E) :
    dc.reading L = ((L.zip (L.rotate (L.length - 1))).map fun ww => dc.entry ww.1 ww.2).reverse.flatten := by
  unfold Deco.reading
  cases hg : L.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp hg]
    rfl
  | some g =>
    dsimp only
    rw [rotate_length_sub_one L g hg, Deco.chain_eq_entries]

/-- **The legs of the entry of a dart of a face are read without repetition** when those of the face are. -/
theorem entry_legs_nodup {E : Type} [DecidableEq E] (dc : Deco E) {φ : Equiv.Perm E} {L : List E}
    (hL : IsCycleList φ L) {y : E} (hy : y ∈ L) (hnd : (itemLegs (dc.reading L)).Nodup) :
    (itemLegs (dc.entry y (φ⁻¹ y))).Nodup := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hz : (L[k], φ⁻¹ L[k]) ∈ L.zip (L.rotate (L.length - 1)) := by
    rw [List.mem_iff_getElem]
    refine ⟨k, by simp [hk], ?_⟩
    rw [List.getElem_zip]
    congr 1
    exact (IsCycleList.inv_getElem hL k hk).symm
  have hmem : dc.entry L[k] (φ⁻¹ L[k]) ∈ (L.zip (L.rotate (L.length - 1))).map fun ww => dc.entry ww.1 ww.2 :=
    List.mem_map.mpr ⟨_, hz, rfl⟩
  rw [Deco.reading_eq_entries] at hnd
  have hsub : List.Sublist (dc.entry L[k] (φ⁻¹ L[k])) (((L.zip (L.rotate (L.length - 1))).map
      fun ww => dc.entry ww.1 ww.2).reverse.flatten) :=
    List.sublist_flatten_of_mem (List.mem_reverse.mpr hmem)
  exact (hsub.filterMap _).nodup hnd

/-- Removing a block of two lists from a list without repetition holding them. -/
theorem filter_out_two {A B G₁ C G₂ E : List ℕ} (hnd : (A ++ B ++ G₁ ++ (C ++ G₂ ++ E)).Nodup) :
    (A ++ B ++ G₁ ++ (C ++ G₂ ++ E)).filter (fun n => !decide (n ∈ G₁ ++ G₂)) = A ++ B ++ (C ++ E) := by
  have hin : ∀ n ∈ A ++ B ++ G₁ ++ (C ++ G₂ ++ E), (n ∈ G₁ ++ G₂) → n ∈ G₁ ∨ n ∈ G₂ := fun n _ h =>
    List.mem_append.mp h
  have key : ∀ (X : List ℕ), (∀ n ∈ X, n ∉ G₁ ++ G₂) → X.filter (fun n => !decide (n ∈ G₁ ++ G₂)) = X :=
    fun X h => List.filter_eq_self.mpr fun n hn => by simp [h n hn]
  have key₀ : ∀ (X : List ℕ), (∀ n ∈ X, n ∈ G₁ ++ G₂) → X.filter (fun n => !decide (n ∈ G₁ ++ G₂)) = [] :=
    fun X h => List.filter_eq_nil_iff.mpr fun n hn => by simp [h n hn]
  have hc := List.nodup_iff_count_le_one.mp hnd
  have hfree : ∀ n, (n ∈ A ∨ n ∈ B ∨ n ∈ C ∨ n ∈ E) → n ∉ G₁ ++ G₂ := by
    intro n hn hg
    have h1 := hc n
    simp only [List.count_append] at h1
    rw [List.mem_append] at hg
    rcases hn with hn | hn | hn | hn <;> rcases hg with hg | hg <;>
      · have := List.count_pos_iff.mpr hn
        have := List.count_pos_iff.mpr hg
        omega
  simp only [List.filter_append]
  rw [key A (fun n hn => hfree n (Or.inl hn)), key B (fun n hn => hfree n (Or.inr (Or.inl hn))),
    key₀ G₁ (fun n hn => List.mem_append_left _ hn), key C (fun n hn => hfree n (Or.inr (Or.inr (Or.inl hn)))),
    key₀ G₂ (fun n hn => List.mem_append_right _ hn), key E (fun n hn => hfree n (Or.inr (Or.inr (Or.inr hn))))]
  simp


variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **At a surviving white dart, the cleaned state after the contraction at a leg that ends nowhere reads the legs of
the record after the core of the contraction.** -/
theorem M2Run.dead_dart_legs (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    {ds' : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hpc : R.next.pieces = [.face ds'])
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1)
    (y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart)
    (hw : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = false)
    (hi : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ∈ f₀.1)
    (hndE : (itemLegs (R.next.frame.dc.entry y ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y))).Nodup) :
    itemLegs ((R.next.clean₃ Kt).frame.dc.entry y ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) =
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys)
        (r₁.m2FaceE d f₁ (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val) := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  obtain ⟨Y, hE1, -, -, -, -, hfree, -⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  obtain ⟨more, hmore⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hmore] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hmore]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hmore
  have hmov := R.moved_renamed hArr hu hI.toCore hIrr
  have hnf : ((r.withProgram (r.program ++ more)).m2Nf d).2.1.1 = r₂.program := by
    rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  have hnm : (r.withProgram (r.program ++ more)).m2Naming nm d R.yf R.ys = r₁.m2Naming nm d R.yf R.ys :=
    (hB.m2Naming_of_program hp d nm R.yf R.ys).symm
  have hFE : (r.withProgram (r.program ++ more)).m2FaceE d f₀ = r₁.m2FaceE d f₁ :=
    (hB.m2FaceE_of_program hp d h₁ h₁').symm
  have hOL : (r.withProgram (r.program ++ more)).m2OldLegs nm d = r.m2OldLegs nm d := hArr.m2OldLegs_eq d hI.toCore nm
  rw [hE1, itemLegs_filter_ghostKeep, ← hnf, ← hnm, ← hFE]
  have hwy : R.next.C.faceColour y = false :=
    ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y).trans hw
  have hinj : ∀ a b : Dt, (R.e a).val = (R.e b).val → a = b := fun a b h => R.e.injective (Fin.ext h)
  by_cases hra : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y = st.S.left⁻¹ (st.S.right R.x₀)
  · have hy : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val = r.m2Ra d := by
      rw [hra]; exact R.ra_enum
    obtain ⟨hS, hRec⟩ := (M2Run.withProgram hI.toCore more hK R).dead_ra_legs hu hIrr hDrr hps htx hmov hf₀
      (hy ▸ hi) y hw hy
    have hS' : itemLegs (R.next.frame.dc.entry y ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) =
        readingLegs (r.withProgram (r.program ++ more)).program nm ((faceItems f₀ (r.m2Ra d)).take
          (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++ R.yf ++ R.ys.reverse ++
        (readingLegs (r.withProgram (r.program ++ more)).program nm ((faceItems f₀ (r.m2Ra d)).drop
          (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
          (r.withProgram (r.program ++ more)).m2OldLegs nm d ++
          readingLegs (r.withProgram (r.program ++ more)).program nm
            ((faceItems f₀ (r.graph.R (r.graph.L (r.m2z d)))).drop (r.stretchItems (r.graph.L (r.m2z d))).length)) :=
      hS
    rw [hOL] at hS'
    have hRec' : readingLegs ((r.withProgram (r.program ++ more)).m2Nf d).2.1.1
        ((r.withProgram (r.program ++ more)).m2Naming nm d R.yf R.ys)
        ((r.withProgram (r.program ++ more)).m2FaceE d f₀
          (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val) =
        readingLegs (r.withProgram (r.program ++ more)).program nm ((faceItems f₀ (r.m2Ra d)).take
          (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++ R.yf ++
        (readingLegs (r.withProgram (r.program ++ more)).program nm ((faceItems f₀ (r.m2Ra d)).drop
          (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
          readingLegs (r.withProgram (r.program ++ more)).program nm
            ((faceItems f₀ (r.graph.R (r.graph.L (r.m2z d)))).drop (r.stretchItems (r.graph.L (r.m2z d))).length)) := by
      rw [hy]; exact hRec
    rw [hS', hRec']
    rw [hS'] at hndE
    simpa only [List.append_assoc] using filter_out_two hndE
  · have hfr := hfree y hwy hra
    rw [List.filter_eq_self.mpr fun n hn => by simp [hfr n hn]]
    have hnra : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ≠ r.m2Ra d := fun e =>
      hra (hinj _ _ (e.trans R.ra_enum.symm))
    have heq := (R.x_deg2 hu (by rw [htx]; rfl)).2
    exact (M2Run.withProgram hI.toCore more hK R).next_dart_legs_other hu hIrr hDrr hf₀ y hw hi hnra
      (by show _ ≠ r.graph.L (r.graph.R (r.m2z d)); rw [← heq]; exact hnra)


/-- **The entries of a face of the record after the core of the contraction, read in the cleaned state** after the
contraction at a leg that ends nowhere. -/
theorem M2Run.dead_entries (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    {ds' : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hpc : R.next.pieces = [.face ds'])
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1)
    (hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false)
    (hL : IsCycleList (SymPlGH.Decision.Even.Open.facePerm R.next.S)
      (dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))))
    (hndR : (itemLegs (R.next.frame.dc.reading
      (dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))))).Nodup) :
    List.Forall₂ (fun (ww : _ × _) (its : List RItem) => (R.next.clean₃ Kt).frame.dc.entry ww.1 ww.2 =
        (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).zip
        ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate
          ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
            (rankBelow (r.graph.m2Keep (r.m2z d))))).length - 1)))
      ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁)) := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  obtain ⟨Y, hE1, -⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  set keep := r.graph.m2Keep (r.m2z d) with hkeep
  set F := (f₀.1.filter keep).map (rankBelow keep) with hF
  set flag := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag with hflag
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  have hu' := (R.next_spec hu laws).1
  have hFm : ∀ i ∈ F, i < m := by
    intro i hi
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hi₀f, hk⟩ := List.mem_filter.mp hi₀
    have hm2 := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
    obtain ⟨y, hy⟩ := (hm2 (R.e.symm ⟨i₀, hlt i₀ hi₀f⟩)).2 (by simp only [Equiv.apply_symm_apply]; rw [R.hx]; exact hk)
    have := he₃ y
    rw [hy, Equiv.apply_symm_apply] at this
    rw [← this]; exact (e₃ y).isLt
  rw [forall₂_entries_iff hL]
  refine ⟨by rw [List.length_map, dartsOf_length e₃ F hFm, hF, List.length_map], fun k hk hk' => ?_⟩
  set y := (dartsOf e₃ F)[k] with hy
  have hyv : (e₃ y).val = F[k]'(by rw [← dartsOf_length e₃ F hFm]; exact hk) := dartsOf_getElem e₃ F hFm k hk
  have hkf : k < (f₀.1.filter keep).length := by
    have := dartsOf_length e₃ F hFm
    rw [hF, List.length_map] at this
    rw [← this]; exact hk
  set i := (f₀.1.filter keep)[k] with hi
  have hiF : F[k]'(by rw [← dartsOf_length e₃ F hFm]; exact hk) = rankBelow keep i := by simp [hF, hi]
  have hifk := List.getElem_mem (l := f₀.1.filter keep) hkf
  rw [← hi] at hifk
  obtain ⟨hif, hik⟩ := List.mem_filter.mp hifk
  have hyi : (R.e (flag y)).val = i := by
    have h1 := he₃ y
    rw [hyv, hiF] at h1
    have hky : keep (R.e (flag y)).val = true := by
      have hm2 := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
      have := (hm2 (flag y)).1 ⟨y, rfl⟩
      rw [hkeep, ← R.hx]; exact this
    exact rankBelow_injective keep hky hik h1.symm
  have hits : ((f₀.1.filter keep).map (r₁.m2FaceE d f₁))[k]'hk' = r₁.m2FaceE d f₁ i := by simp [hi]
  rw [hits]
  have hwhite' : st.C.faceColour (flag y) = false := hwhite _ (by rw [hyi]; exact hif)
  have hyL : y ∈ dartsOf e₃ F := List.getElem_mem hk
  have hndE := entry_legs_nodup R.next.frame.dc hL hyL hndR
  have hlegs := R.dead_dart_legs hD hu hc laws hI hK hA hI₁ h₂ hdd hpc hf₀ h₁ h₁' y hwhite' (by rw [hyi]; exact hif)
    hndE
  rw [hyi] at hlegs
  rw [← hlegs]
  apply eq_map_inl_itemLegs
  intro x hx
  rw [hE1] at hx
  have hx' := (List.mem_filter.mp hx).1
  rcases List.mem_append.mp hx' with hx' | hx'
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx'; exact ⟨n, rfl⟩
  · refine hu'.seg_legs _ ?_ x hx'
    show R.next.C.faceColour (R.next.S.left (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y))) = false
    have : R.next.S.left (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) = y := by
      show SymPlGH.Decision.Even.Open.facePerm R.next.S ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y) = y
      simp
    rw [this]
    exact ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y).trans hwhite'

end SymPlGH.Paper.Section14Record
