module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNextMatch

/-!
# The entries after the contraction without a closing (Lemma 14.8)

When the first neighbour is no leg ending nowhere, or the moved interval has no piece, the steps remove the new
crossing exactly for an interval without a piece (`M2Run.stub_iff_nd`), and at every surviving dart of a white face
the entry of the state after the contraction has the legs of the entry of the record after the move
(`M2Run.next_dart_legs_nd`). So the entries of a face of the record after the move are read, dart by dart, by any
cycle of the face permutation listing its darts in a state that keeps the face data of the state after the
contraction (`M2Run.next_entries_nd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- Without a closing, the steps remove the new crossing exactly for an interval without a piece. -/
theorem M2Run.stub_iff_nd (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st)
    (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = []) :
    (∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) ↔ intervalPieces (r.m2Fz d) = [] := by
  rcases hnd with hlive | hps
  · exact R.stub_iff hu hI hlive
  · refine ⟨fun _ => hps, fun _ => ?_⟩
    rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
    · exact ⟨0, h⟩
    · exact absurd hps hp
    · exact absurd hps hp

open Classical in
/-- **At every surviving dart of a white face the state after the contraction reads the legs of the record after the
move.** -/
theorem M2Run.next_dart_legs_nd (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = [])
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = R.ys.length)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hmov : readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) R.yf R.ys)
      (intervalItems (r.m2Fz d)) = R.yf)
    (hps0 : intervalPieces (r.m2Fz d) = [] → R.ys = [] ∧ r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart)
    (hw : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = false)
    (hi : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ∈ f.1) :
    itemLegs (R.next.deco.entry y ((facePerm R.next.S)⁻¹ y)) =
      readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d R.yf R.ys)
        (r.m2FaceE d f (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val) := by
  set w := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y with hwdef
  have hsurv := (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C w).1 ⟨y, rfl⟩
  have hstub := R.stub_iff_nd hu hI hnd
  -- the strip legs and the old legs stand in both cases
  have hif1 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else R.ys.reverse) = R.ys.reverse := by
    split_ifs with hs
    · rw [(hps0 (hstub.mp hs)).1]; rfl
    · rfl
  have hif2 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) =
      r.m2OldLegs nm d := by
    split_ifs with hs
    · rw [(hps0 (hstub.mp hs)).2]
    · rfl
  have hYs' : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = R.ys.length := fun hn => hYs fun e => hn (hstub.mpr e)
  have hYo' : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length :=
    fun hn => hYo fun e => hn (hstub.mpr e)
  obtain ⟨-, hdeg, hhne⟩ := R.next_change hu
  have hold := R.oldLegs_eq hu hI
  rw [R.next_entry, R.next_pred y hw, ← hwdef]
  have hra_e := R.ra_enum
  have hLb_e := R.Lb_enum
  have hrc_e := R.rc_enum
  have hinj : ∀ a b : Dt, (R.e a).val = (R.e b).val → a = b := fun a b h => R.e.injective (Fin.ext h)
  have hrcf : (R.e (st.S.right (st.S.left R.x₀))).val ∈ f.1 → True := fun _ => trivial
  by_cases hL : w = st.S.left (st.S.right R.x₀)
  · rw [if_pos hL, right_inv_facePerm]
    have hLbf : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1 := by rw [← hLb_e, ← hL]; exact hi
    have hrcmem : (R.e (st.S.right (st.S.left R.x₀))).val ∈ f.1 := by rw [hrc_e]; exact (R.zFace_Lb hu hI hf hLbf).2
    have hrg : st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ := rfl
    rw [hrg, R.next_seg_rg hu]
    have hdrc := R.drop_legs hu hI hf hrcmem
    rw [hrc_e, R.R_rc] at hdrc
    by_cases hR : w = st.S.left⁻¹ (st.S.right R.x₀)
    · -- `ra = L b`: the vertex `x` has degree two
      have hdeg2 : st.S.left (st.S.right R.x₀) = st.S.left⁻¹ (st.S.right R.x₀) := hL.symm.trans hR
      have hheq := hdeg.mpr hdeg2
      have hieq : (R.e w).val = r.m2Ra d := by rw [hR, hra_e]
      have heq : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) := by rw [← hra_e, ← hR, hL, hLb_e]
      rw [if_pos hheq, hieq]
      rw [R.dart_raLb hu hI hD R.yf R.ys hf (hieq ▸ hi) heq hYs' hYo', hif1, hif2, hmov]
      rw [hR] at hL
      have hr : st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) := rfl
      have hta := R.take_legs hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      have hdr := R.drop_legs hu hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      rw [hra_e] at hta hdr
      have hb : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by
        rw [← hdeg2]; simp
      rw [hb] at hdr
      rw [show st.S.right w = st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) by rw [hR]]
      rw [hta, hdr, hdrc, R.next_fringeLegs_a hu, hold]
      simp only [M2Run.smLegs, List.append_assoc]
      rfl
    · have hieq : (R.e w).val = r.graph.L (r.graph.R (r.m2z d)) := by rw [hL, hLb_e]
      have hne : r.graph.L (r.graph.R (r.m2z d)) ≠ r.m2Ra d := by
        rw [← hLb_e, ← hra_e]; exact fun e => hR (hL.trans (hinj _ _ e))
      have hnot : ¬ (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀) :=
        fun e => hR (hL.trans (hdeg.mp e))
      rw [if_neg hnot, List.nil_append, hieq, R.dart_Lb hu hI hD R.yf R.ys hf hLbf hne hYo', hif2]
      have hel := R.entry_legs hu hI hf (w := st.S.left (st.S.right R.x₀)) (by rw [hLb_e]; exact hLbf)
      rw [hLb_e] at hel
      have hb : st.S.left⁻¹ (st.S.left (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
      rw [hb] at hel
      have hfa : st.S.right (st.S.left (st.S.right R.x₀)) ≠ st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) :=
        fun e => hR (hL.trans (st.S.right.injective e))
      rw [hel, hdrc, ← hL, R.next_fringeLegs_other hu (hL ▸ hfa), hold]
      simp only [M2Run.smLegs, List.append_assoc]
      rfl
  · rw [if_neg hL, right_inv_facePerm]
    by_cases hR : w = st.S.left⁻¹ (st.S.right R.x₀)
    · have hieq : (R.e w).val = r.m2Ra d := by rw [hR, hra_e]
      have hne : r.m2Ra d ≠ r.graph.L (r.graph.R (r.m2z d)) := by
        rw [← hLb_e, ← hra_e]; exact fun e => hL (hR.trans (hinj _ _ e))
      have hnot : ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ ≠ ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ :=
        fun e => hL (hR.trans (hdeg.mp e).symm)
      have hh := hhne hnot
      rw [hieq, R.dart_ra hu hI hD R.yf R.ys hf (hieq ▸ hi) hne hYs', hif1, hmov]
      have hta := R.take_legs hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      have hdr := R.drop_legs hu hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      rw [hra_e] at hta hdr
      rw [hta, hdr, hR, R.next_fringeLegs_a hu, ← hh, R.next_seg_h hu hnot, hh]
      simp only [List.append_assoc]
    · have hira : (R.e w).val ≠ r.m2Ra d := by rw [← hra_e]; exact fun e => hR (hinj _ _ e)
      have hiLb : (R.e w).val ≠ r.graph.L (r.graph.R (r.m2z d)) := by rw [← hLb_e]; exact fun e => hL (hinj _ _ e)
      have hk : r.graph.m2Keep (r.m2z d) (R.e w).val = true := by
        have hflag := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
        have := (hflag w).1 ⟨y, rfl⟩
        rw [← R.hx]; exact this
      rw [R.dart_other hu hI hD R.yf R.ys hf hi hk hira hiLb, R.entry_legs hu hI hf hi]
      have hfa : st.S.right w ≠ st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) := fun e => hR (st.S.right.injective e)
      rw [R.next_fringeLegs_other hu hfa]
      congr 1
      refine R.next_seg_other hu (fun e => ?_) (fun e => ?_)
      · have hrg : ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ = st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) := rfl
        by_cases hh : ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀
        · rw [hh, hrg] at e
          have h' : w = st.S.right (st.S.left R.x₀) := by have := congrArg st.S.left e; simpa using this
          exact hsurv.2.2.2 h'
        · rw [hhne hh] at e
          exact hR (by have := congrArg st.S.left e; simpa using this)
      · have hrg : ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ = st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) := rfl
        rw [hrg] at e
        have h' : w = st.S.right (st.S.left R.x₀) := by have := congrArg st.S.left e; simpa using this
        exact hsurv.2.2.2 h'

/-- **The entries of a face of the record after the contraction, read in a cycle of the state.** For a face of the
record whose darts are white in the state, and a cycle of the face permutation after the contraction listing its
surviving darts, renumbered, every state that keeps the face data of the state after the contraction reads at each of
these darts, with the dart before it, the legs of the entry of the record after the move. -/
theorem M2Run.next_entries_nd (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = [])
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
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hwhite : ∀ x : Dt, (R.e x).val ∈ f.1 → st.C.faceColour x = false)
    (hL : IsCycleList (facePerm R.next.S)
      (dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d)))))) :
    List.Forall₂ (fun (ww : _ × _) (its : List RItem) => t.frame.dc.entry ww.1 ww.2 =
        (readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      ((dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).zip
        ((dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate
          ((dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map
            (rankBelow (r.graph.m2Keep (r.m2z d))))).length - 1)))
      ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (r.m2FaceE d f)) := by
  set keep := r.graph.m2Keep (r.m2z d) with hkeep
  set F := (f.1.filter keep).map (rankBelow keep) with hF
  set flag := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag with hflag
  have hlt : ∀ i ∈ f.1, i < r.graph.count := hI.facesNodup.2.1 f hf
  have hu' := (R.next_spec hu laws).1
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
  have hwhite' : st.C.faceColour (flag y) = false := hwhite _ (by rw [hyi]; exact hif)
  have hlegs := R.next_dart_legs_nd hu hI hD hnd hYs hYo hmov hps0 hf y hwhite' (by rw [hyi]; exact hif)
  rw [hyi] at hlegs
  rw [← hlegs]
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
    exact ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y).trans hwhite'


/-- **At every surviving dart of a white face other than `ra` and `L b`, the state after the contraction reads the
legs of the record after the move.** -/
theorem M2Run.next_dart_legs_other (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (hD : Denotes Kt K r nm st) (R : M2Run Kt K letters decs PM r nm d st)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart)
    (hw : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = false)
    (hi : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ∈ f.1)
    (hnra : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ≠ r.m2Ra d)
    (hnLb : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ≠ r.graph.L (r.graph.R (r.m2z d))) :
    itemLegs (R.next.deco.entry y ((facePerm R.next.S)⁻¹ y)) =
      readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d R.yf R.ys)
        (r.m2FaceE d f (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val) := by
  set w := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y with hwdef
  have hsurv := (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C w).1 ⟨y, rfl⟩
  obtain ⟨-, hdeg, hhne⟩ := R.next_change hu
  rw [R.next_entry, R.next_pred y hw, ← hwdef]
  have hra_e := R.ra_enum
  have hLb_e := R.Lb_enum
  have hinj : ∀ a b : Dt, (R.e a).val = (R.e b).val → a = b := fun a b h => R.e.injective (Fin.ext h)
  have hL : ¬ w = st.S.left (st.S.right R.x₀) := fun e => hnLb (by rw [e, hLb_e])
  have hR : ¬ w = st.S.left⁻¹ (st.S.right R.x₀) := fun e => hnra (by rw [e, hra_e])
  rw [if_neg hL, right_inv_facePerm]
  have hira : (R.e w).val ≠ r.m2Ra d := by rw [← hra_e]; exact fun e => hR (hinj _ _ e)
  have hiLb : (R.e w).val ≠ r.graph.L (r.graph.R (r.m2z d)) := by rw [← hLb_e]; exact fun e => hL (hinj _ _ e)
  have hk : r.graph.m2Keep (r.m2z d) (R.e w).val = true := by
    have hflag := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
    have := (hflag w).1 ⟨y, rfl⟩
    rw [← R.hx]; exact this
  rw [R.dart_other hu hI hD R.yf R.ys hf hi hk hira hiLb, R.entry_legs hu hI hf hi]
  have hfa : st.S.right w ≠ st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) := fun e => hR (st.S.right.injective e)
  rw [R.next_fringeLegs_other hu hfa]
  congr 1
  refine R.next_seg_other hu (fun e => ?_) (fun e => ?_)
  · have hrg : ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ = st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) := rfl
    by_cases hh : ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀
    · rw [hh, hrg] at e
      have h' : w = st.S.right (st.S.left R.x₀) := by have := congrArg st.S.left e; simpa using this
      exact hsurv.2.2.2 h'
    · rw [hhne hh] at e
      exact hR (by have := congrArg st.S.left e; simpa using this)
  · have hrg : ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ = st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) := rfl
    rw [hrg] at e
    have h' : w = st.S.right (st.S.left R.x₀) := by have := congrArg st.S.left e; simpa using this
    exact hsurv.2.2.2 h'

end SymPlGH.Paper.Section14Record
