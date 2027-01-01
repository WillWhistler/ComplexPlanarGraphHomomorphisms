module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesWhite
public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen

/-!
# The outer face after the contraction without a closing (Lemma 14.8, proof of Lemma 14.23)

Without a closing, the outer face of the state after the contraction, in every state that keeps its face data and its
pieces, is matched by the image of the outer face of the record after the core of the contraction
(`M2Run.outer_match_nd`), as a white face is (`M2Run.white_match_nd`), with the outer reading (a rotation of the
reading of the outer list) and the outer map (`m2_outer_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- A labelling of a reading of distinct legs by an index list, read rotated. -/
theorem map_rotate_labelled {N : List ℕ} (hN : N.Nodup) (t : ℕ) {l : List ℕ} (hl : l.length = N.length) :
    (N.rotate t).map (fun n => l.getD (N.idxOf n) 0) = l.rotate t := by
  rw [List.map_rotate, map_getD_idxOf_cup hN hl]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The outer face after the contraction without a closing** is matched by the image of the outer face of the
record after the core of the contraction, in every state that keeps the face data and the pieces of the state after
the contraction. -/
theorem M2Run.outer_match_nd (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂)
    (hnd : r₁.m2Dead d = false) {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {t : OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hKt : OState.FacesKept R.next t)
    (hS : t.S = R.next.S) (hltr : t.ltr = st.ltr) (htp : t.pieces = R.next.pieces)
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1)
    (hcont : ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
      (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
        Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
      ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
          (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
        ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
          Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l)
    (hm : FaceMatch K r nm R.e st.frame.dc.entry st.ltr f₀ R.ds st.outerMap st.frame.outerReading) :
    ∃ ds', t.pieces = [.face ds'] ∧
      FaceMatch K r₂ (r₁.m2Naming nm d R.yf R.ys) e₃ t.frame.dc.entry t.ltr (r₁.m2Face d f₁) ds' t.outerMap
        t.frame.outerReading := by
  -- the record `r` on the program of `r₁`
  obtain ⟨more, hmore⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hmore] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hmore]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hmore
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hYs := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).2
  have hps0 := fun hps => M2Run.no_pieces hArr hu hI.toCore R hps
  have hmov := R.moved_renamed hArr hu hI.toCore hIrr
  have hnd0 := m2Dead_false hA hnd
  have hnd' : (r.withProgram (r.program ++ more)).m2Tx d ≠ .equality .nil ∨
      intervalPieces ((r.withProgram (r.program ++ more)).m2Fz d) = [] := hnd0
  -- the old match
  obtain ⟨-, j, t₀, hds, hrd, hval⟩ := hm
  have hcw := hu.records.outerCycle R.ds (by rw [R.pieces]; exact List.mem_singleton_self _)
  have hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false := fun x hx =>
    hcw.2 x (by rw [hds, List.mem_rotate, mem_dartsOf]; exact hx)
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  obtain ⟨ds', hpc, j', hj'⟩ := R.outer_ds hu e₃ he₃ ⟨j, hds⟩ hlt
  have hu' := (R.next_spec hu laws).1
  have hcw' := hu'.records.outerCycle ds' (by rw [hpc]; exact List.mem_singleton_self _)
  rw [hj'] at hcw'
  have hL := IsCycleList.of_rotate_old hcw'.1
  -- the entries, on the record after the core
  have hnf : ((r.withProgram (r.program ++ more)).m2Nf d).2.1.1 = r₂.program := by
    rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  have hnm : (r.withProgram (r.program ++ more)).m2Naming nm d R.yf R.ys = r₁.m2Naming nm d R.yf R.ys :=
    (hB.m2Naming_of_program hp d nm R.yf R.ys).symm
  have hFE : (r.withProgram (r.program ++ more)).m2FaceE d f₀ = r₁.m2FaceE d f₁ :=
    (hB.m2FaceE_of_program hp d h₁ h₁').symm
  have hF1 : (r₁.m2Face d f₁).1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (rankBelow (r₁.graph.m2Keep (r₁.m2z d))) = _
    rw [hA.m2z, hA.graph, h₁]
  have hF2 : (r₁.m2Face d f₁).2.1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (r₁.m2FaceE d f₁) = _
    rw [hA.m2z, hA.graph, h₁]
  have hent : List.Forall₂ (fun (ww : _ × _) (its : List RItem) => t.frame.dc.entry ww.1 ww.2 =
        (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).zip
        ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate
          ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
            (rankBelow (r.graph.m2Keep (r.m2z d))))).length - 1)))
      ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁)) := by
    have h0 := (M2Run.withProgram hI.toCore more hK R).next_entries_nd hu hIrr hDrr laws hnd' hYs hYo hmov hps0
      e₃ he₃ hKt hS hf₀ hwhite hL
    rw [← hnf, ← hnm, ← hFE]
    exact h0
  -- the reading
  have hread := FacesKept.reading_eq hKt hS
  obtain ⟨t', ht'⟩ := reading_rotate_of_entries t.frame.dc r₂.program (r₁.m2Naming nm d R.yf R.ys) hent j'
  have hfr : (((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁))).reverse.flatten =
      Record.faceReading (r₁.m2Face d f₁) := by
    unfold Record.faceReading; rw [hF2]
  rw [hfr] at ht'
  set N' := readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) with hN'
  have hrdn : R.next.frame.dc.reading ds' = (N'.map Sum.inl).rotate t' := by
    rw [← hread, hj']; exact ht'
  have hout : R.next.frame.outerReading = (N'.map Sum.inl).rotate
      (t' + ((R.next.deco.reading ds').idxOf (Sum.inr markOne) + 1)) := by
    rw [OState.outerReading_face hpc]
    unfold afterMark
    rw [show R.next.deco.reading ds' = R.next.frame.dc.reading ds' from rfl, hrdn, List.rotate_rotate]
  set t'' := t' + ((R.next.deco.reading ds').idxOf (Sum.inr markOne) + 1) with ht''
  have hnd'' : N'.Nodup := by
    have h := uinv_reading_legs_nodup hu' (L := ds') (List.mem_append_right _ (by
      rw [hpc]; exact List.mem_singleton_self _))
    rw [show R.next.deco.reading _ = R.next.frame.dc.reading _ from rfl, hrdn, itemLegs_map_inl_rotate] at h
    exact List.nodup_rotate.mp h
  refine ⟨ds', by rw [htp]; exact hpc, ?_, j', t'', by rw [hF1]; exact hj', by rw [hKt.outerReading]; exact hout, ?_⟩
  · rw [hF1, hF2]; exact hent
  -- the map
  obtain ⟨t₁, hrot₁, hR₁⟩ := hcont st.outerMap t₀ hval
  have hrd₁ : st.frame.outerReading = ((readingLegs r₁.program nm (r.m2View d f₁)).map Sum.inl).rotate t₁ := by
    rw [hrd, ← List.map_rotate, ← List.map_rotate, hrot₁]
  have hra : st.S.left⁻¹ (st.S.right R.x₀) ∈ R.ds ↔ r₁.m2Ra d ∈ f₁.1 := by
    rw [hds, List.mem_rotate, mem_dartsOf, R.ra_enum, hA.m2Ra, h₁]
  obtain ⟨hcup, hkeep⟩ := R.newLegs_nd hu hD hI hK hA hI₁ h₂ hnd hf₁
  have hY : nodesLetters r₂.program (r₁.m2Pn d) = R.yf.length := by
    rw [← R.core_ys_length hD hu hI hA hI₁ h₂, R.yf_length]
  have key := m2_outer_content hu R.pieces R.spot hK hI₁ h₂ hf₁ R.black R.move₁ R.move R.away R.fresh hra hrd₁ hR₁
    hout hnd'' hcup hkeep hY
  intro l hl
  rw [hltr] at hl
  have hlen : l.length = N'.length := by
    have := hl.length_eq; simpa using this.symm
  have e1 := hKt.outerMap (fun n => l.getD (N'.idxOf n) 0)
  rw [hout, itemLegs_map_inl_rotate, map_rotate_labelled hnd'' _ hlen] at e1
  rw [e1]
  exact key l hl

end SymPlGH.Paper.Section14Record
