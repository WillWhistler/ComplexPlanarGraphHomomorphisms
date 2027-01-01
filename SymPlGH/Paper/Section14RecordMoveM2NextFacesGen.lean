module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesOuter

/-!
# The faces after the contraction from their entries (Lemma 14.8, proof of Lemma 14.23)

A face of the state after the contraction, in a state whose entries along it are those of the record after the core of
the contraction and whose reading and map along it are those of the state after the contraction, is matched by the
face of the record after the core (`M2Run.white_match_gen`, `M2Run.outer_match_gen`), given the legs of the reading of
the record's face after the core (`hcup`, `hkeep`; away from `ra` they are those of the view, `M2Run.newLegs_keep`).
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

/-- The legs of the reading of a face without `ra` after the core of the contraction are those of its view. -/
theorem M2Run.newLegs_keep (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂) {f₁ : List ℕ × List (List RItem) × ℕ} (hf₁ : f₁ ∈ r₁.faces)
    (hra : r₁.m2Ra d ∉ f₁.1) :
    readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
      readingLegs r₁.program nm (r.m2View d f₁) := by
  obtain ⟨Ls, hLs, hF⟩ := R.m2FaceItems hu hD hI hK hA hI₁ h₂ hf₁ hra
  rw [readingLegs_of_blocks _ _ hF, hLs, readingLegs_eq_blocks]

/-- **An inner white face of the state after the contraction, from its entries.** -/
theorem M2Run.white_match_gen (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {t : OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hltr : t.ltr = st.ltr)
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1)
    (hcont : ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
      (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
        Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
      ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
          (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
        ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
          Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l)
    {w : WRec Dt} (hw : w ∈ st.whites)
    (hm : FaceMatch K r nm R.e st.frame.dc.entry st.ltr f₀ w.ds w.R (st.frame.dc.reading w.ds))
    (hent : List.Forall₂ (fun (ww : _ × _) (its : List RItem) => t.frame.dc.entry ww.1 ww.2 =
        (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).zip
        ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate
          ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
            (rankBelow (r.graph.m2Keep (r.m2z d))))).length - 1)))
      ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁)))
    (hread : t.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds =
      R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds)
    (hcup : r₁.m2Ra d ∈ f₁.1 → ∃ P S, readingLegs r₁.program nm (r.m2View d f₁) = P ++ S ∧
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
        P ++ (R.yf ++ R.ys.reverse) ++ S ∧ P.length = r₁.m2Pos d)
    (hkeep : r₁.m2Ra d ∉ f₁.1 →
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
        readingLegs r₁.program nm (r.m2View d f₁)) :
    FaceMatch K r₂ (r₁.m2Naming nm d R.yf R.ys) e₃ t.frame.dc.entry t.ltr (r₁.m2Face d f₁)
      (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).R
      (t.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds) := by
  obtain ⟨-, j, t₀, hds, hrd, hval⟩ := hm
  have hcw := hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  obtain ⟨j', hj'⟩ := R.white_ds e₃ he₃ ⟨j, hds⟩ hcw.1 hlt
  have hu' := (R.next_spec hu laws).1
  have hw' : m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w ∈ R.next.whites := by
    show _ ∈ (((st.liftAt R.c).m2Norm R.x₀).m2Next Kt R.x₀ R.move₁ R.yf R.ys).strip.whites
    rw [m2_whites_strip]; exact List.mem_map_of_mem hw
  have hF1 : (r₁.m2Face d f₁).1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (rankBelow (r₁.graph.m2Keep (r₁.m2z d))) = _
    rw [hA.m2z, hA.graph, h₁]
  have hF2 : (r₁.m2Face d f₁).2.1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (r₁.m2FaceE d f₁) = _
    rw [hA.m2z, hA.graph, h₁]
  obtain ⟨t', ht'⟩ := reading_rotate_of_entries t.frame.dc r₂.program (r₁.m2Naming nm d R.yf R.ys) hent j'
  have hfr : (((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁))).reverse.flatten =
      Record.faceReading (r₁.m2Face d f₁) := by
    unfold Record.faceReading; rw [hF2]
  rw [hfr] at ht'
  refine ⟨?_, j', t', by rw [hF1]; exact hj', by rw [hj']; exact ht', ?_⟩
  · rw [hF1, hF2]; exact hent
  obtain ⟨t₁, hrot₁, hR₁⟩ := hcont w.R t₀ hval
  have hrd₁ : st.frame.dc.reading w.ds = ((readingLegs r₁.program nm (r.m2View d f₁)).map Sum.inl).rotate t₁ := by
    rw [hrd, ← List.map_rotate, ← List.map_rotate, hrot₁]
  have hrd' : R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds =
      ((readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁))).map
        Sum.inl).rotate t' := by
    rw [← hread, hj']; exact ht'
  have hnd'' : (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁))).Nodup := by
    have h := uinv_reading_legs_nodup hu' (L := (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds)
      (List.mem_append_left _ (List.mem_map_of_mem hw'))
    rw [show R.next.deco.reading _ = R.next.frame.dc.reading _ from rfl, hrd', itemLegs_map_inl_rotate] at h
    exact List.nodup_rotate.mp h
  have hra : st.S.left⁻¹ (st.S.right R.x₀) ∈ w.ds ↔ r₁.m2Ra d ∈ f₁.1 := by
    rw [hds, List.mem_rotate, mem_dartsOf, R.ra_enum, hA.m2Ra, h₁]
  have hY : nodesLetters r₂.program (r₁.m2Pn d) = R.yf.length := by
    rw [← R.core_ys_length hD hu hI hA hI₁ h₂, R.yf_length]
  have key := m2_white_content hu R.pieces R.spot hK hI₁ h₂ hf₁ R.black R.move₁ R.move R.away R.fresh hw hra hrd₁ hR₁
    hrd' hnd'' hcup hkeep hY
  intro l hl
  rw [hltr] at hl
  exact key l hl

/-- **The outer face of the state after the contraction, from its entries.** -/
theorem M2Run.outer_match_gen (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {t : OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hltr : t.ltr = st.ltr)
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1)
    (hcont : ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
      (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
        Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
      ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
          (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
        ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
          Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l)
    (hm : FaceMatch K r nm R.e st.frame.dc.entry st.ltr f₀ R.ds st.outerMap st.frame.outerReading)
    {ds' : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hpc : R.next.pieces = [.face ds'])
    (hent : List.Forall₂ (fun (ww : _ × _) (its : List RItem) => t.frame.dc.entry ww.1 ww.2 =
        (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).zip
        ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate
          ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
            (rankBelow (r.graph.m2Keep (r.m2z d))))).length - 1)))
      ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁)))
    (hread : t.frame.dc.reading ds' = R.next.frame.dc.reading ds')
    (hreadO : t.frame.outerReading = R.next.frame.outerReading)
    (hmapO : ∀ ℓ : ℕ → ℕ, t.outerMap ((itemLegs t.frame.outerReading).map ℓ) =
      R.next.outerMap ((itemLegs R.next.frame.outerReading).map ℓ))
    (hcup : r₁.m2Ra d ∈ f₁.1 → ∃ P S, readingLegs r₁.program nm (r.m2View d f₁) = P ++ S ∧
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
        P ++ (R.yf ++ R.ys.reverse) ++ S ∧ P.length = r₁.m2Pos d)
    (hkeep : r₁.m2Ra d ∉ f₁.1 →
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
        readingLegs r₁.program nm (r.m2View d f₁)) :
    FaceMatch K r₂ (r₁.m2Naming nm d R.yf R.ys) e₃ t.frame.dc.entry t.ltr (r₁.m2Face d f₁) ds' t.outerMap
      t.frame.outerReading := by
  obtain ⟨-, j, t₀, hds, hrd, hval⟩ := hm
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  obtain ⟨ds'', hpc', j', hj'⟩ := R.outer_ds hu e₃ he₃ ⟨j, hds⟩ hlt
  have hds' : ds'' = ds' := by
    have := hpc'.symm.trans hpc
    simp only [List.cons.injEq, Piece.face.injEq, and_true] at this
    exact this
  subst hds'
  have hu' := (R.next_spec hu laws).1
  have hF1 : (r₁.m2Face d f₁).1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (rankBelow (r₁.graph.m2Keep (r₁.m2z d))) = _
    rw [hA.m2z, hA.graph, h₁]
  have hF2 : (r₁.m2Face d f₁).2.1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (r₁.m2FaceE d f₁) = _
    rw [hA.m2z, hA.graph, h₁]
  obtain ⟨t', ht'⟩ := reading_rotate_of_entries t.frame.dc r₂.program (r₁.m2Naming nm d R.yf R.ys) hent j'
  have hfr : (((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁))).reverse.flatten =
      Record.faceReading (r₁.m2Face d f₁) := by
    unfold Record.faceReading; rw [hF2]
  rw [hfr] at ht'
  set N' := readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) with hN'
  have hrdn : R.next.frame.dc.reading ds'' = (N'.map Sum.inl).rotate t' := by
    rw [← hread, hj']; exact ht'
  have hout : R.next.frame.outerReading = (N'.map Sum.inl).rotate
      (t' + ((R.next.deco.reading ds'').idxOf (Sum.inr markOne) + 1)) := by
    rw [OState.outerReading_face hpc']
    unfold afterMark
    rw [show R.next.deco.reading ds'' = R.next.frame.dc.reading ds'' from rfl, hrdn, List.rotate_rotate]
  set t'' := t' + ((R.next.deco.reading ds'').idxOf (Sum.inr markOne) + 1) with ht''
  have hnd'' : N'.Nodup := by
    have h := uinv_reading_legs_nodup hu' (L := ds'') (List.mem_append_right _ (by
      rw [hpc']; exact List.mem_singleton_self _))
    rw [show R.next.deco.reading _ = R.next.frame.dc.reading _ from rfl, hrdn, itemLegs_map_inl_rotate] at h
    exact List.nodup_rotate.mp h
  refine ⟨?_, j', t'', by rw [hF1]; exact hj', by rw [hreadO]; exact hout, ?_⟩
  · rw [hF1, hF2]; exact hent
  obtain ⟨t₁, hrot₁, hR₁⟩ := hcont st.outerMap t₀ hval
  have hrd₁ : st.frame.outerReading = ((readingLegs r₁.program nm (r.m2View d f₁)).map Sum.inl).rotate t₁ := by
    rw [hrd, ← List.map_rotate, ← List.map_rotate, hrot₁]
  have hra : st.S.left⁻¹ (st.S.right R.x₀) ∈ R.ds ↔ r₁.m2Ra d ∈ f₁.1 := by
    rw [hds, List.mem_rotate, mem_dartsOf, R.ra_enum, hA.m2Ra, h₁]
  have hY : nodesLetters r₂.program (r₁.m2Pn d) = R.yf.length := by
    rw [← R.core_ys_length hD hu hI hA hI₁ h₂, R.yf_length]
  have key := m2_outer_content hu R.pieces R.spot hK hI₁ h₂ hf₁ R.black R.move₁ R.move R.away R.fresh hra hrd₁ hR₁
    hout hnd'' hcup hkeep hY
  intro l hl
  rw [hltr] at hl
  have hlen : l.length = N'.length := by
    have := hl.length_eq; simpa using this.symm
  have e1 := hmapO (fun n => l.getD (N'.idxOf n) 0)
  rw [hreadO, hout, itemLegs_map_inl_rotate, map_rotate_labelled hnd'' _ hlen] at e1
  rw [e1]
  exact key l hl

end SymPlGH.Paper.Section14Record
