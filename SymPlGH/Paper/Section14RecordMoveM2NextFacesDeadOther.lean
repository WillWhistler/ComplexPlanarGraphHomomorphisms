module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadMatch

/-!
# The faces away from `ra` after the contraction at a leg that ends nowhere (Lemma 14.8, proof of Lemma 14.23)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, a face of the state after the
contraction away from `ra` reads no leg of the strip (`M2Run.dead_free_reading`), so the cleaning keeps its reading and
its map; it is matched by the face of the record after the core (`M2Run.white_match_gen`, `M2Run.outer_match_gen`),
and so by the same face of the record after the closing, which keeps its content (`FaceMatch.closeStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A face of the record after the core is a face of the record after the closing**, with its content kept. -/
theorem FaceMatch.closeStage {K : RecordKit} (hK : K.DetachedLocal) {r₂ : Record} (hB₂ : Backward r₂.program)
    (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length) (dead : Bool) (top pos y : ℕ) {nm : Naming}
    {E : Type} {m : ℕ} {e : E ≃ Fin m} {entry : E → E → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {F : List ℕ × List (List RItem) × ℕ} {ds : List E} {Rm : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hitems : ∀ its ∈ F.2.1, ∀ it ∈ its, it.node < r₂.program.length) (hc : F.2.2 < r₂.exprs.length)
    (h : FaceMatch K r₂ nm e entry ltr F ds Rm rd) :
    FaceMatch K (m2CloseStage dead top pos y r₂) nm e entry ltr F ds Rm rd := by
  have hL : ∀ its ∈ F.2.1, readingLegs (m2CloseStage dead top pos y r₂).program nm its =
      readingLegs r₂.program nm its := fun its hits => readingLegs_closeStage dead top pos y nm (hitems its hits)
  have hR : readingLegs (m2CloseStage dead top pos y r₂).program nm (Record.faceReading F) =
      readingLegs r₂.program nm (Record.faceReading F) := by
    refine readingLegs_closeStage dead top pos y nm fun it hit => ?_
    unfold Record.faceReading at hit
    obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp hit
    exact hitems its (List.mem_reverse.mp hits) it hit'
  have hE : r₂.Extends (m2CloseStage dead top pos y r₂) := by
    refine ⟨?_, ?_⟩
    · cases dead
      · exact ⟨[], by simp [m2CloseStage]⟩
      · exact ⟨[.dual y], rfl⟩
    · cases dead
      · exact ⟨[], by simp [m2CloseStage]⟩
      · exact ⟨_, rfl⟩
  have hcm : contentMap K (m2CloseStage dead top pos y r₂) F.2.2 = contentMap K r₂ F.2.2 := by
    unfold contentMap
    rw [nodeValue_extend hK hE hB₂ hbel₂ _ hc]
  obtain ⟨hent, j, t, hds, hrd, hval⟩ := h
  refine ⟨forall₂_imp_memR (fun ww its hits hw => by rw [hL its hits]; exact hw) hent, j, t, hds,
    by rw [hR]; exact hrd, fun l hl => ?_⟩
  rw [hcm]
  exact hval l (by rw [← hR]; exact hl)

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- A dart of the list of a face after the contraction is the image of a dart of the face. -/
theorem M2Run.mem_image_face (R : M2Run Kt K letters decs PM r nm d st) {m : ℕ}
    (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f₀ : List ℕ × List (List RItem) × ℕ} {y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart}
    (hy : y ∈ dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))) :
    (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ∈ f₀.1 := by
  rw [mem_dartsOf] at hy
  obtain ⟨i, hi, hie⟩ := List.mem_map.mp hy
  obtain ⟨hif, hik⟩ := List.mem_filter.mp hi
  rw [he₃] at hie
  have hky : r.graph.m2Keep (r.m2z d) (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val = true := by
    have hm2 := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
    have := (hm2 ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).1 ⟨y, rfl⟩
    rw [← R.hx]; exact this
  rw [← rankBelow_injective _ hik hky hie]
  exact hif

/-- **A face away from `ra` after the contraction at a leg that ends nowhere reads no leg of the strip.** -/
theorem M2Run.dead_free_reading (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (htx : r.m2Tx d = .equality .nil) (hps : intervalPieces (r.m2Fz d) ≠ [])
    {ds' : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hpc : R.next.pieces = [.face ds'])
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f₀ : List ℕ × List (List RItem) × ℕ} (hra : r.m2Ra d ∉ f₀.1)
    (hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false)
    {L : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart}
    (hL : IsCycleList (SymPlGH.Decision.Even.Open.facePerm R.next.S) L)
    (hLm : ∀ y ∈ L, y ∈ dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))))) :
    ∀ n ∈ itemLegs (R.next.frame.dc.reading L), n ∉ R.ys.reverse ++ r.m2OldLegs nm d := by
  obtain ⟨Y, -, -, -, -, -, hfree, -⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  intro n hn
  rw [Deco.reading_eq_entries] at hn
  unfold itemLegs at hn
  obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hn
  obtain ⟨E, hE, hxE⟩ := List.mem_flatten.mp hx
  obtain ⟨ww, hww, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hE)
  obtain ⟨k, hk, hkk⟩ := List.getElem_of_mem hww
  have hkL : k < L.length := by simpa using hk
  rw [List.getElem_zip] at hkk
  rw [← hkk] at hxE
  have hprev : (L.rotate (L.length - 1))[k]'(by simp; exact hkL) =
      (SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ L[k] := (IsCycleList.inv_getElem hL k hkL).symm
  rw [hprev] at hxE
  have hyL : L[k] ∈ L := List.getElem_mem hkL
  have hfi := R.mem_image_face e₃ he₃ (hLm _ hyL)
  have hw := hwhite _ hfi
  have hwy : R.next.C.faceColour L[k] = false :=
    ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour L[k]).trans hw
  have hne : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag L[k] ≠ st.S.left⁻¹ (st.S.right R.x₀) := by
    intro e
    rw [e, R.ra_enum] at hfi
    exact hra hfi
  refine hfree _ hwy hne n ?_
  unfold itemLegs
  exact List.mem_filterMap.mpr ⟨x, hxE, hxn⟩


/-- **The content of a face away from `ra` is no content of the closing.** -/
theorem m2Face_content_lt {r₁ r₂ : Record} {d : ℕ} (h₂ : m2Core r₁ d = some r₂)
    {f₁ : List ℕ × List (List RItem) × ℕ} (hraf : r₁.m2Ra d ∉ f₁.1) (hcf : f₁.2.2 < r₁.exprs.length)
    (hpn : r₁.m2Pn d ≠ []) :
    (r₁.m2Face d f₁).2.2 < r₂.exprs.length ∧ (r₁.m2Face d f₁).2.2 ≠ r₁.m2CupTop d := by
  have e : (r₁.m2Face d f₁).2.2 = f₁.2.2 := by simp [Record.m2Face, hraf]
  have hlen := length_m2Op_exprs h₂
  refine ⟨by rw [e]; omega, ?_⟩
  rw [e]
  intro h
  unfold Record.m2CupTop cupChainTop at h
  split_ifs at h with hp
  · exact hpn hp
  · have := List.length_pos_of_ne_nil hpn
    omega

/-- **An inner white face away from `ra` after the contraction at a leg that ends nowhere, cleaned**, is matched by
the same face of the record after the closing. -/
theorem M2Run.white_match_dead_other (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1) (hraf : r₁.m2Ra d ∉ f₁.1)
    (hcf : f₁.2.2 < r₁.exprs.length)
    (hitems₂ : ∀ its ∈ (r₁.m2Face d f₁).2.1, ∀ it ∈ its, it.node < r₂.program.length)
    (hcont : ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
      (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
        Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
      ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
          (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
        ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
          Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l)
    {w : WRec Dt} (hw : w ∈ st.whites)
    (hm : FaceMatch K r nm R.e st.frame.dc.entry st.ltr f₀ w.ds w.R (st.frame.dc.reading w.ds)) :
    FaceMatch K (m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂) (r₁.m2Naming nm d R.yf R.ys) e₃
      (R.next.clean₃ Kt).frame.dc.entry (R.next.clean₃ Kt).ltr (r₁.m2Face d f₁)
      (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds
      (ghostCap Kt.dim (SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)))
        (R.ys.reverse ++ r.m2OldLegs nm d)
        (itemLegs (R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds))
        (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).R)
      ((R.next.clean₃ Kt).frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds) := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  obtain ⟨ds', hpc⟩ : ∃ ds', R.next.pieces = [.face ds'] := ⟨_, R.next_pieces⟩
  obtain ⟨Y, -, hread', -, -, -, -, -⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  have hm' := hm
  obtain ⟨-, j, t₀, hds, -, -⟩ := hm'
  have hcw := hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)
  have hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false := fun x hx =>
    hcw.2 x (by rw [hds, List.mem_rotate, mem_dartsOf]; exact hx)
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  obtain ⟨j', hj'⟩ := R.white_ds e₃ he₃ ⟨j, hds⟩ hcw.1 hlt
  have hu' := (R.next_spec hu laws).1
  have hw' : m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w ∈ R.next.whites := by
    show _ ∈ (((st.liftAt R.c).m2Norm R.x₀).m2Next Kt R.x₀ R.move₁ R.yf R.ys).strip.whites
    rw [m2_whites_strip]; exact List.mem_map_of_mem hw
  have hcw' := hu'.records.whiteCycle _ (List.mem_map_of_mem hw')
  have hcyc := hcw'.1
  rw [hj'] at hcw'
  have hL := IsCycleList.of_rotate_old hcw'.1
  have hndds : (itemLegs (R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds)).Nodup :=
    uinv_reading_legs_nodup hu' (List.mem_append_left _ (List.mem_map_of_mem hw'))
  set Lr := dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))
    with hLr
  have hndds' := hndds
  rw [hj'] at hndds'
  have hndR : (itemLegs (R.next.frame.dc.reading Lr)).Nodup := by
    obtain ⟨t, ht⟩ := reading_rotate R.next.frame.dc Lr j'
    rw [ht, itemLegs_rotate] at hndds'
    exact List.nodup_rotate.mp hndds'
  have hra₀ : r.m2Ra d ∉ f₀.1 := by rw [← h₁, ← hA.m2Ra]; exact hraf
  have hfreeR := R.dead_free_reading hD hu hc laws hI htx hps hpc e₃ he₃ hra₀ hwhite hcyc (fun y hy => by
    rw [hj', List.mem_rotate] at hy; exact hy)
  have hcap : ghostCap Kt.dim (SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)))
        (R.ys.reverse ++ r.m2OldLegs nm d)
        (itemLegs (R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds))
        (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).R = (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).R :=
    ghostCap_of_free _ _ hfreeR _
  have hreadt : (R.next.clean₃ Kt).frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds =
      R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds := by
    rw [hread']; exact filter_ghostKeep_of_free hfreeR
  rw [hcap]
  have hent := R.dead_entries hD hu hc laws hI hK hA hI₁ h₂ hdd hpc e₃ he₃ hf₀ h₁ h₁' hwhite hL hndR
  have hltr : (R.next.clean₃ Kt).ltr = st.ltr := (clean₃_kept Kt R.next).2.2.2.2.2.1
  have hm₂ := R.white_match_gen hD hu hI hK laws hA hI₁ h₂ e₃ he₃ hltr hf₀ hf₁ h₁ h₁' hcont hw hm hent hreadt
    (fun h => absurd h hraf) (fun _ => R.newLegs_keep hu hD hI hK hA hI₁ h₂ hf₁ hraf)
  have hpn : r₁.m2Pn d ≠ [] := by
    intro h
    have hl := congrArg List.length h
    unfold Record.m2Pn at hl
    rw [length_pieceNodes, List.length_nil] at hl
    exact (by rw [hA.m2Fz]; exact hps : intervalPieces (r₁.m2Fz d) ≠ []) (List.eq_nil_of_length_eq_zero hl)
  obtain ⟨hlt₂, -⟩ := m2Face_content_lt h₂ hraf hcf hpn
  exact FaceMatch.closeStage hK hB₂ hbel₂ true _ _ _ hitems₂ hlt₂ hm₂


/-- **The outer face away from `ra` after the contraction at a leg that ends nowhere, cleaned**, is matched by the
same face of the record after the closing. -/
theorem M2Run.outer_match_dead_other (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1) (hraf : r₁.m2Ra d ∉ f₁.1)
    (hcf : f₁.2.2 < r₁.exprs.length)
    (hitems₂ : ∀ its ∈ (r₁.m2Face d f₁).2.1, ∀ it ∈ its, it.node < r₂.program.length)
    (hcont : ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
      (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
        Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
      ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
          (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
        ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
          Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l)
    (hm : FaceMatch K r nm R.e st.frame.dc.entry st.ltr f₀ R.ds st.outerMap st.frame.outerReading) :
    ∃ ds₀, (R.next.clean₃ Kt).pieces = [.face ds₀] ∧
      FaceMatch K (m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂) (r₁.m2Naming nm d R.yf R.ys)
        e₃ (R.next.clean₃ Kt).frame.dc.entry (R.next.clean₃ Kt).ltr (r₁.m2Face d f₁) ds₀ (R.next.clean₃ Kt).outerMap
        (R.next.clean₃ Kt).frame.outerReading := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  have hm' := hm
  obtain ⟨-, j, t₀, hds, -, -⟩ := hm'
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  obtain ⟨ds', hpc, j', hj'⟩ := R.outer_ds hu e₃ he₃ ⟨j, hds⟩ hlt
  obtain ⟨Y, -, hread', -, hO1, ⟨G, hG1, hG2⟩, -⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  have hcw := hu.records.outerCycle R.ds (by rw [R.pieces]; exact List.mem_singleton_self _)
  have hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false := fun x hx =>
    hcw.2 x (by rw [hds, List.mem_rotate, mem_dartsOf]; exact hx)
  have hu' := (R.next_spec hu laws).1
  have hcw' := hu'.records.outerCycle ds' (by rw [hpc]; exact List.mem_singleton_self _)
  have hcyc := hcw'.1
  rw [hj'] at hcw'
  have hL := IsCycleList.of_rotate_old hcw'.1
  have hndds : (itemLegs (R.next.frame.dc.reading ds')).Nodup :=
    uinv_reading_legs_nodup hu' (List.mem_append_right _ (by rw [hpc]; exact List.mem_singleton_self _))
  set Lr := dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))
    with hLr
  have hndds' := hndds
  rw [hj'] at hndds'
  have hndR : (itemLegs (R.next.frame.dc.reading Lr)).Nodup := by
    obtain ⟨t, ht⟩ := reading_rotate R.next.frame.dc Lr j'
    rw [ht, itemLegs_rotate] at hndds'
    exact List.nodup_rotate.mp hndds'
  have hra₀ : r.m2Ra d ∉ f₀.1 := by rw [← h₁, ← hA.m2Ra]; exact hraf
  have hfreeR := R.dead_free_reading hD hu hc laws hI htx hps hpc e₃ he₃ hra₀ hwhite hcyc (fun y hy => by
    rw [hj', List.mem_rotate] at hy; exact hy)
  have hreadt : (R.next.clean₃ Kt).frame.dc.reading ds' = R.next.frame.dc.reading ds' := by
    rw [hread']; exact filter_ghostKeep_of_free hfreeR
  have hreadO : (R.next.clean₃ Kt).frame.outerReading = R.next.frame.outerReading := by
    rw [hO1, hreadt, OState.outerReading_face hpc]; rfl
  have hmapO : ∀ ℓ : ℕ → ℕ, (R.next.clean₃ Kt).outerMap ((itemLegs (R.next.clean₃ Kt).frame.outerReading).map ℓ) =
      R.next.outerMap ((itemLegs R.next.frame.outerReading).map ℓ) := by
    intro ℓ
    rw [hG1 ℓ, ghostCap_of_free _ _ hfreeR, hreadt, hG2 ℓ]
  have hent := R.dead_entries hD hu hc laws hI hK hA hI₁ h₂ hdd hpc e₃ he₃ hf₀ h₁ h₁' hwhite hL hndR
  have hltr : (R.next.clean₃ Kt).ltr = st.ltr := (clean₃_kept Kt R.next).2.2.2.2.2.1
  have hm₂ := R.outer_match_gen hD hu hI hK laws hA hI₁ h₂ e₃ he₃ hltr hf₀ hf₁ h₁ h₁' hcont hm hpc hent hreadt
    hreadO hmapO (fun h => absurd h hraf) (fun _ => R.newLegs_keep hu hD hI hK hA hI₁ h₂ hf₁ hraf)
  have hpn : r₁.m2Pn d ≠ [] := by
    intro h
    have hl := congrArg List.length h
    unfold Record.m2Pn at hl
    rw [length_pieceNodes, List.length_nil] at hl
    exact (by rw [hA.m2Fz]; exact hps : intervalPieces (r₁.m2Fz d) ≠ []) (List.eq_nil_of_length_eq_zero hl)
  obtain ⟨hlt₂, -⟩ := m2Face_content_lt h₂ hraf hcf hpn
  exact ⟨ds', by rw [(clean₃_kept Kt R.next).2.2.1]; exact hpc,
    FaceMatch.closeStage hK hB₂ hbel₂ true _ _ _ hitems₂ hlt₂ hm₂⟩

end SymPlGH.Paper.Section14Record
