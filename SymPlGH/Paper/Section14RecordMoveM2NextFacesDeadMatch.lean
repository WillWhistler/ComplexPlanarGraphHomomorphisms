module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesCloseValue

/-!
# The face of `ra` after the contraction at a leg that ends nowhere, matched (Lemma 14.8, proof of Lemma 14.23)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, the image of the face of `ra`
after the contraction, cleaned, is matched by the face of `ra` of the record after the closing
(`M2Run.white_match_dead_ra`, `M2Run.outer_match_dead_ra`): its entries and reading are those of the record after the
core, and its map, the map after the move capped at the strip legs reversed and the old legs of the interval, is the
content after the cups closed at `m2CloseAt` (`ghostCap_block`, `m2Close_value`).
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

/-- **The value of the image of the face of `ra`, capped.** At every valid labelling of the legs of the reading of the
record after the core, the map after the move capped at the strip legs and the old legs is the content after the
closing. -/
theorem M2Run.dead_cap_value (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    {f₁ : List ℕ × List (List RItem) × ℕ} (hf₁ : f₁ ∈ r₁.faces) (hraf : r₁.m2Ra d ∈ f₁.1)
    (hVw : (nodeValue K r₁ f₁.2.2).tgt = (r.m2View d f₁).flatMap r₁.itemWord)
    {A M B₁ : List RItem} (hv : r.m2View d f₁ = A ++ M ++ B₁) (hlA : itemLetters r₁.program A = r₁.m2Pos d)
    {U V : List ℕ} {G : List ℕ → ℂ}
    (hfree : (∀ n ∈ U, n ∉ R.ys.reverse ++ r.m2OldLegs nm d) ∧ (∀ n ∈ V, n ∉ R.ys.reverse ++ r.m2OldLegs nm d))
    (hgl : (R.ys.reverse ++ r.m2OldLegs nm d).Nodup)
    (hF₁ : R.ys.reverse.map st.ltr = SymPlGH.NativeOwner.WordNode.dualWord
      (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)))
    (hF₂ : (r.m2OldLegs nm d).map st.ltr = SymPlGH.NativeOwner.WordNode.dualWord
      (SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀))))
    (hnd'' : (readingLegs r₁.program nm A ++ (R.yf ++ R.ys.reverse) ++
      (r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁)).Nodup)
    (hG : ∀ ℓ' : ℕ → ℕ, Valid K.A.dim ((readingLegs r₁.program nm A ++ (R.yf ++ R.ys.reverse) ++
        (r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁)).map st.ltr)
        ((readingLegs r₁.program nm A ++ (R.yf ++ R.ys.reverse) ++
          (r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁)).map ℓ') →
      G ((U ++ R.ys.reverse ++ r.m2OldLegs nm d ++ V).map ℓ') = contentMap K r₂ (r₁.m2Face d f₁).2.2
        ((readingLegs r₁.program nm A ++ (R.yf ++ R.ys.reverse) ++
          (r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁)).map ℓ'))
    (ℓ : ℕ → ℕ) (hℓ : Valid K.A.dim ((readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁).map st.ltr)
      ((readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁).map ℓ)) :
    ghostCap K.A.dim (SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)))
        (R.ys.reverse ++ r.m2OldLegs nm d) (U ++ R.ys.reverse ++ r.m2OldLegs nm d ++ V) G ((U ++ V).map ℓ) =
      contentMap K (m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂) (r₂.exprs.length + 1)
        ((readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁).map ℓ) := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  have hps₁ : intervalPieces (r₁.m2Fz d) ≠ [] := by rw [hA.m2Fz]; exact hps
  have hpn : r₁.m2Pn d ≠ [] := by
    intro h
    have hl := congrArg List.length h
    unfold Record.m2Pn at hl
    rw [length_pieceNodes, List.length_nil] at hl
    exact hps₁ (List.eq_nil_of_length_eq_zero hl)
  have hface : ∃ f ∈ r₁.faces, r₁.m2Ra d ∈ f.1 := ⟨f₁, hf₁, hraf⟩
  have hcf := m2CupFace_eq hI₁ hf₁ hraf
  have hpos : r₁.m2Pos d ≤ (nodeValue K r₁ (r₁.m2CupFace d).2.2).tgt.length := by
    rw [hcf, hVw, hv, List.flatMap_append, List.flatMap_append, List.length_append, List.length_append,
      length_flatMap_itemWord_m2r, ← hlA]
    unfold itemLetters
    omega
  set U' := (r₁.m2Pn d).flatMap r₂.program.word with hU'
  have hyl := R.y_letters hD hu hI hA hI₁ h₂
  have hys := R.core_ys_length hD hu hI hA hI₁ h₂
  have hyfl : R.yf.length = U'.length := by
    rw [← R.yf_length, hys]
    unfold nodesLetters
    rw [hU', List.length_flatMap]
  rw [List.map_append] at hyl
  obtain ⟨hyU, hysU⟩ := List.append_inj hyl (by rw [List.length_map, hyfl])
  have hYeq : SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) =
      SymPlGH.NativeOwner.WordNode.dualWord U' := hF₁.symm.trans hysU
  have hval := m2Close_value hK hI₁ h₂ hB₂ hbel₂ hface hpos hpn hps₁
    ((readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁).map ℓ)
  have hclose : r₁.m2CloseAt d = (readingLegs r₁.program nm A ++ R.yf).length := by
    unfold Record.m2CloseAt
    rw [← m2Core_program_eq h₂, List.length_append, length_readingLegs, hlA, hyfl, hU', m2Pn_word hI₁ h₂,
      m2Core_program_eq h₂, m2Nf_word_pieces hI₁ hps₁]
  have hmapl : (readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁).map ℓ =
      (readingLegs r₁.program nm A ++ R.yf).map ℓ ++ (readingLegs r₁.program nm B₁).map ℓ := by
    simp [List.map_append]
  have htk : ((readingLegs r₁.program nm A ++ R.yf).map ℓ ++ (readingLegs r₁.program nm B₁).map ℓ).take
      (r₁.m2CloseAt d) = (readingLegs r₁.program nm A ++ R.yf).map ℓ := by
    rw [hclose]; exact List.take_left' (List.length_map _)
  have hdp : ((readingLegs r₁.program nm A ++ R.yf).map ℓ ++ (readingLegs r₁.program nm B₁).map ℓ).drop
      (r₁.m2CloseAt d) = (readingLegs r₁.program nm B₁).map ℓ := by
    rw [hclose]; exact List.drop_left' (List.length_map _)
  rw [hmapl, htk, hdp] at hval
  rw [hmapl, hval]
  have hne : R.ys.reverse ≠ [] := by simpa using R.ys_ne_nil hu hI hps
  have hfreeN := free_of_nodup_block (U := readingLegs r₁.program nm A ++ R.yf)
    (G := R.ys.reverse ++ r.m2OldLegs nm d) (V := readingLegs r₁.program nm B₁)
    (by simpa only [List.append_assoc] using hnd'')
  have hcore := ghostCap_block K.A.dim st.ltr (Y := SymPlGH.NativeOwner.WordNode.dualWord
      (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀))) (U := U) (V := V)
    (P := readingLegs r₁.program nm A ++ R.yf) (S := readingLegs r₁.program nm B₁) hgl hF₁ hF₂ hne hfree.1 hfree.2
    hfreeN.1 hfreeN.2 (G := G) (c := contentMap K r₂ (r₁.m2CupTop d)) (fun ℓ' hℓ' => by
      have hcon : (r₁.m2Face d f₁).2.2 = r₁.m2CupTop d := by
        simp [Record.m2Face, hraf, Record.m2CupTop, hcf]
      have := hG ℓ' (valid_of_forall_lt fun n hn => hℓ' n (by simpa [List.append_assoc] using hn))
      rw [hcon] at this
      simpa only [List.append_assoc] using this) ℓ
    (forall_lt_of_valid hℓ ℓ rfl)
  rw [hcore, hYeq]

/-- The closing writes one node after the program: the legs of items of the program before are kept. -/
theorem readingLegs_closeStage (dead : Bool) (top pos y : ℕ) {r₂ : Record} (nm : Naming) {its : List RItem}
    (h : ∀ it ∈ its, it.node < r₂.program.length) :
    readingLegs (m2CloseStage dead top pos y r₂).program nm its = readingLegs r₂.program nm its := by
  cases dead
  · rfl
  · show readingLegs (r₂.program ++ [.dual y]) nm its = _
    unfold readingLegs
    refine List.flatMap_congr fun it hit => ?_
    simp only [RItem.legs, WordProgram.word_append _ _ (h it hit)]

/-- **The image of the inner white face of `ra` after the contraction at a leg that ends nowhere, cleaned**, is matched
by the face of `ra` of the record after the closing. -/
theorem M2Run.white_match_dead_ra (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {ds' : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hpc : R.next.pieces = [.face ds'])
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1) (hraf : r₁.m2Ra d ∈ f₁.1)
    (hVw : (nodeValue K r₁ f₁.2.2).tgt = (r.m2View d f₁).flatMap r₁.itemWord)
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
      (R.next.clean₃ Kt).frame.dc.entry (R.next.clean₃ Kt).ltr
      ((r₁.m2Face d f₁).1, (r₁.m2Face d f₁).2.1, r₂.exprs.length + 1)
      (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds
      (ghostCap Kt.dim (SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)))
        (R.ys.reverse ++ r.m2OldLegs nm d)
        (itemLegs (R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds))
        (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).R)
      ((R.next.clean₃ Kt).frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds) := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  obtain ⟨Y, -, -, -, -, -, -, hglnd, hF₁, hF₂, hYd⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  subst hYd
  set r₃ := m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂ with hr₃
  obtain ⟨-, j, t₀, hds, hrd, hval⟩ := hm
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
  rw [hj'] at hcw'
  have hL := IsCycleList.of_rotate_old hcw'.1
  have hndds : (itemLegs (R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds)).Nodup :=
    uinv_reading_legs_nodup hu' (List.mem_append_left _ (List.mem_map_of_mem hw'))
  set Lr := dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))
    with hLr
  rw [hj'] at hndds
  have hndR : (itemLegs (R.next.frame.dc.reading Lr)).Nodup := by
    obtain ⟨t, ht⟩ := reading_rotate R.next.frame.dc Lr j'
    rw [ht, itemLegs_rotate] at hndds
    exact List.nodup_rotate.mp hndds
  -- the entries
  have hent2 := R.dead_entries hD hu hc laws hI hK hA hI₁ h₂ hdd hpc e₃ he₃ hf₀ h₁ h₁' hwhite hL hndR
  have hF1 : (r₁.m2Face d f₁).1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (rankBelow (r₁.graph.m2Keep (r₁.m2z d))) = _
    rw [hA.m2z, hA.graph, h₁]
  have hF2 : (r₁.m2Face d f₁).2.1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (r₁.m2FaceE d f₁) = _
    rw [hA.m2z, hA.graph, h₁]
  have hent3 : List.Forall₂ (fun (ww : _ × _) (its : List RItem) => (R.next.clean₃ Kt).frame.dc.entry ww.1 ww.2 =
        (readingLegs r₃.program (r₁.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      (Lr.zip (Lr.rotate (Lr.length - 1))) ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁)) :=
    forall₂_imp_memR (fun ww its hits h => by
      rw [readingLegs_closeStage true _ _ _ _ (hitems₂ its (by rw [hF2]; exact hits))]; exact h) hent2
  obtain ⟨t₃, ht₃⟩ := reading_rotate_of_entries (R.next.clean₃ Kt).frame.dc r₃.program
    (r₁.m2Naming nm d R.yf R.ys) hent3 j'
  have hfr : (((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁))).reverse.flatten =
      Record.faceReading (r₁.m2Face d f₁) := by
    unfold Record.faceReading; rw [hF2]
  rw [hfr] at ht₃
  refine ⟨?_, j', t₃, by rw [hF1]; exact hj', by rw [hj']; exact ht₃, ?_⟩
  · show List.Forall₂ _ ((dartsOf e₃ (r₁.m2Face d f₁).1).zip ((dartsOf e₃ (r₁.m2Face d f₁).1).rotate
      ((dartsOf e₃ (r₁.m2Face d f₁).1).length - 1))) (r₁.m2Face d f₁).2.1
    rw [hF1, hF2]; exact hent3
  -- the map
  have hN3r : readingLegs r₃.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) := by
    refine readingLegs_closeStage true _ _ _ _ fun it hit => ?_
    unfold Record.faceReading at hit
    obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp hit
    exact hitems₂ its (List.mem_reverse.mp hits) it hit'
  obtain ⟨A, M, B₁, hv, hlA, hMl, -, hN3, ⟨t'', ht''⟩, U, V, hRn, hTt, hU, hV⟩ :=
    R.dead_ra_reading hD hu hc laws hI hK hA hI₁ h₂ hdd hpc e₃ he₃ hf₀ hf₁ h₁ h₁' hraf hwhite hL j' hndds
  set N'' := readingLegs r₁.program nm A ++ (R.yf ++ R.ys.reverse) ++
    (r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁) with hN''
  have hnd'' : N''.Nodup := by
    have := hndds; rw [ht'', itemLegs_map_inl_rotate] at this; exact List.nodup_rotate.mp this
  have hrd' : R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds = (N''.map Sum.inl).rotate t'' := by
    rw [hj']; exact ht''
  obtain ⟨t₁, hrot₁, hR₁⟩ := hcont w.R t₀ hval
  have hrd₁ : st.frame.dc.reading w.ds = ((readingLegs r₁.program nm (r.m2View d f₁)).map Sum.inl).rotate t₁ := by
    rw [hrd, ← List.map_rotate, ← List.map_rotate, hrot₁]
  have hra : st.S.left⁻¹ (st.S.right R.x₀) ∈ w.ds ↔ r₁.m2Ra d ∈ f₁.1 := by
    rw [hds, List.mem_rotate, mem_dartsOf, R.ra_enum, hA.m2Ra, h₁]
  have hcup : r₁.m2Ra d ∈ f₁.1 → ∃ P S, readingLegs r₁.program nm (r.m2View d f₁) = P ++ S ∧
      N'' = P ++ (R.yf ++ R.ys.reverse) ++ S ∧ P.length = r₁.m2Pos d := fun _ =>
    ⟨readingLegs r₁.program nm A, r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁,
      by rw [hv, readingLegs_app_fuse, readingLegs_app_fuse, hMl, List.append_assoc], rfl,
      by rw [length_readingLegs, hlA]⟩
  have hY : nodesLetters r₂.program (r₁.m2Pn d) = R.yf.length := by
    rw [← R.core_ys_length hD hu hI hA hI₁ h₂, R.yf_length]
  have key := m2_white_content hu R.pieces R.spot hK hI₁ h₂ hf₁ R.black R.move₁ R.move R.away R.fresh hw hra hrd₁ hR₁
    hrd' hnd'' hcup (fun h => absurd hraf h) hY
  have hLM := (labelMatch_iff hrd' hnd'').mpr key
  rw [← hj'] at hRn hTt
  have hN₃nd : (readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁).Nodup := by
    refine hnd''.sublist ?_
    rw [hN'']
    simp only [List.append_assoc]
    exact List.Sublist.append_left (List.Sublist.append_left
      ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)) _) _
  rw [hN3r, hN3] at ht₃
  have hrd₃ : (R.next.clean₃ Kt).frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds =
      (((readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁)).map Sum.inl).rotate t₃ := by
    rw [hj']; exact ht₃
  show ∀ l, Valid K.A.dim ((readingLegs r₃.program (r₁.m2Naming nm d R.yf R.ys)
    (Record.faceReading (r₁.m2Face d f₁))).map (R.next.clean₃ Kt).ltr) l → _
  rw [hN3r, hN3]
  refine (labelMatch_iff hrd₃ hN₃nd).mp fun ℓ hℓ => ?_
  have hltr : (R.next.clean₃ Kt).ltr = st.ltr := (clean₃_kept Kt R.next).2.2.2.2.2.1
  rw [hltr] at hℓ
  rw [hTt, hRn, ← hD.dim]
  refine R.dead_cap_value hD hu hI hK hA hI₁ h₂ hdd hB₂ hbel₂ hf₁ hraf hVw hv hlA ⟨hU, hV⟩ hglnd hF₁ hF₂ hnd''
    (fun ℓ' hℓ' => ?_) ℓ hℓ
  have := hLM ℓ' hℓ'
  rw [hRn] at this
  exact this


/-- **The outer face after the contraction at a leg that ends nowhere, cleaned, when it holds `ra`**, is matched by the
face of `ra` of the record after the closing. -/
theorem M2Run.outer_match_dead_ra (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1) (hraf : r₁.m2Ra d ∈ f₁.1)
    (hVw : (nodeValue K r₁ f₁.2.2).tgt = (r.m2View d f₁).flatMap r₁.itemWord)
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
        e₃ (R.next.clean₃ Kt).frame.dc.entry (R.next.clean₃ Kt).ltr
        ((r₁.m2Face d f₁).1, (r₁.m2Face d f₁).2.1, r₂.exprs.length + 1) ds₀ (R.next.clean₃ Kt).outerMap
        (R.next.clean₃ Kt).frame.outerReading := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  obtain ⟨-, j, t₀, hds, hrd, hval⟩ := hm
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  obtain ⟨ds', hpc, j', hj'⟩ := R.outer_ds hu e₃ he₃ ⟨j, hds⟩ hlt
  obtain ⟨Y, -, -, -, hO1, ⟨G, hG1, hG2⟩, -, hglnd, hF₁, hF₂, hYd⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  subst hYd
  set r₃ := m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂ with hr₃
  have hcw := hu.records.outerCycle R.ds (by rw [R.pieces]; exact List.mem_singleton_self _)
  have hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false := fun x hx =>
    hcw.2 x (by rw [hds, List.mem_rotate, mem_dartsOf]; exact hx)
  have hu' := (R.next_spec hu laws).1
  have hcw' := hu'.records.outerCycle ds' (by rw [hpc]; exact List.mem_singleton_self _)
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
  have hndds'' := hndds
  rw [hj'] at hndds''
  -- the entries
  have hent2 := R.dead_entries hD hu hc laws hI hK hA hI₁ h₂ hdd hpc e₃ he₃ hf₀ h₁ h₁' hwhite hL hndR
  have hF1 : (r₁.m2Face d f₁).1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (rankBelow (r₁.graph.m2Keep (r₁.m2z d))) = _
    rw [hA.m2z, hA.graph, h₁]
  have hF2 : (r₁.m2Face d f₁).2.1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (r₁.m2FaceE d f₁) = _
    rw [hA.m2z, hA.graph, h₁]
  have hent3 : List.Forall₂ (fun (ww : _ × _) (its : List RItem) => (R.next.clean₃ Kt).frame.dc.entry ww.1 ww.2 =
        (readingLegs r₃.program (r₁.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      (Lr.zip (Lr.rotate (Lr.length - 1))) ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁)) :=
    forall₂_imp_memR (fun ww its hits h => by
      rw [readingLegs_closeStage true _ _ _ _ (hitems₂ its (by rw [hF2]; exact hits))]; exact h) hent2
  obtain ⟨t₃, ht₃⟩ := reading_rotate_of_entries (R.next.clean₃ Kt).frame.dc r₃.program
    (r₁.m2Naming nm d R.yf R.ys) hent3 j'
  have hfr : (((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁))).reverse.flatten =
      Record.faceReading (r₁.m2Face d f₁) := by
    unfold Record.faceReading; rw [hF2]
  rw [hfr] at ht₃
  have hN3r : readingLegs r₃.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) := by
    refine readingLegs_closeStage true _ _ _ _ fun it hit => ?_
    unfold Record.faceReading at hit
    obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp hit
    exact hitems₂ its (List.mem_reverse.mp hits) it hit'
  obtain ⟨A, M, B₁, hv, hlA, hMl, -, hN3, ⟨t'', ht''⟩, U, V, hRn, hTt, hU, hV⟩ :=
    R.dead_ra_reading hD hu hc laws hI hK hA hI₁ h₂ hdd hpc e₃ he₃ hf₀ hf₁ h₁ h₁' hraf hwhite hL j' hndds''
  rw [← hj'] at hRn hTt ht''
  set N'' := readingLegs r₁.program nm A ++ (R.yf ++ R.ys.reverse) ++
    (r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁) with hN''
  have hnd'' : N''.Nodup := by
    have := hndds; rw [ht'', itemLegs_map_inl_rotate] at this; exact List.nodup_rotate.mp this
  have hout : R.next.frame.outerReading = (N''.map Sum.inl).rotate
      (t'' + ((R.next.deco.reading ds').idxOf (Sum.inr markOne) + 1)) := by
    rw [OState.outerReading_face hpc]
    unfold afterMark
    rw [show R.next.deco.reading ds' = R.next.frame.dc.reading ds' from rfl, ht'', List.rotate_rotate]
  obtain ⟨t₁, hrot₁, hR₁⟩ := hcont st.outerMap t₀ hval
  have hrd₁ : st.frame.outerReading = ((readingLegs r₁.program nm (r.m2View d f₁)).map Sum.inl).rotate t₁ := by
    rw [hrd, ← List.map_rotate, ← List.map_rotate, hrot₁]
  have hra : st.S.left⁻¹ (st.S.right R.x₀) ∈ R.ds ↔ r₁.m2Ra d ∈ f₁.1 := by
    rw [hds, List.mem_rotate, mem_dartsOf, R.ra_enum, hA.m2Ra, h₁]
  have hcup : r₁.m2Ra d ∈ f₁.1 → ∃ P S, readingLegs r₁.program nm (r.m2View d f₁) = P ++ S ∧
      N'' = P ++ (R.yf ++ R.ys.reverse) ++ S ∧ P.length = r₁.m2Pos d := fun _ =>
    ⟨readingLegs r₁.program nm A, r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁,
      by rw [hv, readingLegs_app_fuse, readingLegs_app_fuse, hMl, List.append_assoc], rfl,
      by rw [length_readingLegs, hlA]⟩
  have hY : nodesLetters r₂.program (r₁.m2Pn d) = R.yf.length := by
    rw [← R.core_ys_length hD hu hI hA hI₁ h₂, R.yf_length]
  have key := m2_outer_content hu R.pieces R.spot hK hI₁ h₂ hf₁ R.black R.move₁ R.move R.away R.fresh hra hrd₁ hR₁
    hout hnd'' hcup (fun h => absurd hraf h) hY
  have hLM := (labelMatch_iff hout hnd'').mpr key
  have hN₃nd : (readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁).Nodup := by
    refine hnd''.sublist ?_
    rw [hN'']
    simp only [List.append_assoc]
    exact List.Sublist.append_left (List.Sublist.append_left
      ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)) _) _
  rw [hN3r, hN3] at ht₃
  have hrd₃ : (R.next.clean₃ Kt).frame.dc.reading ds' =
      (((readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁)).map Sum.inl).rotate t₃ := by
    rw [hj']; exact ht₃
  have hrdO : (R.next.clean₃ Kt).frame.outerReading =
      (((readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁)).map Sum.inl).rotate
        (t₃ + (((R.next.clean₃ Kt).frame.dc.reading ds').idxOf (Sum.inr markOne) + 1)) := by
    rw [hO1]; unfold afterMark; rw [hrd₃, List.rotate_rotate]
  refine ⟨ds', by rw [(clean₃_kept Kt R.next).2.2.1]; exact hpc, ?_, j',
    t₃ + (((R.next.clean₃ Kt).frame.dc.reading ds').idxOf (Sum.inr markOne) + 1), by rw [hF1]; exact hj', ?_, ?_⟩
  · show List.Forall₂ _ ((dartsOf e₃ (r₁.m2Face d f₁).1).zip ((dartsOf e₃ (r₁.m2Face d f₁).1).rotate
      ((dartsOf e₃ (r₁.m2Face d f₁).1).length - 1))) (r₁.m2Face d f₁).2.1
    rw [hF1, hF2]; exact hent3
  · show _ = ((readingLegs r₃.program (r₁.m2Naming nm d R.yf R.ys)
      (Record.faceReading (r₁.m2Face d f₁))).map Sum.inl).rotate _
    rw [hN3r, hN3]; exact hrdO
  show ∀ l, Valid K.A.dim ((readingLegs r₃.program (r₁.m2Naming nm d R.yf R.ys)
    (Record.faceReading (r₁.m2Face d f₁))).map (R.next.clean₃ Kt).ltr) l → _
  rw [hN3r, hN3]
  refine (labelMatch_iff hrdO hN₃nd).mp fun ℓ hℓ => ?_
  have hltr : (R.next.clean₃ Kt).ltr = st.ltr := (clean₃_kept Kt R.next).2.2.2.2.2.1
  rw [hltr] at hℓ
  rw [hG1 ℓ, hTt, hRn, ← hD.dim]
  refine R.dead_cap_value hD hu hI hK hA hI₁ h₂ hdd hB₂ hbel₂ hf₁ hraf hVw hv hlA ⟨hU, hV⟩ hglnd hF₁ hF₂ hnd''
    (fun ℓ' hℓ' => ?_) ℓ hℓ
  have h1 := hG2 ℓ'
  rw [hRn] at h1
  rw [h1]
  exact hLM ℓ' hℓ'

end SymPlGH.Paper.Section14Record
