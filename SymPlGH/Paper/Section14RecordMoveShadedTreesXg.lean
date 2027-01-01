module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesParts

/-!
# The graft at `P_x` of the shaded bigon against the state (Lemma 14.9, proof of Lemma 14.23)

Under the naming before the normal form, on the program before the normal forms, the graft `xgR` of the record has
the structure of the graft of the state built from the cleaned hanging trees, which cleans like the graft `xgTree` of
the state (`SBGraftIn.xg_merged`): with `I` empty an equality tensor of the trees of the left side, else the crossing
by the string of `I` above it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming} {zpx zpy zLx zLy : List ℕ} {FJ FI : List (Bool × CTree)}

theorem stretchContour_ne_nil {fs : List (Bool × RTree)} (hne : fs ≠ []) (h : ∀ f ∈ fs, f.2.contour ≠ []) :
    stretchContour fs ≠ [] := by
  obtain ⟨f, gs, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [stretchContour_cons]
  intro h'
  exact h f List.mem_cons_self (List.append_eq_nil_iff.mp h').1

theorem stripsFull_xgCopy_clean (Fs : List (Bool × CTree)) (ρ : ℕ → ℕ) :
    CTree.StripsFull (xgCopy (cleanFr Fs) ρ) := by
  refine CForest.stripsFull_ofList _ fun t ht => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hf)
  exact CTree.stripsFull_mapLegs ρ _ (CTree.stripsFull_clean_norm _)

theorem SBGraftIn.grow_stretchC (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (more : WordProgram) :
    stretchC (r.program ++ more) nm ((r.sbParts d).J ++ (r.sbParts d).I) =
      stretchC r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
  unfold stretchC
  exact List.map_congr_left fun f hf => by rw [sb_toCTree_grow r H.backward more nm f.2 (H.hang.below f hf)]

/-- **The graft at `P_x` of the record has the structure of a graft that cleans like the graft of the state.** -/
theorem SBGraftIn.xg_merged (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    ∃ Sx : CTree, CTree.Merged ((r.sbParts d).xg.toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy)) Sx ∧
      Sx.clean = (xgTree (fringeWord (FI.map (toFringe Kt))) (intervalLegs FI) zpx (FJ ++ FI)
        (renameTo (lLegs (FJ ++ FI)) zLx)).clean ∧ CTree.StripsFull Sx := by
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hl : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false →
      f.2.toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) =
        (f.2.toCTree (r.sbParts d).sLL.2 nm).mapLegs (renameTo (lLegs (FJ ++ FI)) zLx) := by
    intro f hf h
    rw [e₀]
    exact H.left_toCTree more hf h
  by_cases hI : (r.sbParts d).I = []
  · have hFI : FI = [] := H.frI.nil_iff hI
    have hsI : (r.sbParts d).sI.1 = none := (sbI_node r d H.backward H.hang).1 hI
    refine ⟨xgCopy (cleanFr (FJ ++ FI)) (renameTo (lLegs (FJ ++ FI)) zLx), ?_, ?_, stripsFull_xgCopy_clean _ _⟩
    · have e : ((r.sbParts d).xg).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) =
          xgCopy (stretchC (r.sbParts d).sLL.2 nm ((r.sbParts d).J ++ (r.sbParts d).I))
            (renameTo (lLegs (FJ ++ FI)) zLx) := by
        rw [sbParts_xg, hsI]
        simp only [xgR, RTree.toCTree, RForest.toCForest_ofListS, xgCopy]
        rw [lFringes_stretchC]
        simp only [stretchC, List.map_map]
        refine congrArg CTree.copy (congrArg CForest.ofList (List.map_congr_left fun f hf => ?_))
        have hf' := List.mem_filter.mp hf
        exact hl f hf'.1 (by simpa using hf'.2)
      rw [e, e₀, H.grow_stretchC more]
      exact merged_xgCopy H.fr _
    · have hz : zpx = [] := by
        have := H.lzpx; rw [hFI] at this; exact List.eq_nil_of_length_eq_zero (by simpa [intervalLegs] using this)
      rw [hz, hFI]
      simp only [xgTree, intervalLegs, List.flatMap_nil, List.map_nil, Decision.Even.Open.fringeWord,
        List.reverse_nil]
      have hd : WordNode.dualWord ([] : Word) = [] := by simp [WordNode.dualWord]
      rw [hd, CTree.clean_strip_nil]
      exact (clean_xgCopy _ _).symm
  · obtain ⟨P, hP, hw⟩ := (sbI_node r d H.backward H.hang).2 hI
    have hWI : fringeWord (FI.map (toFringe Kt)) = itemsString r.program (stretchContour (r.sbParts d).I) :=
      H.frI.fringeWord fun f hf => H.readout f (List.mem_append_right _ hf)
    have hlenI : (intervalLegs FI).length = (fringeWord (FI.map (toFringe Kt))).length :=
      length_fringeWord_wf Kt FI fun f hf => H.wf f (List.mem_append_right _ hf)
    have hnear : names (sbNaming₀ r d nm zpx zpy zLx zLy) (2 * r.sbKeyBound) nearSide 0
        (fringeWord (FI.map (toFringe Kt))).length = intervalLegs FI :=
      names_of_getD _ _ _ _ _ hlenI.symm fun i => by
        rw [sbNaming₀_x_near, H.frI.legs]
    have hfar : names (sbNaming₀ r d nm zpx zpy zLx zLy) (2 * r.sbKeyBound) farSide 0
        (fringeWord (FI.map (toFringe Kt))).length = zpx.reverse :=
      names_of_getD _ _ _ _ _ (by rw [List.length_reverse, H.lzpx, hlenI]) fun i => sbNaming₀_x_far r d nm zpx zpy zLx zLy i
    refine ⟨xgTree (fringeWord (FI.map (toFringe Kt))) (intervalLegs FI) zpx (cleanFr (FJ ++ FI))
      (renameTo (lLegs (FJ ++ FI)) zLx), ?_, (clean_xgTree _ _ _ _ _).symm, ?_⟩
    · rw [sbParts_xg, hP, toCTree_xgR (r.sbParts d).sLL.2 nm _ (2 * r.sbKeyBound) P _ _ _ _ _ (hw.trans hWI.symm)
        hnear hfar hl, e₀, H.grow_stretchC more]
      exact merged_xgTree H.fr _ _ _ _ hlenI (H.lzpx.trans hlenI)
    · refine ⟨fun h₀ => ?_, stripsFull_xgCopy_clean _ _⟩
      have h₁ := h₀.1
      have hne : fringeWord (FI.map (toFringe Kt)) ≠ [] := by
        rw [hWI]
        refine itemsString_ne_nil H.wordsNonempty (stretchContour_ne_nil hI fun f hf =>
          H.hang.contour f (List.mem_append_right _ hf)) (stretchContour_below fun f hf =>
            H.hang.contour_below f (List.mem_append_right _ hf))
      exact hne (by simpa [WordNode.dualWord] using h₁)

end SymPlGH.Paper.Section14Record
