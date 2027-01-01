module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadOther
public import SymPlGH.Paper.Section14RecordMoveM2NextFacesLive

/-!
# The faces of the cleaned state after the contraction (Lemma 14.8, proof of Lemma 14.23)

The outer face and the inner white faces of the cleaned state after the contraction are matched by the faces of the
record after the contraction, the closing included (`M2Run.next_faces`): without a closing by `M2Run.next_faces_nd`;
with a closing, the face of `ra` with its closed content by `M2Run.white_match_dead_ra` or `M2Run.outer_match_dead_ra`,
the other faces by `M2Run.white_match_dead_other` and `M2Run.outer_match_dead_other` (`M2Run.next_faces_dead`).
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

/-- The faces after the closing. -/
theorem m2CloseStage_faces_true (top pos y : ℕ) (r₂ : Record) :
    (m2CloseStage true top pos y r₂).faces =
      r₂.faces.map fun f => if f.2.2 = top then (f.1, f.2.1, r₂.exprs.length + 1) else f := rfl

/-- **The faces of the cleaned state after the contraction with a closing.** -/
theorem M2Run.next_faces_dead (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hI : RunInv K r) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    (hitems₂ : ∀ f ∈ r₂.faces, ∀ its ∈ f.2.1, ∀ it ∈ its, it.node < r₂.program.length)
    (hcf₁ : ∀ f ∈ r₁.faces, f.2.2 < r₁.exprs.length)
    (hVw : ∀ f ∈ r₁.faces, (nodeValue K r₁ f.2.2).tgt = (r.m2View d f).flatMap r₁.itemWord)
    (hRot : List.Forall₂ (fun f₀ f₁ : List ℕ × List (List RItem) × ℕ => f₁.1 = f₀.1 ∧ f₁.2.1 = f₀.2.1 ∧
      ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
        (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
          Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
        ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
            (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
          ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
            Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l) r.faces r₁.faces)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∃ outer inner, (m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂).faces = outer :: inner ∧
      (∃ ds₀, (R.next.clean₃ Kt).pieces = [.face ds₀] ∧
        FaceMatch K (m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂)
          (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
          (R.next.clean₃ Kt).ltr outer ds₀ (R.next.clean₃ Kt).outerMap (R.next.clean₃ Kt).frame.outerReading) ∧
      ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ Kt).whites ∧
        List.Forall₂ (fun f (w : WRec _) =>
          FaceMatch K (m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂)
            (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
            (R.next.clean₃ Kt).ltr f w.ds w.R ((R.next.clean₃ Kt).frame.dc.reading w.ds)) inner ws := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  have hpc : R.next.pieces = [.face _] := R.next_pieces
  obtain ⟨Y, -, -, hW, -, -, -, -, -, -, hYd⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  subst hYd
  have hpn : r₁.m2Pn d ≠ [] := by
    intro h
    have hl := congrArg List.length h
    unfold Record.m2Pn at hl
    rw [length_pieceNodes, List.length_nil] at hl
    exact (by rw [hA.m2Fz]; exact hps : intervalPieces (r₁.m2Fz d) ≠ []) (List.eq_nil_of_length_eq_zero hl)
  obtain ⟨outer₀, inner₀, hfs, ⟨ds₀, hp₀, hmo⟩, ws, hws, hF⟩ := R.hFaces
  have hds₀ : ds₀ = R.ds := by
    have := hp₀.symm.trans R.pieces
    simp only [List.cons.injEq, Piece.face.injEq, and_true] at this
    exact this
  subst hds₀
  rw [hfs] at hRot
  obtain ⟨outer₁, inner₁, ⟨ho₁, ho₁', hocont⟩, hRi, hf₁s⟩ := List.forall₂_cons_left_iff.mp hRot
  have hmem₀ : ∀ f ∈ outer₀ :: inner₀, f ∈ r.faces := fun f hf => hfs ▸ hf
  have hmem₁ : ∀ f ∈ outer₁ :: inner₁, f ∈ r₁.faces := fun f hf => hf₁s ▸ hf
  have hitF : ∀ f₁ ∈ r₁.faces, ∀ its ∈ (r₁.m2Face d f₁).2.1, ∀ it ∈ its, it.node < r₂.program.length :=
    fun f₁ hf₁ => hitems₂ _ (by rw [m2Core_faces_eq h₂]; exact List.mem_map_of_mem hf₁)
  -- the closing of a face after the core
  set top := r₁.m2CupTop d with htop
  set cl : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ := fun f =>
    if f.2.2 = top then (f.1, f.2.1, r₂.exprs.length + 1) else f with hcl
  have hcl_ra : ∀ f₁ ∈ r₁.faces, r₁.m2Ra d ∈ f₁.1 →
      cl (r₁.m2Face d f₁) = ((r₁.m2Face d f₁).1, (r₁.m2Face d f₁).2.1, r₂.exprs.length + 1) := by
    intro f₁ hf₁ hra
    have hcf := m2CupFace_eq hI₁ hf₁ hra
    have : (r₁.m2Face d f₁).2.2 = top := by simp [Record.m2Face, hra, htop, Record.m2CupTop, hcf]
    simp only [hcl, this, if_true]
  have hcl_no : ∀ f₁ ∈ r₁.faces, r₁.m2Ra d ∉ f₁.1 → cl (r₁.m2Face d f₁) = r₁.m2Face d f₁ := by
    intro f₁ hf₁ hra
    have := (m2Face_content_lt h₂ hra (hcf₁ f₁ hf₁) hpn).2
    show (if (r₁.m2Face d f₁).2.2 = top then _ else _) = _
    rw [if_neg this]
  have hfaces₃ : (m2CloseStage true top (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂).faces =
      (outer₁ :: inner₁).map (fun f => cl (r₁.m2Face d f)) := by
    rw [m2CloseStage_faces_true, m2Core_faces_eq h₂, hf₁s, List.map_map]
    rfl
  refine ⟨cl (r₁.m2Face d outer₁), inner₁.map fun f => cl (r₁.m2Face d f), hfaces₃, ?_, ?_⟩
  · by_cases hra : r₁.m2Ra d ∈ outer₁.1
    · rw [hcl_ra _ (hmem₁ _ List.mem_cons_self) hra]
      exact R.outer_match_dead_ra hD hu hc laws hI hK hA hI₁ h₂ hdd hB₂ hbel₂ e₃ he₃ (hmem₀ _ List.mem_cons_self)
        (hmem₁ _ List.mem_cons_self) ho₁ ho₁' hra (hVw _ (hmem₁ _ List.mem_cons_self))
        (hitF _ (hmem₁ _ List.mem_cons_self)) hocont hmo
    · rw [hcl_no _ (hmem₁ _ List.mem_cons_self) hra]
      exact R.outer_match_dead_other hD hu hc laws hI hK hA hI₁ h₂ hdd hB₂ hbel₂ e₃ he₃ (hmem₀ _ List.mem_cons_self)
        (hmem₁ _ List.mem_cons_self) ho₁ ho₁' hra (hcf₁ _ (hmem₁ _ List.mem_cons_self))
        (hitF _ (hmem₁ _ List.mem_cons_self)) hocont hmo
  · set cap : WRec (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart → WRec _ := fun w =>
      ⟨w.ds, ghostCap Kt.dim (SymPlGH.NativeOwner.WordNode.dualWord
        (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀))) (R.ys.reverse ++ r.m2OldLegs nm d)
        (itemLegs (R.next.frame.dc.reading w.ds)) w.R⟩ with hcap
    refine ⟨ws.map fun w => cap (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w), ?_, ?_⟩
    · rw [hW]
      have e : R.next.whites = st.whites.map (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys) :=
        m2_whites_strip _ _ _ _ _ _ _
      rw [e, List.map_map]
      exact hws.map _
    · refine forall₂_map_both_m2f _ _ (forall₂_join_left hRi hF fun f₀ f₁ w hf₀ hf₁ hw hP hQ => ?_)
      have hf₀' := hmem₀ _ (List.mem_cons_of_mem _ hf₀)
      have hf₁' := hmem₁ _ (List.mem_cons_of_mem _ hf₁)
      have hw' := hws.subset hw
      by_cases hra : r₁.m2Ra d ∈ f₁.1
      · rw [hcl_ra _ hf₁' hra]
        exact R.white_match_dead_ra hD hu hc laws hI hK hA hI₁ h₂ hdd hB₂ hbel₂ e₃ he₃ hpc hf₀' hf₁' hP.1 hP.2.1 hra
          (hVw _ hf₁') (hitF _ hf₁') hP.2.2 hw' hQ
      · rw [hcl_no _ hf₁' hra]
        exact R.white_match_dead_other hD hu hc laws hI hK hA hI₁ h₂ hdd hB₂ hbel₂ e₃ he₃ hf₀' hf₁' hP.1 hP.2.1 hra
          (hcf₁ _ hf₁') (hitF _ hf₁') hP.2.2 hw' hQ

/-- **The faces of the cleaned state after the contraction** are matched by the faces of the record after the
contraction, the closing included. -/
theorem M2Run.next_faces (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hI : RunInv K r) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    (hitems₂ : ∀ f ∈ r₂.faces, ∀ its ∈ f.2.1, ∀ it ∈ its, it.node < r₂.program.length)
    (hcf₁ : ∀ f ∈ r₁.faces, f.2.2 < r₁.exprs.length)
    (hVw : ∀ f ∈ r₁.faces, (nodeValue K r₁ f.2.2).tgt = (r.m2View d f).flatMap r₁.itemWord)
    (hRot : List.Forall₂ (fun f₀ f₁ : List ℕ × List (List RItem) × ℕ => f₁.1 = f₀.1 ∧ f₁.2.1 = f₀.2.1 ∧
      ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
        (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
          Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
        ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
            (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
          ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
            Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l) r.faces r₁.faces)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∃ outer inner, (m2CloseStage (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂).faces =
        outer :: inner ∧
      (∃ ds₀, (R.next.clean₃ Kt).pieces = [.face ds₀] ∧
        FaceMatch K (m2CloseStage (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂)
          (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
          (R.next.clean₃ Kt).ltr outer ds₀ (R.next.clean₃ Kt).outerMap (R.next.clean₃ Kt).frame.outerReading) ∧
      ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ Kt).whites ∧
        List.Forall₂ (fun f (w : WRec _) =>
          FaceMatch K (m2CloseStage (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂)
            (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
            (R.next.clean₃ Kt).ltr f w.ds w.R ((R.next.clean₃ Kt).frame.dc.reading w.ds)) inner ws := by
  cases hdd : r₁.m2Dead d
  · exact R.next_faces_nd hD hu hc hI hK laws hA hI₁ h₂ hdd hRot e₃ he₃
  · exact R.next_faces_dead hD hu hc hI hK laws hA hI₁ h₂ hdd hB₂ hbel₂ hitems₂ hcf₁ hVw hRot e₃ he₃

end SymPlGH.Paper.Section14Record
