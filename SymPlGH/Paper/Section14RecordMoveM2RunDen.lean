module

public import SymPlGH.Paper.Section14RecordMoveM2Assembly
public import SymPlGH.Paper.Section14RecordMoveM2InvOp

/-!
# The record after the contraction describes the cleaned state and keeps the invariants (Lemma 14.8, Lemma 14.23)

The description of the cleaned state after the contraction (`m2_denotes_of`) follows from the stages: the rotated
record agrees with the record and keeps the invariants of the run but those of the contents
(`m2RotStage_agree`, `m2RotStage_runInvCore`), the record after the closing agrees with the record after the core
(`m2CloseStage_agree`), given the faces of the record after the move (`hFaces`). The invariants of the run and the sound
forms after the move (`m2_runInv_of`) follow from `m2Op_runInv_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The record after the contraction describes the cleaned state after the move**, given its faces (`hFaces`). -/
theorem m2_denotes_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hFaces : ∀ {r r₂ : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes Kt K r nm st → UInv Kt letters decs PM st → st.Clean → RunInv K r → r.FormsSound K Kt →
      (R : M2Run Kt K letters decs PM r nm d st) → m2Core (m2RotStage ops r d) d = some r₂ →
      ∀ e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃
          Fin (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
            ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂).graph.count,
        (∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
          (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) →
        ∃ outer inner, (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
            ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂).faces = outer :: inner ∧
          (∃ ds₀, (R.next.clean₃ Kt).pieces = [.face ds₀] ∧
            FaceMatch K (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
                ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂)
              ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
              (R.next.clean₃ Kt).ltr outer ds₀ (R.next.clean₃ Kt).outerMap (R.next.clean₃ Kt).frame.outerReading) ∧
          ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ Kt).whites ∧
            List.Forall₂ (fun f (w : WRec _) =>
              FaceMatch K (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
                  ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂)
                ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
                (R.next.clean₃ Kt).ltr f w.ds w.R ((R.next.clean₃ Kt).frame.dc.reading w.ds)) inner ws) :
    ∀ {r r' : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes Kt K r nm st → UInv Kt letters decs PM st → st.Clean → RunInv K r → r.FormsSound K Kt →
      (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) →
      (R : M2Run Kt K letters decs PM r nm d st) → m2Op ops r d = some r' →
      Denotes Kt K r' ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) (R.next.clean₃ Kt) := by
  intro r r' nm Dt _ _ st d hD hu hc hI hFS hon R h
  obtain ⟨r₂, h₂, rfl⟩ := m2Op_eq ops h
  have hI₁ := (m2RotStage_runInvCore (d := d) ops hrot hI hFS hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hI hon)).1
  have hu'' := (uinv_clean₃ laws (R.next_spec hu laws).1).1
  have hC := m2CloseStage_agree ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
    ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂
  exact R.denotes_close hD hu hc hI laws (m2RotStage_agree ops r d) hI₁ h₂ hu'' hC
    (fun e₃ he₃ => hFaces hD hu hc hI hFS R h₂ e₃ he₃)

end SymPlGH.Paper.Section14Record
