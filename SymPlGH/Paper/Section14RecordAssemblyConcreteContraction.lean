module

public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveM2RunFromFaces
public import SymPlGH.Paper.Section14RecordMoveM2FacesBoundary

/-!
# The invariants of the run after the contraction at the matrix of the datum (Lemma 14.8, Lemma 14.23)

At the matrix of the datum the record after the contraction keeps the invariants of the run and its forms are sound
(`concrete_contraction_run`): the readings of the faces after the move are those of the views of the faces before
it (`M2Run.m2FaceItems`, `M2Run.m2CupItems`, `M2Run.m2CupCut`, `M2Run.m2DeadItems`). So the contraction is a move of
the run from the faces of the record after the move (`concrete_contraction_of_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {r : ℕ}

/-- **The invariants of the run and the sound forms after the contraction at the matrix of the datum.** -/
theorem concrete_contraction_run (W : RouteWireSystem X) :
    ∀ {r₀ r' : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes (concreteKt X) (recordKit X r) r₀ nm st →
      UInv (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) st → st.Clean →
      RunInv (recordKit X r) r₀ → r₀.FormsSound (recordKit X r) (concreteKt X) →
      (∀ p < r₀.program.length, MagicBlocks.OnWord (routeBlocks X).letters (r₀.program.word p)) →
      M2Run (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) r₀ nm d st →
      m2Op (concreteFormOps X r) r₀ d = some r' →
      RunInv (recordKit X r) r' ∧ r'.FormsSound (recordKit X r) (concreteKt X) :=
  m2_runInv_forms_of_faces (concreteFormOps X r) (concreteFormOps_rotInv X r) (kitLaws W (routeBlocks X))
    (recordKit_detachedLocal X r) (recordKit_dim X r)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
    (recordKit_bank_letters X r)
    (by intro _ _ _ _ _ _ _ hu hD hI hK R _ _ hA hI₁ h₂ _ hf₁ hra
      ; exact M2Run.m2FaceItems hu hD hI hK R hA hI₁ h₂ hf₁ hra)
    (by intro _ _ _ _ _ _ _ hu hD hI hK R _ _ hA hI₁ h₂ _ hf₁ hnd hra
      ; exact M2Run.m2CupItems hu hD hI hK R hA hI₁ h₂ hf₁ hnd hra)
    (by intro _ _ _ _ _ _ _ hu hD hI hK R _ hA hI₁ _ hf₁ hra
      ; exact M2Run.m2CupCut hu hD hI hK R hA hI₁ hf₁ hra)
    (by intro _ _ _ _ _ _ _ hu hD hI hK R _ _ hA hI₁ h₂ _ hf₁ hdd hra
      ; exact M2Run.m2DeadItems hu hD hI hK R hA hI₁ h₂ hf₁ hdd hra)

/-- **The contraction at the matrix of the datum** (Lemma 14.8 with Lemma 14.23), from the faces of the record after
the move. -/
theorem concrete_contraction_of_faces (W : RouteWireSystem X)
    (hFaces : ∀ {r₀ r₂ : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes (concreteKt X) (recordKit X r) r₀ nm st → UInv (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) st → st.Clean → RunInv (recordKit X r) r₀ → r₀.FormsSound (recordKit X r) (concreteKt X) →
      (R : M2Run (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) r₀ nm d st) → m2Core (m2RotStage (concreteFormOps X r) r₀ d) d = some r₂ →
      ∀ e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃
          Fin (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
            ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂).graph.count,
        (∀ y, (e₃ y).val = rankBelow (r₀.graph.m2Keep (r₀.m2z d))
          (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) →
        ∃ outer inner, (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
            ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂).faces = outer :: inner ∧
          (∃ ds₀, (R.next.clean₃ (concreteKt X)).pieces = [.face ds₀] ∧
            FaceMatch (recordKit X r) (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
                ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂)
              ((m2RotStage (concreteFormOps X r) r₀ d).m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ (concreteKt X)).frame.dc.entry
              (R.next.clean₃ (concreteKt X)).ltr outer ds₀ (R.next.clean₃ (concreteKt X)).outerMap (R.next.clean₃ (concreteKt X)).frame.outerReading) ∧
          ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ (concreteKt X)).whites ∧
            List.Forall₂ (fun f (w : WRec _) =>
              FaceMatch (recordKit X r) (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
                  ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂)
                ((m2RotStage (concreteFormOps X r) r₀ d).m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ (concreteKt X)).frame.dc.entry
                (R.next.clean₃ (concreteKt X)).ltr f w.ds w.R ((R.next.clean₃ (concreteKt X)).frame.dc.reading w.ds)) inner ws) :
    MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .contraction (m2Op (concreteFormOps X r)) :=
  concrete_contraction W (concrete_contraction_run W) hFaces

end Route

end SymPlGH.Paper.Section14Record
