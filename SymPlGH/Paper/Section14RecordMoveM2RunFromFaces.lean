module

public import SymPlGH.Paper.Section14RecordMoveM2RunMovedLegs

/-!
# The invariants of the run after the contraction, from the faces after the move (Lemma 14.8, Lemma 14.23)

For every record of the run where the contraction applies, the record after the move keeps the invariants of the
run and its forms are sound (`m2_runInv_forms_of_faces`), given, for any record agreeing with it but for the
contents and its contraction with its cups: the readings of the faces not holding `ra` in runs of blocks of the
legs of their views (`FA`), the reading of the face of `ra` without a closing (`FB`), the cut of its view at the
letter of the cups (`FC`), and with a closing the cut of its view around the old interval (`FD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The invariants of the run and the sound forms after the contraction**, from the faces after the move. -/
theorem m2_runInv_forms_of_faces
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (FA : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ r' : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      m2Core r₁ d = some r' → ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Ra d ∉ f₁.1 →
      ∃ Ls : List (List (List ℕ)), Ls.flatten = (r.m2View d f₁).map (RItem.legs r₁.program nm) ∧
        List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading (r₁.m2Face d f₁)) Ls)
    (FB : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ r' : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      m2Core r₁ d = some r' → ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Dead d = false →
      r₁.m2Ra d ∈ f₁.1 → ∃ A B, r.m2View d f₁ = A ++ B ∧ (readingLegs r₁.program nm A).length = r₁.m2Pos d ∧
        ∃ Ls : List (List (List ℕ)),
          Ls.flatten = A.map (RItem.legs r₁.program nm) ++
            (intervalItems (r₁.m2Fz d)).map (RItem.legs r'.program (r₁.m2Naming nm d R.yf R.ys)) ++
            (if intervalPieces (r₁.m2Fz d) = [] then [] else [R.ys.reverse]) ++ B.map (RItem.legs r₁.program nm) ∧
          List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
            (Record.faceReading (r₁.m2Face d f₁)) Ls)
    (FC : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Ra d ∈ f₁.1 →
      ∃ Pi Si, r.m2View d f₁ = Pi ++ Si ∧ itemLetters r₁.program Pi = r₁.m2Pos d)
    (FD : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ r' : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      m2Core r₁ d = some r' → ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Dead d = true →
      r₁.m2Ra d ∈ f₁.1 → ∃ A M B₁, r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters r₁.program A = r₁.m2Pos d ∧
        M.flatMap r₁.itemWord = piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) ∧
        ∃ Ls : List (List (List ℕ)),
          Ls.flatten = A.map (RItem.legs r₁.program nm) ++
            (intervalItems (r₁.m2Fz d)).map (RItem.legs r'.program (r₁.m2Naming nm d R.yf R.ys)) ++
            B₁.map (RItem.legs r₁.program nm) ∧
          List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
            (Record.faceReading (r₁.m2Face d f₁)) Ls) :
    ∀ {r r' : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes Kt K r nm st → UInv Kt letters decs PM st → st.Clean → RunInv K r → r.FormsSound K Kt →
      (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) →
      M2Run Kt K letters decs PM r nm d st → m2Op ops r d = some r' → RunInv K r' ∧ r'.FormsSound K Kt := by
  intro r r' nm Dt _ _ st d hD hu hc hI hFS hon R h
  have hA := m2RotStage_agree ops r d
  have hI₁ := (m2RotStage_runInvCore ops hrot hI hFS hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hI hon)).1
  exact R.m2Op_runInv_forms_of_items ops hrot laws hK hdim PL MC hbank hD hu hc hI hFS hon
    (fun r₂ h₂ f₁ hf₁ hra => FA hu hD hI hK R hA hI₁ h₂ hf₁ hra)
    (fun r₂ h₂ hnd f₁ hf₁ hra => FB hu hD hI hK R hA hI₁ h₂ hf₁ hnd hra)
    (fun f₁ hf₁ hra => FC hu hD hI hK R hA hI₁ hf₁ hra)
    (fun r₂ h₂ hdd f₁ hf₁ hra => FD hu hD hI hK R hA hI₁ h₂ hf₁ hdd hra)
    (fun r₂ h₂ => R.moved_legs hu hI hA hI₁ h₂)
    (fun hps => (R.no_pieces hA hu hI.toCore hps).1) h

/-- **The record after the contraction with its cups and after the closing**, from the faces after the move: the
invariants of the run but the contents and the sound forms after the cups, the cut of the closing, and the invariants
of the run and the sound forms after the closing. -/
theorem m2_stage_facts_of_faces
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (FA : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ r' : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      m2Core r₁ d = some r' → ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Ra d ∉ f₁.1 →
      ∃ Ls : List (List (List ℕ)), Ls.flatten = (r.m2View d f₁).map (RItem.legs r₁.program nm) ∧
        List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading (r₁.m2Face d f₁)) Ls)
    (FB : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ r' : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      m2Core r₁ d = some r' → ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Dead d = false →
      r₁.m2Ra d ∈ f₁.1 → ∃ A B, r.m2View d f₁ = A ++ B ∧ (readingLegs r₁.program nm A).length = r₁.m2Pos d ∧
        ∃ Ls : List (List (List ℕ)),
          Ls.flatten = A.map (RItem.legs r₁.program nm) ++
            (intervalItems (r₁.m2Fz d)).map (RItem.legs r'.program (r₁.m2Naming nm d R.yf R.ys)) ++
            (if intervalPieces (r₁.m2Fz d) = [] then [] else [R.ys.reverse]) ++ B.map (RItem.legs r₁.program nm) ∧
          List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
            (Record.faceReading (r₁.m2Face d f₁)) Ls)
    (FC : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Ra d ∈ f₁.1 →
      ∃ Pi Si, r.m2View d f₁ = Pi ++ Si ∧ itemLetters r₁.program Pi = r₁.m2Pos d)
    (FD : ∀ {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      UInv Kt letters decs PM st → Denotes Kt K r nm st → RunInv K r → K.DetachedLocal →
      (R : M2Run Kt K letters decs PM r nm d st) → ∀ {r₁ r' : Record}, M2RotAgree r r₁ → RunInvCore K r₁ →
      m2Core r₁ d = some r' → ∀ {f₁ : List ℕ × List (List RItem) × ℕ}, f₁ ∈ r₁.faces → r₁.m2Dead d = true →
      r₁.m2Ra d ∈ f₁.1 → ∃ A M B₁, r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters r₁.program A = r₁.m2Pos d ∧
        M.flatMap r₁.itemWord = piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) ∧
        ∃ Ls : List (List (List ℕ)),
          Ls.flatten = A.map (RItem.legs r₁.program nm) ++
            (intervalItems (r₁.m2Fz d)).map (RItem.legs r'.program (r₁.m2Naming nm d R.yf R.ys)) ++
            B₁.map (RItem.legs r₁.program nm) ∧
          List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
            (Record.faceReading (r₁.m2Face d f₁)) Ls)
    {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ}
    (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean) (hI : RunInv K r)
    (hFS : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (R : M2Run Kt K letters decs PM r nm d st) {r₂ : Record} (h₂ : m2Core (m2RotStage ops r d) d = some r₂) :
    RunInvCore K r₂ ∧ r₂.FormsSound K Kt ∧ ((m2RotStage ops r d).m2Dead d = true →
      ∀ T, r₂.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) → ∃ c e,
        splitItems r₂.program ((m2RotStage ops r d).m2CloseAt d) T = some c ∧
        splitItems r₂.program (2 * (r₂.program.word ((m2RotStage ops r d).m2Wy d).2).length) c.2 = some e ∧
        itemsWord r₂.program e.1 = WordNode.dualWord (r₂.program.word ((m2RotStage ops r d).m2Wy d).2) ++
          r₂.program.word ((m2RotStage ops r d).m2Wy d).2) ∧
      RunInv K (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
        ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂) ∧
      (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
        ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂).FormsSound K Kt := by
  have hA := m2RotStage_agree ops r d
  have hI₁ := (m2RotStage_runInvCore ops hrot hI hFS hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hI hon)).1
  have h : m2Op ops r d = some (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂) := by
    unfold m2Op; simp only [h₂, Option.map_some]
  obtain ⟨a₁, a₂, a₃⟩ := R.m2Core_stage_facts ops hrot hK hdim PL MC hbank hD hu hI hFS hon
    (fun f₁ hf₁ hra => FC hu hD hI hK R hA hI₁ hf₁ hra)
    (fun r₂ h₂ hdd f₁ hf₁ hra => FD hu hD hI hK R hA hI₁ h₂ hf₁ hdd hra) h₂
  exact ⟨a₁, a₂, a₃, m2_runInv_forms_of_faces ops hrot laws hK hdim PL MC hbank FA FB FC FD hD hu hc hI hFS hon R h⟩

end SymPlGH.Paper.Section14Record
