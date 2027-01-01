module

public import SymPlGH.Paper.Section14RecordMoveM2RunAssembly

/-!
# The invariants of the run after the contraction, from the items of the readings (Lemma 14.8, Lemma 14.23)

The legs of a reading read in runs of blocks are the blocks flattened (`readingLegs_of_blocks`), so the legs of the
readings after the move follow from their runs of blocks, the moved interval having the legs `yf` and no strip leg
being written without a piece (`M2Run.m2Op_runInv_forms_of_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The invariants of the run and the sound forms after the contraction**, from the readings of the faces after
the move in runs of blocks of legs, the cuts of the face of `ra`, the legs `yf` of the moved interval and no strip
leg without a piece. -/
theorem M2Run.m2Op_runInv_forms_of_items
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean) (hI : RunInv K r)
    (hFS : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (R : M2Run Kt K letters decs PM r nm d st)
    (hFA' : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → ∀ f₁ ∈ (m2RotStage ops r d).faces,
      (m2RotStage ops r d).m2Ra d ∉ f₁.1 → ∃ Ls : List (List (List ℕ)),
      Ls.flatten = (r.m2View d f₁).map (RItem.legs (m2RotStage ops r d).program nm) ∧
      List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
        (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) Ls)
    (hFB' : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = false →
      ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ A B, r.m2View d f₁ = A ++ B ∧
      (readingLegs (m2RotStage ops r d).program nm A).length = (m2RotStage ops r d).m2Pos d ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs (m2RotStage ops r d).program nm) ++
          (intervalItems ((m2RotStage ops r d).m2Fz d)).map
            (RItem.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)) ++
          (if intervalPieces ((m2RotStage ops r d).m2Fz d) = [] then [] else [R.ys.reverse]) ++
          B.map (RItem.legs (m2RotStage ops r d).program nm) ∧
        List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) Ls)
    (hFC : ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ Pi Si,
      r.m2View d f₁ = Pi ++ Si ∧ itemLetters (m2RotStage ops r d).program Pi = (m2RotStage ops r d).m2Pos d)
    (hFD : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = true →
      ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ A M B₁,
      r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters (m2RotStage ops r d).program A = (m2RotStage ops r d).m2Pos d ∧
      M.flatMap (m2RotStage ops r d).itemWord =
        piecesWord (m2RotStage ops r d).program (intervalPieces ((m2RotStage ops r d).m2Fz d)) ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs (m2RotStage ops r d).program nm) ++
          (intervalItems ((m2RotStage ops r d).m2Fz d)).map
            (RItem.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)) ++
          B₁.map (RItem.legs (m2RotStage ops r d).program nm) ∧
        List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) Ls)
    (hmov : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ →
      readingLegs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)
        (intervalItems ((m2RotStage ops r d).m2Fz d)) = R.yf)
    (hnp : intervalPieces ((m2RotStage ops r d).m2Fz d) = [] → R.ys = [])
    {r'' : Record} (h : m2Op ops r d = some r'') : RunInv K r'' ∧ r''.FormsSound K Kt := by
  refine R.m2Op_runInv_forms ops hrot laws hK hdim PL MC hbank hD hu hc hI hFS hon ?_ hFA' ?_ hFB' hFC hFD
    (fun r₂ h₂ _ => hmov r₂ h₂) h
  · intro r₂ h₂ f₁ hf₁ hra
    obtain ⟨Ls, hLs, hR⟩ := hFA' r₂ h₂ f₁ hf₁ hra
    rw [readingLegs_of_blocks _ _ hR, hLs, flatten_map_eq]
    rfl
  · intro r₂ h₂ hnd f₁ hf₁ hra
    obtain ⟨A, B, hv, hlen, Ls, hLs, hR⟩ := hFB' r₂ h₂ hnd f₁ hf₁ hra
    refine ⟨readingLegs (m2RotStage ops r d).program nm A, readingLegs (m2RotStage ops r d).program nm B,
      by rw [hv]; simp [readingLegs], ?_, hlen⟩
    rw [readingLegs_of_blocks _ _ hR, hLs]
    have hm := hmov r₂ h₂
    by_cases hps : intervalPieces ((m2RotStage ops r d).m2Fz d) = []
    · have hni : intervalItems ((m2RotStage ops r d).m2Fz d) = [] := by
        have := congrArg List.length (intervalItems_node ((m2RotStage ops r d).m2Fz d))
        rw [hps] at this
        simpa using this
      rw [hni] at hm
      rw [if_pos hps, hni, ← hm, hnp hps]
      simp [readingLegs, flatten_map_eq]
    · rw [if_neg hps]
      simp only [List.flatten_append, flatten_map_eq, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [show (intervalItems ((m2RotStage ops r d).m2Fz d)).flatMap
          (RItem.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)) = R.yf from hm]
      simp only [readingLegs, List.append_assoc]

end SymPlGH.Paper.Section14Record
