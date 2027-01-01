module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCompose

/-!
# The runs of the merged content

The merged content is `closeO o₆ (rotO o₅ (closeO o₃ (rotO o₁ xB ⊗ rotO o₂ xD)))` over the contents `xB` and `xD` of
the faces `fB` and `fD` (`Record.nodeTagged_mergeCloseRoot`), the steps fitting the ports of the items of their
targets (`RotItems`, `CloseItems`). `mergeBack` sends each of its letters to a letter of `xB` or `xD`, at its face.
Two letters lie on one run exactly when their images lie on one run of `xB` or `xD` joined at the closed pairs of
the two closings (`mergeCut`), and the letters go to letters of the two contents (`merge_runs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (fB fD : ℕ) (xB xD : CExpr P.R.signature)
  (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
  (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))

/-- The juxtaposition of the two rotated contents. -/
def mgT : CExpr P.R.signature := .tensor (Cat.rotO ws o₁ xB) (Cat.rotO ws o₂ xD)

/-- After the closing of `S` against `c`. -/
def mgZ3 : CExpr P.R.signature := Cat.closeO ws o₃ (mgT Cat ws xB xD o₁ o₂)

/-- After the last rotation. -/
def mgZ5 : CExpr P.R.signature := Cat.rotO ws o₅ (mgZ3 Cat ws xB xD o₁ o₂ o₃)

/-- The merged content. -/
def mgZ6 : CExpr P.R.signature := Cat.closeO ws o₆ (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃)

/-- The letters of the juxtaposition, at the two faces. -/
def mgBackT (u : ℕ × ℕ) : WPos :=
  if u.1 < leafCount (Cat.rotO ws o₁ xB) then .content fB (Cat.rotOBack ws o₁ xB u)
  else .content fD (Cat.rotOBack ws o₂ xD (unshiftL (leafCount (Cat.rotO ws o₁ xB)) u))

/-- After the closing. -/
def mgBack3 : ℕ × ℕ → WPos :=
  mgBackT Cat ws fB fD xB xD o₁ o₂ ∘ Cat.closeOBack ws o₃ (mgT Cat ws xB xD o₁ o₂)

/-- After the last rotation. -/
def mgBack5 : ℕ × ℕ → WPos :=
  mgBack3 Cat ws fB fD xB xD o₁ o₂ o₃ ∘ Cat.rotOBack ws o₅ (mgZ3 Cat ws xB xD o₁ o₂ o₃)

/-- **The letters of the merged content at the two faces.** -/
def mergeBack : ℕ × ℕ → WPos :=
  mgBack5 Cat ws fB fD xB xD o₁ o₂ o₅ o₃ ∘ Cat.closeOBack ws o₆ (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃)

/-- **The closed pairs of the two closings.** -/
def mergeCut : List (WPos × WPos) :=
  closeOCut Cat ws o₃ (mgT Cat ws xB xD o₁ o₂) (mgBackT Cat ws fB fD xB xD o₁ o₂) ++
    closeOCut Cat ws o₆ (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃) (mgBack5 Cat ws fB fD xB xD o₁ o₂ o₅ o₃)

/-- The joins of a content, at its face. -/
def contentJoins (f : ℕ) (x : CExpr P.R.signature) (a b : WPos) : Prop :=
  ∃ s t φ, a = .content f s ∧ b = .content f t ∧ RunJoins (Cat.plusProgram ws) x 0 s t φ

/-- The letters of a content, at its face. -/
def contentLetter (f : ℕ) (x : CExpr P.R.signature) (p : WPos) : Prop :=
  ∃ z, p = .content f z ∧ LetterAt (Cat.plusProgram ws) x 0 z

/-- The ports of the target after the four steps. -/
def mgPorts (WB WD : List (ℕ × Bool)) : List (ℕ × Bool) :=
  closeOPorts o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))

/-- The inherited occurrences of the juxtaposition: those of `xB` and of `xD` at their places. -/
def MgInhT (Q : ℕ) (B : OccBlock) : Prop :=
  (∃ B₀, OccAtO Cat ws xB 0 Q B₀ ∧ B = shiftB (Cat.rotOShift ws o₁) B₀) ∨
  ∃ B₀, (∃ B₁, OccAtO Cat ws xD 0 Q B₁ ∧ B₀ = shiftB (Cat.rotOShift ws o₂) B₁) ∧
    B = shiftB (leafCount (Cat.rotO ws o₁ xB)) B₀

/-- The inherited occurrences after the last rotation: those of the juxtaposition and the bend of the first closing,
at their places. -/
def MgInh5 (Q : ℕ) (B : OccBlock) : Prop :=
  ∃ B₀, (MgInhT Cat ws xB xD o₁ o₂ Q B₀ ∨ ∃ t, o₃ = some t ∧ ∃ kd', kd' ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
    B₀ = capBlock (Cat := Cat) (ws := ws) (mgT Cat ws xB xD o₁ o₂) t.1 kd') ∧ B = shiftB (Cat.rotOShift ws o₅) B₀

variable {Cat ws fB fD xB xD o₁ o₂ o₅ o₃ o₆}

/-- **The runs of the merged content** (see the head of the file). -/
theorem merge_runs (hne : fB ≠ fD) {WB WD : List (ℕ × Bool)}
    (hB : StepState (Cat := Cat) (ws := ws) xB WB) (hD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := ws) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    (h₆ : CloseFits (Cat := Cat) (ws := ws) o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))) :
    RunRep Cat ws (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆)
      (fun a b => (contentJoins Cat ws fB xB a b ∨ contentJoins Cat ws fD xD a b) ∨
        (a, b) ∈ mergeCut Cat ws fB fD xB xD o₁ o₂ o₅ o₃ o₆)
      (fun p => (∃ z, p = .content fB z) ∨ ∃ z, p = .content fD z)
      (fun p => contentLetter Cat ws fB xB p ∨ contentLetter Cat ws fD xD p)
      (mergeBack Cat ws fB fD xB xD o₁ o₂ o₅ o₃ o₆) ∧
    StepState (Cat := Cat) (ws := ws) (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) (mgPorts o₁ o₂ o₅ o₃ o₆ WB WD) := by
  have sB := hB.rotO h₁
  have sD := hD.rotO h₂
  have sT := sB.tensor sD
  have s3 := sT.closeO h₃
  have s5 := s3.rotO h₅
  refine ⟨?_, s5.closeO h₆⟩
  have rB := (RunRep.base (Cat := Cat) (ws := ws) xB fB).rotO' hB h₁
  have rD := (RunRep.base (Cat := Cat) (ws := ws) xD fD).rotO' hD h₂
  have rT := rB.tensor rD (face_support_disjoint hne)
  have r3 := rT.closeO' sT h₃
  have r5 := r3.rotO' s3 h₅
  have r6 := r5.closeO' s5 h₆
  refine r6.congrRel fun a b => ?_
  simp only [mergeCut, List.mem_append, contentJoins]
  constructor
  · rintro ((h | h) | h | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h
  · rintro (((h | h) | h) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)


/-- **The target of the merged content**, carried back: the two targets rotated, juxtaposed, cut, rotated and cut. -/
theorem merge_tgt {WB WD : List (ℕ × Bool)}
    (hB : StepState (Cat := Cat) (ws := ws) xB WB) (hD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := ws) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    (h₆ : CloseFits (Cat := Cat) (ws := ws) o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))) :
    (tgtL (Cat.plusProgram ws) (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) 0).map (mergeBack Cat ws fB fD xB xD o₁ o₂ o₅ o₃ o₆) =
      closeOTgt Cat ws o₆ ((closeOTgt Cat ws o₃
        (((tgtL (Cat.plusProgram ws) xB 0).map (WPos.content fB)).rotate (Cat.rotOLen ws o₁) ++
          ((tgtL (Cat.plusProgram ws) xD 0).map (WPos.content fD)).rotate (Cat.rotOLen ws o₂))).rotate
        (Cat.rotOLen ws o₅)) := by
  have sB := hB.rotO h₁
  have sD := hD.rotO h₂
  have sT := sB.tensor sD
  have s3 := sT.closeO h₃
  have s5 := s3.rotO h₅
  simp only [mergeBack, mgZ6, mgBack5, mgZ5, mgBack3, mgZ3, mgT]
  rw [tgtL_closeO_back' s5 h₆, tgtL_rotO_back' s3 h₅, tgtL_closeO_back' sT h₃]
  have e : mgBackT Cat ws fB fD xB xD o₁ o₂ = fun u => if u.1 < leafCount (Cat.rotO ws o₁ xB) then
      (WPos.content fB ∘ Cat.rotOBack ws o₁ xB) u
      else (WPos.content fD ∘ Cat.rotOBack ws o₂ xD) (unshiftL (leafCount (Cat.rotO ws o₁ xB)) u) := rfl
  rw [e, tgtL_tensor_back, tgtL_rotO_back' hB h₁, tgtL_rotO_back' hD h₂]

/-- **The markers of the merged content.** -/
theorem merge_markers :
    MarkRep (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) (mergeBack Cat ws fB fD xB xD o₁ o₂ o₅ o₃ o₆)
      (fun p l => (∃ e ∈ markers xB, p = .content fB (e.1, 0) ∧ l = e.2.1) ∨
        ∃ e ∈ markers xD, p = .content fD (e.1, 0) ∧ l = e.2.1) := by
  have mB := (MarkRep.base xB fB).rotO (Cat := Cat) (ws := ws) o₁
  have mD := (MarkRep.base xD fD).rotO (Cat := Cat) (ws := ws) o₂
  exact ((((mB.tensor mD).closeO (Cat := Cat) (ws := ws) o₃).rotO (Cat := Cat) (ws := ws) o₅).closeO
    (Cat := Cat) (ws := ws) o₆)


/-- A closing meets its bend at the closed ports of the target before it, or the occurrence there is chained to an
inherited one (`Inh`) (the hypothesis of `FreshRep.close`). -/
def CapMeets (x : CExpr P.R.signature) (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))
    (W : List (ℕ × Bool)) (Q : ℕ) (Inh : OccBlock → Prop) : Prop :=
  ∀ t M, o = some t → W = t.1 ++ M ++ t.2.2 → ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) x W Q TB L w R kd →
    (∃ L' R', L = t.1 ++ L' ∧ M = L' ++ w :: R') → (∃ kd', kd' ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
      StepO Cat ws (.comp x (Cat.capStepM ws t.1 t.2.1 t.2.2)) 0 Q TB (capBlock (Cat := Cat) (ws := ws) x t.1 kd')) ∨
    ∃ B', Inh B' ∧ ChainO Cat ws x 0 Q TB B'

/-- **The occurrences of the merged content that are not at the target**: those of `xB` and of `xD` at their places,
and those at the bends of the two closings. -/
def MgInh (Q : ℕ) (B : OccBlock) : Prop :=
  (∃ B₀, OccAtO Cat ws xB 0 Q B₀ ∧ B = shiftB (Cat.rotOShift ws o₅) (shiftB (Cat.rotOShift ws o₁) B₀)) ∨
  (∃ B₀, OccAtO Cat ws xD 0 Q B₀ ∧ B = shiftB (Cat.rotOShift ws o₅)
    (shiftB (leafCount (Cat.rotO ws o₁ xB)) (shiftB (Cat.rotOShift ws o₂) B₀))) ∨
  (∃ t, o₃ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
    B = shiftB (Cat.rotOShift ws o₅) (capBlock (Cat := Cat) (ws := ws) (mgT Cat ws xB xD o₁ o₂) t.1 kd)) ∨
  (∃ t, o₆ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
    B = capBlock (Cat := Cat) (ws := ws) (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃) t.1 kd)

/-- **Every occurrence of the merged content** of a node of nonempty string is chained to an inherited one or to one
at the target. -/
theorem merge_fresh {WB WD : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (hB : StepState (Cat := Cat) (ws := ws) xB WB) (hD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := ws) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    (h₆ : CloseFits (Cat := Cat) (ws := ws) o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))))
    (c₃ : CapMeets (Cat := Cat) (ws := ws) (mgT Cat ws xB xD o₁ o₂) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD) Q
      (MgInhT Cat ws xB xD o₁ o₂ Q))
    (c₆ : CapMeets (Cat := Cat) (ws := ws) (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃) o₆
      (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))) Q
      (MgInh5 Cat ws xB xD o₁ o₂ o₅ o₃ Q)) :
    FreshRep (Cat := Cat) (ws := ws) (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆)
      (MgInh (Cat := Cat) (ws := ws) (xB := xB) (xD := xD) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) (o₆ := o₆) Q)
      (mgPorts o₁ o₂ o₅ o₃ o₆ WB WD) Q := by
  have sB := hB.rotO h₁
  have sD := hD.rotO h₂
  have sT := sB.tensor sD
  have s3 := sT.closeO h₃
  have fB' := (FreshRep.base (Cat := Cat) (ws := ws) xB WB Q).rotO' hQ hB h₁
  have fD' := (FreshRep.base (Cat := Cat) (ws := ws) xD WD Q).rotO' hQ hD h₂
  have fT := FreshRep.tensor sB.2 fB' fD'
  have f3 := FreshRep.closeO hQ o₃ (fun t ht => by
    obtain ⟨M, hW, hM⟩ := h₃ t ht
    exact ⟨M, hW, hM, c₃ t M ht hW⟩) fT
  have f5 := f3.rotO' hQ s3 h₅
  have f6 := FreshRep.closeO hQ o₆ (fun t ht => by
    obtain ⟨M, hW, hM⟩ := h₆ t ht
    exact ⟨M, hW, hM, c₆ t M ht hW⟩) f5
  refine f6.mono fun B hB' => ?_
  rcases hB' with ⟨B₅, hB₅, rfl⟩ | ⟨t, ht, kd, hk, rfl⟩
  · rcases hB₅ with (⟨B₀, h₀, rfl⟩ | ⟨B₁, ⟨B₀, h₀, rfl⟩, rfl⟩) | ⟨t, ht, kd, hk, rfl⟩
    · exact .inl ⟨B₀, h₀, rfl⟩
    · exact .inr (.inl ⟨B₀, h₀, rfl⟩)
    · exact .inr (.inr (.inl ⟨t, ht, kd, hk, rfl⟩))
  · exact .inr (.inr (.inr ⟨t, ht, kd, hk, rfl⟩))

end SymPlGH.Paper.Section14Record
