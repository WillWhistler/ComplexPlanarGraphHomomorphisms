module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTgtOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeEmbed

/-!
# An occurrence at the target of an old content, carried to the target of the merged content

`merge_back6`: occurrences at the targets of the two contents at the letters of old occurrences (`BackRep`, with any
inherited occurrences) give occurrences at the target of the merged content at the same old letters, chained to the
inherited ones moved through the steps. With a single inherited occurrence `B` at the target of one content
(`backRep_single`) and none at the other (`backRep_none`), an occurrence at the target of the content of a face is
carried, with its chain, to an occurrence at the target of the merged content wherever its letters stand there
(`Embeds.chainLinked`, a chain of a content inside the merged one).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **One occurrence at the target of a content**, at the letters `g`. -/
theorem backRep_single {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {T : List WPos} {B : OccBlock}
    {g : ℕ → WPos} (hB : OccAtO Cat ws x 0 Q B)
    (hT : ∀ L w R kd, W = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
      (∀ p < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (g p)) →
      ∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) x 0)[Cat.pLen ws L + Cat.occPos ws Q kd p]? =
        some (blockLetter (Cat.plusProgram ws) Q B p)) :
    BackRep (Cat := Cat) (ws := ws) x W Q (· = B) T (· = g) :=
  BackRep.base fun L w R kd g' hW hk hg hTg => by
    subst hg
    exact ⟨B, rfl, hB, hT L w R kd hW hk hTg⟩

/-- **No occurrence at a target that never reads the letters `g`.** -/
theorem backRep_none {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {T : List WPos} {g : ℕ → WPos}
    (hQ : 0 < Cat.qLen ws Q) (hT : ∀ j : ℕ, T[j]? ≠ some (g 0)) :
    BackRep (Cat := Cat) (ws := ws) x W Q (fun _ => False) T (· = g) := by
  intro L w R kd g' _ _ hg hTg
  subst hg
  exact absurd (hTg 0 hQ) (hT _)

variable {xB xD : CExpr P.R.signature} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}

/-- **Through the rotations and the juxtaposition.** -/
theorem merge_backT' {WB WD : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {TB TD : List WPos}
    {InhB InhD : OccBlock → Prop} {Old : (ℕ → WPos) → Prop}
    (sB : StepState (Cat := Cat) (ws := ws) xB WB) (sD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (lB : TB.length = Cat.pLen ws WB) (lD : TD.length = Cat.pLen ws WD)
    (bB : BackRep (Cat := Cat) (ws := ws) xB WB Q InhB TB Old)
    (bD : BackRep (Cat := Cat) (ws := ws) xD WD Q InhD TD Old) :
    BackRep (Cat := Cat) (ws := ws) (mgT Cat ws xB xD o₁ o₂) (rotOPorts o₁ WB ++ rotOPorts o₂ WD) Q
      (fun X => (∃ B₀, InhB B₀ ∧ X = shiftB (Cat.rotOShift ws o₁) B₀) ∨
        ∃ B₀, (∃ B₁, InhD B₁ ∧ B₀ = shiftB (Cat.rotOShift ws o₂) B₁) ∧ X = shiftB (leafCount (Cat.rotO ws o₁ xB)) B₀)
      (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂)) Old :=
  BackRep.tensor (sB.rotO h₁).2 (by rw [List.length_rotate, lB, pLen_rotOPorts h₁])
    (bB.rotO' hQ sB h₁ lB) (bD.rotO' hQ sD h₂ lD)

/-- **Through the first closing and the last rotation.** -/
theorem merge_back5' {WB WD : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {TB TD : List WPos}
    {InhB InhD : OccBlock → Prop} {Old : (ℕ → WPos) → Prop}
    (sB : StepState (Cat := Cat) (ws := ws) xB WB) (sD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := ws) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    (lB : TB.length = Cat.pLen ws WB) (lD : TD.length = Cat.pLen ws WD)
    (bB : BackRep (Cat := Cat) (ws := ws) xB WB Q InhB TB Old)
    (bD : BackRep (Cat := Cat) (ws := ws) xD WD Q InhD TD Old) :
    BackRep (Cat := Cat) (ws := ws) (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃)
      (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))) Q
      (fun X => (∃ B₀, InhB B₀ ∧ X = shiftB (Cat.rotOShift ws o₅) (shiftB (Cat.rotOShift ws o₁) B₀)) ∨
        ∃ B₀, InhD B₀ ∧ X = shiftB (Cat.rotOShift ws o₅)
          (shiftB (leafCount (Cat.rotO ws o₁ xB)) (shiftB (Cat.rotOShift ws o₂) B₀)))
      ((closeOTgt Cat ws o₃ (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂))).rotate
        (Cat.rotOLen ws o₅)) Old := by
  have sT := (sB.rotO h₁).tensor (sD.rotO h₂)
  have lT : (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂)).length =
      Cat.pLen ws (rotOPorts o₁ WB ++ rotOPorts o₂ WD) := by
    rw [List.length_append, List.length_rotate, List.length_rotate, lB, lD, pLen_append, pLen_rotOPorts h₁,
      pLen_rotOPorts h₂]
  have b3 := (merge_backT' (o₁ := o₁) (o₂ := o₂) hQ sB sD h₁ h₂ lB lD bB bD).closeO' h₃ lT
  refine (b3.rotO' hQ (sT.closeO h₃) h₅ (length_closeOTgt h₃ lT)).mono fun X hX => ?_
  obtain ⟨B₀, hB₀, rfl⟩ := hX
  rcases hB₀ with ⟨B₂, h2, rfl⟩ | ⟨B₁, ⟨B₃, h3, rfl⟩, rfl⟩
  · exact .inl ⟨B₂, h2, rfl⟩
  · exact .inr ⟨B₃, h3, rfl⟩

/-- **Through the five steps of the merged content.** -/
theorem merge_back6 {WB WD : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {TB TD : List WPos}
    {InhB InhD : OccBlock → Prop} {Old : (ℕ → WPos) → Prop}
    (sB : StepState (Cat := Cat) (ws := ws) xB WB) (sD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := ws) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    (h₆ : CloseFits (Cat := Cat) (ws := ws) o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))))
    (lB : TB.length = Cat.pLen ws WB) (lD : TD.length = Cat.pLen ws WD)
    (bB : BackRep (Cat := Cat) (ws := ws) xB WB Q InhB TB Old)
    (bD : BackRep (Cat := Cat) (ws := ws) xD WD Q InhD TD Old) :
    BackRep (Cat := Cat) (ws := ws) (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) (mgPorts o₁ o₂ o₅ o₃ o₆ WB WD) Q
      (fun X => (∃ B₀, InhB B₀ ∧ X = shiftB (Cat.rotOShift ws o₅) (shiftB (Cat.rotOShift ws o₁) B₀)) ∨
        ∃ B₀, InhD B₀ ∧ X = shiftB (Cat.rotOShift ws o₅)
          (shiftB (leafCount (Cat.rotO ws o₁ xB)) (shiftB (Cat.rotOShift ws o₂) B₀)))
      (closeOTgt Cat ws o₆ ((closeOTgt Cat ws o₃ (TB.rotate (Cat.rotOLen ws o₁) ++
        TD.rotate (Cat.rotOLen ws o₂))).rotate (Cat.rotOLen ws o₅))) Old := by
  have b5 := merge_back5' (o₃ := o₃) (o₅ := o₅) hQ sB sD h₁ h₂ h₃ h₅ lB lD bB bD
  have lT : (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂)).length =
      Cat.pLen ws (rotOPorts o₁ WB ++ rotOPorts o₂ WD) := by
    rw [List.length_append, List.length_rotate, List.length_rotate, lB, lD, pLen_append, pLen_rotOPorts h₁,
      pLen_rotOPorts h₂]
  have l5 : ((closeOTgt Cat ws o₃ (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂))).rotate
      (Cat.rotOLen ws o₅)).length = Cat.pLen ws (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))) := by
    rw [List.length_rotate, length_closeOTgt h₃ lT, pLen_rotOPorts h₅]
  exact b5.closeO' h₆ l5

/-- **A chain of a content inside another is a chain of the other, moved.** -/
theorem Embeds.chainLinked {X c : CExpr P.R.signature} {o Q : ℕ} (h : Embeds (Cat.plusProgram ws) X o c)
    {B B' : OccBlock} (hch : ChainLinked (Cat.plusProgram ws) X Q B B') :
    ChainLinked (Cat.plusProgram ws) c Q (shiftB o B) (shiftB o B') := by
  induction hch with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨h.occAt hab.1, h.occAt hab.2.1, h.chainStep hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem occAtO_zero_iff {c : CExpr P.R.signature} {Q : ℕ} {B : OccBlock} :
    OccAtO Cat ws c 0 Q B ↔ OccAt (Cat.plusProgram ws) c Q B := Iff.rfl

end SymPlGH.Paper.Section14Record
