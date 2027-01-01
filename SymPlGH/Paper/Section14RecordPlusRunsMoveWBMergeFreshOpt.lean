module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshClose
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeOpt

/-!
# Occurrences through an optional rotation or closing

`FreshRep` passes through `PlusCatalogue.rotO` (`FreshRep.rotO`: the inherited occurrences moved by the first leaf
of the content in the rotation, `PlusCatalogue.rotOShift`, none without a rotation) and `PlusCatalogue.closeO`
(`FreshRep.closeO`, with the occurrence at the bend when there is a closing); a larger set of inherited
occurrences keeps it (`FreshRep.mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The first leaf of the content in an optional rotation. -/
def PlusCatalogue.rotOShift (Cat : PlusCatalogue P) (ws : WordProgram) :
    Option (List (ℕ × Bool) × List (ℕ × Bool)) → ℕ
  | none => 0
  | some YC => Cat.rotD ws YC.1

/-- The ports of the target after an optional rotation. -/
def rotOPorts : Option (List (ℕ × Bool) × List (ℕ × Bool)) → List (ℕ × Bool) → List (ℕ × Bool)
  | none, W => W
  | some YC, _ => YC.2 ++ YC.1

/-- The ports of the target after an optional closing. -/
def closeOPorts : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) → List (ℕ × Bool) → List (ℕ × Bool)
  | none, W => W
  | some t, _ => t.1 ++ t.2.2

theorem shiftB_zero (B : OccBlock) : shiftB 0 B = B := rfl

theorem FreshRep.mono {c : CExpr P.R.signature} {Inh Inh' : OccBlock → Prop} {W : List (ℕ × Bool)} {Q : ℕ}
    (h : FreshRep (Cat := Cat) (ws := ws) c Inh W Q) (hI : ∀ B, Inh B → Inh' B) :
    FreshRep (Cat := Cat) (ws := ws) c Inh' W Q := by
  intro B hB
  rcases h B hB with ⟨B', h1, h2⟩ | h'
  · exact .inl ⟨B', hI B' h1, h2⟩
  · exact .inr h'

theorem FreshRep.rotO {x : CExpr P.R.signature} {Inh : OccBlock → Prop} {W : List (ℕ × Bool)} {Q : ℕ}
    (hQ : 0 < Cat.qLen ws Q) (o : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (ho : ∀ YC, o = some YC → W = YC.1 ++ YC.2 ∧ runSrc (Cat.plusProgram ws) x 0 = [] ∧
      (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws YC.1 + Cat.pLen ws YC.2)
    (h : FreshRep (Cat := Cat) (ws := ws) x Inh W Q) :
    FreshRep (Cat := Cat) (ws := ws) (Cat.rotO ws o x)
      (fun B => ∃ B₀, Inh B₀ ∧ B = shiftB (Cat.rotOShift ws o) B₀) (rotOPorts o W) Q := by
  cases o with
  | none => exact h.mono fun B hB => ⟨B, hB, rfl⟩
  | some YC =>
    obtain ⟨hW, hs, hm⟩ := ho YC rfl
    subst hW
    exact FreshRep.rotE hQ hs hm h

theorem FreshRep.closeO {x : CExpr P.R.signature} {Inh : OccBlock → Prop} {W : List (ℕ × Bool)} {Q : ℕ}
    (hQ : 0 < Cat.qLen ws Q) (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))
    (ho : ∀ t, o = some t → ∃ M, W = t.1 ++ M ++ t.2.2 ∧ Cat.pLen ws M = 2 * Cat.plen ws t.2.1 ∧
      ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) x W Q TB L w R kd →
        (∃ L' R', L = t.1 ++ L' ∧ M = L' ++ w :: R') → (∃ kd', kd' ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
          StepO Cat ws (.comp x (Cat.capStepM ws t.1 t.2.1 t.2.2)) 0 Q TB (capBlock (Cat := Cat) (ws := ws) x t.1 kd')) ∨
          ∃ B', Inh B' ∧ ChainO Cat ws x 0 Q TB B')
    (h : FreshRep (Cat := Cat) (ws := ws) x Inh W Q) :
    FreshRep (Cat := Cat) (ws := ws) (Cat.closeO ws o x)
      (fun B => Inh B ∨ ∃ t, o = some t ∧ ∃ kd', kd' ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
        B = capBlock (Cat := Cat) (ws := ws) x t.1 kd') (closeOPorts o W) Q := by
  cases o with
  | none => exact h.mono fun B hB => .inl hB
  | some t =>
    obtain ⟨M, hW, hM, hcap⟩ := ho t rfl
    subst hW
    refine (FreshRep.close hQ h hcap hM).mono fun B hB => ?_
    rcases hB with hB | ⟨kd', hk, rfl⟩
    · exact .inl hB
    · exact .inr ⟨t, rfl, kd', hk, rfl⟩

end SymPlGH.Paper.Section14Record
