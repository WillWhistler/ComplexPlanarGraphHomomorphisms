module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePorts

/-!
# The steps of the merged content, in terms of the ports of their targets

`StepState x W`: the expression `x` reads no source and its target has the letters of the ports `W`. It passes
through an optional rotation (to `rotOPorts`), an optional closing (to `closeOPorts`) and a juxtaposition
(`StepState.rotO`, `StepState.closeO`, `StepState.tensor`); with it the runs, the targets and the occurrences pass
through the steps without further length conditions (`RunRep.rotO'`, `RunRep.closeO'`, `tgtL_rotO_back'`,
`tgtL_closeO_back'`, `FreshRep.rotO'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **An expression reading no source, with the letters of the ports `W` at its target.** -/
def StepState (x : CExpr P.R.signature) (W : List (ℕ × Bool)) : Prop :=
  runSrc (Cat.plusProgram ws) x 0 = [] ∧ (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws W

/-- The decomposition of the ports that an optional rotation reads. -/
def RotFits (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) (W : List (ℕ × Bool)) : Prop :=
  ∀ YC, o = some YC → W = YC.1 ++ YC.2

/-- The decomposition of the ports that an optional closing reads. -/
def CloseFits (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (W : List (ℕ × Bool)) : Prop :=
  ∀ t, o = some t → ∃ M, W = t.1 ++ M ++ t.2.2 ∧ Cat.pLen ws M = 2 * Cat.plen ws t.2.1

variable {x : CExpr P.R.signature} {W : List (ℕ × Bool)}

theorem StepState.rotO (h : StepState (Cat := Cat) (ws := ws) x W) {o : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    (hf : RotFits o W) : StepState (Cat := Cat) (ws := ws) (Cat.rotO ws o x) (rotOPorts o W) := by
  cases o with
  | none => exact h
  | some YC =>
    have hW := hf YC rfl
    refine ⟨runSrc_rotE Cat ws x YC.1 YC.2 0, ?_⟩
    simp only [PlusCatalogue.rotO, rotOPorts]
    rw [length_tgtL_rotE, pLen_append]

theorem StepState.closeO (h : StepState (Cat := Cat) (ws := ws) x W)
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (hf : CloseFits (Cat := Cat) (ws := ws) o W) :
    StepState (Cat := Cat) (ws := ws) (Cat.closeO ws o x) (closeOPorts o W) := by
  cases o with
  | none => exact h
  | some t =>
    refine ⟨h.1, ?_⟩
    simp only [PlusCatalogue.closeO, closeOPorts]
    rw [length_tgtL_close, pLen_append]

theorem StepState.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)}
    (h₁ : StepState (Cat := Cat) (ws := ws) f W₁) (h₂ : StepState (Cat := Cat) (ws := ws) g W₂) :
    StepState (Cat := Cat) (ws := ws) (.tensor f g) (W₁ ++ W₂) := by
  refine ⟨?_, ?_⟩
  · rw [runSrc_tensor, h₁.1, runSrc_offset, h₂.1]; rfl
  · rw [length_tgtL_tensor, h₁.2, h₂.2, pLen_append]

theorem StepState.rotLen (h : StepState (Cat := Cat) (ws := ws) x W) {o : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    (hf : RotFits o W) :
    ∀ YC, o = some YC → (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws YC.1 + Cat.pLen ws YC.2 :=
  fun YC h' => by rw [h.2, hf YC h', pLen_append]

theorem StepState.closeLen (h : StepState (Cat := Cat) (ws := ws) x W)
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (hf : CloseFits (Cat := Cat) (ws := ws) o W) :
    ∀ t, o = some t → (tgtL (Cat.plusProgram ws) x 0).length =
      Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1 + Cat.pLen ws t.2.2 := fun t h' => by
  obtain ⟨M, hW, hM⟩ := hf t h'
  rw [h.2, hW, pLen_append, pLen_append, hM]

variable {R : WPos → WPos → Prop} {Dom L : WPos → Prop} {β : ℕ × ℕ → WPos}

theorem RunRep.rotO' (h : RunRep Cat ws x R Dom L β) (hs : StepState (Cat := Cat) (ws := ws) x W)
    {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (hf : RotFits o W) :
    RunRep Cat ws (Cat.rotO ws o x) R Dom L (β ∘ Cat.rotOBack ws o x) :=
  h.rotO o fun YC h' => ⟨hs.1, hs.rotLen hf YC h'⟩

theorem RunRep.closeO' (h : RunRep Cat ws x R Dom L β) (hs : StepState (Cat := Cat) (ws := ws) x W)
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (hf : CloseFits (Cat := Cat) (ws := ws) o W) :
    RunRep Cat ws (Cat.closeO ws o x) (fun a b => R a b ∨ (a, b) ∈ closeOCut Cat ws o x β) Dom L
      (β ∘ Cat.closeOBack ws o x) :=
  h.closeO o (hs.closeLen hf)

theorem tgtL_rotO_back' (hs : StepState (Cat := Cat) (ws := ws) x W)
    {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (hf : RotFits o W) :
    (tgtL (Cat.plusProgram ws) (Cat.rotO ws o x) 0).map (β ∘ Cat.rotOBack ws o x) =
      ((tgtL (Cat.plusProgram ws) x 0).map β).rotate (Cat.rotOLen ws o) :=
  tgtL_rotO_back o (hs.rotLen hf)

theorem tgtL_closeO_back' (hs : StepState (Cat := Cat) (ws := ws) x W)
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (hf : CloseFits (Cat := Cat) (ws := ws) o W) :
    (tgtL (Cat.plusProgram ws) (Cat.closeO ws o x) 0).map (β ∘ Cat.closeOBack ws o x) =
      closeOTgt Cat ws o ((tgtL (Cat.plusProgram ws) x 0).map β) :=
  tgtL_closeO_back o (hs.closeLen hf)

theorem FreshRep.rotO' {Inh : OccBlock → Prop} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (hs : StepState (Cat := Cat) (ws := ws) x W) {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (hf : RotFits o W)
    (h : FreshRep (Cat := Cat) (ws := ws) x Inh W Q) :
    FreshRep (Cat := Cat) (ws := ws) (Cat.rotO ws o x)
      (fun B => ∃ B₀, Inh B₀ ∧ B = shiftB (Cat.rotOShift ws o) B₀) (rotOPorts o W) Q :=
  FreshRep.rotO hQ o (fun YC h' => ⟨hf YC h', hs.1, hs.rotLen hf YC h'⟩) h

end SymPlGH.Paper.Section14Record
