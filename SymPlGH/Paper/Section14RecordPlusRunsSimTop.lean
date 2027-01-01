module

public import SymPlGH.Paper.Section14RecordPlusRunsSimOcc

/-!
# The runs of a stored form from simulations

A simulation of the runs (`RunSim`) and of the occurrences (`OccSim`) of the expansion of the map of a stored form by
that of its node, with a map `fwd` back that lifts the joins of the node and returns the targets and the markers, give
the runs of the form against those of its node (`formRunsE_of_sim`); beyond the simulations it takes the source of the
map among the displacement letters, no displacement letter in the targets, the runs of the displacement letters with
their starts (`SrcStart`), markers of equal codes, and the codes and the shared leaves of the map. A simulation of the runs has such
a map `fwd` returning any set of its letters away from the new letters on which `back` is injective
(`RunSim.exists_fwd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Fwd

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ}
  {NA NB : ℕ × ℕ → Prop}

/-- **A lift of the joins returning chosen letters**: for a set `Pos` of letters of `A` away from the new letters on
which `back` is injective, a map `fwd` that lifts the joins of `B`, puts every letter of `A` on the run of the image
of its image, and returns the letters of `Pos`. -/
theorem RunSim.exists_fwd (h : RunSim W A B back NA NB) (Pos : ℕ × ℕ → Prop)
    (hPos : ∀ x, Pos x → LetterAt W A 0 x ∧ ¬ NA x)
    (hinj : ∀ x x', Pos x → Pos x' → back x = back x' → x = x') :
    ∃ fwd : ℕ × ℕ → ℕ × ℕ, (∀ c d, JoinsAt W B 0 c d → ¬ NB c → LinkedAt W A 0 (fwd c) (fwd d)) ∧
      (∀ x, LetterAt W A 0 x → ¬ NA x → LinkedAt W A 0 x (fwd (back x))) ∧ ∀ x, Pos x → fwd (back x) = x := by
  obtain ⟨ℓ, hj, hb⟩ := h.lift
  let fwd : ℕ × ℕ → ℕ × ℕ := fun y => if hy : ∃ x, Pos x ∧ back x = y then hy.choose else ℓ y
  have hf : ∀ y, LinkedAt W A 0 (fwd y) (ℓ y) := by
    intro y
    by_cases hy : ∃ x, Pos x ∧ back x = y
    · simp only [fwd, hy, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := hy.choose_spec
      obtain ⟨hl, hn⟩ := hPos _ h1
      have := hb _ hl hn
      rwa [h2] at this
    · simp only [fwd, hy, ↓reduceDIte]; exact Relation.EqvGen.refl _
  refine ⟨fwd, fun c d hcd hc => (hf c).trans _ _ _ ((hj c d hcd hc).trans _ _ _ (hf d).symm'), fun x hx hxn =>
    (hb x hx hxn).trans _ _ _ (hf _).symm', fun x hx => ?_⟩
  have hy : ∃ x', Pos x' ∧ back x' = back x := ⟨x, hx, rfl⟩
  simp only [fwd, hy, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := hy.choose_spec
  exact hinj _ _ h1 hx h2

end Fwd

section Top

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}


/-- **The runs of a stored form from simulations** of the runs and of the occurrences of the expansion of its map by
that of its node (see the head of the file). -/
theorem formRunsE_of_sim {r : Record} {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop} {GB : ℕ → Prop}
    (hR : RunSim (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node)
      back NewM NewC)
    (hO : OccSim (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node)
      back NewM NewC (Cat.flatAddr r.program) (fun q => IsProgLeaf r.program q ∧ ¬ Record.SharedLeaf K r q)
      GB bBack bFwd)
    (hGB : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → GB q)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hfj : ∀ c d, JoinsAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0 c d → ¬ NewC c →
      LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0 (fwd c) (fwd d))
    (hfb : ∀ x, LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0 x → ¬ NewM x →
      LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0 x (fwd (back x)))
    (hSrc : ∀ x, ExprSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → NewM x)
    (hTgtM : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0, ¬ NewM vb.1)
    (hTgtC : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0, ¬ NewC vb.1)
    (hTgtFwd : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0, fwd (back vb.1) = vb.1)
    (newRuns : ∀ x, RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → NewM x →
      ∃ a b : RunEndPt, a ≠ b ∧
        a.Valid (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) ∧
        b.Valid (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) ∧
        ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x
          (a.letter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)) ∧
        ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x
          (b.letter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)) ∧
        ∀ c : RunEndPt, c.Valid (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) →
          ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x
            (c.letter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)) → c = a ∨ c = b)
    (newStart : ∀ x, RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → NewM x →
      ∃! a, ((∃ e ∈ markers (Record.nodeTagged Cat K r fm.map), a = (e.1, 0) ∧
          Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
        SrcStart (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)
          (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a) ∧
        ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x a)
    (hMk : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ¬ NewM (e.1, 0) →
      ∃ e₀ ∈ markers (Record.nodeTagged Cat K r fm.node), back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) ∧
        e₀.2.1 = e.2.1)
    (hMk' : ∀ e₀ ∈ markers (Record.nodeTagged Cat K r fm.node), ¬ NewC (e₀.1, 0) →
      ∃ e ∈ markers (Record.nodeTagged Cat K r fm.map), ¬ NewM (e.1, 0) ∧ back (e.1, 0) = (e₀.1, 0) ∧
        fwd (e₀.1, 0) = (e.1, 0))
    (sharedNoOcc : ∀ q p x, Record.SharedLeaf K r q →
      ¬ OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) p x)
    (codes : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ e' ∈ markers (Record.nodeTagged Cat K r fm.map),
      e.2.1 = e'.2.1 → e = e')
    (codesOther : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ f < r.faces.length,
      Record.faceContent r f ≠ fm.node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)), e.2.1 ≠ e'.2.1) :
    Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC := by
  set W := Cat.plusProgram r.program
  set A := Record.nodeTagged Cat K r fm.map
  set B := Record.nodeTagged Cat K r fm.node
  have eA : (runTgt W A 0).filter (keepP NewM) = runTgt W A 0 := by
    rw [List.filter_eq_self]; intro vb hvb; simp [keepP, hTgtM vb hvb]
  have eB : (runTgt W B 0).filter (keepP NewC) = runTgt W B 0 := by
    rw [List.filter_eq_self]; intro vb hvb; simp [keepP, hTgtC vb hvb]
  refine ⟨fun x y h hx => (hR.closedA' h).mp hx, fun x y h hx => (hR.closedB' h).mp hx, hSrc, hTgtM, hTgtC,
    newRuns, newStart, fun x hx hxn => hR.letter x hx hxn, fun a b φ h ha => hfj a b ⟨φ, h⟩ ha,
    fun a b φ h ha => hR.joinBack a b ⟨φ, h⟩ ha, fun x hx hxn => hfb x hx hxn, ?_, hTgtFwd, ?_, hMk',
    fun q p x hq hsh hx => hO.occ q ⟨hq, hsh⟩ p x hx, sharedNoOcc,
    fun q hq hsh β hβ => hO.block q (hGB q hq hsh) β hβ,
    fun q hq hsh β β' h1 h2 h3 => hO.step q (hGB q hq hsh) β β' h1 h2 h3,
    fun q hq hsh β hβ => hO.backFwd q (hGB q hq hsh) β hβ, codes, codesOther, ?_⟩
  · have := hR.tgt
    rw [eA, eB] at this
    exact this
  · intro e he hn
    obtain ⟨e₀, he₀, h1, h2, h3⟩ := hMk e he hn
    refine ⟨e₀, he₀, h1, h2, ?_, ?_, ?_⟩
    · unfold Record.markerLeaf; rw [h3]
    · rw [h3]
    · unfold Record.markerAux; rw [h3]
  · intro q hq hsh β ks hβ hks
    have hks' : ∀ p < (W.word (Cat.flatAddr r.program q)).length,
        (tgtN W B NewC)[ks p]? = some (blockLetter W (Cat.flatAddr r.program q) β p) := by
      intro p hp
      obtain ⟨a, ha⟩ := hks p hp
      unfold tgtN; rw [eB, List.getElem?_map, ha]; rfl
    obtain ⟨D, hD, hDk, hDc⟩ := hO.tgtBlock q (hGB q hq hsh) (hpos q hq hsh) β ks hβ hks'
    refine ⟨D, hD, fun p hp => ?_, hDc⟩
    have := hDk p hp
    unfold tgtN at this; rw [eA] at this
    exact getElem?_map_fst_pair this

end Top

end SymPlGH.Paper.Section14Record
