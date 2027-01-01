module

public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcEnds
public import SymPlGH.Paper.Section14RecordPlusRunsChainCutStarts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangle
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCover

/-!
# The ends of a box at its target places (Lemma 14.40, Lemma 14.22)

Let `E` be the expansion with markers of a node `m` with no source items that is a tangle with no source. If a place
`j` of its target goes to a marker `e`, the run of `E` through the place `j` meets the target only at `j` and has the
marker as its only end; by the balance of the expansion with markers (`flow_balance`) for the orientation and for the
orientation of the colour letters, the value of the marker is the weight of the letter `a` at the place `j` of the
string of the target items. So the leg of the marker is auxiliary exactly when `a` is no colour letter, and the wire
leaves its local tensor there exactly when `a` is read forwards (`Record.boxMarker_signs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The marker at a target place of a box**: its leg is auxiliary exactly when the letter at the place is no colour
letter, and it starts the run exactly when that letter is read forwards and is no colour letter. -/
theorem Record.boxMarker_signs (hinj : Cat.LettersApart) (htr : Cat.TransColour) {R : Record}
    (hE : Record.ExpOK Cat K R) {m : ℕ} {ta : List Item} (hlm : R.exprLegs K m = some ([], ta))
    {π : TPt → TPt} (hT : Tangle (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0 π)
    {j : ℕ} {x : ℕ × ℕ} (hj : j < (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0).length)
    (hjx : π (.t j) = .e x) {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Record.nodeTagged Cat K R m))
    (hex : x = (e.1, 0)) {a : Letter} (ha : (Cat.flatW (itemsWord R.program ta))[j]? = some a) :
    (Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true ↔
      a.2 = false ∧ Cat.isColour a = false) ∧ Record.markerAux Cat K R e = !Cat.isColour a := by
  set W := Cat.plusProgram R.program with hW
  set E := Record.nodeTagged Cat K R m with hEdef
  have hmlt : m < R.exprs.length := by
    by_contra hc
    have h' := hlm
    simp only [Record.exprLegs] at h'
    rw [List.getD_eq_default _ _ (by rw [length_legsFrom_ports]; simp; omega)] at h'
    cases h'
  have hB : Blk Cat R.program (recQ Cat K R) E := by
    have hall := blk_plusFrom htr R hE.cov (R.exprLegs K) 0 [] R.exprs rfl rfl (fun c hc => absurd hc List.not_mem_nil)
    have p' := hE.plusAt hlm
    unfold Record.plusAt at p'
    have hj' : m < (PlusCatalogue.plusFrom Cat R.program (Cat.legTag R.program) K (R.exprLegs K) 0 [] R.exprs).length := by
      rw [plusFrom_length]; simp; omega
    rw [List.getD_eq_getElem _ _ hj'] at p'
    exact hall _ (List.getElem_mem hj') _ p'
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram R.program) (Cat.idLeg R.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr R.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr R.program a ha])
  obtain ⟨c', hc', hTy⟩ := PlusCatalogue.typed_fold R K (Cat.idLeg R.program) hleg hE.listed hE.old hE.typed R.exprs
    [] [] 0 rfl rfl rfl hE.cov (fun j la h => by simp at h) m ([], ta) hlm
  have hrel := forall₂_getD (plusFrom_legRel Cat R.program (leg₁ := Cat.legTag R.program) (leg₂ := Cat.idLeg R.program) K
    (R.exprLegs K) R.exprs 0 List.Forall₂.nil) m
  have p' := hE.plusAt hlm
  unfold Record.plusAt at p'
  rw [p', hc'] at hrel
  have hL : LegRel (LegPair (Cat.legTag R.program) (Cat.idLeg R.program)) E c' := by
    cases hrel with
    | some h => exact h
  obtain ⟨s₂, t₂, hl₂, -, -, hin⟩ := hE.typed m hmlt
  rw [hlm] at hl₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl₂)
  have hIW : Cat.IW R.program ta = (Cat.flatW (itemsWord R.program ta)).map P.X.letterOf :=
    PlusCatalogue.iw_of_words (Cat := Cat) (ws := R.program) ta (fun it hit => hin it (List.mem_append_right _ hit))
  have hwk : (Cat.IW R.program ta)[j]? = some (P.X.letterOf a) := by rw [hIW, List.getElem?_map, ha]; rfl
  have hal : a ∈ Cat.letters := flatW_listed' (itemsWord R.program ta) a (List.mem_of_getElem? ha)
  -- the run through the place `j`
  obtain ⟨y, b, hyb⟩ : ∃ y b, (runTgt W E 0)[j]? = some (y, b) := ⟨_, _, List.getElem?_eq_getElem hj⟩
  have hylet : TPt.letter W E 0 (.t j) = y := by
    simp [TPt.letter, tgtL, List.getD_eq_getElem?_getD, hyb]
  set C : ℕ × ℕ → Prop := fun z => RunLinked W E y z with hCdef
  have hC : ∀ x' y' φ, RunJoins W E 0 x' y' φ → (C x' ↔ C y') := fun x' y' φ h =>
    ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ ⟨φ, h⟩),
      fun h2 => Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, h⟩))⟩
  obtain ⟨i, jj, off, a', u, v, hQ, hlu, ha', hleaf, hcode⟩ := blk_marker hB he
  have hvt : (TPt.t j).Valid W E 0 := hj
  -- the target places in the run
  have honlyT : ∀ j' z c, (runTgt W E 0)[j']? = some (z, c) → C z → j' = j := by
    intro j' z c hz hCz
    have hj' : (TPt.t j').Valid W E 0 := (List.getElem?_eq_some_iff.mp hz).1
    have hzl : TPt.letter W E 0 (.t j') = z := by
      simp [TPt.letter, tgtL, List.getD_eq_getElem?_getD, hz]
    rcases hT.exact hvt hj' (by rw [hylet, hzl]; exact hCz) with h | h
    · cases h; rfl
    · rw [hjx] at h; cases h
  -- the ends in the run
  have honly : ∀ (wt : Fin P.R.letters → ℤ), ∀ p ∈ tagEnds Cat K R wt E 0, C p.1 → p.1 = (e.1, 0) := by
    intro wt p hp hCp
    obtain ⟨e', he', hpe⟩ := blk_ends_mem hB wt hp
    rw [hpe] at hCp ⊢
    have hv' : (TPt.e (e'.1, 0)).Valid W E 0 := by
      show (e'.1, 0) ∈ endsAt E 0; rw [endsAt_zero]; exact ⟨e', he', rfl⟩
    rcases hT.exact hvt hv' (by rw [hylet]; exact hCp) with h | h
    · cases h
    · rw [hjx, hex] at h
      injection h with h'
  have hCe : C (e.1, 0) := by
    have hl := hT.link _ hvt
    rw [hjx, hylet, hex] at hl
    exact hl
  have bal : ∀ wt, WeightOK Cat wt → wt (P.X.letterOf a) = markerVal Cat K R wt (legCode i jj off) := by
    intro wt hw
    obtain ⟨-, hlt, h⟩ := flow_balance (C := C) hw hE.listed hB hL hTy hC
    rw [slotSum_single (C := C) (Relation.EqvGen.refl y) hlt hyb hwk honlyT,
      endSum_single (blk_ends_nodup hB wt) (blk_ends_of_leaf wt (y := (e.1, 0)) hleaf rfl) (honly wt) hCe] at h
    have h0 : slotSum C wt (runSrc W E 0) (Cat.IW R.program []) = 0 := by
      simp [PlusCatalogue.IW, PlusCatalogue.pw, PlusCatalogue.ports]
    rw [h0] at h
    linarith
  have e1 := bal _ (weightOK_orient hinj)
  have e2 := bal _ (weightOK_colourOrient hinj)
  rw [markerVal_orient hinj hQ hlu ha', orientW_letter hinj hal] at e1
  rw [markerVal_colourOrient hinj hQ hlu ha'] at e2
  simp only [colourOrientW] at e2
  rw [orientW_letter hinj hal, colourW_letter hinj hal] at e2
  unfold Record.markerAux
  rw [hcode, legOfCode_legCode]
  unfold Record.runStarts
  generalize Record.legLeaving Cat K R i jj off = L at e1 e2 ⊢
  generalize Record.legAux Cat K R i jj off = A at e1 e2 ⊢
  generalize a.2 = s at e1 e2 ⊢
  generalize Cat.isColour a = c at e1 e2 ⊢
  cases L <;> cases A <;> cases s <;> cases c <;> simp at e1 e2 ⊢

end SymPlGH.Paper.Section14Record
