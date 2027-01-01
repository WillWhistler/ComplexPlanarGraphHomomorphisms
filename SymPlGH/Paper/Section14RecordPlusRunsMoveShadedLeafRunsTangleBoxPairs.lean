module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxSigns

/-!
# The runs of a box between two of its ends (Lemma 14.40, Lemma 14.22)

Let `E` be the expansion with markers of a node with no source items that is a tangle with no source. A run of `E`
between two ends meets neither the source nor the target, so by the balance of the expansion with markers
(`flow_balance`) for the weight of the auxiliary letters the values of its two markers add up to `0`
(`Record.boxPair_markerVal`): if one of its legs is auxiliary, both are, and the run starts at exactly one of them
(`Record.boxPair_starts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The two markers of a run of a box between two of its ends** have opposite values for the weight of the
auxiliary letters. -/
theorem Record.boxPair_markerVal (hinj : Cat.LettersApart) (htr : Cat.TransColour) {R : Record}
    (hE : Record.ExpOK Cat K R) {m : ℕ} {ta : List Item} (hlm : R.exprLegs K m = some ([], ta))
    {π : TPt → TPt} (hT : Tangle (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0 π)
    {e₁ e₂ : ℕ × ℕ × (ℕ × Bool)} (he₁ : e₁ ∈ markers (Record.nodeTagged Cat K R m))
    (he₂ : e₂ ∈ markers (Record.nodeTagged Cat K R m)) (hπ : π (.e (e₁.1, 0)) = .e (e₂.1, 0)) :
    ∃ i₁ j₁ o₁ i₂ j₂ o₂, e₁.2.1 = legCode i₁ j₁ o₁ ∧ e₂.2.1 = legCode i₂ j₂ o₂ ∧
      (∃ u v a, Record.legWords Cat K R i₁ j₁ = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧ (u ++ v)[o₁]? = some a) ∧
      (∃ u v a, Record.legWords Cat K R i₂ j₂ = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧ (u ++ v)[o₂]? = some a) ∧
      markerVal Cat K R (auxOrientW Cat) (legCode i₁ j₁ o₁) + markerVal Cat K R (auxOrientW Cat) (legCode i₂ j₂ o₂) = 0 := by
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
  have hv₁ : (TPt.e (e₁.1, 0)).Valid W E 0 := by
    show (e₁.1, 0) ∈ endsAt E 0; rw [endsAt_zero]; exact ⟨e₁, he₁, rfl⟩
  set y : ℕ × ℕ := (e₁.1, 0) with hy
  set C : ℕ × ℕ → Prop := fun z => RunLinked W E y z with hCdef
  have hC : ∀ x' y' φ, RunJoins W E 0 x' y' φ → (C x' ↔ C y') := fun x' y' φ h =>
    ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ ⟨φ, h⟩),
      fun h2 => Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, h⟩))⟩
  obtain ⟨i₁, j₁, o₁, a₁, u₁, v₁, hQ₁, hl₁, ha₁, hleaf₁, hcode₁⟩ := blk_marker hB he₁
  obtain ⟨i₂, j₂, o₂, a₂, u₂, v₂, hQ₂, hl₂, ha₂, hleaf₂, hcode₂⟩ := blk_marker hB he₂
  have hne : (e₁.1, 0) ≠ (e₂.1, 0) := by
    intro h; apply hT.ne _ hv₁; rw [hπ]; exact congrArg TPt.e h.symm
  have hC₂ : C (e₂.1, 0) := by
    have hl := hT.link _ hv₁
    rw [hπ] at hl
    exact hl
  have honlyT : ∀ (j' : ℕ) (z : ℕ × ℕ) (c : Bool), (runTgt W E 0)[j']? = some (z, c) → ¬ C z := by
    intro j' z c hz hCz
    have hj' : (TPt.t j').Valid W E 0 := (List.getElem?_eq_some_iff.mp hz).1
    have hzl : TPt.letter W E 0 (.t j') = z := by
      simp [TPt.letter, tgtL, List.getD_eq_getElem?_getD, hz]
    rcases hT.exact hv₁ hj' (by rw [hzl]; exact hCz) with h | h
    · cases h
    · rw [hπ] at h; cases h
  have honly : ∀ (wt : Fin P.R.letters → ℤ), ∀ p ∈ tagEnds Cat K R wt E 0, C p.1 →
      p.1 = (e₁.1, 0) ∨ p.1 = (e₂.1, 0) := by
    intro wt p hp hCp
    obtain ⟨e', he', hpe⟩ := blk_ends_mem hB wt hp
    rw [hpe] at hCp ⊢
    have hv' : (TPt.e (e'.1, 0)).Valid W E 0 := by
      show (e'.1, 0) ∈ endsAt E 0; rw [endsAt_zero]; exact ⟨e', he', rfl⟩
    rcases hT.exact hv₁ hv' hCp with h | h
    · left; injection h with h'
    · right; rw [hπ] at h; injection h with h'
  refine ⟨i₁, j₁, o₁, i₂, j₂, o₂, hcode₁, hcode₂, ⟨u₁, v₁, a₁, hQ₁, hl₁, ha₁⟩, ⟨u₂, v₂, a₂, hQ₂, hl₂, ha₂⟩, ?_⟩
  obtain ⟨-, -, h⟩ := flow_balance (C := C) (weightOK_auxOrient hinj) hE.listed hB hL hTy hC
  rw [slotSum_eq_zero _ (fun p hp hCp => by
      obtain ⟨j', hj'⟩ := List.getElem?_of_mem hp
      exact honlyT j' p.1 p.2 hj' hCp),
    endSum_pair (blk_ends_nodup hB _) hne (blk_ends_of_leaf _ (y := (e₁.1, 0)) hleaf₁ rfl)
      (blk_ends_of_leaf _ (y := (e₂.1, 0)) hleaf₂ rfl) (honly _) (Relation.EqvGen.refl _) hC₂] at h
  have h0 : slotSum C (auxOrientW Cat) (runSrc W E 0) (Cat.IW R.program []) = 0 := by
    simp [PlusCatalogue.IW, PlusCatalogue.pw, PlusCatalogue.ports]
  rw [h0] at h
  linarith

end SymPlGH.Paper.Section14Record
