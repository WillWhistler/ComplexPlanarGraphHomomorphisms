module

public import SymPlGH.Paper.Section14RecordPlusRunsChainCutStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainLeafJoins
public import SymPlGH.Paper.Section14RecordPlusRunsChainLetterPaths
public import SymPlGH.Paper.Section14RecordPlusRunsChainReaders
public import SymPlGH.Paper.Section14RecordPlusRunsTaggedTransfer
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStart

/-!
# A public start for every auxiliary run of `D⁺` (Section 14.10, Lemmas 14.40 and 14.47; Lemma 14.23)

The expansion with markers and `D⁺ = Record.plusD` agree except at the legs; a leg that is an identity in `D⁺` has its
two letters sent to its one letter (`legLetterMap`), every other letter is kept. So the good joins of the expansion
with markers (the joins that are not cut at a through current) become good joins of `D⁺` (`Record.GoodAdjD`), and
a start of a run becomes a reader or a selection of `D⁺`, a cut start a cut start.

A **public start** of `D⁺` (`Record.StartSeedAt`) is a letter that carries a variable (the target of a reader or of a
selection) or a cut start. From the letter `x` of an auxiliary run, the good joins lead to a first reader, selection or
cut start (`first_exit`); on the way no join is inside a reader, a selection or a cut crossing, so every join is a band
or a passing letter of a crossing (`stepAdj_of_good`). Read backwards, this is a chain of steps from a public start to
`x` (`Record.cutStart_exists`), with a passage through a reader at its start when the path meets the reader at its
source. A selection that is not free is met at its target: at its source it is joined only to a letter of its local
tensor, which has no second join.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-! ## Chains of letters as chains from a start -/

theorem startChainOK_of_letterChain {c : CExpr P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} :
    ∀ {x y : ℕ × ℕ} {steps : List (FlowStep × Bool)}, LetterChainOK (Record.tws Cat K r) passes c x steps y →
      Record.StartChainOK Cat K r c passes x (steps.map fun p => StartStep.step p.1 p.2) y
  | x, y, [], h => h
  | x, y, (st, true) :: rest, h => by
      obtain ⟨z, h1, h2⟩ := h
      exact ⟨z, h1, startChainOK_of_letterChain h2⟩
  | x, y, (st, false) :: rest, h => by
      obtain ⟨z, h1, h2⟩ := h
      exact ⟨z, h1, startChainOK_of_letterChain h2⟩

/-! ## The public starts of `D⁺` -/

variable (Cat K r) in
/-- **A public start** of an expression: a letter that carries a variable, or the first letter of the target of a
table whose source is not dualized (a cut start). -/
def Record.StartSeedAt (c : CExpr P.R.signature) (x₀ : ℕ × ℕ) : Prop :=
  (∃ v, (x₀, v) ∈ varLetters c 0 0) ∨ CutStartAt Cat r c x₀

variable (Cat K r) in
/-- **A good join of `D⁺`**: a join that is not cut. -/
def Record.GoodJoinD (x y : ℕ × ℕ) : Prop :=
  (∃ φ, RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x y φ) ∧
    ¬ CutPair Cat r (leavesFrom (Record.plusD Cat K r) 0) x y

variable (Cat K r) in
/-- **Two letters next to each other on a cut run of `D⁺`.** -/
def Record.GoodAdjD (x y : ℕ × ℕ) : Prop := Record.GoodJoinD Cat K r x y ∨ Record.GoodJoinD Cat K r y x

theorem Record.goodAdjD_symm {x y : ℕ × ℕ} (h : Record.GoodAdjD Cat K r x y) : Record.GoodAdjD Cat K r y x := h.symm

variable (Cat K r) in
/-- **A letter at a reader, at a selection or at a cut start of `D⁺`.** -/
def Record.SeedPtD (y : ℕ × ℕ) : Prop :=
  (∃ a, (y.1, CExpr.read a) ∈ leavesFrom (Record.plusD Cat K r) 0) ∨
    (∃ ls, (y.1, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0) ∨ CutStartAt Cat r (Record.plusD Cat K r) y

/-! ## The leaves of `D⁺` -/

section Leaves

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

theorem leafPair_plusD {o : ℕ} {c d : CExpr P.R.signature}
    (hc : (o, c) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (hd : (o, d) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    (c = d ∧ PlainLeaf c) ∨ LegPairD Cat K r c d := by
  obtain ⟨e, he, h1, h2⟩ := forall₂_mem_right_r1 (leaves_plusD Cat K r htr hcov) hd
  have hee : e = (o, c) := leaf_unique_of he hc h1
  subst hee
  rcases h2 with ⟨h, hp⟩ | h
  · exact Or.inl ⟨h, hp⟩
  · exact Or.inr h

theorem leaf_tagged_of_plusD {o : ℕ} {d : CExpr P.R.signature} (hd : (o, d) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    ∃ c, (o, c) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧ ((c = d ∧ PlainLeaf c) ∨ LegPairD Cat K r c d) := by
  obtain ⟨e, he, h1, h2⟩ := forall₂_mem_right_r1 (leaves_plusD Cat K r htr hcov) hd
  obtain ⟨e1, e2⟩ := e
  simp only at h1 h2
  subst h1
  exact ⟨e2, he, h2⟩

omit htr hcov in
theorem legD_shape {i j o : ℕ} {a : Letter} :
    Record.legD Cat K r (Record.runStarts Cat K r) i j o a = .select [P.X.letterOf a] ∨
      Record.legD Cat K r (Record.runStarts Cat K r) i j o a = .read (P.X.letterOf a) ∨
      Record.legD Cat K r (Record.runStarts Cat K r) i j o a = .identity (Cat.leafAddr r.program a, false) := by
  unfold Record.legD PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- **The tables of `D⁺`** are the tables of the expansion with markers whose source is not dualized. -/
theorem table_plusD_tagged {o l : ℕ} {s t : ℕ × Bool}
    (hd : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧ s.2 = false := by
  obtain ⟨c, hc, h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hd
  · obtain ⟨rfl, hp⟩ := h
    exact ⟨hc, hp⟩
  · rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
      rw [h] at hdd <;> cases hdd

/-- **The selections of `D⁺`** select one letter, at a marker. -/
theorem select_plusD {o : ℕ} {ls : List (Fin P.R.letters)}
    (hd : (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0) : ∃ a, ls = [a] := by
  obtain ⟨c, hc, h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hd
  · obtain ⟨rfl, -⟩ := h
    rcases tagged_leaf htr hcov hc with h | ⟨k, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩
    · exact absurd h id
    · cases h
    · simp [PlusCatalogue.legTag] at h
  · rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
      rw [h] at hdd
    · cases hdd; exact ⟨_, rfl⟩
    · cases hdd
    · cases hdd

/-- **The tables of `D⁺` are good tables.** -/
theorem table_plusD_good {o l : ℕ} {s t : ℕ × Bool}
    (hd : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) : Cat.GoodTable r.program s t := by
  obtain ⟨h1, h2⟩ := table_plusD_tagged htr hcov hd
  exact tagged_table_good htr hcov h1 h2

end Leaves

/-! ## From the expansion with markers to `D⁺` -/

section Transfer

variable (Cat K r) in
/-- **The legs that are identities in `D⁺`.** -/
def Record.IdLegD (o : ℕ) : Prop :=
  ∃ c d, (o, c) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧ (o, d) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧
    ¬ PlainLeaf c ∧ ∃ w, d = .identity w

theorem legsQ_plusD : LegsQ (Record.IdLegD Cat K r) (Record.plusTagged Cat K r).2 (Record.plusD Cat K r) 0 := by
  intro o c d hc hd
  constructor
  · rintro ⟨c', d', hc', hd', h1, h2⟩
    have e1 : (o, c) = (o, c') := leaf_unique_of hc hc' rfl
    have e2 : (o, d) = (o, d') := leaf_unique_of hd hd' rfl
    simp only [Prod.mk.injEq, true_and] at e1 e2
    subst e1 e2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨c, d, hc, hd, h1, h2⟩

theorem legShapes_plusD : LegShapes (Record.tws Cat K r) (LegPairD Cat K r) := by
  rintro c d ⟨⟨i, j, o, a, ha, rfl, rfl⟩, -⟩
  have hw : ((Record.tws Cat K r).word (Cat.leafAddr r.program a)).length = 1 := by
    show ((Cat.plusProgram r.program).word (Cat.leafAddr r.program a)).length = 1
    rw [Cat.word_leafAddr r.program a ha]; rfl
  refine ⟨⟨legCode i j o, Cat.leafAddr r.program a, rfl, hw⟩, ?_⟩
  rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o) (a := a) with h | h | h <;> rw [h]
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr ⟨_, rfl, hw⟩)

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **The letters of `D⁺` are kept by the map of the letters.** -/
theorem legMap_plusD_letter {x : ℕ × ℕ} (hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x) :
    legLetterMap (Record.IdLegD Cat K r) x = x := by
  by_cases hq : Record.IdLegD Cat K r x.1
  · rw [legMap_of_pos hq]
    obtain ⟨c, d, hc, hd, hnp, w, rfl⟩ := hq
    obtain ⟨e, he, h1, hx'⟩ := hx
    have hee : e = (x.1, .identity w) := leaf_unique_of he hd h1
    subst hee
    have hpair := leafPair_plusD htr hcov hc hd
    rcases hpair with ⟨-, hp⟩ | hpair
    · exact absurd hp hnp
    · obtain ⟨-, hd'⟩ := legShapes_plusD c _ hpair
      rcases hd' with ⟨a, h⟩ | ⟨a, h⟩ | ⟨w', h, hw⟩
      · cases h
      · cases h
      · cases h
        have hp1 : (portWordAt (Record.tws Cat K r) w).length = 1 := by rw [length_portWordAt]; exact hw
        simp only [runSrc, runTgt, lettersAt, hp1, List.range_one, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, or_self] at hx'
        rw [hx']
  · exact legMap_of_not hq

theorem not_idLeg_of_table {o l : ℕ} {s t : ℕ × Bool}
    (hd : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0) : ¬ Record.IdLegD Cat K r o := by
  rintro ⟨c, d, -, hd', -, w, rfl⟩
  have := leaf_unique_of hd hd' rfl
  simp at this

/-- **A cut of `D⁺` between images is a cut of the expansion with markers.** -/
theorem cutPair_of_plusD {x y : ℕ × ℕ}
    (h : CutPair Cat r (leavesFrom (Record.plusD Cat K r) 0) (legLetterMap (Record.IdLegD Cat K r) x)
      (legLetterMap (Record.IdLegD Cat K r) y)) :
    CutPair Cat r (leavesFrom (Record.plusTagged Cat K r).2 0) x y := by
  obtain ⟨e, he, l, s, t, he2, hs, hx, hy⟩ := h
  obtain ⟨o, c⟩ := e
  simp only at he2 hx hy
  subst he2
  have hnq := not_idLeg_of_table htr hcov he
  have hkeep : ∀ z : ℕ × ℕ, (legLetterMap (Record.IdLegD Cat K r) z).1 = o → legLetterMap (Record.IdLegD Cat K r) z = z := by
    intro z hz
    by_cases hq : Record.IdLegD Cat K r z.1
    · rw [legMap_of_pos hq] at hz
      simp only at hz
      exact absurd (hz ▸ hq) hnq
    · exact legMap_of_not hq
  rw [hkeep x (by rw [hx])] at hx
  rw [hkeep y (by rw [hy])] at hy
  exact ⟨(o, .table l s t), (table_plusD_tagged htr hcov he).1, l, s, t, rfl, hs, hx, hy⟩

/-- **A good join of the expansion with markers is a good join of `D⁺` between the images, or has one image.** -/
theorem goodAdj_plusD {x y : ℕ × ℕ} (h : Record.GoodAdj Cat K r x y) :
    legLetterMap (Record.IdLegD Cat K r) x = legLetterMap (Record.IdLegD Cat K r) y ∨
      Record.GoodAdjD Cat K r (legLetterMap (Record.IdLegD Cat K r) x) (legLetterMap (Record.IdLegD Cat K r) y) := by
  have key : ∀ u v, Record.GoodJoin Cat K r u v →
      legLetterMap (Record.IdLegD Cat K r) u = legLetterMap (Record.IdLegD Cat K r) v ∨
        Record.GoodJoinD Cat K r (legLetterMap (Record.IdLegD Cat K r) u) (legLetterMap (Record.IdLegD Cat K r) v) := by
    rintro u v ⟨⟨φ, hj⟩, hnc⟩
    rcases runJoins_legMap (Record.tws Cat K r) (legShapes_plusD) (legRel_plusD Cat K r htr hcov) 0 legsQ_plusD hj
      with e | ⟨φ', h'⟩
    · exact Or.inl e
    · exact Or.inr ⟨⟨φ', h'⟩, fun hc => hnc (cutPair_of_plusD htr hcov hc)⟩
  rcases h with h | h
  · rcases key x y h with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · rcases key y x h with e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr e)

theorem reach_plusD {x y : ℕ × ℕ} (h : Relation.ReflTransGen (Record.GoodAdj Cat K r) x y) :
    Relation.ReflTransGen (Record.GoodAdjD Cat K r) (legLetterMap (Record.IdLegD Cat K r) x)
      (legLetterMap (Record.IdLegD Cat K r) y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
      rcases goodAdj_plusD htr hcov hbc with e | e
      · rw [← e]; exact ih
      · exact Relation.ReflTransGen.tail ih e

omit htr hcov in
/-- **A start of a run is at a reader or a selection of `D⁺`.** -/
theorem runStart_plusD {p : ℕ × ℕ} (hp : Record.RunStart Cat K r p) :
    legLetterMap (Record.IdLegD Cat K r) p = p ∧ Record.SeedPtD Cat K r p := by
  obtain ⟨e, he, rfl, hs⟩ := hp
  obtain ⟨a, ha⟩ := marker_plusWith Cat K r (Record.runStarts Cat K r) he
  have hD : (e.1, Record.legD Cat K r (Record.runStarts Cat K r) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1
      (legOfCode e.2.1).2.2 a) ∈ leavesFrom (Record.plusD Cat K r) 0 := ha
  have hshape : Record.legD Cat K r (Record.runStarts Cat K r) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1
      (legOfCode e.2.1).2.2 a = .select [P.X.letterOf a] ∨ Record.legD Cat K r (Record.runStarts Cat K r)
      (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 a = .read (P.X.letterOf a) := by
    unfold Record.legD PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split <;> simp [hs]
  have hnq : ¬ Record.IdLegD Cat K r e.1 := by
    rintro ⟨c, d, -, hd, -, w, rfl⟩
    have := leaf_unique_of hD hd rfl
    simp only [Prod.mk.injEq, true_and] at this
    rcases hshape with h | h <;> rw [h] at this <;> cases this
  refine ⟨legMap_of_not hnq, ?_⟩
  rcases hshape with h | h <;> rw [h] at hD
  · exact Or.inr (Or.inl ⟨_, hD⟩)
  · exact Or.inl ⟨_, hD⟩

/-- **A cut start of the expansion with markers is a cut start of `D⁺`.** -/
theorem cutStart_plusD {p : ℕ × ℕ} (hp : CutStartAt Cat r (Record.plusTagged Cat K r).2 p) :
    legLetterMap (Record.IdLegD Cat K r) p = p ∧ CutStartAt Cat r (Record.plusD Cat K r) p := by
  obtain ⟨o, l, s, t, he, hs, rfl⟩ := hp
  have hD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 :=
    mem_plusD_of_plain Cat K r htr hcov he hs
  exact ⟨legMap_of_not (not_idLeg_of_table htr hcov hD), o, l, s, t, hD, hs, rfl⟩

end Transfer

end SymPlGH.Paper.Section14Record
