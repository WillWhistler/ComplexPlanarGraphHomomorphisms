module

public import SymPlGH.Paper.Section14RecordPlusRunsSim
public import SymPlGH.Paper.Section14RecordPlusRunsFormRuns

/-!
# The runs of a stored form as a simulation (Lemma 14.39, the stored forms)

The first place of a join is a letter (`joinsAt_fst_letter`); two places on one run are equal or both ends of joins
(`linkedAt_ends`). The runs of the map of a stored form against those of its node (`Record.FormRunsE`) are a
simulation (`RunSim`) of the expansion of the map by that of the node (`runSim_of_formRunsE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Ends

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

theorem mem_runTgt_letterAt {c : CExpr S} {o : ℕ} {x : ℕ × ℕ} {b : Bool} (h : (x, b) ∈ runTgt W c o) :
    LetterAt W c o x := runTgt_letter (ws := W) c o _ h

/-- **The first place of a join is a letter.** -/
theorem joinsAt_fst_letter : ∀ (c : CExpr S) (o : ℕ) {x y : ℕ × ℕ}, JoinsAt W c o x y → LetterAt W c o x
  | .comp f g, o, x, y, ⟨φ, h⟩ => by
      rcases h with h | h | ⟨k, a, b, hx, -, -⟩
      · exact letterAt_comp.mpr (.inl (joinsAt_fst_letter f o ⟨φ, h⟩))
      · exact letterAt_comp.mpr (.inr (joinsAt_fst_letter g _ ⟨φ, h⟩))
      · exact letterAt_comp.mpr (.inl (runTgt_letter (ws := W) f o _ (List.mem_of_getElem? hx)))
  | .tensor f g, o, x, y, ⟨φ, h⟩ => by
      rcases h with h | h
      · exact letterAt_tensor.mpr (.inl (joinsAt_fst_letter f o ⟨φ, h⟩))
      · exact letterAt_tensor.mpr (.inr (joinsAt_fst_letter g _ ⟨φ, h⟩))
  | .read _, o, x, y, ⟨φ, h⟩ => by
      obtain ⟨rfl, -, -⟩ := h
      exact mem_runTgt_letterAt W (b := false) (by simp [runTgt])
  | .select ls, o, x, y, ⟨φ, h⟩ => by
      obtain ⟨j, hj, rfl, -, -⟩ := h
      exact mem_runTgt_letterAt W (b := false) (by simp [runTgt]; exact hj)
  | .table l s t, o, x, y, ⟨φ, h⟩ => by
      obtain ⟨j, hj, rfl, -, -⟩ := h
      exact mem_runTgt_letterAt W (b := false) (by simp [runTgt]; exact hj)
  | .occ _, _, _, _, ⟨_, h⟩ | .identity _, _, _, _, ⟨_, h⟩ | .cup _, _, _, _, ⟨_, h⟩ | .cap _, _, _, _, ⟨_, h⟩ =>
      h.elim

variable {W}

/-- **Two places on one run are equal, or both ends of joins.** -/
theorem linkedAt_ends {c : CExpr S} {a b : ℕ × ℕ} (h : LinkedAt W c 0 a b) : a = b ∨ (JEnd W c a ∧ JEnd W c b) := by
  induction h with
  | rel a b h => exact .inr ⟨⟨b, .inl h⟩, ⟨a, .inr h⟩⟩
  | refl => exact .inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨h1, h2⟩
    · exact .inl rfl
    · exact .inr ⟨h2, h1⟩
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨h1, h2⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨h3, h4⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inr ⟨h1, h4⟩

end Ends

/-! ## The occurrences -/

section Occ

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- The letters of the target of an expression away from its new letters. -/
def tgtN (A : CExpr S) (N : ℕ × ℕ → Prop) : List (ℕ × ℕ) := ((runTgt W A 0).filter (keepP N)).map Prod.fst

/-- The letters of the source of an expression away from its new letters. -/
def srcN (A : CExpr S) (N : ℕ × ℕ → Prop) : List (ℕ × ℕ) := ((runSrc W A 0).filter (keepP N)).map Prod.fst

/-- **The occurrences of `A` simulated by those of `B`**, for the nodes `q` at the addresses `addr q` of the
program `W`: an occurrence letter of `A` of a node with `GO` lies on the run of the image of an occurrence letter of
`B`, and no occurrence letter of `B` is new; for the nodes with `GB` the occurrences of `A` go to occurrences of `B`
(`bBack`), the steps of the chains of `B` to chains of `A` (`bFwd`), every occurrence of `A` is chained to the image
of its image, and an occurrence of `B` at places of its target (of its source) away from the new letters has an
occurrence of `A` at the same places, chained to its image. -/
structure OccSim (A B : CExpr S) (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) (addr : ℕ → ℕ)
    (GO GB : ℕ → Prop) (bBack bFwd : ℕ → OccBlock → OccBlock) : Prop where
  occ : ∀ q, GO q → ∀ p x, OccLetter W A (addr q) p x →
    ¬ NA x ∧ ∃ y, OccLetter W B (addr q) p y ∧ LinkedAt W B 0 y (back x)
  occNewB : ∀ q, GO q → ∀ p y, OccLetter W B (addr q) p y → ¬ NB y
  block : ∀ q, GB q → ∀ β, OccAt W A (addr q) β → OccAt W B (addr q) (bBack q β)
  step : ∀ q, GB q → ∀ β β', OccAt W B (addr q) β → OccAt W B (addr q) β' → ChainStep W B (addr q) β β' →
    ChainLinked W A (addr q) (bFwd q β) (bFwd q β')
  backFwd : ∀ q, GB q → ∀ β, OccAt W A (addr q) β → ChainLinked W A (addr q) β (bFwd q (bBack q β))
  tgtBlock : ∀ q, GB q → 0 < (W.word (addr q)).length → ∀ β (ks : ℕ → ℕ), OccAt W B (addr q) β →
    (∀ p < (W.word (addr q)).length, (tgtN W B NB)[ks p]? = some (blockLetter W (addr q) β p)) →
    ∃ D, OccAt W A (addr q) D ∧ (∀ p < (W.word (addr q)).length, (tgtN W A NA)[ks p]? = some (blockLetter W (addr q) D p)) ∧
      ChainLinked W A (addr q) (bFwd q β) D
  srcBlock : ∀ q, GB q → 0 < (W.word (addr q)).length → ∀ β (ks : ℕ → ℕ), OccAt W B (addr q) β →
    (∀ p < (W.word (addr q)).length, (srcN W B NB)[ks p]? = some (blockLetter W (addr q) β p)) →
    ∃ D, OccAt W A (addr q) D ∧ (∀ p < (W.word (addr q)).length, (srcN W A NA)[ks p]? = some (blockLetter W (addr q) D p)) ∧
      ChainLinked W A (addr q) (bFwd q β) D

end Occ

section Forms

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs of the map of a stored form are a simulation by those of its node**, when the node reads no source
away from its displacement letters. -/
theorem runSim_of_formRunsE {r : Record} {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC)
    (hBs : ((runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0).filter (keepP NewC)) = []) :
    RunSim (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node)
      back NewM NewC := by
  set W := Cat.plusProgram r.program
  set A := Record.nodeTagged Cat K r fm.map
  set B := Record.nodeTagged Cat K r fm.node
  have clA : ∀ x y, JoinsAt W A 0 x y → (NewM x ↔ NewM y) := fun x y hj =>
    ⟨H.newClosedM x y (Relation.EqvGen.rel _ _ hj), H.newClosedM y x (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
  have clB : ∀ x y, JoinsAt W B 0 x y → (NewC x ↔ NewC y) := fun x y hj =>
    ⟨H.newClosedC x y (Relation.EqvGen.rel _ _ hj), H.newClosedC y x (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
  have ljB : ∀ {u v : ℕ × ℕ}, LinkedAt W B 0 u v → LetterAt W B 0 u → LJ W B v := fun hl hu => by
    rcases linkedAt_ends hl with rfl | ⟨-, h⟩
    · exact .inl hu
    · exact .inr h
  refine ⟨clA, clB, fun x hx hxn => H.letter x hx hxn, ?_, ?_, ⟨fwd, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx hxn
    rcases hx with hx | ⟨y, hj | hj⟩
    · obtain ⟨h1, h2⟩ := H.letter x hx hxn; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := H.letter x (joinsAt_fst_letter W A 0 hj) hxn; exact ⟨.inl h1, h2⟩
    · have hy := joinsAt_fst_letter W A 0 hj
      have hyn : ¬ NewM y := fun h' => hxn ((clA y x hj).mp h')
      obtain ⟨h1, h2⟩ := H.letter y hy hyn
      obtain ⟨φ, hj⟩ := hj
      have hl := H.join' y x φ hj hyn
      exact ⟨ljB hl h1, fun h' => h2 (H.newClosedC _ _ (Relation.EqvGen.symm _ _ hl) h')⟩
  · rintro x y ⟨φ, hj⟩ hxn
    exact H.join' x y φ hj hxn
  · rintro c d ⟨φ, hj⟩ hc
    exact H.join c d φ hj hc
  · intro x hx hxn
    exact H.bf x hx hxn
  · have hA : ((runSrc W A 0).filter (keepP NewM)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro vb hvb
      simp [keepP, H.newSrc vb.1 ⟨vb.2, hvb⟩]
    rw [hA, hBs]; rfl
  · have hA : ((runTgt W A 0).filter (keepP NewM)) = runTgt W A 0 := by
      rw [List.filter_eq_self]
      intro vb hvb
      simp [keepP, H.newTgtM vb hvb]
    have hB : ((runTgt W B 0).filter (keepP NewC)) = runTgt W B 0 := by
      rw [List.filter_eq_self]
      intro vb hvb
      simp [keepP, H.newTgtC vb hvb]
    rw [hA, hB]
    exact H.tgt


/-- **The occurrences of the map of a stored form are simulated by those of its node**, for the leaves of the program
other than the shared ones (`GO`) and the nodes other than the shared leaves (`GB`), when no occurrence letter of the
node is a displacement letter and the node reads no source away from them. -/
theorem occSim_of_formRunsE {r : Record} {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC)
    (hBs : ((runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0).filter (keepP NewC)) = [])
    (hON : ∀ q, IsProgLeaf r.program q → ¬ Record.SharedLeaf K r q → ∀ p y,
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (Cat.flatAddr r.program q) p y →
        ¬ NewC y) :
    OccSim (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node)
      back NewM NewC (Cat.flatAddr r.program) (fun q => IsProgLeaf r.program q ∧ ¬ Record.SharedLeaf K r q)
      (fun q => q < r.program.length ∧ ¬ Record.SharedLeaf K r q) bBack bFwd := by
  set W := Cat.plusProgram r.program
  have hAt : ∀ vb ∈ runTgt W (Record.nodeTagged Cat K r fm.map) 0, keepP NewM vb = true := fun vb hvb => by
    simp [keepP, H.newTgtM vb hvb]
  have hBt : ∀ vb ∈ runTgt W (Record.nodeTagged Cat K r fm.node) 0, keepP NewC vb = true := fun vb hvb => by
    simp [keepP, H.newTgtC vb hvb]
  refine ⟨fun q hq p x hx => H.occ q p x hq.1 hq.2 hx, fun q hq p y hy => hON q hq.1 hq.2 p y hy,
    fun q hq β hβ => H.block q hq.1 hq.2 β hβ, fun q hq β β' h1 h2 h3 => H.step q hq.1 hq.2 β β' h1 h2 h3,
    fun q hq β hβ => H.backFwd q hq.1 hq.2 β hβ, ?_, ?_⟩
  · intro q hq _ β ks hβ hks
    have eA : tgtN W (Record.nodeTagged Cat K r fm.map) NewM = (runTgt W (Record.nodeTagged Cat K r fm.map) 0).map Prod.fst := by
      unfold tgtN; rw [List.filter_eq_self.mpr hAt]
    have eB : tgtN W (Record.nodeTagged Cat K r fm.node) NewC = (runTgt W (Record.nodeTagged Cat K r fm.node) 0).map Prod.fst := by
      unfold tgtN; rw [List.filter_eq_self.mpr hBt]
    rw [eB] at hks
    have hks' : ∀ p < (W.word (Cat.flatAddr r.program q)).length, ∃ a,
        (runTgt W (Record.nodeTagged Cat K r fm.node) 0)[ks p]? = some (blockLetter W (Cat.flatAddr r.program q) β p, a) := by
      intro p hp
      have := hks p hp
      rw [List.getElem?_map] at this
      cases h : (runTgt W (Record.nodeTagged Cat K r fm.node) 0)[ks p]? with
      | none => rw [h] at this; cases this
      | some vb => rw [h] at this; exact ⟨vb.2, by simp only [Option.map_some, Option.some.injEq] at this; rw [← this]⟩
    obtain ⟨D, hD, hDj, hDl⟩ := H.tgtBlock q hq.1 hq.2 β ks hβ hks'
    refine ⟨D, hD, fun p hp => ?_, hDl⟩
    rw [eA, List.getElem?_map]
    obtain ⟨a, ha⟩ := hDj p hp
    rw [ha]; rfl
  · intro q hq hpos β ks hβ hks
    exfalso
    have := hks 0 hpos
    unfold srcN at this
    rw [hBs] at this
    simp at this

end Forms

end SymPlGH.Paper.Section14Record
