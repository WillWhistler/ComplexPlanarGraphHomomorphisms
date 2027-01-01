module

public import SymPlGH.Paper.Section14PlusDiscTotalSim
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit

/-!
# The colour bit along the chains of steps (Section 14.10, Lemma 14.47)

Every step of a chain of letters joins two letters of one run (`runLinked_of_stepJoins`): a band joins the letter of
the target of the first arm of a composite to the letter at its place in the source of the second, a crossing that
passes continues a letter of its source into its target, a reader joins its two letters. So wherever the colour bit is
constant along the runs of `D⁺`, the letters of the runs of the letters off the colour wires carry no colour letter
(`colAt_of_labRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Joins

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

/-- **A join at a leaf is a join of the expression.** -/
theorem runJoins_of_leafIn : ∀ {c : CExpr S} {o o' : ℕ} {e : CExpr S}, (o', e) ∈ leavesFrom c o →
    ∀ {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws e o' x y φ → RunJoins ws c o x y φ
  | .comp f g, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (runJoins_of_leafIn h hj)
      · exact Or.inr (Or.inl (runJoins_of_leafIn h hj))
  | .tensor f g, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (runJoins_of_leafIn h hj)
      · exact Or.inr (runJoins_of_leafIn h hj)
  | .occ _, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .read _, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .select _, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .table _ _ _, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .identity _, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .cup _, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .cap _, o, o', e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj

end Joins

section Steps

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws : WordProgram}

/-- **The two letters of a step lie on one run.** -/
theorem runLinked_of_stepJoins {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c : CExpr R₀.signature} {st : FlowStep}
    {x z : ℕ × ℕ} (h : StepJoins ws passes c st x z) : RunLinked ws c x z := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hx, hz⟩ := h
      obtain ⟨φ, hj⟩ := runJoins_of_compPairs ws c 0 (List.mem_of_getElem? hi) hx hz
      exact Relation.EqvGen.rel _ _ ⟨φ, hj⟩
  | cross o j =>
      obtain ⟨l, s, t, he, hj, -, rfl, rfl⟩ := h
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨false, runJoins_of_leafIn he ⟨j, hj, rfl, rfl, rfl⟩⟩)
  | read o =>
      obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := h
      · exact Relation.EqvGen.rel _ _ ⟨false, runJoins_of_leafIn ha ⟨rfl, rfl, rfl⟩⟩
      · exact Relation.EqvGen.rel _ _ ⟨false, runJoins_of_leafIn (freeSelects_sub _ _ _ ha)
          ⟨0, Nat.zero_lt_one, rfl, rfl, rfl⟩⟩

/-- **Letters joined by chains of steps lie on one run.** -/
theorem runLinked_of_eqvGen {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c : CExpr R₀.signature} {x y : ℕ × ℕ}
    (h : Relation.EqvGen (fun a b => ∃ st, StepJoins ws passes c st a b) x y) : RunLinked ws c x y := by
  induction h with
  | rel a b hab => obtain ⟨st, hs⟩ := hab; exact runLinked_of_stepJoins hs
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Steps

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Runs

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The letters of the runs of the letters off the colour wires carry no colour letter**, where the colour bit is
constant along the runs of `D⁺` and unset at the letters of the nodes off the colour wires at the occurrences on their
paths. -/
theorem colAt_of_labRun
    (hrun : ∀ x y, RunLinked (Record.tws Cat K r) (Record.plusD Cat K r) x y →
      colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x =
        colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) y)
    (hblock : ∀ Y x', x' ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p →
        colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0)
          (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x') p) = false)
    {x : ℕ × ℕ} (hx : Record.labRun Cat K r x) :
    colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false := by
  obtain ⟨Y, x', hx', p, hp, hl, hE⟩ := hx
  rw [hrun _ _ (runLinked_of_eqvGen hE)]
  exact hblock Y x' hx' p hp hl

end Runs

end SymPlGH.Paper.Decorations
