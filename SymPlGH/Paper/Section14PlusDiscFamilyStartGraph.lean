module

public import SymPlGH.Paper.Section14DiscLinkedBalance
public import SymPlGH.Paper.Section14PlusOneStartEnds
public import SymPlGH.Paper.Section14RecordPlusRunsChainSeedWalk

/-!
# No run holds three letters of local tensors (Lemma 14.36)

A chain of letters stays on one run, whatever crossings it is allowed (`disc_runLinked_of_chain`), and every table of
a disc with colour crossings has injective continuation (`ColTables.allDeg`); so no run of a disc over the record
program holds three distinct letters of local tensors (`disc_three_occ_false`, `disc_three_ends_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Chains

variable {L : ExactFieldPresentation} {R : RecordDatum L} {ws : WordProgram} {D : CExpr R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {x y : ℕ × ℕ}

/-- Each step is a join, read in the reverse direction at a crossing. -/
theorem disc_runLinked_of_step {st : FlowStep} (hs : StepJoins ws passes D st x y) :
    RunLinked ws D x y := by
  cases st with
  | band i k =>
    obtain ⟨T, Sr, hi, ha, hb⟩ := hs
    exact .rel _ _ (runJoins_of_compPairs ws D 0 (List.mem_of_getElem? hi) ha hb)
  | cross o j =>
    obtain ⟨l, s, t, he, hj, -, rfl, rfl⟩ := hs
    exact .symm _ _ (.rel _ _ ⟨false, runJoins_of_leaf ws D 0 he ⟨j, hj, rfl, rfl, rfl⟩⟩)
  | read o =>
    obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := hs
    · exact .rel _ _ ⟨false, runJoins_of_mem_leaf ws D 0 ha ⟨rfl, rfl, rfl⟩⟩
    · exact .rel _ _ ⟨false, runJoins_of_mem_leaf ws D 0 (freeSelects_sub D 0 _ ha)
        ⟨0, by simp, rfl, rfl, rfl⟩⟩

/-- A chain using any restriction on allowed crossings stays on one run. -/
theorem disc_runLinked_of_chain {s : List (FlowStep × Bool)} (hs : LetterChainOK ws passes D x s y) :
    RunLinked ws D x y := by
  induction s generalizing x with
  | nil =>
    rw [LetterChainOK] at hs
    subst y
    exact .refl _
  | cons st s ih =>
    rcases st with ⟨st, _ | _⟩
    · obtain ⟨w, hw, h⟩ := hs
      exact .trans _ _ _ (.symm _ _ (disc_runLinked_of_step hw)) (ih h)
    · obtain ⟨w, hw, h⟩ := hs
      exact .trans _ _ _ (disc_runLinked_of_step hw) (ih h)

end Chains

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {D : CExpr P.R.signature}

/-- Every table in a disc with colour crossings has injective continuation. -/
theorem ColTablesAt.allDeg {o : ℕ} (h : ColTablesAt Cat ws D o) : AllDeg (Cat.plusProgram ws) D := by
  induction D generalizing o with
  | comp _ _ ih₁ ih₂ => exact ⟨ih₁ h.comp_left, ih₂ h.comp_right⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨ih₁ h.tensor_left, ih₂ h.tensor_right⟩
  | table l s t => exact goodTable_deg (h o l s t (by simp [leavesFrom])).goodTable
  | _ => trivial

theorem ColTables.allDeg (h : ColTables Cat ws D) : AllDeg (Cat.plusProgram ws) D :=
  ColTablesAt.allDeg ((colTables_iff D).mp h)

/-- A component with one-to-one continuations has at most two distinct letters of local tensors. -/
theorem disc_three_occ_false {n : ℕ} {S : CouponSignature n} {c : CExpr S}
    (hd : AllDeg ws c) {x y z : ℕ × ℕ}
    (hx : ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom c 0)
    (hy : ∃ k, (y.1, CExpr.occ k) ∈ leavesFrom c 0)
    (hz : ∃ k, (z.1, CExpr.occ k) ∈ leavesFrom c 0)
    (hxy : RunLinked ws c x y) (hxz : RunLinked ws c x z)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) : False := by
  let J := joinsL ws c 0
  let U := insert x (J.map Prod.fst ++ J.map Prod.snd).toFinset
  have hU : ∀ v, Relation.ReflTransGen (JoinAdj J) x v → v ∈ U := by
    intro v hv
    cases hv with
    | refl => exact Finset.mem_insert_self _ _
    | tail _ h => exact Finset.mem_insert_of_mem (mem_ends_of_adj (joinAdj_symm h))
  have h₂ (v : ℕ × ℕ) : AtMostTwoNbrs (JoinAdj J) v :=
    fun _ _ _ h₁ h₂ h₃ => nbrs_le_two ws hd (o := 0) h₁ h₂ h₃
  have h₁ (v : ℕ × ℕ) (hv : ∃ k, (v.1, CExpr.occ k) ∈ leavesFrom c 0) :
      AtMostOneNbr (JoinAdj J) v :=
    fun _ _ h h' => occ_nbrs_le_one ws hv h h'
  exact three_ends_false (R := JoinAdj J) (fun _ _ => joinAdj_symm) U hU
    (fun v _ => h₂ v) .refl (runLinked_reach ws hxy) (runLinked_reach ws hxz)
    nxy nxz nyz (h₁ _ hx) (h₁ _ hy) (h₁ _ hz)

/-- For an arbitrary disc over the record program, three distinct occurrence letters
cannot be on the same run. -/
theorem disc_three_ends_false {r : Record} (hx : ColTables Cat r.program D)
    {x y z : ℕ × ℕ} {kx ky kz : Fin P.R.signature.coupons}
    (ho₁ : (x.1, CExpr.occ kx) ∈ leavesFrom D 0)
    (ho₂ : (y.1, CExpr.occ ky) ∈ leavesFrom D 0)
    (ho₃ : (z.1, CExpr.occ kz) ∈ leavesFrom D 0)
    (hxy : RunLinked (Cat.plusProgram r.program) D x y)
    (hxz : RunLinked (Cat.plusProgram r.program) D x z)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) : False :=
  disc_three_occ_false hx.allDeg ⟨_, ho₁⟩ ⟨_, ho₂⟩ ⟨_, ho₃⟩ hxy hxz nxy nxz nyz

end SymPlGH.Paper.Section14Composite
