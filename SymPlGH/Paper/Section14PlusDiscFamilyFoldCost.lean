module

public import SymPlGH.Paper.Section14PlusDiscFamilyLinearUse

/-! Charging marked references once in the table of symbolic discs (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- References consumed by a marked step. -/
def discUsedRefs (x : Bool × (ℕ × ENode)) : List ℕ := if x.1 then x.2.2.refs else []

/-- Reserve one copy of the local tensor per remaining step. Making a
local token can then spend one copy without multiplying the estimate. -/
def discCharge (k : ℕ) (s : SNodeParts P) : ℕ :=
  partsCount Cat ws s + partsPay Cat ws s + k * partsPort s

theorem discCharge_step (c : SDiscCtx) (hc : c.Sound Cat)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (sstep : SStep P) (own : SDiscCtx → ℕ → ENode → ℕ)
    (senv : ℕ → SNodeParts P) (i : ℕ) (e : ENode)
    (hspec : StepCountSpec Cat legOf sstep own e) (k : ℕ) :
    discCharge Cat c.1.program k (sstep c.1.program (legOf c.1) c.legs c.2.2.1 senv i e) ≤
      (k + 2) * own c i e + (e.refs.map fun j => discCharge Cat c.1.program (k + 1) (senv j)).sum := by
  obtain ⟨hc₁, h₁, hc₂⟩ := hspec c senv i hc
  have h₃ := Nat.mul_le_mul_left k h₁
  rw [Nat.mul_add] at h₃
  rw [List.sum_map_add] at hc₂
  simp only [discCharge, List.sum_map_add, List.sum_map_mul_left, Nat.add_mul, one_mul]
  omega

theorem discCharge_none (k : ℕ) : discCharge Cat ws k sNone = 0 := by
  change 0 + 0 + k * 0 = 0
  simp

variable (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (sstep : SStep P) (own : SDiscCtx → ℕ → ENode → ℕ)

/-- The two token bounds for every row, including earlier rows whose
references have already been consumed. -/
theorem sFoldM_cost (hspec : ∀ e, StepCountSpec Cat legOf sstep own e)
    (c : SDiscCtx) (hc : c.Sound Cat) (xs : List (Bool × (ℕ × ENode)))
    (hd : (xs.flatMap discUsedRefs).Nodup) (B : ℕ)
    (hown : ∀ x ∈ xs, x.1 = true → own c x.2.1 x.2.2 ≤ B) :
    ∀ s ∈ sFoldM legOf sstep c xs,
      partsCount Cat c.1.program s + partsPay Cat c.1.program s ≤ xs.length * ((xs.length + 2) * B) := by
  let step (acc : List (SNodeParts P)) (x : Bool × ℕ × ENode) :=
    if x.1 then sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => acc.getD j sNone)
      x.2.1 x.2.2 else sNone
  have hm (k : ℕ) (s : SNodeParts P) :
      discCharge Cat c.1.program k s ≤ discCharge Cat c.1.program (k + 1) s := by
    simp only [discCharge, Nat.succ_mul]
    omega
  have hs (x : Bool × ℕ × ENode) (hx : x ∈ xs) (l : List (SNodeParts P)) (k : ℕ) (hk : k < xs.length) :
      discCharge Cat c.1.program k (step l x) ≤ (xs.length + 2) * B +
        ((discUsedRefs x).map fun j => discCharge Cat c.1.program (k + 1) (l.getD j sNone)).sum := by
    by_cases h : x.1 = true
    · simp only [step, discUsedRefs, h, ↓reduceIte]
      exact (discCharge_step Cat c hc legOf sstep own (fun j => l.getD j sNone) _ _ (hspec _) k).trans
        (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (hown x hx h)) _)
    · simp [step, h, discCharge_none]
  have hz : (((xs.flatMap discUsedRefs).map fun j =>
      discCharge Cat c.1.program xs.length (([] : List (SNodeParts P)).getD j sNone)).sum) ≤ 0 := by
    simp [discCharge_none]
  have h := snocFold_linear_use step discUsedRefs sNone (discCharge Cat c.1.program) hm _ xs hd hs [] 0
    (by simp) hz
  simpa only [discCharge, zero_mul, Nat.add_zero, Nat.zero_add, step, sFoldM] using h


end SymPlGH.Paper.Section14Record
