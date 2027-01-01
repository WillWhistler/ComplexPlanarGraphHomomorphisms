module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlacePoly
public import SymPlGH.Paper.Section14PlusDiscFamilyFoldBound
public import SymPlGH.Paper.Section14PlusDiscFamilyOwn

/-! A common per-node allowance and a cap for every prefix of the disc table (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)

/-- One common contribution for the step dispatch. -/
def discOwn (c : SDiscCtx) (i : ℕ) (e : ENode) : ℕ :=
  ownD Cat legOf sstep c i e + (placeCupBudget Cat c.1.program c.2.2.1 + 128)

theorem discOwn_base (c : SDiscCtx) (i : ℕ) (e : ENode) :
    ownD Cat legOf sstep c i e ≤ discOwn Cat legOf sstep c i e := Nat.le_add_right _ _

theorem discOwn_const (c : SDiscCtx) (i : ℕ) (e : ENode) :
    128 ≤ discOwn Cat legOf sstep c i e := by unfold discOwn; omega

theorem discOwn_place (c : SDiscCtx) (i : ℕ) (e : ENode) :
    placeCupBudget Cat c.1.program c.2.2.1 ≤ discOwn Cat legOf sstep c i e := by unfold discOwn; omega

theorem StepCountSpec.enlarge {Cat : PlusCatalogue P}
    {legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {sstep : SStep P}
    {a b : SDiscCtx → ℕ → ENode → ℕ} {e : ENode}
    (h : StepCountSpec Cat legOf sstep a e)
    (hab : ∀ (c : SDiscCtx) (i : ℕ), c.Sound Cat → a c i e ≤ b c i e) :
    StepCountSpec Cat legOf sstep b e := by
  intro c env i hc
  obtain ⟨hu,hv,hw⟩ := h c env i hc
  have hh := hab c i hc
  exact ⟨hu.trans (Nat.add_le_add_right hh _), hv.trans (Nat.add_le_add_right hh _),
    hw.trans (Nat.add_le_add_right hh _)⟩

theorem StepCountSpec.discOwn_of_base {Cat : PlusCatalogue P}
    {legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {sstep : SStep P} {e : ENode}
    (h : StepCountSpec Cat legOf sstep (ownD Cat legOf sstep) e) :
    StepCountSpec Cat legOf sstep (discOwn Cat legOf sstep) e :=
  h.enlarge (fun c i _ => discOwn_base Cat legOf sstep c i e)

variable (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P))
    (expansion : Program Record WordProgram recordData programBits)

theorem discOwn_poly (hstep : ∀ e, StepProgSpec Cat legOf sstep stepP e)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program) :
    ∃ C d : ℕ, ∀ (c : SDiscCtx) (i : ℕ) (e : ENode), c.Sound Cat → c.1.exprs[i]? = some e →
      discOwn Cat legOf sstep c i e ≤ C * (sctxBits.size c + 1) ^ d := by
  obtain ⟨A,b,hA⟩ := ownOfStepP Cat legOf sstep stepP (fun _ => True) (fun e _ => hstep e)
  obtain ⟨U,k,hU⟩ := placeCupBudget_poly Cat expansion hW
  refine ⟨A + U, max b k, ?_⟩
  intro c i e hc he
  rw [discOwn, Nat.add_mul]
  exact Nat.add_le_add
    ((hA c i e trivial hc he).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hU c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))


/-- Once the per-node programs and size estimates are proved, the fold
has a uniform cap for all marked lists without repeated references. -/
theorem discFoldP_exists_cap (hstep : ∀ e, StepProgSpec Cat legOf sstep stepP e)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hcount : ∀ e, StepCountSpec Cat legOf sstep (discOwn Cat legOf sstep) e) :
    ∃ C d : ℕ, ∀ (c : SDiscCtx), c.Sound Cat → ∀ xs : List (Bool × ℕ × ENode),
      (xs.flatMap discUsedRefs).Nodup →
      (∀ x ∈ xs, x.1 = true → c.1.exprs[x.2.1]? = some x.2.2) →
      (discFoldP stepP C d).run (xs.map fun x => (x, c)) =
        (sFoldM legOf sstep c xs).map (SNodeParts.toks Cat c.1.program) := by
  obtain ⟨C,d,h⟩ := discOwn_poly Cat legOf sstep stepP expansion hstep hW
  refine ⟨discTableC C, discTableD d, ?_⟩
  intro c hc xs hn he
  apply discFoldP_run hstep _ _ c hc xs
  exact sFoldM_hbound Cat legOf sstep _ hcount C d c hc xs hn
    (fun x hx hm => h c _ _ hc (he x hx hm))


end SymPlGH.Paper.Section14Record
