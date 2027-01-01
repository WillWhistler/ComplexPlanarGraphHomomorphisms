module

public import SymPlGH.Paper.Section14PlusDiscFamilyFoldOwn

/-!
# The capped fold where the program of a node is right at good nodes only (Lemma 14.36)

Where the program of a node prints the tokens of its symbolic parts at the good nodes only (`StepProgSpecOn`), the
own part of the good nodes of a record is still polynomial in the size of the context (`ownOfStepP_on`,
`discOwn_poly_on`), and the capped fold prints the symbolic parts of all nodes wherever the marked nodes are good
(`discFoldP_exists_cap_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P)) (Good : SDiscCtx → ℕ → ENode → Prop)

/-- **The own part of a good node of a record is polynomial in the size of the context**, where a program prints the
parts of the good nodes. -/
theorem ownOfStepP_on (hspec : ∀ e, StepProgSpecOn Cat legOf sstep Good stepP e) :
    ∃ A B : ℕ, ∀ (c : SDiscCtx) (i : ℕ) (e : ENode), Good c i e → c.Sound Cat → c.1.exprs[i]? = some e →
      ownD Cat legOf sstep c i e ≤ A * (sctxBits.size c + 1) ^ B := by
  obtain ⟨C, d, hb⟩ := stepP.outputSize
  set s0 := (tokPartsBits P).size ((dummyParts (P := P)).toks Cat []) with hs0d
  refine ⟨C * (16 * (s0 + 6)) ^ d, d, ?_⟩
  intro c i e hg hc he
  set sl := List.replicate c.2.1.length (dummyParts (P := P)) with hsld
  have hrun := hspec e c sl i hc hg
  have hsenv : (fun j => sl.getD j sNone) = senvL c := funext (getD_replicate_dummy c)
  rw [hsenv] at hrun
  have h1 : ownD Cat legOf sstep c i e ≤
      (tokPartsBits P).size (stepP.run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c)) := by
    rw [hrun]; exact parts_le_toks Cat c.1.program _
  refine le_trans h1 (le_trans (hb _) ?_)
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have hs0 : ∀ x ∈ sl.map (SNodeParts.toks Cat c.1.program), (tokPartsBits P).size x ≤ s0 := by
    intro x hx
    simp only [hsld, List.map_replicate, List.mem_replicate] at hx
    rw [hx.2]; rfl
  have hsl := lsize_le_of_forall (tokPartsBits P) s0 _ hs0
  have hlen : (sl.map (SNodeParts.toks Cat c.1.program)).length = c.2.1.length := by simp [hsld]
  rw [hlen] at hsl
  have hi := addr_size_le c.1 i e he
  have hE := node_size_le c.1 i e he
  have hC := ctx_size_ge c
  have hx : (sinBits P).size (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) + 1 ≤
      16 * (s0 + 6) * (sctxBits.size c + 1) := by
    simp only [sinBits]
    rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size]
    dsimp only
    have hL : c.2.1.length ≤ sctxBits.size c := by omega
    have hmul : c.2.1.length * (s0 + 1) ≤ sctxBits.size c * (s0 + 1) := Nat.mul_le_mul_right _ hL
    have hexp : 16 * (s0 + 6) * (sctxBits.size c + 1) =
        16 * (sctxBits.size c * (s0 + 1)) + 80 * sctxBits.size c + 16 * s0 + 96 := by ring
    refine le_trans ?_ hexp.symm.le
    generalize c.2.1.length * (s0 + 1) = p at hsl hmul
    generalize sctxBits.size c * (s0 + 1) = q at hmul ⊢
    omega
  calc ((sinBits P).size (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) + 1) ^ d
      ≤ (16 * (s0 + 6) * (sctxBits.size c + 1)) ^ d := Nat.pow_le_pow_left hx d
    _ = (16 * (s0 + 6)) ^ d * (sctxBits.size c + 1) ^ d := by rw [Nat.mul_pow]

variable (expansion : Program Record WordProgram recordData programBits)

theorem discOwn_poly_on (hstep : ∀ e, StepProgSpecOn Cat legOf sstep Good stepP e)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program) :
    ∃ C d : ℕ, ∀ (c : SDiscCtx) (i : ℕ) (e : ENode), Good c i e → c.Sound Cat → c.1.exprs[i]? = some e →
      discOwn Cat legOf sstep c i e ≤ C * (sctxBits.size c + 1) ^ d := by
  obtain ⟨A, b, hA⟩ := ownOfStepP_on Cat legOf sstep stepP Good hstep
  obtain ⟨U, k, hU⟩ := placeCupBudget_poly Cat expansion hW
  refine ⟨A + U, max b k, ?_⟩
  intro c i e hg hc he
  rw [discOwn, Nat.add_mul]
  exact Nat.add_le_add
    ((hA c i e hg hc he).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hU c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

/-- **The capped fold prints the symbolic parts of all nodes** wherever the marked nodes are nodes of the record and
good, and their references are distinct. -/
theorem discFoldP_exists_cap_on (hstep : ∀ e, StepProgSpecOn Cat legOf sstep Good stepP e)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hcount : ∀ e, StepCountSpec Cat legOf sstep (discOwn Cat legOf sstep) e) :
    ∃ C d : ℕ, ∀ (c : SDiscCtx), c.Sound Cat → ∀ xs : List (Bool × ℕ × ENode),
      (xs.flatMap discUsedRefs).Nodup →
      (∀ x ∈ xs, x.1 = true → c.1.exprs[x.2.1]? = some x.2.2) →
      (∀ x ∈ xs, x.1 = true → Good c x.2.1 x.2.2) →
      (discFoldP stepP C d).run (xs.map fun x => (x, c)) =
        (sFoldM legOf sstep c xs).map (SNodeParts.toks Cat c.1.program) := by
  obtain ⟨C, d, h⟩ := discOwn_poly_on Cat legOf sstep stepP Good expansion hstep hW
  refine ⟨discTableC C, discTableD d, ?_⟩
  intro c hc xs hn he hg
  apply discFoldP_run_on Good hstep _ _ c hc xs hg
  exact sFoldM_hbound Cat legOf sstep _ hcount C d c hc xs hn
    (fun x hx hm => h c _ _ (hg x hx hm) hc (he x hx hm))

end SymPlGH.Paper.Section14Record
