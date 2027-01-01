module

public import SymPlGH.Paper.Section14RecordPlusRunsSimOcc
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs

/-!
# The occurrence letters of a simulation

The clause of a simulation of the occurrences about the occurrence letters alone (`OccRel`): every occurrence letter of
the letter `p` of a node in `A` is no new letter and lies on the run of the image of an occurrence letter of `p` in `B`
which is no new letter. It passes to juxtapositions and composites (`OccRel.tensor`, `OccRel.comp`), and composes
with the weaker clause for the occurrence letters away from the new letters (`OccRelW`, `OccRel.trans`). A simulation
of the occurrences gives it (`OccSim.occRel`), and so do the runs of a stored form, for the leaves of the program other
than the shared ones (`FormRunsX.occRel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Rel

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **The occurrence letters of `A` go to occurrence letters of `B`**, away from the new letters. -/
def OccRel (W : WordProgram) (A B : CExpr S) (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) (addr : ℕ → ℕ)
    (GO : ℕ → Prop) : Prop :=
  ∀ q, GO q → ∀ p x, OccLetter W A (addr q) p x →
    ¬ NA x ∧ ∃ y, OccLetter W B (addr q) p y ∧ ¬ NB y ∧ LinkedAt W B 0 y (back x)

/-- **The occurrence letters of `A` away from the new letters go to occurrence letters of `B`.** -/
def OccRelW (W : WordProgram) (A B : CExpr S) (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) (addr : ℕ → ℕ)
    (GO : ℕ → Prop) : Prop :=
  ∀ q, GO q → ∀ p x, OccLetter W A (addr q) p x → ¬ NA x →
    ∃ y, OccLetter W B (addr q) p y ∧ ¬ NB y ∧ LinkedAt W B 0 y (back x)

variable {A B C A₁ A₂ B₁ B₂ : CExpr S} {back b₁ b₂ : ℕ × ℕ → ℕ × ℕ} {NA NB NC NA₁ NA₂ NB₁ NB₂ : ℕ × ℕ → Prop}
  {addr : ℕ → ℕ} {GO GO' GB : ℕ → Prop} {bB bF : ℕ → OccBlock → OccBlock}

theorem OccSim.occRel (h : OccSim W A B back NA NB addr GO GB bB bF) : OccRel W A B back NA NB addr GO :=
  fun q hq p x hx => by
    obtain ⟨hn, y, hy, hl⟩ := h.occ q hq p x hx
    exact ⟨hn, y, hy, h.occNewB q hq p y hy, hl⟩

theorem OccSim.monoGO (h : OccSim W A B back NA NB addr GO GB bB bF) (hG : ∀ q, GO' q → GO q) :
    OccSim W A B back NA NB addr GO' GB bB bF :=
  ⟨fun q hq => h.occ q (hG q hq), fun q hq => h.occNewB q (hG q hq), h.block, h.step, h.backFwd, h.tgtBlock,
    h.srcBlock⟩

theorem OccRel.mono (h : OccRel W A B back NA NB addr GO) (hG : ∀ q, GO' q → GO q) :
    OccRel W A B back NA NB addr GO' := fun q hq => h q (hG q hq)

theorem OccRel.refl (A : CExpr S) (addr : ℕ → ℕ) (GO : ℕ → Prop) :
    OccRel W A A id (fun _ => False) (fun _ => False) addr GO :=
  fun _ _ _ x hx => ⟨id, x, hx, id, Relation.EqvGen.refl _⟩

theorem OccRel.tensor (h₁ : OccRel W A₁ B₁ b₁ NA₁ NB₁ addr GO) (h₂ : OccRel W A₂ B₂ b₂ NA₂ NB₂ addr GO) :
    OccRel W (.tensor A₁ A₂) (.tensor B₁ B₂) (backC (leafCount A₁) (leafCount B₁) b₁ b₂)
      (newC (leafCount A₁) NA₁ NA₂) (newC (leafCount B₁) NB₁ NB₂) addr GO := by
  intro q hq p x hx
  rcases occLetter_tensor0 hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
  · obtain ⟨hn, y, hy, hny, hly⟩ := h₁ q hq p x hx
    have hyl : y.1 < leafCount B₁ := by
      have := letterAt_range (runLetter_of_occ W (addr q) B₁ p y hy); simpa using this.2
    refine ⟨by rw [newC_lt hl]; exact hn, y, occLetter_tensor_left0 hy, by rw [newC_lt hyl]; exact hny, ?_⟩
    rw [backC_lt hl]; exact hly.tensor_left
  · obtain ⟨hn, y, hy, hny, hly⟩ := h₂ q hq p _ hx
    refine ⟨by rw [← shiftL_unshiftL hl, newC_shift]; exact hn, shiftL (leafCount B₁) y, occLetter_tensor_right0 hy,
      by rw [newC_shift]; exact hny, ?_⟩
    rw [← shiftL_unshiftL hl, backC_shift]; exact linkedAt_tensor_right0 hly

theorem OccRel.comp (h₁ : OccRel W A₁ B₁ b₁ NA₁ NB₁ addr GO) (h₂ : OccRel W A₂ B₂ b₂ NA₂ NB₂ addr GO) :
    OccRel W (.comp A₁ A₂) (.comp B₁ B₂) (backC (leafCount A₁) (leafCount B₁) b₁ b₂)
      (newC (leafCount A₁) NA₁ NA₂) (newC (leafCount B₁) NB₁ NB₂) addr GO := by
  intro q hq p x hx
  rcases occLetter_comp0 hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
  · obtain ⟨hn, y, hy, hny, hly⟩ := h₁ q hq p x hx
    have hyl : y.1 < leafCount B₁ := by
      have := letterAt_range (runLetter_of_occ W (addr q) B₁ p y hy); simpa using this.2
    refine ⟨by rw [newC_lt hl]; exact hn, y, occLetter_comp_left0 hy, by rw [newC_lt hyl]; exact hny, ?_⟩
    rw [backC_lt hl]; exact hly.comp_left
  · obtain ⟨hn, y, hy, hny, hly⟩ := h₂ q hq p _ hx
    refine ⟨by rw [← shiftL_unshiftL hl, newC_shift]; exact hn, shiftL (leafCount B₁) y, occLetter_comp_right0 hy,
      by rw [newC_shift]; exact hny, ?_⟩
    rw [← shiftL_unshiftL hl, backC_shift]; exact linkedAt_comp_right0 hly

theorem OccRel.trans (h₁ : OccRel W A B b₁ NA NB addr GO) (h₂ : OccRelW W B C b₂ NB NC addr GO)
    (hR : RunSim W B C b₂ NB NC) : OccRel W A C (b₂ ∘ b₁) NA NC addr GO := by
  intro q hq p x hx
  obtain ⟨hn, y, hy, hny, hly⟩ := h₁ q hq p x hx
  obtain ⟨z, hz, hnz, hlz⟩ := h₂ q hq p y hy hny
  exact ⟨hn, z, hz, hnz, hlz.trans' (hR.linkBack hly hny)⟩

theorem OccRel.weak (h : OccRel W A B back NA NB addr GO) : OccRelW W A B back NA NB addr GO :=
  fun q hq p x hx _ => (h q hq p x hx).2

end Rel

section Forms

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The occurrence letters of the map of a stored form** at the leaves of the program other than the shared ones go
to those of its node. -/
theorem FormRunsX.occRel {r : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) :
    OccRel (Cat.plusProgram r.program) Em Ec back NewM NewC (Cat.flatAddr r.program)
      (fun q => IsProgLeaf r.program q ∧ ¬ Record.SharedLeaf K r q) := by
  intro q hq p x hx
  obtain ⟨hn, y, hy, hly⟩ := X.occ q p x hq.1 hq.2 hx
  have hxL : RunLetter (Cat.plusProgram r.program) Em x := runLetter_of_occ _ _ _ p x hx
  have hbn := (X.letter x hxL hn).2
  exact ⟨hn, y, hy, fun hy' => hbn (X.newClosedC y (back x) hly hy'), hly⟩

end Forms

end SymPlGH.Paper.Section14Record
