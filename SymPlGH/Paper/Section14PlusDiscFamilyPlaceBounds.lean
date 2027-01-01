module

public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled
public import SymPlGH.Paper.Section14PlusDiscFamilyInsertPay
public import SymPlGH.Paper.Section14PlusDiscFamilyBlockBudget

/-! Bounds on token sizes for symbolic insertion of a cup in Lemma 14.36. -/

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


/-- A budget uniform in the address, the cut and the incoming parts. -/
def placeCupBudget (G : List ℕ) : ℕ :=
  let k := 1 + ws.length * (2 * G.length)
  100 + 5 * k + (k + 1) * insertAllowance Cat ws (8 * programBits.size (Cat.plusProgram ws) + 24)

private theorem placeCupBudget_le (p : ℕ) (G : List ℕ) :
    let I := insertAllowance Cat ws (8 * programBits.size (Cat.plusProgram ws) + 24)
    100 ≤ placeCupBudget Cat ws G ∧
    5 * (sCupBlocks Cat ws p G).length + 2 ≤ placeCupBudget Cat ws G ∧
    (sCupBlocks Cat ws p G).length * I ≤ placeCupBudget Cat ws G ∧
    I ≤ placeCupBudget Cat ws G := by
  dsimp only [placeCupBudget]
  have h := sCupBlocks_length_le Cat ws p G
  have hh := Nat.mul_le_mul_right (insertAllowance Cat ws (8 * programBits.size (Cat.plusProgram ws) + 24)) h
  simp only [Nat.add_mul, one_mul] at hh ⊢
  omega

private theorem placeDiscBounds (d : Option (SDisc P)) (n p : ℕ) (G : List ℕ) :
    let d' := d.map fun a => sInsertCups Cat ws a n (sCupBlocks Cat ws p G)
    let b' := d'.map fun a => Body.disc a .nil
    let B := placeCupBudget Cat ws G
    let C := tokCount (d.map (Disc.stoks Cat ws))
    let M := payMax (d.map (Disc.stoks Cat ws))
    tokCount (d'.map (Disc.stoks Cat ws)) ≤ B + C ∧
    tokCount (b'.map (Body.stoks Cat ws)) ≤ B + C ∧
    payMax (d'.map (Disc.stoks Cat ws)) ≤ B + M ∧
    payMax (b'.map (Body.stoks Cat ws)) ≤ B + M := by
  cases d with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some d =>
    have h := placeCupBudget_le Cat ws p G
    have hc := sInsertCups_count Cat ws d n (sCupBlocks Cat ws p G)
    have hm := sInsertCups_peak Cat ws d n (sCupBlocks Cat ws p G) _
      (fun _ hx => sCupBlocks_size_le Cat ws p G hx)
    have ha := peakTags
    dsimp only [Option.map_some]
    simp only [tokCount, Option.map_some, Option.getD_some]
    change _ ∧ _ ∧ peakTokens _ ≤ _ + peakTokens _ ∧ peakTokens _ ≤ _ + peakTokens _
    simp only [Body.stoks, peakTokens_cons, peakTokens_append, peakTokens_nil, zeroLen_tag_size,
      optionBitEncoding_size_none, lsize_nil, List.length_cons, List.length_append, List.length_nil]
    omega

private theorem placePortBounds (t : Option (STerm P)) (n p : ℕ) (G : List ℕ) :
    let t' := t.bind fun a => sPortCup Cat ws a n (sNodeW Cat ws p)
    let toks := t'.map (Term.stoks (P := P))
    tokCount toks ≤ placeCupBudget Cat ws G ∧
    paySum toks ≤ placeCupBudget Cat ws G + paySum (t.map (Term.stoks (P := P))) ∧
    payMax toks ≤ placeCupBudget Cat ws G + paySum (t.map (Term.stoks (P := P))) := by
  have hm (ts : Option (List (DTok P))) : payMax ts ≤ paySum ts := by
    cases ts with
    | none => exact le_rfl
    | some ts => exact peakTokens_le_sum ts
  cases t with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some t =>
    have hs : swBits.size (sNodeW Cat ws p) ≤ 8 * programBits.size (Cat.plusProgram ws) + 24 :=
      sNodePort_size_le Cat ws p false
    have h := placeCupBudget_le Cat ws p G
    have hc := sPortCup_count Cat ws t n (sNodeW Cat ws p)
    have hp := sPortCup_pay Cat ws t n (sNodeW Cat ws p) (splitAllowance Cat ws)
      (fun w => splitAllowance_le Cat ws w n)
    have hB := h.2.2.2
    unfold insertAllowance at hB
    dsimp only [Option.bind_some, Option.map_some]
    refine ⟨by omega, ?_, (hm _).trans ?_⟩ <;> omega

/-- The count, port and maximum bounds for the actual node step. -/
theorem sNodeParts_placeCup_countSpec (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (own : SDiscCtx → ℕ → ENode → ℕ) (p a n : ℕ)
    (ho : ∀ (c : SDiscCtx) (i : ℕ), c.Sound Cat →
      placeCupBudget Cat c.1.program c.2.2.1 ≤ own c i (.placeCup p a n)) :
    StepCountSpec Cat legOf (sNodeParts Cat K) own (.placeCup p a n) := by
  intro c senv i hc
  have h := ho c i hc
  simp only [sNodeParts, sPlaceCupParts, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  split
  · rename_i cr _
    let j := sWLen Cat c.1.program (Cat.ports c.1.program cr.1)
    have hd := placeDiscBounds Cat c.1.program (senv a).disc j p c.2.2.1
    have ht := placePortBounds Cat c.1.program (senv a).port j p c.2.2.1
    simp only [Option.map_map, Function.comp_def, j] at hd ht
    simp only [partsCount, partsPay, partsPort, Option.map_map, Function.comp_def]
    omega
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩


end SymPlGH.Paper.Section14Record
