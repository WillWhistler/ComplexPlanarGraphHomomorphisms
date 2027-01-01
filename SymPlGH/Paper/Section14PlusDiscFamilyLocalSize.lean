module

public import SymPlGH.Paper.Section14PlusDiscFamilyPeak
public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled

/-! Bounding the source and the local expressions of a port simultaneously (Lemma 14.36). -/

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


/-- The full expression list and the source together fit the old port.
Each atom already records both its expression and its source. -/
theorem port_source_locals_le : ∀ t : STerm P,
    4 * swBits.size (t.src (sKinds (P := P))) +
    2 * (listBitEncoding (compressBits (S := P.R.signature))).size (sTermLocals t) ≤
    paySum (some (Term.stoks (P := P) t))
  | .atom a => by
    rw [Term.src, sTermLocals, Term.stoks]
    change 4 * swBits.size a.src + _ ≤ (dtokBits P).size (zeroLen (9, [], some a, [], 0)) + 0
    rw [zeroLen_tag_size, optionBitEncoding_size_some, spieceBits, injBits_size, SPiece.fields]
    split <;> cases a.expr <;>
      simp only [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none,
        Option.toList_some, Option.toList_none, listBitEncoding_size_cons', lsize_nil] <;> omega
  | .ident w => by
    rw [Term.src, sTermLocals, Term.stoks]
    change _ ≤ (dtokBits P).size (zeroLen (10, [w], none, [], 0)) + 0
    simp only [zeroLen_tag_size, listBitEncoding_size_cons', lsize_nil]
    omega
  | .comp f g => by
    have hf := port_source_locals_le f
    have hg := port_source_locals_le g
    have hl := lsize_append_le (compressBits (S := P.R.signature)) (sTermLocals f) (sTermLocals g)
    simp only [Term.src, sTermLocals, Term.stoks, paySum, Option.getD_some,
      List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hf hg ⊢
    omega
  | .tensor f g => by
    have hf := port_source_locals_le f
    have hg := port_source_locals_le g
    have hl := lsize_append_le (compressBits (S := P.R.signature)) (sTermLocals f) (sTermLocals g)
    have hw : swBits.size (f.src (sKinds (P := P)) ++ g.src (sKinds (P := P))) ≤
        swBits.size (f.src (sKinds (P := P))) + swBits.size (g.src (sKinds (P := P))) :=
      lsize_append_le sitemBits _ _
    simp only [Term.src, sTermLocals, Term.stoks, paySum, Option.getD_some,
      List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hf hg ⊢
    omega

theorem headLocal_peak (t : STerm P) (j : ℕ) :
    (dtokBits P).size (zeroLen (1, [t.src (sKinds (P := P))], none, sTermLocals t, j)) ≤
      128 + paySum (some (Term.stoks (P := P) t)) := by
  have h := port_source_locals_le t
  have ht := peakTags
  simp only [zeroLen_tag_size, listBitEncoding_size_cons', lsize_nil, optionBitEncoding_size_none]
  omega

theorem sCompParts_bounds (a b : SNodeParts P) :
    partsCount Cat ws (sCompParts a b) ≤ 128 + partsCount Cat ws a + partsCount Cat ws b ∧
    partsPort (sCompParts a b) = 0 ∧
    partsPay Cat ws (sCompParts a b) ≤ 128 + partsPort a + partsPay Cat ws b := by
  unfold sCompParts
  cases ha : a.port with
  | none => exact ⟨Nat.zero_le _, rfl, Nat.zero_le _⟩
  | some t =>
    cases hb : b.body with
    | none => exact ⟨Nat.zero_le _, rfl, Nat.zero_le _⟩
    | some r =>
      dsimp only
      split
      · have hl := headLocal_peak t (sBodyFrontLen Cat ws r)
        have hm := peakTokens_le_sum (P := P) (Term.stoks t)
        have ht := peakTags
        refine ⟨?_, rfl, ?_⟩
        · simp only [sDiscParts, partsCount, ha, hb, tokCount, Option.map_some, Option.map_none,
            Option.getD_some, Option.getD_none, Disc.stoks, Body.stoks, List.length_append, List.length_cons,
            List.length_nil]
          omega
        · have hn : payMax (P := P) none = 0 := rfl
          have hs (ts : List (DTok P)) : payMax (some ts) = peakTokens ts := rfl
          simp only [sDiscParts, partsPay, partsPort, ha, hb, Option.map_some, Option.map_none, hn, hs,
            Disc.stoks, Body.stoks, peakTokens_cons, peakTokens_append, peakTokens_nil]
          have he (a : ℕ) (j : ℕ) (h : NB.size a ≤ 20) :
              (dtokBits P).size (zeroLen (a, [], none, [], j)) ≤ 128 := by
            simp only [zeroLen_tag_size, lsize_nil, optionBitEncoding_size_none]
            omega
          have h₆ := he 6 0 (by decide)
          have h₇ := he 7 0 (by decide)
          omega
      · exact ⟨Nat.zero_le _, rfl, Nat.zero_le _⟩

theorem sApplyStepP_countSpec (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (own : SDiscCtx → ℕ → ENode → ℕ) (m a : ℕ)
    (ho : ∀ (c : SDiscCtx) (i : ℕ), c.Sound Cat → 128 ≤ own c i (.apply m a)) :
    StepCountSpec Cat legOf (sNodeParts Cat K) own (.apply m a) := by
  intro c senv i hc
  obtain ⟨hc₁, h₀, hc₂⟩ := sCompParts_bounds Cat c.1.program (senv a) (senv m)
  have hb := ho c i hc
  simp only [sNodeParts, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega


end SymPlGH.Paper.Section14Record
