module

public import SymPlGH.Paper.Section14PlusDiscFamilyLocalSize
public import SymPlGH.Paper.Section14PlusDiscFamilyOwn

/-!
# The size of the parts of a node that composes two nodes (Lemma 14.36)

The parts of a composite of two nodes are either the disc of the first node (`sDiscParts_bounds`) or the composite of
the two nodes (`sCompParts_bounds`); in both cases the number of their tokens, the size of the local tensor in their
port and their largest token are at most a constant and the measures of the parts of the two nodes
(`sRegroupParts_bounds`, `sMcompStepP_countSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The parts of a disc of the parts of a node** are at most a constant and the measures of the parts. -/
theorem sDiscParts_bounds (a : SNodeParts P) (Δ : SDisc P) (hd : a.disc = some Δ) :
    partsCount Cat ws (sDiscParts Δ) ≤ 128 + partsCount Cat ws a ∧ partsPort (sDiscParts Δ) = 0 ∧
    partsPay Cat ws (sDiscParts Δ) ≤ 128 + partsPay Cat ws a := by
  have hn : payMax (P := P) none = 0 := rfl
  have hs (ts : List (DTok P)) : payMax (some ts) = peakTokens ts := rfl
  have hc : (Disc.stoks Cat ws Δ).length ≤ partsCount Cat ws a := by
    have : tokCount (a.disc.map (Disc.stoks Cat ws)) ≤ partsCount Cat ws a := le_max_left _ _
    simpa [hd, tokCount] using this
  have hp : peakTokens (Disc.stoks Cat ws Δ) ≤ partsPay Cat ws a := by
    have : payMax (a.disc.map (Disc.stoks Cat ws)) ≤ partsPay Cat ws a := le_max_left _ _
    simpa [hd, hs] using this
  have ht := peakTags
  have he (x : ℕ) (j : ℕ) (h : NB.size x ≤ 20) : (dtokBits P).size (zeroLen (x, [], none, [], j)) ≤ 128 := by
    simp only [zeroLen_tag_size, lsize_nil, optionBitEncoding_size_none]
    omega
  have h₆ := he 6 0 (by decide)
  have h₇ := he 7 0 (by decide)
  refine ⟨?_, rfl, ?_⟩
  · have hcount : partsCount Cat ws (sDiscParts Δ) =
        max (Disc.stoks Cat ws Δ).length (max ((Disc.stoks Cat ws Δ).length + 2) 0) := by
      simp [sDiscParts, partsCount, tokCount, Body.stoks]; omega
    rw [hcount]
    omega
  · have hpay : partsPay Cat ws (sDiscParts Δ) = max (peakTokens (Disc.stoks Cat ws Δ))
        (max (max ((dtokBits P).size (zeroLen (7, [], none, [], 0))) (max (peakTokens (Disc.stoks Cat ws Δ))
          (max ((dtokBits P).size (zeroLen (6, [], none, [], 0))) 0))) 0) := by
      simp only [sDiscParts, partsPay, Option.map_some, Option.map_none, hn, hs, Body.stoks, peakTokens_cons,
        peakTokens_append, peakTokens_nil]
    rw [hpay]
    omega

/-- The parts of a regrouping are those of the composite, or those of the disc of the first node. -/
theorem sRegroupParts_cases (a b : SNodeParts P) (T : Option (List Item)) :
    sRegroupParts Cat ws a b T = sCompParts a b ∨
      ∃ Δ, a.disc = some Δ ∧ sRegroupParts Cat ws a b T = sDiscParts Δ := by
  unfold sRegroupParts
  rcases hd : a.disc with _ | Δ
  · exact Or.inl rfl
  rcases b.port with _ | t
  · exact Or.inl rfl
  rcases T with _ | T
  · exact Or.inl rfl
  dsimp only
  split_ifs
  · exact Or.inr ⟨Δ, rfl, rfl⟩
  · exact Or.inl rfl

/-- **The parts of a regrouping** are at most a constant and the measures of the parts of the two nodes. -/
theorem sRegroupParts_bounds (a b : SNodeParts P) (T : Option (List Item)) :
    partsCount Cat ws (sRegroupParts Cat ws a b T) ≤ 128 + partsCount Cat ws a + partsCount Cat ws b ∧
    partsPort (sRegroupParts Cat ws a b T) = 0 ∧
    partsPay Cat ws (sRegroupParts Cat ws a b T) ≤ 128 + (partsPay Cat ws a + partsPort a) + partsPay Cat ws b := by
  rcases sRegroupParts_cases Cat ws a b T with h | ⟨Δ, hd, h⟩ <;> rw [h]
  · obtain ⟨hc₁, h₀, hc₂⟩ := sCompParts_bounds Cat ws a b
    exact ⟨hc₁, h₀, by omega⟩
  · obtain ⟨hd₁, hd₀, hd₂⟩ := sDiscParts_bounds Cat ws a Δ hd
    exact ⟨by omega, hd₀, by omega⟩

/-- **The size specification of a node composing two nodes**, with any own part of at least `128`. -/
theorem sMcompStepP_countSpec (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (own : SDiscCtx → ℕ → ENode → ℕ) (a b : ℕ)
    (ho : ∀ (c : SDiscCtx) (i : ℕ), c.Sound Cat → 128 ≤ own c i (.mcomp a b)) :
    StepCountSpec Cat legOf (sNodeParts Cat K) own (.mcomp a b) := by
  intro c senv i hc
  obtain ⟨hc₁, h₀, hc₂⟩ := sRegroupParts_bounds Cat c.1.program (senv a) (senv b) ((c.legs b).map Prod.snd)
  have hb := ho c i hc
  simp only [sNodeParts, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **The size specification of a node composing two nodes, with the own part `128`.** -/
theorem sMcompStepP_countSpec_const (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (a b : ℕ) : StepCountSpec Cat legOf (sNodeParts Cat K) (fun _ _ _ => 128) (.mcomp a b) :=
  sMcompStepP_countSpec Cat K legOf _ a b fun _ _ _ => le_rfl

/-- **The size specification of a node composing two nodes, with the own part `max 128 ownD`.** -/
theorem sMcompStepP_countSpec_ownD (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (a b : ℕ) :
    StepCountSpec Cat legOf (sNodeParts Cat K) (fun c i e => max 128 (ownD Cat legOf (sNodeParts Cat K) c i e))
      (.mcomp a b) :=
  sMcompStepP_countSpec Cat K legOf _ a b fun _ _ _ => le_max_left _ _

end SymPlGH.Paper.Section14Record
