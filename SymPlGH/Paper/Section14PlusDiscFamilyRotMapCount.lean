module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapStep
public import SymPlGH.Paper.Section14PlusDiscFamilyOwn

/-!
# The size specification of the map of a rotated form (Lemma 14.36)

The number of tokens, the size of the local tensor in the port and the largest token of the parts of the map of a
rotated form are at most those of its parts with the earlier nodes read as a dummy disc (`senvL`) and those of the parts
of the map of the form (`sRotMapParts_countL`, `sRotMapParts_payL`, `sRotMapParts_portL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem sRotMapParts_dummyL (c : SDiscCtx) (G : List ℕ) (i tR tL j k : ℕ) (hj : j < c.2.1.length) :
    sRotMapParts Cat K c.1.program leg c.legs G (senvL c) i tR tL j k =
      sRotMapParts Cat K c.1.program leg c.legs G (fun _ => dummyParts) i tR tL j k := by
  simp [sRotMapParts, senvL, hj]

theorem sRotMapParts_off (c : SDiscCtx) (G : List ℕ) (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ)
    (hj : c.2.1.length ≤ j) : sRotMapParts Cat K c.1.program leg c.legs G senv i tR tL j k = sNone := by
  have hl : c.legs j = none := by
    simp only [SDiscCtx.legs]; rw [List.getD_eq_default _ _ hj]
  unfold sRotMapParts
  rw [sRotMapDisc_eq]
  rcases (senv j).disc with _ | Δ
  · rfl
  · simp [rotMapData, hl]

/-- **The number of tokens of the parts of the map of a rotated form.** -/
theorem sRotMapParts_countL (c : SDiscCtx) (G : List ℕ) (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsCount Cat c.1.program (sRotMapParts Cat K c.1.program leg c.legs G senv i tR tL j k) ≤
      partsCount Cat c.1.program (sRotMapParts Cat K c.1.program leg c.legs G (senvL c) i tR tL j k) +
        partsCount Cat c.1.program (senv j) := by
  by_cases hj : j < c.2.1.length
  · rw [sRotMapParts_dummyL Cat K leg c G i tR tL j k hj]; exact sRotMapParts_count leg K c.legs G senv i tR tL j k
  · rw [sRotMapParts_off Cat K leg c G senv i tR tL j k (by omega)]
    simp [partsCount, sNone, tokCount]

/-- **The largest token of the parts of the map of a rotated form.** -/
theorem sRotMapParts_payL (c : SDiscCtx) (G : List ℕ) (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsPay Cat c.1.program (sRotMapParts Cat K c.1.program leg c.legs G senv i tR tL j k) ≤
      partsPay Cat c.1.program (sRotMapParts Cat K c.1.program leg c.legs G (senvL c) i tR tL j k) +
        partsPay Cat c.1.program (senv j) := by
  by_cases hj : j < c.2.1.length
  · rw [sRotMapParts_dummyL Cat K leg c G i tR tL j k hj]; exact sRotMapParts_pay leg K c.legs G senv i tR tL j k
  · rw [sRotMapParts_off Cat K leg c G senv i tR tL j k (by omega)]
    simp [partsPay, sNone, payMax]

/-- The parts of the map of a rotated form have no local tensor in their port. -/
theorem sRotMapParts_portL (c : SDiscCtx) (G : List ℕ) (senv : ℕ → SNodeParts P) (i tR tL j k : ℕ) :
    partsPort (sRotMapParts Cat K c.1.program leg c.legs G senv i tR tL j k) = 0 :=
  sRotMapParts_port leg K c.legs G senv i tR tL j k

/-- **The size specification of the map of a rotated form**, the own part being the measures of its parts with the
earlier nodes read as a dummy disc (`ownD`): for every step whose parts at `.rotMap tR tL j k` are those of
`sRotMapParts`. -/
theorem rotMap_countSpec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (hstep : ∀ ws leg legs G senv i tR tL j k, sstep ws leg legs G senv i (.rotMap tR tL j k) =
      sRotMapParts Cat K ws leg legs G senv i tR tL j k) (tR tL j k : ℕ) :
    StepCountSpec Cat legOf sstep (ownD Cat legOf sstep) (.rotMap tR tL j k) := by
  intro c senv i _
  have hr : (ENode.rotMap tR tL j k).refs = [tR, tL, j] := rfl
  simp only [ownD, hr, hstep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_⟩
  · have := sRotMapParts_countL Cat K (legOf c.1) c c.2.2.1 senv i tR tL j k
    have h1 := le_max_left (partsCount Cat c.1.program
      (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i tR tL j k))
      (max (partsPort (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i tR tL j k))
        (partsPay Cat c.1.program (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i tR tL j k)))
    omega
  · rw [sRotMapParts_portL]; omega
  · have := sRotMapParts_payL Cat K (legOf c.1) c c.2.2.1 senv i tR tL j k
    have h1 : partsPay Cat c.1.program
        (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i tR tL j k) ≤
        max (partsCount Cat c.1.program
          (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i tR tL j k))
          (max (partsPort (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i tR tL j k))
            (partsPay Cat c.1.program (sRotMapParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i tR tL j k))) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    omega

end SymPlGH.Paper.Section14Record
