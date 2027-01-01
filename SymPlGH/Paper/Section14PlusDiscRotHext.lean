module

public import SymPlGH.Paper.Section14PlusDiscRotPlaced
public import SymPlGH.Paper.Section14PlusSeamRotSafe

/-!
# The letter entries of the map of a rotated form read their parts (Section 14.10, Lemma 14.47)

At a node `.rotMap tR tL j k` whose disc in the family with seams is `rotDisc'` (`rotMapDisc'_eq_some'`), the disc
entries of `Record.rotMapLetterEs` read their parts in that disc: the entries of the ports (`rotPortEntries_placed`),
those of the sides and seams (given), and those of the disc of the map of the form, read in it and moved to its place
(`rotInner_famDisc`, `entPlaced_famDisc`); the body entries read their parts in the construction (C1) of the disc
(`rotMap_hext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- **The data of the disc of the map of a rotated form with the seams**, with the sides as found by
`rotSidePieces`. -/
theorem rotMapDisc'_eq_some' {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {dJ : Option (Disc Letter (Piece P))} {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)}
    (h : rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k = some Δ) :
    ∃ dJ' lR lL lJ cJ cR cL cLt cRt oR oL ss, dJ = some dJ' ∧ legs tR = some lR ∧ legs tL = some lL ∧
      legs j = some lJ ∧ splitItems ws k lJ.2 = some cJ ∧
      splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR ∧
      splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL ∧ splitItems ws k lL.2 = some cLt ∧
      splitItems ws k lR.2 = some cRt ∧
      rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
        (itemsWord ws cRt.2) = some oR ∧
      rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
        (itemsWord ws cLt.2) = some oL ∧
      seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1) = some ss ∧
      Δ = rotDisc' Cat ws oR oL ss cJ.1 cJ.2 dJ' := by
  unfold rotMapDisc' at h
  split at h
  · rename_i dJ' lR lL lJ e2 e3 e4
    split at h
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      split_ifs at h with hn
      split at h
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, ss, rfl, e2, e3, e4, f1, f2, f3, f4, f5, g1, g2, hss,
          rfl⟩
      · cases h
    · cases h
  · cases h

variable (K : RecordKit) (r : Record)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program

/-- The parts of a node of the map of a rotated form with a disc: that disc is found by `rotMapDisc'`. -/
theorem partsAt'_rotMap {i tR tL j k : ℕ} (hi : i < r.exprs.length) (hE : r.exprs[i] = .rotMap tR tL j k)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ) :
    rotMapDisc' Cat r.program leg cands K (r.exprLegs K) (Record.envParts' Cat leg cands K r i j).disc i tR tL j k =
        some Δ ∧
      (Record.partsAt' Cat leg cands K r i).body = some (.disc Δ .nil) := by
  rw [partsAt'_eq_env Cat leg cands K r i hi, hE, nodePartsWith_rotMap] at hΔ ⊢
  split at hΔ
  · rename_i Δ' h'
    simp only [discParts, Option.some.injEq] at hΔ
    subst hΔ
    exact ⟨h', rfl⟩
  · cases hΔ

/-- **The letter entries of the map of a rotated form read their parts**: the disc entries in its disc, the body
entries in its construction (C1), when the entries of the sides and seams read theirs in every disc of that form
(`hsides`) and the entries of the disc of the map of the form read theirs in it (`hchild`). -/
theorem rotMap_hext {extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop}
    (hone : ∀ o p dl dp a, extOK o rotOneTag [p, dl, dp] (.atom a)) (sidesE : RotSidesEs P)
    (hsides : ∀ (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
      (cJ cR cL cLt cRt : List Item × List Item) (o : ℕ) (dJ : Disc Letter (Piece P)),
      ∀ e ∈ sidesE oR oL ss cJ cR cL cLt cRt o,
        EntPlaced (𝐊) isDiscL (okD Cat K r extOK) (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ) e)
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    {i o tR tL j k : ℕ} (hi : i < r.exprs.length) (hE : r.exprs[i] = .rotMap tR tL j k)
    (hchild : ∀ dJ, (Record.envParts' Cat leg cands K r i j).disc = some dJ →
      ∀ e ∈ (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1,
        EntPlaced (𝐊) isDiscL (okD Cat K r extOK) dJ e) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).1,
        EntPlaced (𝐊) isDiscL (okD Cat K r extOK) Δ e) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).2,
        BEntPlaced (𝐊) isDiscL (okD Cat K r extOK) b e) := by
  have key : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).1,
        EntPlaced (𝐊) isDiscL (okD Cat K r extOK) Δ e := by
    intro Δ hΔ e he
    obtain ⟨hrm, -⟩ := partsAt'_rotMap Cat leg cands K r hi hE hΔ
    obtain ⟨dJ, lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, ss, hdJ, e2, e3, e4, f1, f2, f3, f4, f5, g1, g2, hss, rfl⟩ :=
      rotMapDisc'_eq_some' Cat r.program leg cands hrm
    simp only [Record.rotMapLetterEs, hi, ↓reduceDIte, hE, e2, e3, e4, f1, f2, f3, f4, f5, g1, g2, hss,
      List.mem_append] at he
    rcases he with (he | he) | he
    · exact rotPortEntries_placed Cat r.program oR oL ss cJ.1 cJ.2 dJ K r hone _ _ _ _ _ _ e he
    · exact hsides oR oL ss cJ cR cL cLt cRt o dJ e he
    · simp only [prefL, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      exact entPlaced_famDisc (rotInner_famDisc Cat r.program oR oL ss cJ.1 cJ.2 dJ) (hchild dJ hdJ e0 he0)
  refine ⟨key, fun b hb e he => ?_⟩
  by_cases hd : ∃ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ
  · obtain ⟨Δ, hΔ⟩ := hd
    obtain ⟨-, hbody⟩ := partsAt'_rotMap Cat leg cands K r hi hE hΔ
    rw [hbody] at hb
    cases hb
    have hsplit : (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).2 =
        prefL [Step.tens_l] (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).1 := by
      unfold Record.rotMapLetterEs
      repeat' split
      all_goals first | rfl | simp [prefL]
    rw [hsplit] at he
    simp only [prefL, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact bEntPlaced_disc (key Δ hΔ e0 he0)
  · exfalso
    rw [partsAt'_eq_env Cat leg cands K r i hi, hE, nodePartsWith_rotMap] at hb hd
    split at hb
    · rename_i Δ' h'
      exact hd ⟨Δ', by rw [h']; rfl⟩
    · cases hb

end SymPlGH.Paper.Section14Composite
