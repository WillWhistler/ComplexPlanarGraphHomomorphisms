module

public import SymPlGH.Paper.Section14PlusDiscNodeChildBend
public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSync
public import SymPlGH.Paper.Section14PlusDiscRotateEntries

/-!
# The disc of the child of a rotation after the cups placed later (Section 14.10, Lemma 14.47)

The disc of a rotation is a pairing, with nothing on its left, of the wraps of the disc of the child by the duals of the
factors. After the cups placed later the pairing is the pairing of the wraps with cups placed after the paired parts
(`DiscInnerE.pair`), and the disc of the child inside the wraps, whose front begins after the strings of the wraps, has a
history of its own (`DiscAfterE.project_sync`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

local notation "𝐊" => plusKinds Cat ws

theorem p36WrapSteps_snoc : ∀ m : ℕ, p36WrapSteps m ++ p36WrapSteps 1 = p36WrapSteps (m + 1)
  | 0 => by simp [p36WrapSteps]
  | m + 1 => by
      have := p36WrapSteps_snoc m
      simp only [p36WrapSteps, List.append_assoc] at this ⊢
      rw [this]

/-- **The disc inside the wraps by the duals of the factors** begins after the strings of the wraps. -/
theorem frontSeg_wrapItems : ∀ (l : List Item) (Δ : Disc Letter (Piece P)),
    FrontSeg (𝐊) (wrapItems Cat ws Δ l) (p36WrapSteps l.length) Δ (discLetters Cat ws l).length
  | [], Δ => by simpa [wrapItems, p36WrapSteps, discLetters, PlusCatalogue.ports, PlusCatalogue.pws] using
      FrontSeg.self (K := 𝐊) Δ
  | it :: rest, Δ => by
      have h1 := frontSeg_wrapItems rest
        (.wrap [] (WordNode.dualWord (discLetters Cat ws [it])) (.ident (WordNode.dualWord (discLetters Cat ws [it]))) Δ)
      have h2 : FrontSeg (𝐊) (.wrap [] (WordNode.dualWord (discLetters Cat ws [it]))
          (.ident (WordNode.dualWord (discLetters Cat ws [it]))) Δ) (p36WrapSteps 1)
          Δ (WordNode.dualWord (discLetters Cat ws [it])).length := by
        simpa [p36WrapSteps] using FrontSeg.wrap (K := 𝐊) [] _ _ (FrontSeg.self (K := 𝐊) Δ)
      have h3 := h1.trans h2
      have hs : p36WrapSteps rest.length ++ p36WrapSteps 1 = p36WrapSteps (it :: rest).length := by
        simp only [List.length_cons]; exact p36WrapSteps_snoc rest.length
      have hl : (discLetters Cat ws rest).length + (WordNode.dualWord (discLetters Cat ws [it])).length =
          (discLetters Cat ws (it :: rest)).length := by
        rw [show it :: rest = [it] ++ rest from rfl, discLetters_append]
        simp [WordNode.dualWord]; omega
      simpa [wrapItems, hs, hl] using h3

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter} {ext : ExtLetterEs}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program

/-- **The child of a rotation, in the inner image of the disc of the node**: the inner image is the pairing of the wraps
with cups placed after the paired parts; inside the wraps the disc of the child, whose front begins after the strings
of the wraps, has its own history with cups placed after the paired parts, at its place in the disc of the root. Where
the disc of the node is valid and the entries of the child stand in those of the node inside the wraps. -/
theorem Record.dLink_child_rotate_exact {i o a k : ℕ} (he : r.exprs[i]? = some (.rotate a k)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hL : ∀ c, (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c →
      ∀ e ∈ (Record.letterEs' Cat K r leg cands ext a
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
        (rotatePath c.1.length ++ e.1, e.2) ∈ (Record.letterEs' Cat K r leg cands ext i o).1) :
    ∃ (c : List Item × List Item) (da : Disc Letter (Section14Composite.Piece P)) (Yd R : List Letter)
      (pp : Section14Composite.Piece P) (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s τ : ℕ → ℕ)
      (D : Disc Letter (Section14Composite.Piece P)) (R' : List Letter) (p : List Step)
      (Fa : Disc Letter (Section14Composite.Piece P)) (τa : ℕ → ℕ) (Ea : List LetterEntry),
      (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c ∧
      (Record.partsAt' Cat leg cands K r a).disc = some da ∧
      (Record.partsAt' Cat leg cands K r i).disc = some (.pairing (wrapItems Cat r.program da c.1) [] Yd R pp) ∧
      Yd.length = (discLetters Cat r.program c.1).length ∧
      EndWrap (𝐊) G F Wp s ∧ G = .pairing D [] Yd R' pp ∧
      (∀ j < R.length, σ j = s (τ j)) ∧ (∀ j < R.length, τ j < (G.front (𝐊)).length) ∧
      FrontSync (𝐊) (wrapItems Cat r.program da c.1) (p36WrapSteps c.1.length) da
        (discLetters Cat r.program c.1).length D p Fa ∧
      DiscAfterE (𝐊) isDiscL splitAtL cutAtL (2 * Yd.length - (discLetters Cat r.program c.1).length) da
        (Record.letterEs' Cat K r leg cands ext a
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1 Fa Ea τa ∧
      (∀ j < (da.front (𝐊)).length, tensorσ (2 * Yd.length) (2 * Yd.length) id τ
        ((discLetters Cat r.program c.1).length + j) = (discLetters Cat r.program c.1).length + τa j) ∧
      Record.DLinkDisc Cat K r leg cands ext Δr a
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
        (Pth ++ Wp ++ [Step.compL] ++ p) Fa τa Ea := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hvi := hv _ hΔi
  have hΔi0 := hΔi
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts] at hΔi
  split at hΔi
  · rename_i da c hda hc
    simp only [discParts, Option.some.injEq] at hΔi
    subst hΔi
    obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hda
    obtain ⟨G, EG, Wp, s, τ, hw, hin, hσ, hEG⟩ := DiscInsE.inner hh
    obtain ⟨D, R', Ea1, rfl, hD, hE1⟩ := DiscInnerE.pair
      (Ea := prefL (p36WrapSteps c.1.length)
        (Record.letterEs' Cat K r leg cands ext a
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1) hvi
      (fun e he => by
        simp only [prefL, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        exact ⟨_, hL c hc e' he', by simp [rotatePath], rfl, rfl⟩) hin
    have hYd : (WordNode.dualWord (discLetters Cat r.program c.1)).length = (discLetters Cat r.program c.1).length := by
      simp [WordNode.dualWord]
    obtain ⟨p, Fa, Ea, τa, hs, hA, hEa, hτ⟩ := DiscAfterE.project_sync hvi.1
      (frontSeg_wrapItems Cat r.program c.1 da) (fun e he => underE_pref (List.mem_map.mpr ⟨e, he, rfl⟩))
      (by rw [hYd]; omega) hD
    refine ⟨c, da, _, _, _, _, Wp, s, τ, D, R', p, Fa, τa, Ea, hc, hda', hΔi0, hYd, hw, rfl,
      fun j hj => hσ j (by simpa [Disc.front] using hj),
      fun j hj => (hin.toE.toAt.slot (by simpa [Disc.front] using hj)).1, hs, hA, hτ, da, hda', ?_,
      hA.toInner.toE, fun e he => ?_⟩
    · have := FamDiscAt.trans' (FamDiscAt.trans' hF hw.famDiscAt) (.pairing hs.seg.fam)
      simpa [List.append_assoc] using this
    · obtain ⟨e0, he0, k1, k2, k3⟩ := UnderE.trans (UnderE.trans (UnderE.trans (hEa e he) hE1) hEG) hroot
      exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩
  · simp at hΔi

end SymPlGH.Paper.Section14Record
