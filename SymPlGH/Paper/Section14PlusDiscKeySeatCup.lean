module

public import SymPlGH.Paper.Section14PlusDiscKeySeat

/-!
# The seat of the child of a cup placed in a front (Section 14.10, Lemmas 14.36 and 14.47)

The construction (C1) of a cup placed in a front is its disc alone, so a seat of the construction is a seat of the disc
(`Record.hconv_disc1`, as for a node whose parts are a disc alone); at a seat of the disc the child stands at the same
place with the same keys. The local tensor in its port is the identity of the child with the cup placed in it, so a seat
there leaves the child an identity in its port (it has no variables).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Conv

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter} {ext : ExtLetterEs}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program

/-- **A segment of the construction of a node whose construction is its disc alone is that disc**, at its place under
`[tens_l]` with the same map: where the construction entries of the node are its disc entries under `[tens_l]`. -/
theorem Record.hconv_disc1 {i o : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hbd0 : (Record.partsAt' Cat leg cands K r i).body = some (.disc Δ .nil))
    (hdisc : (Record.partsAt' Cat leg cands K r i).disc = some Δ)
    (hb : (Record.letterEs' Cat K r leg cands ext i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1) :
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
  intro Pth Bimg Bpost σ E' hlink
  obtain ⟨b, hbd, ⟨Pd, q, lam, Bpre, hfam, rfl⟩, hh, hroot⟩ := hlink
  rw [hbd0, Option.some.injEq] at hbd
  subst hbd
  rw [hb] at hh
  obtain ⟨F, Ed', rfl, hF, rfl⟩ := BodyInsE.single rfl rfl hh
  refine ⟨F, Ed', rfl, Δ, hdisc, ?_, hF, fun e he => ?_⟩
  · have hB := famDiscAtB_append_discT F Bpost Bpre
    have hBp : Bpre.append ((Body.disc F .nil).append Bpost) = Bpre.append (.disc F Bpost) := by
      simp [Body.append]
    rw [hBp] at hfam
    cases lam with
    | none =>
        have := FamDiscAt.trans' hfam (.body hB)
        simpa [List.append_assoc] using this
    | some l =>
        have := FamDiscAt.trans' hfam (.bodyL hB)
        simpa [List.append_assoc] using this
  · obtain ⟨e0, he0, k1, k2, k3⟩ := hroot ([Step.tens_l] ++ e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩

end Conv

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter} {r : Record}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
  {Δr : Disc Letter (Section14Composite.Piece P)} {ext : ExtLetterEs}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r rotD r.rootNode
local notation "𝐋" => Record.DLinkDisc Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐒𝐝" => Record.DKeySlice Cat K cands r rotD Δr
local notation "𝐒𝐞" => Record.ReaderSeat Cat K r (Record.discLeg Cat K r) cands ext Δr 𝐤𝐃 𝐤𝐩

/-- **A seat of a construction that is the disc alone, with the keys of the disc, gives a seat of the disc.** -/
theorem Record.discSeat_of_body1 {i o : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hbd0 : (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).body = some (.disc Δ .nil))
    (hdisc : (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ)
    (hb : (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hk : (𝐤𝐩 i).body = (𝐤𝐩 i).disc) {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hl : Record.DLinkBody Cat K r (Record.discLeg Cat K r) cands ext Δr i o Pth Bimg Bpost σ E')
    (hslice : Record.DSliceBody Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth Bimg Bpost) :
    ∃ Pth F σ E', 𝐋 i o Pth F σ E' ∧ 𝐒𝐝 i Pth := by
  have hsub := Record.dLinkBody_sub hl
  obtain ⟨F, E'', rfl, hF⟩ := Record.hconv_disc1 hbd0 hdisc hb Pth _ Bpost σ E' hl
  have ht : flatten Cat r.program (((Body.disc F .nil).append Bpost).term 𝐊) =
      .tensor (flatten Cat r.program (F.term 𝐊)) (flatten Cat r.program (Bpost.term 𝐊)) := by
    simp [Body.append, Body.term, flatten]
  obtain ⟨iB, vB, hpB⟩ := posAt_of_compressedSub hsub
  have hkB := hslice iB vB hpB
  rw [hk] at hkB
  have he : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) Pth 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsub, ht]
    simp [compressedBase]
  refine ⟨_, _, _, _, hF, Record.dKeySliceL_of_ref (e0 := flatten Cat r.program (((Body.disc F .nil).append
    Bpost).term 𝐊)) (i0 := iB) (v0 := vB) (by rw [he]; exact hpB) hkB⟩

/-- **The seat of the child of a cup placed in a front**: a seat of the child, or the child is an identity in its port
(a seat of the local tensor in the port of the node), where the disc of the child is valid and the cups of the blocks go
at an allowed place of its front. -/
theorem Record.seat_child_placeCup {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) (hs : 𝐒𝐞 i o)
    (hpl : ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w) :
    𝐒𝐞 a (Record.childOff Cat K r i [Step.compL] o) ∨
      ∃ w, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).port = some (.ident w) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hP := Record.partsEnv'_node (Cat := Cat) (K := K) (cands := cands) he (by intro _ _ _ _ h; cases h)
  have hstep : ∀ Pth F σ E', 𝐋 i o Pth F σ E' → 𝐒𝐝 i Pth → 𝐒𝐞 a (Record.childOff Cat K r i [Step.compL] o) := by
    intro Pth F σ E' hl hd
    obtain ⟨σa, Ea, hla, hsa⟩ := Record.dKeySlice_child_placeCup he hl hd hpl
    exact Or.inl ⟨Pth, F, σa, Ea, hla, Record.dSliceDisc_of hsa F⟩
  rcases hs with ⟨Pth, F, σ, E', hl, hd⟩ | ⟨Pth, Bimg, Bpost, σ, E', hl, hd⟩ | ⟨Pth, t, hl, hd⟩
  · exact Or.inl (hstep Pth F σ E' hl (Record.dKeySlice_of_dSliceDisc hl hd))
  · left
    have hB : ∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).body = some (.disc Δ .nil) ∧
        (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ := by
      obtain ⟨b, hbd, -⟩ := hl
      change (Record.partsEnv' Cat K cands r i).body = some b at hbd
      change ∃ Δ, (Record.partsEnv' Cat K cands r i).body = _ ∧ (Record.partsEnv' Cat K cands r i).disc = _
      rw [hP] at hbd ⊢
      simp only [nodeParts] at hbd ⊢
      split at hbd
      · rcases hA : (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a).disc with _ | da
        · simp [hA] at hbd
        · simp
      · simp at hbd
    obtain ⟨Δ, hbd0, hdisc⟩ := hB
    have hb : (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.1 =
        prefL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1 := by
      rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp only [he']
    have hk : (𝐤𝐩 i).body = (𝐤𝐩 i).disc := by rw [Record.keyPartsAt_eq he]; rfl
    obtain ⟨Pth', F, σ', E'', hl', hd'⟩ := Record.discSeat_of_body1 hbd0 hdisc hb hk hl hd
    exact hstep Pth' F σ' E'' hl' hd'
  · right
    obtain ⟨ht, -, -⟩ := hl
    change (Record.partsEnv' Cat K cands r i).port = some t at ht
    rw [hP] at ht
    simp only [nodeParts] at ht
    split at ht
    · rcases hA : (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a).port with _ | t0
      · simp [hA] at ht
      · have ha : a < i := by by_contra h; simp [Record.envParts', h] at hA
        simp only [hA, Option.bind_some] at ht
        rw [Record.envParts'_of_lt ha] at hA
        cases t0 with
        | ident w => exact ⟨w, hA⟩
        | _ => cases ht
    · simp at ht

end SymPlGH.Paper.Section14Record
