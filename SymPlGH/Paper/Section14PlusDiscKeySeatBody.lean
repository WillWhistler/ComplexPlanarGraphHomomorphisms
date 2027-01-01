module

public import SymPlGH.Paper.Section14PlusDiscKeySeatRun
public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtBodyAt

/-!
# The seats of the children of a juxtaposition at a seat of its construction (Section 14.10, Lemma 14.47)

The construction (C1) of a juxtaposition or a tensor of maps is the construction of its first child followed by that of
its second. At a seat of the construction of the node, after the cups placed later, the construction of the first child
stands at the same place, and that of the second after the discs and legs of the first
(`Record.dLink_child_juxtBody_exact`); the keys there are those of the constructions of the children, the variables of
the first before those of the second (`posAt_append_tensRs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter} {r : Record}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
  {Δr : Disc Letter (Section14Composite.Piece P)} {ext : ExtLetterEs}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐁" B:arg => flatten Cat r.program (Body.term 𝐊 B)
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r rotD r.rootNode
local notation "𝐋𝐛" => Record.DLinkBody Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐒𝐞" => Record.ReaderSeat Cat K r (Record.discLeg Cat K r) cands ext Δr 𝐤𝐃 𝐤𝐩

/-- **The construction after the discs and legs of a construction**, past their leaves, after their variables. -/
theorem posAt_append_tensRs {c : CExpr P.R.signature} :
    ∀ (Ba R : Body Letter (Section14Composite.Piece P)) (o i v : ℕ), PosAt c (𝐁 (Ba.append R)) o i v →
      ∃ i', PosAt c (𝐁 R) (compressedBase (𝐁 (Ba.append R)) (tensRs Ba.items.length) o) i'
        (v + plusVarCount (𝐁 Ba))
  | .nil, R, o, i, v, h => ⟨i, by simpa [Body.append, Body.items, tensRs, compressedBase, Body.term] using h⟩
  | .disc d r', R, o, i, v, h => by
      simp only [Body.append, Body.term, flatten] at h
      obtain ⟨i', h'⟩ := posAt_append_tensRs r' R _ _ _ h.tens_r
      refine ⟨i', ?_⟩
      simp only [Body.append, Body.items, List.length_cons, tensRs, Body.term, flatten, compressedBase,
        plusVarCount, nVars_eq_plusVarCount] at h' ⊢
      simpa [Nat.add_assoc] using h'
  | .leg w r', R, o, i, v, h => by
      simp only [Body.append, Body.term, flatten] at h
      obtain ⟨i', h'⟩ := posAt_append_tensRs r' R _ _ _ h.tens_r
      refine ⟨i', ?_⟩
      simp only [Body.append, Body.items, List.length_cons, tensRs, Body.term, flatten, compressedBase,
        plusVarCount, nVars_eq_plusVarCount] at h' ⊢
      have h0 : plusVarCount (flatten Cat r.program (Term.ident w)) = 0 := plusVarCount_flatten_ident Cat r.program w
      simpa [h0, Nat.add_assoc] using h'

/-- **The seats of the children of a juxtaposition or a tensor of maps at a seat of its construction (C1).** -/
theorem Record.bodySeat_child_two (hrot : RotDiscLeavesOK' Cat K cands r rotD)
    (hc1 : ∀ i o (Δ : Disc Letter (Section14Composite.Piece P)),
      Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i = discParts Δ →
      (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.1 =
        prefL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b) ∨ r.exprs[i]? = some (.mtensor a b))
    {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hl : 𝐋𝐛 i o Pth Bimg Bpost σ E') (hd : Record.DSliceBody Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth Bimg Bpost) :
    𝐒𝐞 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐞 b (Record.childOff Cat K r i [Step.tens_r] o) := by
  obtain ⟨ba, Ba, Bb, σa, σb, Ea, Eb, hba, rfl, -, -, hla, hlb⟩ : ∃ (ba : Body Letter (Section14Composite.Piece P))
      (Ba Bb : Body Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).body = some ba ∧
      Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
      (∀ j, σ j = tensorσ (ba.front (plusKinds Cat r.program)).length (Ba.front (plusKinds Cat r.program)).length
        σa σb j) ∧
      𝐋𝐛 a (Record.childOff Cat K r i [Step.tens_l] o) Pth Ba (Bb.append Bpost) σa Ea ∧
      𝐋𝐛 b (Record.childOff Cat K r i [Step.tens_r] o) (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb := by
    rcases he with he | he
    · exact Record.dLink_child_juxtBody_exact (Cat := Cat) (K := K) (r := r) (leg := Record.discLeg Cat K r)
        (cands := cands) (ext := ext) hc1 he hl
    · exact Record.dLink_child_mtensorBody_exact (Cat := Cat) (K := K) (r := r) (leg := Record.discLeg Cat K r)
        (cands := cands) (ext := ext) hc1 he hl
  -- the keys of the construction of the node
  have hbi := hl
  obtain ⟨b0, hb0, -⟩ := hbi
  have hb0' : (Record.partsEnv' Cat K cands r i).body = some b0 := hb0
  have hlt : a < i ∧ b < i := by
    rcases he with he | he <;>
    · rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hb0'
      simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb0'
      obtain ⟨x, hx, y, hy, -⟩ := hb0'
      exact ⟨by by_contra h; simp [Record.envParts', h] at hx, by by_contra h; simp [Record.envParts', h] at hy⟩
  obtain ⟨ha, hb⟩ := hlt
  have hK : (𝐤𝐩 i).body = (𝐤𝐩 a).body ++ (𝐤𝐩 b).body := by
    rcases he with he | he <;> (rw [Record.keyPartsAt_eq he]; simp [nodeDiscKeys, ha, hb])
  -- the reference place
  have hsub := Record.dLinkBody_sub hl
  obtain ⟨i0, v0, h0⟩ := posAt_of_compressedSub hsub
  have hk0 := hd i0 v0 h0
  have hassoc : (Ba.append Bb).append Bpost = Ba.append (Bb.append Bpost) := Body.append_assoc' Ba Bb Bpost
  have hva : plusVarCount (𝐁 Ba) = (𝐤𝐩 a).body.length := by
    obtain ⟨b1, hb1, -, hh, -⟩ := hla
    rw [BodyInsAt.plusVarCount hh.toAt]
    exact Record.plusVarCount_body hrot hb1
  refine ⟨Or.inr (Or.inl ⟨Pth, Ba, Bb.append Bpost, σa, Ea, hla, ?_⟩),
    Or.inr (Or.inl ⟨Pth ++ tensRs Ba.items.length, Bb, Bpost, σb, Eb, hlb, ?_⟩)⟩
  · intro iD vbD hp m hm
    rw [hp.vb_eq_of_leaf h0 rfl, hk0 m (by rw [hK, List.length_append]; omega), hK, List.getElem?_append_left hm]
  · intro iD vbD hp m hm
    rw [hassoc] at h0
    obtain ⟨i1, h1⟩ := posAt_append_tensRs Ba (Bb.append Bpost) _ _ _ h0
    have hsub' : compressedSub (𝐜𝐃) Pth = some (𝐁 (Ba.append (Bb.append Bpost))) := by rw [← hassoc]; exact hsub
    rw [← compressedBase_append_of _ _ _ _ _ hsub'] at h1
    rw [hp.vb_eq_of_leaf h1 rfl, hva, Nat.add_assoc, hk0 _ (by rw [hK, List.length_append]; omega), hK,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

end SymPlGH.Paper.Section14Record
