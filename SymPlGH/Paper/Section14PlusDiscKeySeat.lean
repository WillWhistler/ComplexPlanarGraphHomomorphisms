module

public import SymPlGH.Paper.Section14PlusDiscKeySliceKinds2
public import SymPlGH.Paper.Section14PlusDiscFamilyVarDisc

/-!
# The seats of the children of a node (Section 14.10, Lemmas 14.36 and 14.47)

A seat of a node (`Record.ReaderSeat`, with the keys `Record.discKeys'` of the disc of the root and the keys
`Record.keyPartsAt` of the nodes) is a place of its disc, of its construction (C1) or of its local tensor in its port in
the disc of the root carrying the keys of that part. From a seat of a node the children get seats at their leaves
(`Record.seat_child_*`): a seat of a construction of a node whose parts are a disc alone is a seat of its disc
(`Record.ReaderSeat.of_discParts`), and at a seat of a disc the children stand at the places of their insertion
histories with their keys (`Record.dKeySlice_child_*`).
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
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r rotD r.rootNode
local notation "𝐋" => Record.DLinkDisc Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐋𝐛" => Record.DLinkBody Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐋𝐩" => Record.DLinkPort Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐒𝐝" => Record.DKeySlice Cat K cands r rotD Δr
local notation "𝐒𝐛" => Record.DKeySliceBody Cat K cands r rotD Δr
local notation "𝐒𝐩" => Record.DKeySlicePort Cat K cands r rotD Δr
local notation "𝐒𝐞" => Record.ReaderSeat Cat K r (Record.discLeg Cat K r) cands ext Δr 𝐤𝐃 𝐤𝐩

/-! ## Slices and seats -/

theorem Record.dSliceDisc_of {i : ℕ} {Pth : List Step} (h : 𝐒𝐝 i Pth) (F : Disc Letter (Section14Composite.Piece P)) :
    Record.DSliceDisc Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth F :=
  fun iD vbD hp m hm => h _ iD vbD hp m hm

theorem Record.dSliceBody_of {i : ℕ} {Pth : List Step} (h : 𝐒𝐛 i Pth)
    (Bimg Bpost : Body Letter (Section14Composite.Piece P)) : Record.DSliceBody Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth Bimg Bpost :=
  fun iD vbD hp m hm => h _ iD vbD hp m hm

theorem Record.dSlicePort_of {i : ℕ} {Pth : List Step} (h : 𝐒𝐩 i Pth) (t : Term Letter (Section14Composite.Piece P)) :
    Record.DSlicePort Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth t :=
  fun iD vbD hp m hm => h _ iD vbD hp m hm

/-- **The slice at a place of a disc from the slice at the disc standing there.** -/
theorem Record.dKeySlice_of_dSliceDisc {i o : ℕ} {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hlink : 𝐋 i o Pth F σ E') (h : Record.DSliceDisc Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth F) :
    𝐒𝐝 i Pth := by
  obtain ⟨-, -, hF, -, -⟩ := hlink
  obtain ⟨i0, v0, h0⟩ := posAt_of_compressedSub
    (compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub (K := 𝐊) hF))
  exact Record.dKeySliceL_of_ref h0 (h i0 v0 h0)

/-- The root seat. -/
theorem Record.keySeat_root (hΔ : (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r r.rootNode).disc = some Δr) :
    𝐒𝐞 r.rootNode 0 :=
  Record.ReaderSeat.at_root hΔ rfl

/-- **A seat of a node whose parts are a disc alone, or none, is a seat of its disc.** -/
theorem Record.discSeat_of {i o : ℕ} (hs : 𝐒𝐞 i o)
    (hP : (∃ Δ, Record.partsEnv' Cat K cands r i = discParts Δ) ∨
      Record.partsEnv' Cat K cands r i = ⟨none, none, none⟩)
    (hb : ∀ Δ, Record.partsEnv' Cat K cands r i = discParts Δ →
      (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.1 =
        prefL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hk : (𝐤𝐩 i).body = (𝐤𝐩 i).disc) :
    ∃ Pth F σ E', 𝐋 i o Pth F σ E' ∧ 𝐒𝐝 i Pth := by
  rcases hP with ⟨Δ, hP⟩ | hP
  · obtain ⟨Pth, F, σ, E', hl, hd⟩ := Record.ReaderSeat.of_discParts hs hP (hb Δ hP) hk
    exact ⟨Pth, F, σ, E', hl, Record.dKeySlice_of_dSliceDisc hl hd⟩
  · exfalso
    change Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i = _ at hP
    rcases hs with ⟨_, _, _, _, ⟨Δ, hΔ, -⟩, -⟩ | ⟨_, _, _, _, _, ⟨b, hb', -⟩, -⟩ | ⟨_, _, ⟨ht, -⟩, -⟩
    · rw [hP] at hΔ; cases hΔ
    · rw [hP] at hb'; cases hb'
    · rw [hP] at ht; cases ht

/-! ## The seats of the children -/

section Seats

variable (hbody : ∀ i o Δ, Record.partsEnv' Cat K cands r i = discParts Δ →
  (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.1 =
    prefL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)

include hbody

/-- **The seats of the children of an application of a map**: the local tensor in its port of the map applied, and the
construction (C1) of the map. -/
theorem Record.seat_child_apply (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o m a : ℕ}
    (he : r.exprs[i]? = some (.apply m a)) (hs : 𝐒𝐞 i o) :
    𝐒𝐞 a (Record.childOff Cat K r i [Step.compL] o) ∧ 𝐒𝐞 m (Record.childOff Cat K r i [Step.compR] o) := by
  have hP : (∃ Δ, Record.partsEnv' Cat K cands r i = discParts Δ) ∨
      Record.partsEnv' Cat K cands r i = ⟨none, none, none⟩ := by
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, compParts]
    split
    · split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr rfl
    · exact Or.inr rfl
  have hk : (𝐤𝐩 i).body = (𝐤𝐩 i).disc := by
    rw [Record.keyPartsAt_eq he]; rfl
  obtain ⟨Pth, F, σ, E', hl, hd⟩ := Record.discSeat_of hs hP (hbody i o) hk
  obtain ⟨l, Wp, B, σG, Eb, hport, hsp, hbd, hsb⟩ := Record.dKeySlice_child_apply hrot he hl hd
  exact ⟨Or.inr (Or.inr ⟨_, l, hport, Record.dSlicePort_of hsp l⟩),
    Or.inr (Or.inl ⟨_, B, .nil, σG, Eb, hbd, Record.dSliceBody_of hsb B .nil⟩)⟩

/-- **The seats of the children of a composite of maps**: where the disc of the first node is kept, a seat of its disc
(the second then having no seat of its own); otherwise the local tensor in its port of the first and the construction
(C1) of the second. -/
theorem Record.seat_child_mcomp (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a b : ℕ}
    (he : r.exprs[i]? = some (.mcomp a b)) (hs : 𝐒𝐞 i o) :
    ((∃ (Δa : Disc Letter (Section14Composite.Piece P)) (t : Term Letter (Section14Composite.Piece P))
        (T : List Item), (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some Δa ∧
        (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r b).port = some t ∧
        (r.exprLegs K b).map Prod.snd = some T ∧ t.atoms = 0 ∧ GapsOK Cat r.program Δa T) ∧
      𝐒𝐞 a (Record.childOff Cat K r i [Step.compL] o)) ∨
    (𝐒𝐞 a (Record.childOff Cat K r i [Step.compL] o) ∧ 𝐒𝐞 b (Record.childOff Cat K r i [Step.compR] o)) := by
  have hP : (∃ Δ, Record.partsEnv' Cat K cands r i = discParts Δ) ∨
      Record.partsEnv' Cat K cands r i = ⟨none, none, none⟩ := by
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, regroupParts, compParts]
    split
    · split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · split
        · split_ifs
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr rfl
        · exact Or.inr rfl
    · split
      · split_ifs
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr rfl
      · exact Or.inr rfl
  have hk : (𝐤𝐩 i).body = (𝐤𝐩 i).disc := by
    rw [Record.keyPartsAt_eq he]
    simp only [nodeDiscKeys]
    split
    · split_ifs <;> rfl
    · rfl
  obtain ⟨Pth, F, σ, E', hl, hd⟩ := Record.discSeat_of hs hP (hbody i o) hk
  rcases Record.dKeySlice_child_mcomp hrot he hl hd with ⟨hkeep, Ea, hla, hsa⟩ |
      ⟨l, Wp, B, σG, Eb, hport, hsp, hbd, hsb⟩
  · exact Or.inl ⟨hkeep, Or.inl ⟨Pth, F, σ, Ea, hla, Record.dSliceDisc_of hsa F⟩⟩
  · exact Or.inr ⟨Or.inr (Or.inr ⟨_, l, hport, Record.dSlicePort_of hsp l⟩),
      Or.inr (Or.inl ⟨_, B, .nil, σG, Eb, hbd, Record.dSliceBody_of hsb B .nil⟩)⟩

/-- **The seat of the child of a closing**, where the disc of the node is valid and the entries of the child stand in
those of the node under the first arm of the pairing. -/
theorem Record.seat_child_close (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a n p : ℕ}
    (he : r.exprs[i]? = some (.close a n p)) (hs : 𝐒𝐞 i o)
    (hv : ∀ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hL : (∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) →
      ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compL] o)).1,
      ([Step.compL] ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1) :
    𝐒𝐞 a (Record.childOff Cat K r i [Step.compL] o) := by
  have hP : (∃ Δ, Record.partsEnv' Cat K cands r i = discParts Δ) ∨
      Record.partsEnv' Cat K cands r i = ⟨none, none, none⟩ := by
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts]
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl
  have hk : (𝐤𝐩 i).body = (𝐤𝐩 i).disc := by
    rw [Record.keyPartsAt_eq he]; rfl
  obtain ⟨Pth, F, σ, E', hl, hd⟩ := Record.discSeat_of hs hP (hbody i o) hk
  obtain ⟨q, Fa, τa, Ea, hla, hsa⟩ := Record.dKeySlice_child_close hrot he hl hd hv
    (hL (by obtain ⟨Δ, hΔ, -⟩ := hl; exact ⟨Δ, hΔ⟩))
  exact Or.inl ⟨_, Fa, τa, Ea, hla, Record.dSliceDisc_of hsa Fa⟩

/-- **The seat of the child of a rotation**, where the disc of the node is valid and the entries of the child stand in
those of the node inside the wraps. -/
theorem Record.seat_child_rotate (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a k : ℕ}
    (he : r.exprs[i]? = some (.rotate a k)) (hs : 𝐒𝐞 i o)
    (hv : ∀ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hL : (∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) →
      ∀ c, (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c →
      ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
        (rotatePath c.1.length ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1) :
    𝐒𝐞 a (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) := by
  have hP : (∃ Δ, Record.partsEnv' Cat K cands r i = discParts Δ) ∨
      Record.partsEnv' Cat K cands r i = ⟨none, none, none⟩ := by
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts]
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl
  have hk : (𝐤𝐩 i).body = (𝐤𝐩 i).disc := by
    rw [Record.keyPartsAt_eq he]; rfl
  obtain ⟨Pth, F, σ, E', hl, hd⟩ := Record.discSeat_of hs hP (hbody i o) hk
  obtain ⟨q, Fa, τa, Ea, hla, hsa⟩ := Record.dKeySlice_child_rotate hrot he hl hd hv
    (hL (by obtain ⟨Δ, hΔ, -⟩ := hl; exact ⟨Δ, hΔ⟩))
  exact Or.inl ⟨_, Fa, τa, Ea, hla, Record.dSliceDisc_of hsa Fa⟩

end Seats

/-- **The seat of the child of a scalar multiple**: the child has the parts, the entries and the keys of the node. -/
theorem Record.seat_child_scalar {i o c a : ℕ} (he : r.exprs[i]? = some (.scalar c a)) (hs : 𝐒𝐞 i o) :
    𝐒𝐞 a (Record.childOff Cat K r i [] o) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  by_cases ha : a < i
  · have hP : Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i =
        Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a := by
      change Record.partsEnv' Cat K cands r i = _
      rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      rw [Record.envParts'_of_lt ha]; rfl
    have hL : Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o =
        Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a (Record.childOff Cat K r i [] o) := by
      rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp [he', ha]
    have hK : 𝐤𝐩 i = 𝐤𝐩 a := by
      rw [Record.keyPartsAt_eq he]; simp [nodeDiscKeys, ha]
    unfold Record.ReaderSeat Record.DLinkDisc Record.DLinkBody Record.DLinkPort Record.DSliceDisc
      Record.DSliceBody Record.DSlicePort at hs ⊢
    rw [hP, hL, hK] at hs
    exact hs
  · exfalso
    have hP : Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i = ⟨none, none, none⟩ := by
      change Record.partsEnv' Cat K cands r i = _
      rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      rw [Record.envParts'_eq_none ha]
    rcases hs with ⟨_, _, _, _, ⟨Δ, hΔ, -⟩, -⟩ | ⟨_, _, _, _, _, ⟨b, hb', -⟩, -⟩ | ⟨_, _, ⟨ht, -⟩, -⟩
    · rw [hP] at hΔ; cases hΔ
    · rw [hP] at hb'; cases hb'
    · rw [hP] at ht; cases ht

/-- **A bend** stands at no record with the shape of its targets. -/
theorem Record.seat_child_bend (hshape : ExprsTgtShape r.exprs) {i a k : ℕ} (he : r.exprs[i]? = some (.bend a k)) :
    False :=
  hshape.noBend a k (List.mem_of_getElem? he)

end SymPlGH.Paper.Section14Record
