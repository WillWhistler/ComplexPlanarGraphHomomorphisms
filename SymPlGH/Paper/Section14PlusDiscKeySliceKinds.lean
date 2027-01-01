module

public import SymPlGH.Paper.Section14PlusDiscKeySlice

/-!
# The keys of the disc of the root at the children of a node (Section 14.10, Lemmas 14.36 and 14.47)

At the place of a node in the disc of the root whose keys are those of the node (`Record.DKeySlice`), the children of
the node stand at their places given by their insertion histories (the children of the nodes in the inner image,
`Record.dLink_child_juxt_exact` and the others), and there the keys of the disc of the root are those of the parts of
the children: of their discs, of the local tensor in its port of the first child of a composite, and of the discs and
legs of the construction (C1) of its second child.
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
local notation "𝐒𝐝" => Record.DKeySlice Cat K cands r rotD Δr
local notation "𝐒𝐛" => Record.DKeySliceBody Cat K cands r rotD Δr
local notation "𝐒𝐩" => Record.DKeySlicePort Cat K cands r rotD Δr

/-- The parts of a node that is no map of a rotated form. -/
theorem Record.partsEnv'_node {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e) (hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    Record.partsEnv' Cat K cands r i = nodeParts Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
      (Record.gapPlan Cat K r) (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i) i e := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  change Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i = _
  rw [partsAt'_eq_env Cat (Record.discLeg Cat K r) cands K r i hi, he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]

theorem Record.envParts'_eq_none {i a : ℕ} (h : ¬ a < i) :
    Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a = ⟨none, none, none⟩ := by
  simp [Record.envParts', h]

theorem Record.envParts'_of_lt {i a : ℕ} (h : a < i) :
    Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a = Record.partsEnv' Cat K cands r a := by
  simp [Record.envParts', h]; rfl

/-- The keys of the earlier nodes, as a node reads them, at an earlier node. -/
theorem Record.keyEnv_of_lt {i a : ℕ} (h : a < i) :
    (fun j => if j < i then 𝐤𝐩 j else (⟨[], [], []⟩ : KeyParts)) a = 𝐤𝐩 a := by
  simp [h]

/-! ## A juxtaposition and a tensor of maps -/

/-- **The keys at the children of a juxtaposition.** -/
theorem Record.dKeySlice_child_juxt (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a b : ℕ}
    (he : r.exprs[i]? = some (.juxt a b)) {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth) :
    (∃ p Fa τa Ea, 𝐋 a (Record.childOff Cat K r i [Step.tens_l] o) p Fa τa Ea ∧ 𝐒𝐝 a p) ∧
      (∃ p Fb τb Eb, 𝐋 b (Record.childOff Cat K r i [Step.tens_r] o) p Fb τb Eb ∧ 𝐒𝐝 b p) := by
  obtain ⟨da, db, G, Wp, s, σG, Fa, Fb, τa, τb, Ea, Eb, hda, hdb, hw, hG, h5, h6, h7, hla, hlb⟩ :=
    Record.dLink_child_juxt_exact he hlink
  have h := Record.dKeySlice_two_of hrot (Or.inl he)
    (fun env => by simp [List.getD_eq_getElem?_getD, he, nodeDiscKeys]) hlink hs hw hG hla hlb
  exact ⟨⟨_, _, _, _, hla, h.1⟩, ⟨_, _, _, _, hlb, h.2⟩⟩

/-- **The keys at the children of a tensor of maps.** -/
theorem Record.dKeySlice_child_mtensor (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a b : ℕ}
    (he : r.exprs[i]? = some (.mtensor a b)) {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth) :
    (∃ p Fa τa Ea, 𝐋 a (Record.childOff Cat K r i [Step.tens_l] o) p Fa τa Ea ∧ 𝐒𝐝 a p) ∧
      (∃ p Fb τb Eb, 𝐋 b (Record.childOff Cat K r i [Step.tens_r] o) p Fb τb Eb ∧ 𝐒𝐝 b p) := by
  obtain ⟨da, db, G, Wp, s, σG, Fa, Fb, τa, τb, Ea, Eb, hda, hdb, hw, hG, h5, h6, h7, hla, hlb⟩ :=
    Record.dLink_child_mtensor_exact he hlink
  have h := Record.dKeySlice_two_of hrot (Or.inr he)
    (fun env => by simp [List.getD_eq_getElem?_getD, he, nodeDiscKeys]) hlink hs hw hG hla hlb
  exact ⟨⟨_, _, _, _, hla, h.1⟩, ⟨_, _, _, _, hlb, h.2⟩⟩

/-! ## A scalar multiple and a cup placed in a front -/

/-- **The keys at the child of a scalar multiple**: the same place. -/
theorem Record.dKeySlice_child_scalar {i o c a : ℕ} (he : r.exprs[i]? = some (.scalar c a)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth) :
    𝐋 a (Record.childOff Cat K r i [] o) Pth F σ E' ∧ 𝐒𝐝 a Pth := by
  refine ⟨Record.dLink_child_scalar he hlink, ?_⟩
  obtain ⟨Δi, hΔi, -⟩ := hlink
  change (Record.partsEnv' Cat K cands r i).disc = some Δi at hΔi
  have ha : a < i := by
    by_contra h
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔi
    simp [nodeParts, Record.envParts'_eq_none h] at hΔi
  refine Record.dKeySliceL_congr ?_ hs
  rw [Record.keyPartsAt_eq he]
  simp [nodeDiscKeys, ha]

/-- **The keys at the child of a cup placed in a front**: the same place, where the disc of the child is valid and the
cups of the blocks go at an allowed place of its front. -/
theorem Record.dKeySlice_child_placeCup {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth)
    (hpl : ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w) :
    ∃ σa Ea, 𝐋 a (Record.childOff Cat K r i [Step.compL] o) Pth F σa Ea ∧ 𝐒𝐝 a Pth := by
  obtain ⟨c, da, Ea, -, -, hla⟩ := Record.dLink_child_placeCup_exact he hlink hpl
  refine ⟨_, Ea, hla, ?_⟩
  obtain ⟨Δi, hΔi, -⟩ := hlink
  change (Record.partsEnv' Cat K cands r i).disc = some Δi at hΔi
  have ha : a < i := by
    by_contra h
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔi
    simp only [nodeParts, Record.envParts'_eq_none h] at hΔi
    split at hΔi <;> simp at hΔi
  refine Record.dKeySliceL_congr ?_ hs
  rw [Record.keyPartsAt_eq he]
  simp [nodeDiscKeys, ha]

/-! ## A composite of two nodes -/

/-- **The keys at the children of a composite of two nodes (`compParts`)**: at the place of the local tensor in its
port of the first, its keys; at the place of the discs and legs of the construction (C1) of the second, theirs. -/
theorem Record.dKeySlice_comp_of (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i x y : ℕ}
    (hK : (𝐤𝐩 i).disc = (𝐤𝐩 x).port ++ (𝐤𝐩 y).body) {l : Term Letter (Section14Composite.Piece P)}
    (hl : (Record.partsEnv' Cat K cands r x).port = some l) {Pth : List Step}
    {F G : Disc Letter (Section14Composite.Piece P)} (hF : FamDiscAt Δr Pth F) (hs : 𝐒𝐝 i Pth) {Wp : List Step}
    {s : ℕ → ℕ} {B : Body Letter (Section14Composite.Piece P)} (hw : EndWrap 𝐊 G F Wp s)
    (hG : G = .local (l.src (𝐊)) (some l) B) :
    𝐒𝐩 x (Pth ++ Wp ++ [Step.compL]) ∧ 𝐒𝐛 y (Pth ++ Wp ++ [Step.compR]) := by
  obtain ⟨i0, v0, i1, h0, h1, hsG⟩ := Record.dLink_ref hF hw
  subst hG
  simp only [Disc.term, flatten] at h1
  have hvl : nVars (flatten Cat r.program l) = (𝐤𝐩 x).port.length := by
    rw [nVars_eq_plusVarCount]; exact Record.plusVarCount_port hrot hl
  refine ⟨Record.dKeySliceL_of_ref (e0 := flatten Cat r.program l) (i0 := i1 + 1) (v0 := v0) ?_ fun m hm => ?_,
    Record.dKeySliceL_of_ref (e0 := flatten Cat r.program (B.term 𝐊))
      (i0 := i1 + 1 + nComp (flatten Cat r.program l)) (v0 := v0 + nVars (flatten Cat r.program l)) ?_
      fun m hm => ?_⟩
  · rw [Record.compressedBase_past hsG]
    simpa [Disc.term, flatten, compressedBase] using h1.compL
  · rw [hs _ _ _ h0 m (by rw [hK, List.length_append]; omega), hK, List.getElem?_append_left hm]
  · rw [Record.compressedBase_past hsG]
    simpa [Disc.term, flatten, compressedBase] using h1.compR
  · rw [hvl, Nat.add_assoc, hs _ _ _ h0 _ (by rw [hK, List.length_append]; omega), hK,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- **The keys at the children of an application of a map.** -/
theorem Record.dKeySlice_child_apply (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o m a : ℕ}
    (he : r.exprs[i]? = some (.apply m a)) {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth) :
    ∃ (l : Term Letter (Section14Composite.Piece P)) (Wp : List Step) (B : Body Letter (Section14Composite.Piece P))
      (σG : ℕ → ℕ) (Eb : List LetterEntry),
      Record.DLinkPort Cat K r (Record.discLeg Cat K r) cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
        (Pth ++ Wp ++ [Step.compL]) l ∧ 𝐒𝐩 a (Pth ++ Wp ++ [Step.compL]) ∧
      Record.DLinkBody Cat K r (Record.discLeg Cat K r) cands ext Δr m (Record.childOff Cat K r i [Step.compR] o)
        (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb ∧ 𝐒𝐛 m (Pth ++ Wp ++ [Step.compR]) := by
  obtain ⟨l, b, G, Wp, s, σG, B, Eb, hl, -, hw, hG, -, -, -, hport, hbody⟩ :=
    Record.dLink_child_apply_exact he hlink
  obtain ⟨Δi, hΔi, hF, -, -⟩ := hlink
  change (Record.partsEnv' Cat K cands r i).disc = some Δi at hΔi
  rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔi
  simp only [nodeParts] at hΔi
  unfold compParts at hΔi
  rcases hl0 : (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a).port with _ | l0 <;>
    rcases hb0 : (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i m).body with _ | b0 <;>
    simp only [hl0, hb0, reduceCtorEq] at hΔi
  have ha : a < i := by by_contra h; simp [Record.envParts', h] at hl0
  have hm : m < i := by by_contra h; simp [Record.envParts', h] at hb0
  have hK : (𝐤𝐩 i).disc = (𝐤𝐩 a).port ++ (𝐤𝐩 m).body := by
    rw [Record.keyPartsAt_eq he]
    simp [nodeDiscKeys, KeyParts.comp, KeyParts.ofDisc, ha, hm]
  have h := Record.dKeySlice_comp_of hrot hK hl hF hs hw hG
  exact ⟨l, Wp, B, σG, Eb, hport, h.1, hbody, h.2⟩

end SymPlGH.Paper.Section14Record
