module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsMain

/-!
# The ribbons of the entrance as chains on its diagram (Lemma 14.40, (R3); Lemma 14.21)

`entrance_chains`: for every node of the program of the entrance with forms that is not a shared leaf, any two
of its occurrences in the diagram are joined by a chain of steps (`Record.WRibbonsChain`, the field `chains` of
`PlusRunInvW`).

An occurrence at a side of the trees of the entrance is the whole node of the side, at a crossing or at a readout,
and the near and the far side of a crossing are joined by a step (`side_block`). A node sealed in the content of a
face occurs in that face only (`dartSeal_reach`, `faces_walk_eq`) and at no side, so its occurrences lie on one chain.
Every other node has its occurrences in the contents chained to the targets of the contents: at the place of the
target it stands at the side of the reading there (when it is the node of a crossing or of a readout), joined to it
by a step (`wStep_tgt_side`), or it is the node of the item there, which is the place of one item over all faces
(`tail_pos_unique`), where it has one occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem chForall₂_getElem {α β : Type} {Rl : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rl l₁ l₂ →
    ∀ i (h₁ : i < l₁.length), ∃ h₂ : i < l₂.length, Rl l₁[i] l₂[i]
  | _, _, .nil, i, h => by simp at h
  | _, _, .cons h hr, 0, _ => ⟨by simp, h⟩
  | _, _, .cons _ hr, i + 1, h₁ => by
    obtain ⟨h₂, hR⟩ := chForall₂_getElem hr i (by simpa using h₁)
    exact ⟨by simpa using h₂, by simpa using hR⟩

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- The node of a side of the trees of the entrance is a leaf of a site, the key of the side. -/
theorem side_node {κ p : ℕ}
    (h : (κ, p) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks) ∨
      ∃ d, (κ, p, d) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks)) :
    p = κ ∧ ∃ v j, j < halfDegree x v ∧ κ = siteOffset x v + j ∧
      (((κ, p) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks) ∧ 1 ≤ j) ∨
        ((κ, p, 0) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks) ∧ j = 0)) := by
  rcases h with h | ⟨d, h⟩
  · obtain ⟨v, j, h1, h2, rfl, rfl⟩ := entranceWithForms_crossing C x wt ops B banks h
    exact ⟨rfl, v, j, h2, rfl, .inl ⟨h, h1⟩⟩
  · have h' := h
    obtain ⟨v, rfl, rfl, rfl⟩ := entranceWithForms_readout C x wt ops B banks h
    exact ⟨rfl, v, 0, halfDegree_pos x v, rfl, .inr ⟨h', rfl⟩⟩

/-- A key of the entrance is not both the key of a crossing and of a readout. -/
theorem key_cross_readout {κ p p' d : ℕ} (h₁ : (κ, p) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks))
    (h₂ : (κ, p', d) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks)) : False := by
  obtain ⟨v, j, h1, h2, rfl, -⟩ := entranceWithForms_crossing C x wt ops B banks h₁
  obtain ⟨w, hw, -, -⟩ := entranceWithForms_readout C x wt ops B banks h₂
  by_cases hvw : v = w
  · subst hvw; omega
  · rcases ef_siteOffset_disjoint x hvw with h | h <;> unfold nodesPerSite at h <;> omega

variable (hF : Cat.FlatCat) (hR : Cat.FlatReach)

include hF hR in
/-- **An occurrence at a side of the trees** is the whole node of the side, read as the side reads it. -/
theorem side_block {q : ℕ} (hq : q < (entranceWithForms C x wt ops B banks).program.length)
    (hL : 0 < Cat.flatLen (entranceWithForms C x wt ops B banks).program q) {κ c off : ℕ} {rev : Bool}
    (h : Record.WBlockAt Cat K (entranceWithForms C x wt ops B banks) q (.side κ c off rev)) :
    κ = q ∧ off = 0 ∧ rev = Record.sideDual (entranceWithForms C x wt ops B banks) κ c ∧
      (((κ, κ) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks) ∧ c < 2) ∨
        ((κ, κ, 0) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks) ∧ c = 2)) := by
  set rF := entranceWithForms C x wt ops B banks
  set ws := rF.program
  have hP : ProgramOfLeaves ws := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hB := backward_of_leaves ws hP
  have hws : ws = (entranceBase C x wt K banks).program := ewf_program C x wt ops B banks (K := K)
  obtain ⟨hk1, p', hp', hoc⟩ := h
  obtain ⟨rfl, v, j, hj, rfl, -⟩ := side_node C x wt ops B banks hp'
  have hlenB : (entranceAt C x wt).program.length ≤ ws.length := by rw [hws]; simp [entranceBase]
  have hκl : siteOffset x v + j < ws.length :=
    lt_of_lt_of_le (siteNode_lt (C := C) (wt := wt) v (j := j) (by unfold nodesPerSite; omega)) hlenB
  have hr : ProgReach ws (siteOffset x v + j) q := by
    by_contra hr
    rw [portOccs_noReach hP hR hκl hq hr] at hoc; simp at hoc
  obtain ⟨c0, o0, hc0⟩ : ∃ c o, ws.getD (siteOffset x v + j) .empty = .letter c o := by
    rw [hws]; exact baseGetD_letter C x wt banks v (by unfold nodesPerSite; omega) (.inl (by omega))
  have hqk : q = siteOffset x v + j :=
    (progReach_leaf_iff (fun a b h => by rw [hc0] at h; cases h) (fun a h => by rw [hc0] at h; cases h)).mp hr
  subst hqk
  have hself : ∀ b kd, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws (siteOffset x v + j))
      (Cat.flatAddr ws (siteOffset x v + j), b) → kd = (0, b) := by
    intro b kd hk
    cases b
    · exact self_occ hB hF hκl hL hk
    · rw [portOccs_true_flip] at hk
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
      rw [self_occ hB hF hκl hL hk0]
      simp
  have e := hself _ _ hoc
  simp only [Prod.mk.injEq] at e
  refine ⟨rfl, e.1, e.2, ?_⟩
  rcases hk1 with ⟨p'', hp'', hc⟩ | ⟨p'', d, hp'', hc⟩
  · obtain ⟨rfl, -⟩ := side_node C x wt ops B banks (.inl hp'')
    exact .inl ⟨hp'', hc⟩
  · obtain ⟨rfl, -⟩ := side_node C x wt ops B banks (.inr ⟨d, hp''⟩)
    obtain ⟨-, -, -, rfl⟩ := entranceWithForms_readout C x wt ops B banks hp''
    exact .inr ⟨hp'', hc⟩

/-- A sealed node is no node of a side of the trees. -/
theorem seal_not_side {d : IDart x} (hd : icol x d = false) {q : ℕ} (hs : DartSeal x d q)
    (h : (∃ κ, (κ, q) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks)) ∨
      ∃ κ dd, (κ, q, dd) ∈ Record.readoutItems (entranceWithForms C x wt ops B banks)) : False := by
  obtain ⟨v, j, hj, rfl⟩ : ∃ v j, j < halfDegree x v ∧ q = siteOffset x v + j := by
    rcases h with ⟨κ, h⟩ | ⟨κ, dd, h⟩
    · obtain ⟨e, v, j, hj, hκ, -⟩ := side_node C x wt ops B banks (.inl h)
      exact ⟨v, j, hj, by rw [e, hκ]⟩
    · obtain ⟨e, v, j, hj, hκ, -⟩ := side_node C x wt ops B banks (.inr ⟨dd, h⟩)
      exact ⟨v, j, hj, by rw [e, hκ]⟩
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  unfold DartSeal at hs
  by_cases hv : dartSite x d = v
  · rw [hv] at hs hk
    exact seal_side_idx hk hj hs
  · have hb : ∀ i, SealN (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) i →
        siteOffset x (dartSite x d) ≤ i ∧ i < siteOffset x (dartSite x d) + nodesPerSite (halfDegree x (dartSite x d)) := by
      intro i hi
      unfold SealN keepNode keepDual at hi; unfold nodesPerSite
      split_ifs at hi <;> omega
    have := hb _ hs
    unfold nodesPerSite at this
    rcases ef_siteOffset_disjoint x hv with h | h <;> unfold nodesPerSite at h <;> omega

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
include hC hcov hF hR

/-- **The ribbons of the entrance as chains on its diagram** (Lemma 14.40, (R3); Lemma 14.21): any two occurrences
of a node of the program of the entrance with forms that is not a shared leaf are joined by a chain of steps of its
diagram (the field `chains` of `PlusRunInvW`). -/
theorem entrance_chains : Record.WRibbonsChain Cat K (entranceWithForms C x wt ops B banks) := by
  set rF := entranceWithForms C x wt ops B banks with hrF
  set ws := rF.program
  have hws : ws = (entranceBase C x wt K banks).program := ewf_program C x wt ops B banks (K := K)
  have hP : ProgramOfLeaves ws := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hP0 : ProgramOfLeaves (entranceBase C x wt K banks).program := hws ▸ hP
  have hB := backward_of_leaves ws hP
  have hfc := entranceWithForms_faces_ch (Cat := Cat) (K := K) C x wt ops B banks hC hP0 hF hR hcov
  have hsh := ewf_faceShape C x wt ops B banks (K := K)
  have hlen : rF.faces.length = (faceStarts x).length := hfc.length_eq
  -- the data of a face
  have face : ∀ f (hf : f < rF.faces.length),
      (rF.faces.getD f ([], [], 0)).2.1 = (faceWalk x ((faceStarts x)[f]'(hlen ▸ hf))).map (dartItems x) ∧
      ChIs Cat K (rF.exprLegs K) rF (Record.faceContent rF f) (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))
        (DartsNode x (faceWalk x ((faceStarts x)[f]'(hlen ▸ hf))).reverse)
        (DartsSeal x (faceWalk x ((faceStarts x)[f]'(hlen ▸ hf))).reverse) := by
    intro f hf
    obtain ⟨g1, h1⟩ := chForall₂_getElem hsh f hf
    obtain ⟨g2, h2⟩ := chForall₂_getElem hfc f hf
    have e : rF.faces.getD f ([], [], 0) = rF.faces[f] := List.getD_eq_getElem _ _ hf
    refine ⟨by rw [e]; exact h1, ?_⟩
    unfold Record.faceContent
    rw [e]
    exact h2
  intro q hq hsh0 hex Bk Bk' hBk hBk'
  -- the node has a nonempty string
  have hL : 0 < Cat.flatLen ws q := by
    obtain ⟨p, x0, hx0⟩ := hex
    cases x0 with
    | content f y =>
      obtain ⟨-, hp, -⟩ := hx0
      rw [length_word_flatAddr hq] at hp
      exact Nat.lt_of_le_of_lt (Nat.zero_le p) hp
    | side κ c k =>
      obtain ⟨hp, -⟩ := hx0
      exact Nat.lt_of_le_of_lt (Nat.zero_le p) hp
  set Q := Cat.flatAddr ws q
  have hQ : 0 < Cat.qLen ws Q := by rw [qLen_flatAddr hq]; exact hL
  -- the expansion of a content
  have tag : ∀ f (hf : f < rF.faces.length), ∃ c, EL Cat K (rF.exprLegs K) rF (Record.faceContent rF f) = some c ∧
      Record.nodeTagged Cat K rF (Record.faceContent rF f) = c := by
    intro f hf
    obtain ⟨-, ⟨-, -, -, c, hc, -⟩⟩ := face f hf
    exact ⟨c, hc, nodeTagged_of_EL hc⟩
  -- the status of the node in each face
  have status : ∀ f (hf : f < rF.faces.length),
      ChTgt Cat ws (Record.nodeTagged Cat K rF (Record.faceContent rF f))
          (Cat.ports ws (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))) Q ∨
        (DartsSeal x (faceWalk x ((faceStarts x)[f]'(hlen ▸ hf))).reverse q ∧
          ChOne Cat ws (Record.nodeTagged Cat K rF (Record.faceContent rF f)) Q) := by
    intro f hf
    obtain ⟨-, ⟨-, -, -, c, hc, -, hs⟩⟩ := face f hf
    rw [nodeTagged_of_EL hc]
    exact hs q hq hL
  have leaves : ∀ f (hf : f < rF.faces.length),
      LeavesInN Cat ws (DartsNode x (faceWalk x ((faceStarts x)[f]'(hlen ▸ hf))).reverse)
        (Record.nodeTagged Cat K rF (Record.faceContent rF f)) ∧
      (∀ a, DartsNode x (faceWalk x ((faceStarts x)[f]'(hlen ▸ hf))).reverse a → a < ws.length) := by
    intro f hf
    obtain ⟨-, ⟨-, hN, -, c, hc, hl, -⟩⟩ := face f hf
    rw [nodeTagged_of_EL hc]
    exact ⟨hl, hN⟩
  have startMem : ∀ f (hf : f < rF.faces.length), (faceStarts x)[f]'(hlen ▸ hf) ∈ faceStarts x :=
    fun f hf => List.getElem_mem _
  have colW : ∀ f (hf : f < rF.faces.length), ∀ e ∈ faceWalk x ((faceStarts x)[f]'(hlen ▸ hf)), icol x e = false :=
    fun f hf => icol_faceWalk x _ (start_props (startMem f hf)).1
  have itemsNode : ∀ f (hf : f < rF.faces.length), ∀ it ∈ faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)),
      ∃ a b, it = .node a b := by
    intro f hf it hit
    obtain ⟨d, -, a, b, h, -⟩ := mem_faceItems x (startMem f hf) hit
    exact ⟨a, b, h⟩
  -- an occurrence in a content chained to the target stands at an item of the target
  have atItem : ∀ f (hf : f < rF.faces.length) X, OccAtO Cat ws (Record.nodeTagged Cat K rF (Record.faceContent rF f)) 0 Q X →
      ChTgt Cat ws (Record.nodeTagged Cat K rF (Record.faceContent rF f))
          (Cat.ports ws (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))) Q →
      ∃ i, ∃ hi : i < (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf))).length, ∃ a b kd TB R w,
        (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))[i] = .node a b ∧ w = (Cat.flatAddr ws a, b) ∧
        TgtBlockAt (Cat := Cat) (ws := ws) (Record.nodeTagged Cat K rF (Record.faceContent rF f))
          (Cat.ports ws (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))) Q TB
          (Cat.ports ws ((faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf))).take i)) w R kd ∧
        Record.WChainLinked Cat K rF q (.content f X) (.content f TB) := by
    intro f hf X hX ht
    rcases ht X hX with ⟨_, hF', _⟩ | ⟨L, w, R, kd, TB, htb, hch⟩
    · exact hF'.elim
    obtain ⟨i, hi, ⟨a, b, he, hw⟩, hLe⟩ := ports_split_items _ (itemsNode f hf) htb.1
    subst hLe
    exact ⟨i, hi, a, b, kd, TB, R, w, he, hw, htb, wChain_of_chainO hf hch⟩
  by_cases hS : ∃ f, ∃ hf : f < rF.faces.length,
      ¬ ChTgt Cat ws (Record.nodeTagged Cat K rF (Record.faceContent rF f))
        (Cat.ports ws (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))) Q
  · -- a sealed node: all its occurrences in one face, on one chain
    obtain ⟨f₀, hf₀, hn⟩ := hS
    obtain ⟨⟨d, hdw, hds⟩, hone⟩ := (status f₀ hf₀).resolve_left hn
    have hdw' := List.mem_reverse.mp hdw
    have hdc := colW f₀ hf₀ d hdw'
    have only : ∀ Bx, Record.WBlockAt Cat K rF q Bx → ∃ X, Bx = .content f₀ X ∧
        OccAtO Cat ws (Record.nodeTagged Cat K rF (Record.faceContent rF f₀)) 0 Q X := by
      intro Bx hBx
      cases Bx with
      | content f X =>
        obtain ⟨hf, hX⟩ := hBx
        obtain ⟨hl, hN⟩ := leaves f hf
        obtain ⟨a, b, ha, hra, -⟩ := hl.occ hB hR hN hq hL hX
        obtain ⟨d', hd', hd'a⟩ := ha
        have hd'w := List.mem_reverse.mp hd'
        have hd'c := colW f hf d' hd'w
        have e := dartSeal_reach C x wt K banks hdc hd'c hds hd'a (by rw [← hws]; exact hra)
        subst e
        have hff := faces_walk_eq x (hlen ▸ hf) (hlen ▸ hf₀) hd'w hdw'
        subst hff
        exact ⟨X, rfl, hX⟩
      | side κ c off rev =>
        exfalso
        obtain ⟨rfl, -, -, hk⟩ := side_block C x wt ops B banks hF hR hq hL hBx
        rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩
        · exact seal_not_side C x wt ops B banks hdc hds (.inl ⟨_, hk⟩)
        · exact seal_not_side C x wt ops B banks hdc hds (.inr ⟨_, _, hk⟩)
    obtain ⟨X, rfl, hX⟩ := only Bk hBk
    obtain ⟨X', rfl, hX'⟩ := only Bk' hBk'
    exact wChain_of_chainO hf₀ (hone X X' hX hX')
  push_neg at hS
  have hslot : ∀ f (hf : f < rF.faces.length), Record.readingSlots Cat rF f =
      chSlotsOf Cat rF (Record.faceReading (rF.faces.getD f ([], [], 0))) := fun _ _ => rfl
  -- the place of an item of the target, against the reading
  have place : ∀ f (hf : f < rF.faces.length) i (hi : i < (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf))).length),
      ∃ rit : RItem, ItemSide Cat rF (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))[i] rit ∧
        ∀ k < Record.itemLen Cat rF rit.node,
          (Record.readingSlots Cat rF f)[Cat.pLen ws (Cat.ports ws
            ((faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf))).take i)) + k]? = some (rit.key, rit.sideCode, k) := by
    intro f hf i hi
    have hfs := face_itemSide (Cat := Cat) C x wt ops B banks (startMem f hf) (face f hf).1
    obtain ⟨h2, hR'⟩ := chForall₂_getElem hfs i hi
    refine ⟨_, hR', fun k hk => ?_⟩
    rw [hslot f hf]
    exact slots_at _ _ (hfs.imp fun _ _ h => h.pLen) i hi h2 k hk
  by_cases hside : ∃ κ, (κ, q) ∈ Record.crossingItems rF ∨ ∃ dd, (κ, q, dd) ∈ Record.readoutItems rF
  · -- the node of a side: everything is chained to the side
    obtain ⟨κ₀, hκ₀⟩ := hside
    obtain ⟨hqκ, v₀, j₀, hj₀, hκv, hcr⟩ := side_node C x wt ops B banks hκ₀
    subst hqκ
    have hql : ∃ c o, ws.getD q .empty = .letter c o := by
      rw [hws, hκv]; exact baseGetD_letter C x wt banks v₀ (by unfold nodesPerSite; omega) (.inl (by omega))
    set c₀ : ℕ := if (q, q) ∈ Record.crossingItems rF then 0 else 2 with hc₀
    set H : WBlock := .side q c₀ 0 (Record.sideDual rF q c₀)
    have hselfOcc : ∀ c, (0, Record.sideDual rF q c) ∈ portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws q,
        Record.sideDual rF q c) := by
      intro c
      have h0 : ((0 : ℕ), false) ∈ portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws q, false) := by
        simp [portOccs, subOcc, Q]
      cases hsd : Record.sideDual rF q c
      · exact h0
      · rw [portOccs_true_flip]
        refine List.mem_map.mpr ⟨_, h0, ?_⟩
        simp [Q]
    have hH : Record.WBlockAt Cat K rF q H := by
      rcases hcr with ⟨hc, -⟩ | ⟨hc, -⟩
      · have : c₀ = 0 := by rw [hc₀, if_pos hc]
        refine ⟨.inl ⟨q, hc, by omega⟩, q, .inl hc, hselfOcc c₀⟩
      · have hnc : (q, q) ∉ Record.crossingItems rF := fun h => key_cross_readout C x wt ops B banks h hc
        have : c₀ = 2 := by rw [hc₀, if_neg hnc]
        refine ⟨.inr ⟨q, 0, hc, this⟩, q, .inr ⟨0, hc⟩, hselfOcc c₀⟩
    have sideHub : ∀ c off rev, Record.WBlockAt Cat K rF q (.side q c off rev) →
        Record.WChainLinked Cat K rF q (.side q c off rev) H := by
      intro c off rev hb
      obtain ⟨-, rfl, rfl, hk⟩ := side_block C x wt ops B banks hF hR hq hL hb
      rcases hk with ⟨hk, hc⟩ | ⟨hk, rfl⟩
      · have hc0 : c₀ = 0 := by rw [hc₀, if_pos hk]
        have inv := ewf_crossing_inv C x wt ops B banks hk
        have sd0 : Record.sideDual rF q 0 = false := by unfold Record.sideDual; rw [inv]; rfl
        have sd1 : Record.sideDual rF q 1 = true := by unfold Record.sideDual; rw [inv]; rfl
        interval_cases c
        · rw [show H = .side q 0 0 (Record.sideDual rF q 0) by simp [H, hc0]]
          exact Relation.EqvGen.refl _
        · -- the far side, one step from the near side
          have hH0 : H = .side q 0 0 false := by simp [H, hc0, sd0]
          rw [hH0] at hH ⊢
          rw [sd1] at hb ⊢
          refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hH, hb, fun p hp => ?_⟩)
          refine ⟨rfl, .inl ⟨q, hk, rfl, rfl, by simpa [Record.wLetter] using hp, ?_⟩⟩
          simp [Record.wLetter]
      · have hnc : (q, q) ∉ Record.crossingItems rF := fun h => key_cross_readout C x wt ops B banks h hk
        have hc0 : c₀ = 2 := by rw [hc₀, if_neg hnc]
        rw [show H = .side q 2 0 (Record.sideDual rF q 2) by simp [H, hc0]]
        exact Relation.EqvGen.refl _
    have hub : ∀ Bx, Record.WBlockAt Cat K rF q Bx → Record.WChainLinked Cat K rF q Bx H := by
      intro Bx hBx
      cases Bx with
      | side κ c off rev =>
        obtain ⟨rfl, -⟩ := side_block C x wt ops B banks hF hR hq hL hBx
        exact sideHub c off rev hBx
      | content f X =>
        obtain ⟨hf, hX⟩ := hBx
        obtain ⟨i, hi, a, b, kd, TB, R', w, he, hw, htb, hch⟩ := atItem f hf X hX (hS f hf)
        obtain ⟨rit, hrit, hsl⟩ := place f hf i hi
        have hk : kd ∈ portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws a, b) := by rw [← hw]; exact htb.2.1
        rcases itemSide_occ hP hF hR hrit he hq hk with ⟨hqn, hk'⟩ | ⟨hqa, hda⟩
        · -- the side of the reading at the place
          have hplen : Cat.plen ws w = Record.itemLen Cat rF rit.node := by
            have := hrit.pLen
            rw [he, show Cat.ports ws [Item.node a b] = [w] by
              simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hw], pLen_single] at this
            exact this
          have st := wStep_tgt_side (K := K) hf hq htb (κ := rit.key) (c := rit.sideCode)
            (fun k hk2 => hsl k (by rw [← hplen]; exact hk2))
          obtain ⟨-, -, -, -, -, -, hside', -, -⟩ := hrit
          have hsb : Record.WBlockAt Cat K rF q (.side rit.key rit.sideCode kd.1 kd.2) := by
            refine ⟨?_, rit.node, ?_, hk'⟩
            · rcases hside' with ⟨h1, h2⟩ | ⟨dd, h1, h2⟩
              · exact .inl ⟨_, h1, h2⟩
              · exact .inr ⟨_, _, h1, h2⟩
            · rcases hside' with ⟨h1, -⟩ | ⟨dd, h1, -⟩
              · exact .inl h1
              · exact .inr ⟨dd, h1⟩
          have hkq : rit.key = q := (side_block C x wt ops B banks hF hR hq hL hsb).1
          have hTB : Record.WBlockAt Cat K rF q (.content f TB) := ⟨hf, htb.2.2.1⟩
          rw [hkq] at hsb st
          exact hch.trans _ _ _ ((Relation.EqvGen.rel _ _ ⟨hTB, hsb, st⟩).trans _ _ _ (sideHub _ _ _ hsb))
        · exfalso
          obtain ⟨c0, o0, hc0⟩ := hql
          rw [← hqa, hc0] at hda
          cases hda
    exact (hub Bk hBk).trans _ _ _ (Relation.EqvGen.symm _ _ (hub Bk' hBk'))
  · -- no side: the one item of the node
    push_neg at hside
    have noSide : ∀ κ c off rev, ¬ Record.WBlockAt Cat K rF q (.side κ c off rev) := by
      intro κ c off rev hb
      obtain ⟨rfl, -, -, hk⟩ := side_block C x wt ops B banks hF hR hq hL hb
      rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩
      · exact (hside κ).1 hk
      · exact (hside κ).2 0 hk
    have toItem : ∀ f X, Record.WBlockAt Cat K rF q (.content f X) → ∃ hf : f < rF.faces.length,
        ∃ i, ∃ hi : i < (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf))).length, ∃ b kd TB R w,
          (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))[i] = .node q b ∧ w = (Cat.flatAddr ws q, b) ∧
          TgtBlockAt (Cat := Cat) (ws := ws) (Record.nodeTagged Cat K rF (Record.faceContent rF f))
            (Cat.ports ws (faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf)))) Q TB
            (Cat.ports ws ((faceContentItems x ((faceStarts x)[f]'(hlen ▸ hf))).take i)) w R kd ∧
          Record.WChainLinked Cat K rF q (.content f X) (.content f TB) := by
      intro f X hBx
      obtain ⟨hf, hX⟩ := hBx
      obtain ⟨i, hi, a, b, kd, TB, R', w, he, hw, htb, hch⟩ := atItem f hf X hX (hS f hf)
      obtain ⟨rit, hrit, -⟩ := place f hf i hi
      have hk : kd ∈ portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws a, b) := by rw [← hw]; exact htb.2.1
      rcases itemSide_occ hP hF hR hrit he hq hk with ⟨hqn, -⟩ | ⟨hqa, -⟩
      · exfalso
        obtain ⟨-, -, -, -, -, -, hside', -, -⟩ := hrit
        rw [← hqn] at hside'
        rcases hside' with ⟨h1, -⟩ | ⟨dd, h1, -⟩
        · exact (hside _).1 h1
        · exact (hside _).2 dd h1
      · subst hqa
        exact ⟨hf, i, hi, b, kd, TB, R', w, he, hw, htb, hch⟩
    cases Bk with
    | side κ c off rev => exact absurd hBk (noSide κ c off rev)
    | content f₁ X₁ =>
    cases Bk' with
    | side κ c off rev => exact absurd hBk' (noSide κ c off rev)
    | content f₂ X₂ =>
    obtain ⟨hf₁, i₁, hi₁, b₁, kd₁, TB₁, R₁, w₁, he₁, hw₁, ht₁, hch₁⟩ := toItem f₁ X₁ hBk
    obtain ⟨hf₂, i₂, hi₂, b₂, kd₂, TB₂, R₂, w₂, he₂, hw₂, ht₂, hch₂⟩ := toItem f₂ X₂ hBk'
    obtain ⟨hff, hii⟩ := tail_pos_unique x (hlen ▸ hf₁) (hlen ▸ hf₂) hi₁ hi₂ (by rw [he₁, he₂]; rfl)
    subst hff hii
    rw [he₁] at he₂
    simp only [Item.node.injEq, true_and] at he₂
    subst he₂
    subst hw₁ hw₂
    have hkk : kd₁ = kd₂ := portOccs_flat_eq hB hP hF hR hq hL q hq b₁ kd₁ kd₂ ht₁.2.1 ht₂.2.1
    subst hkk
    have e0 := ht₁.2.2.2 0 hQ
    have e0' := ht₂.2.2.2 0 hQ
    rw [e0] at e0'
    have hleaf : TB₁.leaf = TB₂.leaf := by
      have := congrArg Prod.fst (Option.some.inj e0')
      simpa [blockLetter] using this
    obtain ⟨hl, hN⟩ := leaves f₁ hf₁
    have := hl.occ_eq hB hP hF hR hN hq hL ht₁.2.2.1 ht₂.2.2.1 hleaf
    subst this
    exact hch₁.trans _ _ _ (Relation.EqvGen.symm _ _ hch₂)

end Instance

end SymPlGH.Paper.Section14Record
