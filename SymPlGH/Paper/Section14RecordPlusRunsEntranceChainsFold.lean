module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsSteps

/-!
# The chains of occurrences of the contents of the faces of the entrance (Lemma 14.40, (R3))

Every sector of the entrance with forms is the cup of its incidence leg (at the first corner of a vertex of
half-degree at least two), or it is written with its items and its occurrences chained (`ChIs`) on the nodes of its
sector, every occurrence chained to the target except those of the leaf of `W_{s,m}` and its dual at the last corner,
which lie on one chain (`sectorStep_ch`). A pair of sectors keeps every occurrence chained to its target except those
of the sealed nodes of its two sectors, which lie on one chain (`pairStep_ch`); a face content juxtaposes its pairs,
whose sealed nodes lie below no node of another pair (`dartSeal_reach`), and so has its occurrences chained to its
target except those of the sealed nodes of its darts (`entranceWithForms_faces_ch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}

/-- The nodes of the sector `k` of a vertex of half-degree `m` with nodes from `o`. -/
def SecNode (m o k a : ℕ) : Prop := ∃ j, secIdx m k j ∧ a = o + j

/-- The nodes below the leaf of `W_{s,m}` and its dual, at the last corner of a vertex. -/
def SecS (ws : WordProgram) (m o k q : ℕ) : Prop :=
  m ≠ 1 ∧ k + 1 = m ∧ (ProgReach ws (o + m) q ∨ ProgReach ws (o + 2 * m) q)

variable (Cat K L) in
/-- **A sector written as the cup of its incidence leg or with its occurrences chained.** -/
def SecCh (r : Record) (i m o k : ℕ) : Prop :=
  (m ≠ 1 ∧ k = 0 ∧ CupIs Cat K L r i (keepDual m o k)) ∨
    ((m = 1 ∨ k ≠ 0) ∧ ChIs Cat K L r i (Item.node (keepDual m o k) false :: secTail m o k) (SecNode m o k)
      (SecS r.program m o k))

theorem tail_idx {m o k : ℕ} (hk : k < m) {it : Item} (h : it ∈ secTail m o k) :
    ∃ t b, tailIdx m k t ∧ it = Item.node (o + t) b := by
  unfold secTail at h
  unfold tailIdx
  split_ifs at h with h1 h0 h2
  · simp only [List.mem_singleton] at h; subst h; exact ⟨0, false, by simp [h1], rfl⟩
  · simp only [List.mem_singleton] at h; subst h
    refine ⟨4 * m - 1, true, by simp [h1, h0], ?_⟩
    have h2m : 2 ≤ m := by omega
    simp [keepDual, h0, h2m]; omega
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨m + k, false, by simp [h1, h0, h2], by simp; omega⟩
    · exact ⟨k + 1, false, by simp [h1, h0, h2], by simp; omega⟩
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨2 * m - 1, false, by simp [h1, h0, h2], by simp; omega⟩
    · exact ⟨0, false, by simp [h1, h0, h2], rfl⟩

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-! ## The nodes of the sectors -/

theorem secNode_lt (v : PublicExteriorSite (seedGraph x)) {k : ℕ} (hk : k < halfDegree x v) {a : ℕ}
    (h : SecNode (halfDegree x v) (siteOffset x v) k a) : a < (entranceBase C x wt K banks).program.length := by
  obtain ⟨j, hj, rfl⟩ := h
  have := siteNode_lt (C := C) (wt := wt) v (secIdx_lt_nodes hk hj)
  simp [entranceBase]; omega

theorem baseGetD_letter (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (hj : j < nodesPerSite (halfDegree x v))
    (hl : j ≤ halfDegree x v ∨ (2 * halfDegree x v < j ∧ j < 3 * halfDegree x v)) :
    ∃ c o, (entranceBase C x wt K banks).program.getD (siteOffset x v + j) .empty = .letter c o := by
  rw [baseGetD_site C x wt banks v j hj]
  unfold siteNode
  split_ifs <;> first | exact ⟨_, _, rfl⟩ | (exfalso; omega)

theorem baseGetD_keepNode (v : PublicExteriorSite (seedGraph x)) {k : ℕ} (hk : k < halfDegree x v) :
    ∃ c o, (entranceBase C x wt K banks).program.getD (keepNode (halfDegree x v) (siteOffset x v) k) .empty =
      .letter c o := by
  unfold keepNode
  split_ifs with h0
  · exact baseGetD_letter C x wt banks (K := K) v (by unfold nodesPerSite; omega) (.inl (by omega))
  · rw [Nat.add_assoc]
    exact baseGetD_letter C x wt banks (K := K) v (by unfold nodesPerSite; omega) (.inr ⟨by omega, by omega⟩)

/-- Below two nodes of one vertex with no common position below them, no common node. -/
theorem noReach_idx (v : PublicExteriorSite (seedGraph x)) {j j₂ : ℕ} (hj : j < nodesPerSite (halfDegree x v))
    (hj₂ : j₂ < nodesPerSite (halfDegree x v))
    (h : ∀ t t', rchIdx (halfDegree x v) j t → rchIdx (halfDegree x v) j₂ t' → t ≠ t') {q : ℕ}
    (hr : ProgReach (entranceBase C x wt K banks).program (siteOffset x v + j) q) :
    ¬ ProgReach (entranceBase C x wt K banks).program (siteOffset x v + j₂) q := by
  intro hr₂
  obtain ⟨t, ht, rfl⟩ := reach_site C x wt K banks v hj hr
  obtain ⟨t', ht', he⟩ := reach_site C x wt K banks v hj₂ hr₂
  exact h t t' ht ht' (by omega)

/-- The nodes below the leaf of `W_{s,m}` and its dual are sealed. -/
theorem secS_seal (v : PublicExteriorSite (seedGraph x)) {k q : ℕ} (hk : k < halfDegree x v)
    (h : SecS (entranceBase C x wt K banks).program (halfDegree x v) (siteOffset x v) k q) :
    SealN (halfDegree x v) (siteOffset x v) k q := by
  obtain ⟨h1, h2, hr | hr⟩ := h
  · obtain ⟨t, ht, rfl⟩ := reach_site C x wt K banks v (by unfold nodesPerSite; omega) hr
    exact seal_of_last h2 (by omega) (.inl ht)
  · obtain ⟨t, ht, rfl⟩ := reach_site C x wt K banks v (by unfold nodesPerSite; omega) hr
    exact seal_of_last h2 (by omega) (.inr ht)

/-- The nodes below the leaf of `W_{s,1}` and its dual are sealed. -/
theorem keep_seal (v : PublicExteriorSite (seedGraph x)) {k q : ℕ} (hk : k < halfDegree x v)
    (h1 : halfDegree x v = 1 ∨ k ≠ 0)
    (h : ProgReach (entranceBase C x wt K banks).program (keepNode (halfDegree x v) (siteOffset x v) k) q ∨
      ProgReach (entranceBase C x wt K banks).program (keepDual (halfDegree x v) (siteOffset x v) k) q) :
    SealN (halfDegree x v) (siteOffset x v) k q := by
  obtain ⟨j, hj, hje⟩ := secIdx_keep hk (siteOffset x v)
  obtain ⟨j', hj', hje'⟩ := secIdx_keepDual hk (siteOffset x v)
  rcases h with hr | hr
  · rw [hje] at hr
    obtain ⟨t, ht, rfl⟩ := reach_site C x wt K banks v (secIdx_lt_nodes hk hj) hr
    exact seal_of_keep hk h1 (.inl (by rw [hje, Nat.add_sub_cancel_left]; exact ht))
  · rw [hje'] at hr
    obtain ⟨t, ht, rfl⟩ := reach_site C x wt K banks v (secIdx_lt_nodes hk hj') hr
    exact seal_of_keep hk h1 (.inr (by rw [hje', Nat.add_sub_cancel_left]; exact ht))

/-- A sealed node lies below no item of its sector after the incidence leg. -/
theorem seal_tail (v : PublicExteriorSite (seedGraph x)) {k q : ℕ} (hk : k < halfDegree x v)
    (hs : SealN (halfDegree x v) (siteOffset x v) k q) :
    ∀ a b, Item.node a b ∈ secTail (halfDegree x v) (siteOffset x v) k →
      ¬ ProgReach (entranceBase C x wt K banks).program a q := by
  intro a b h hr
  obtain ⟨t, b', ht, he⟩ := tail_idx hk h
  simp only [Item.node.injEq] at he
  rw [he.1] at hr
  obtain ⟨t', ht', rfl⟩ := reach_site C x wt K banks v (secIdx_lt_nodes hk (tailIdx_sec hk ht)) hr
  exact seal_tail_idx hk ht ht' hs

/-- The leaf of `W_{s,m}` and its dual lie below neither the leaf of `W_{s,1}` nor its dual. -/
theorem secS_keep (v : PublicExteriorSite (seedGraph x)) {k q : ℕ} (hk : k < halfDegree x v)
    (h : SecS (entranceBase C x wt K banks).program (halfDegree x v) (siteOffset x v) k q) :
    ¬ ProgReach (entranceBase C x wt K banks).program (keepNode (halfDegree x v) (siteOffset x v) k) q ∧
      ¬ ProgReach (entranceBase C x wt K banks).program (keepDual (halfDegree x v) (siteOffset x v) k) q := by
  obtain ⟨h1, h2, hr⟩ := h
  have hk0 : k ≠ 0 := by omega
  have ek : keepNode (halfDegree x v) (siteOffset x v) k = siteOffset x v + (2 * halfDegree x v + k) := by
    simp [keepNode, hk0]; omega
  have ed : keepDual (halfDegree x v) (siteOffset x v) k = siteOffset x v + (3 * halfDegree x v - 1 + k) := by
    simp [keepDual, hk0]; omega
  rw [ek, ed]
  have hn : ∀ j, j < 4 * halfDegree x v → j < nodesPerSite (halfDegree x v) := by
    intro j hj; unfold nodesPerSite; omega
  rcases hr with hr | hr
  · exact ⟨noReach_idx C x wt banks v (hn _ (by omega)) (hn _ (by omega)) (by unfold rchIdx; omega) hr,
      noReach_idx C x wt banks v (hn _ (by omega)) (hn _ (by omega)) (by unfold rchIdx; omega) hr⟩
  · exact ⟨noReach_idx C x wt banks v (hn _ (by omega)) (hn _ (by omega)) (by unfold rchIdx; omega) hr,
      noReach_idx C x wt banks v (hn _ (by omega)) (hn _ (by omega)) (by unfold rchIdx; omega) hr⟩

/-! ## The sectors -/

variable (Cat K L) in
/-- The records before the final one, with a program of leaves and duals. -/
def PreC (r : Record) : Prop := PreF Cat K L r

theorem boxStep_chC (base₀ : ℕ) (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1) (hp : PreF Cat K L (boxStep banks base₀ R Lo tag t g r).1)
    {N : ℕ → Prop} (hN : ∀ a, N a → a < r.program.length) (hgN : ∀ a ∈ g, N a) (S : ℕ → Prop) :
    ChIs Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) N S := by
  have hmem : ENode.fixed t [] g ∈ (boxStep banks base₀ R Lo tag t g r).1.exprs := by
    show ENode.fixed t [] g ∈ (r.pushExprs _).exprs
    rw [Record.pushExprs_exprs]; simp
  have hc := hp.2 _ hmem
  simp only [PlusCatalogue.NodeCovered] at hc
  rw [show (boxStep banks base₀ R Lo tag t g r).1.program = r.program from Record.pushExprs_program _ _] at hc
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc
  exact boxStep_ch banks base₀ R Lo tag t g r k hk hg hN hgN S

variable (hC : EntranceClassWires C) (hP0 : ProgramOfLeaves (entranceBase C x wt K banks).program)
  (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
include hC hP0 hFC hFR

theorem sectorStep_ch (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hkm : k < halfDegree x v) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1) :
    SecCh Cat K L
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).2.node
      (halfDegree x v) (siteOffset x v) k := by
  have hkd := keepDual_lt (C := C) (wt := wt) v hkm
  set s := shoreSide v with hs
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have lt : ∀ j, j < nodesPerSite m → o + j < (entranceAt C x wt).program.length := fun j hj => siteNode_lt v hj
  have hnps : nodesPerSite m = 2 * m + 1 + 2 * (m - 1) + min 1 (m - 1) := rfl
  have hlen : (entranceAt C x wt).program.length ≤ r.program.length := by
    rw [hr]; simp [entranceBase]
  have hNlt : ∀ a, SecNode m o k a → a < r.program.length := fun a h => by
    rw [hr]; exact secNode_lt C x wt banks v hkm h
  have sn : ∀ j, secIdx m k j → SecNode m o k (o + j) := fun j h => ⟨j, h, rfl⟩
  have wc : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + j) = [(C.classWire s m j, false)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt j (by omega))]; exact efWord_class C x wt v j h1 h2
  have wcd : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + (m + j)) = [(C.classWire s m j, true)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt (m + j) (by omega))]; exact efWord_classDual C x wt v j h1 h2
  have wo : r.program.word o = [(C.readoutWire (wt v), true)] := by
    rw [hr, baseWord_lt (by simpa using lt 0 (by omega))]; exact efWord_readout C x wt v
  have wi : r.program.word (keepDual m o k) = [(C.classWire s 1 1, true)] := by
    rw [hr, baseWord_lt hkd]; exact efWord_keepDual C x wt hC v k hkm
  obtain ⟨jd, hjd, hjde⟩ := secIdx_keepDual hkm o
  unfold sectorStep at hp ⊢
  split_ifs at hp ⊢ with h1 h0 h2
  · -- a vertex of half-degree one: the box of the weight
    right
    refine ⟨Or.inl h1, ?_⟩
    have hk0 : k = 0 := by omega
    have hg : ∀ q ∈ [o + 2, o], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show o + 2 = o + (m + 1) by omega, wcd 1 le_rfl (by omega)]; rfl
      · rw [wo]; rfl
    rw [show secTail m o k = [Item.node o false] by simp [secTail, h1],
      show keepDual m o k = o + 2 by simp [keepDual, hk0, h1]]
    exact boxStep_chC (Cat := Cat) (K := K) (L := L) banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v))
      (B.wTag (wt v)) (C.wbox (wt v)) [o + 2, o] r hg hp hNlt (by
        intro a ha
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact sn 2 (by unfold secIdx; simp [h1])
        · exact ⟨0, by unfold secIdx; simp [h1], rfl⟩)
      (SecS _ m o k)
  · -- the first corner: the cup of the incidence leg
    left
    refine ⟨h1, h0, ?_⟩
    exact cupStep_is _ r (by omega) (by rw [wi]; rfl)
  · -- a middle corner: the split box, rotated
    right
    refine ⟨Or.inr h0, ?_⟩
    set b0 := boxStep banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1)) (B.sTag s m (k + 1))
      (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r
    have hb0 : StepOK b0.1 b0 := ⟨Extends.refl _, (boxStep_ok K banks _ _ _ _ _ _ r).1.2⟩
    have hext := (rotStep_ok K ops (o + m + (k + 1)) 1 hb0).1.1
    have hg : ∀ q ∈ [o + k + 1, keepDual m o k, o + m + k], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [show o + k + 1 = o + (k + 1) by omega, wc (k + 1) (by omega) (by omega)]; rfl
      · rw [wi]; rfl
      · rw [show o + m + k = o + (m + k) by omega, wcd k (by omega) (by omega)]; rfl
    have hb := boxStep_chC (Cat := Cat) (K := K) (L := L) banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1))
      (B.sTag s m (k + 1)) (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r hg (hp.of_extends hext)
      hNlt (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨k + 1, by unfold secIdx; simp [h1, h0, h2], by omega⟩
        · rw [hjde]; exact sn jd hjd
        · exact ⟨m + k, by unfold secIdx; simp [h1, h0, h2], by omega⟩) (fun _ => False)
    have hpb : b0.1.program = r.program := Record.pushExprs_program _ _
    have := rotStep_ch ops (o + m + (k + 1)) hb hp.1 (by rw [hpb, hr]; exact hP0) hFR (fun _ h => h.elim)
    rw [show secTail m o k = [Item.node (o + m + k) false, Item.node (o + k + 1) false] by simp [secTail, h1, h0, h2]]
    simpa using this.mono fun _ h => h.elim
  · -- the last corner: the split box, rotated, closed against the box of the weight
    right
    refine ⟨Or.inr h0, ?_⟩
    have hkm' : k + 1 = m := by omega
    set a := rotStep ops (o + 2 * m) 1
      (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r)
    set bb := boxStep banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1
    set j := juxtStep banks (bankBase C x wt) ops a.2 bb
    have hbox := boxStep_ok K banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r
    have ha := rotStep_ok K ops (o + 2 * m) 1 (⟨Extends.refl _, hbox.1.2⟩ : StepOK _ (boxStep banks (bankBase C x wt)
      (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m) [o + m, keepDual m o k, o + 2 * m - 1] r))
    have hbb := boxStep_ok K banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1
    have hj := juxtStep_ok K banks (bankBase C x wt) ops a.2 (⟨Extends.refl _, hbb.1.2⟩ : StepOK bb.1 bb)
      (lt_of_lt_of_le ha.1.2 hbb.1.1.length_le)
    have hc := closeStep_ok K 2 (o + m) (⟨Extends.refl _, hj.1.2⟩ : StepOK j.1 j)
    have hpj := hp.of_extends hc.1.1
    have hpbb := hpj.of_extends hj.1.1
    have hpa := hpbb.of_extends hbb.1.1
    have hpb := hpa.of_extends ha.1.1
    have hap : a.1.program = r.program := ha.1.1.program
    have hbp : (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r).1.program = r.program := Record.pushExprs_program _ _
    have hg : ∀ q ∈ [o + m, keepDual m o k, o + 2 * m - 1], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [wc m (by omega) le_rfl]; rfl
      · rw [wi]; rfl
      · rw [show o + 2 * m - 1 = o + (m + (m - 1)) by omega, wcd (m - 1) (by omega) (by omega)]; rfl
    have hg' : ∀ q ∈ [o + 2 * m, o], (a.1.program.word q).length = 1 := by
      intro q hq
      rw [hap]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show o + 2 * m = o + (m + m) by omega, wcd m (by omega) le_rfl]; rfl
      · rw [wo]; rfl
    have h1' := boxStep_chC (Cat := Cat) (K := K) (L := L) banks (bankBase C x wt) (B.sR s m m) (B.sL s m m)
      (B.sTag s m m) (C.split s m) [o + m, keepDual m o k, o + 2 * m - 1] r hg hpb hNlt (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact sn m (by unfold secIdx; simp [h1, h0, h2])
        · rw [hjde]; exact sn jd hjd
        · exact ⟨2 * m - 1, by unfold secIdx; simp [h1, h0, h2], by omega⟩) (fun _ => False)
    have h2' := rotStep_ch ops (o + 2 * m) h1' hpa.1 (by rw [hbp, hr]; exact hP0) hFR (fun _ h => h.elim)
    have h3' := boxStep_chC (Cat := Cat) (K := K) (L := L) banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v))
      (B.wTag (wt v)) (C.wbox (wt v)) [o + 2 * m, o] a.1 hg' hpbb (by rw [hap]; exact hNlt) (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨2 * m, by unfold secIdx; simp [h1, h0, h2], rfl⟩
        · exact ⟨0, by unfold secIdx; simp [h1, h0, h2], rfl⟩) (fun _ => False)
    have h4' := juxtStep_ch banks (bankBase C x wt) ops a.2 (rf := bb) (h2'.ext hbb.1.1) h3'
      (by rw [show bb.1.program = r.program from hbb.1.1.program.trans hap, hr]; exact hP0) hFR
      (fun _ h => h.elim) (fun _ h => h.elim)
    have hjp : j.1.program = r.program := hj.1.1.program.trans (hbb.1.1.program.trans hap)
    have hmd : (entranceBase C x wt K banks).program.getD (o + 2 * m) .empty = .dual (o + m) := by
      rw [show o + 2 * m = o + (m + m) by omega]; exact baseGetD_classDual C x wt banks v (by omega) le_rfl
    have hn4 : ∀ j', j' < 4 * m → j' < nodesPerSite m := by intro j' hj'; unfold nodesPerSite; omega
    have h5' := closeStep_ch 2 (o + m) (o + 2 * m) (rf := j)
      (c1 := [Item.node (keepDual m o k) false, Item.node (o + 2 * m - 1) false]) (d2 := [Item.node o false])
      ((h4'.monoN (N' := SecNode m o k) (fun a h => h.elim id id) (by rw [hjp]; exact hNlt)).mono
        (S' := fun _ => False) (fun _ h => h.elim id id))
      hp.1 rfl (by rw [hjp]; exact lt_of_lt_of_le (lt m (by omega)) hlen)
      (by rw [hjp, hr]; exact hP0) hFC hFR
      (by rw [hjp, hr]; exact baseGetD_letter C x wt banks (K := K) v (hn4 m (by omega)) (.inl le_rfl))
      (by rw [hjp, hr]; exact hmd)
      (by rw [hjp, wc m (by omega) le_rfl, show o + 2 * m = o + (m + m) by omega, wcd m (by omega) le_rfl]; rfl)
      (by
        rw [hjp]
        simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wc m (by omega) le_rfl, show o + 2 * m = o + (m + m) by omega, wcd m (by omega) le_rfl]
        rfl)
      (fun _ h => h.elim)
      (by
        intro q hq a' c' ha'
        rw [hjp, hr] at hq ⊢
        rw [hjde] at ha'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Item.node.injEq] at ha'
        have key : ∀ j₂, j₂ < 4 * m → (∀ t t', rchIdx m m t → rchIdx m j₂ t' → t ≠ t') →
            (∀ t t', rchIdx m (2 * m) t → rchIdx m j₂ t' → t ≠ t') →
            ¬ ProgReach (entranceBase C x wt K banks).program (o + j₂) q := by
          intro j₂ hj₂ e1 e2
          rcases hq with hq | hq
          · exact noReach_idx C x wt banks v (hn4 m (by omega)) (hn4 j₂ hj₂) e1 hq
          · exact noReach_idx C x wt banks v (hn4 (2 * m) (by omega)) (hn4 j₂ hj₂) e2 hq
        have hjdv : jd = 3 * m - 1 + k := by
          have := hjde; simp [keepDual, h0] at this; omega
        rcases ha' with (⟨rfl, -⟩ | ⟨rfl, -⟩) | ⟨rfl, -⟩
        · exact key jd (by omega) (by unfold rchIdx; omega) (by unfold rchIdx; omega)
        · rw [show o + 2 * m - 1 = o + (2 * m - 1) by omega]
          exact key (2 * m - 1) (by omega) (by unfold rchIdx; omega) (by unfold rchIdx; omega)
        · exact key 0 (by omega) (by unfold rchIdx; omega) (by unfold rchIdx; omega))
    rw [show secTail m o k = [Item.node (o + 2 * m - 1) false, Item.node o false] by simp [secTail, h1, h0, h2]]
    have hcp : (closeStep 2 (o + m) j).1.program = r.program := hc.1.1.program.trans hjp
    refine (h5'.mono ?_)
    rintro q (h | h)
    · exact h.elim
    · rw [hcp]; exact ⟨h1, hkm', by rw [← hjp]; exact h⟩

end Instance

end SymPlGH.Paper.Section14Record
