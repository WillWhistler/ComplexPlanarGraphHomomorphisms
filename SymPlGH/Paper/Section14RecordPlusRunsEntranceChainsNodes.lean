module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsExpr
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelFaces
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFold

/-!
# The program nodes of the sectors of the entrance

At a vertex of half-degree `m` with program nodes from `o`, the sector `k` writes its boxes, its cup and its
rotations on the nodes `o + j` for `j` in a set `secIdx m k` of positions (with the leaf `keepNode m o k` of its wire
`W_{s,1}`, on which the box of the edge of its pair is written); these sets are disjoint for distinct sectors of the
vertex (`secIdx_inj`). The nodes below a node `o + j` of the vertex are `o + j` and, when it is a dual, the leaf it
is the dual of (`rchIdx`, `reach_site`).

The **sealed nodes** of a sector (`SealN`): the leaf of its wire `W_{s,1}` and its dual, outside the first corner of
a vertex of half-degree at least two, and, at the last corner, the leaf of the class wire `W_{s,m}` and its dual.
A sealed node lies below the nodes of its own sector only (`seal_reach`), below no node of the items of the sector
after its incidence leg (`seal_tail`), and is no node of a crossing or of a readout (`seal_side`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Positions in a vertex -/

/-- **The positions of the nodes of the sector `k`** of a vertex of half-degree `m`. -/
def secIdx (m k j : ℕ) : Prop :=
  if m = 1 then j ≤ 2
  else if k = 0 then (j = 1 ∨ j = 4 * m - 1)
  else if k + 1 < m then (j = k + 1 ∨ j = m + k ∨ j = 2 * m + k ∨ j = 3 * m - 1 + k)
  else (j = 0 ∨ j = m ∨ j = 2 * m - 1 ∨ j = 2 * m ∨ j = 3 * m - 1 ∨ j = 4 * m - 2)

/-- **The positions below the position `j`** of a vertex of half-degree `m`: `j`, and the leaf of a dual. -/
def rchIdx (m j j' : ℕ) : Prop :=
  j' = j ∨ (m < j ∧ j ≤ 2 * m ∧ j' = j - m) ∨ (3 * m ≤ j ∧ j + 1 < 4 * m ∧ j' = j + 1 - m) ∨
    (4 * m ≤ j + 1 ∧ j' = 1)

/-- **The sealed nodes of the sector `k`** of a vertex of half-degree `m` with nodes from `o`. -/
def SealN (m o k q : ℕ) : Prop :=
  ((m = 1 ∨ k ≠ 0) ∧ (q = keepNode m o k ∨ q = keepDual m o k)) ∨ (2 ≤ m ∧ k + 1 = m ∧ (q = o + m ∨ q = o + 2 * m))

/-- The positions of the items of a sector after its incidence leg. -/
def tailIdx (m k t : ℕ) : Prop :=
  if m = 1 then t = 0 else if k = 0 then t = 4 * m - 1 else if k + 1 < m then (t = m + k ∨ t = k + 1)
  else (t = 2 * m - 1 ∨ t = 0)

theorem secIdx_lt_nodes {m k j : ℕ} (hk : k < m) (h : secIdx m k j) : j < nodesPerSite m := by
  unfold secIdx at h; unfold nodesPerSite; split_ifs at h <;> omega

theorem secIdx_inj {m k k' j : ℕ} (hk : k < m) (hk' : k' < m) (h : secIdx m k j) (h' : secIdx m k' j) : k = k' := by
  unfold secIdx at h h'; split_ifs at h h' <;> omega

theorem tailIdx_sec {m k t : ℕ} (hk : k < m) (h : tailIdx m k t) : secIdx m k t := by
  unfold tailIdx at h; unfold secIdx; split_ifs at h ⊢ <;> omega

theorem secIdx_keep {m k : ℕ} (hk : k < m) (o : ℕ) : ∃ j, secIdx m k j ∧ keepNode m o k = o + j := by
  unfold keepNode
  split_ifs with h0
  · exact ⟨1, by unfold secIdx; split_ifs <;> omega, rfl⟩
  · exact ⟨2 * m + k, by unfold secIdx; split_ifs <;> omega, by omega⟩

theorem secIdx_keepDual {m k : ℕ} (hk : k < m) (o : ℕ) : ∃ j, secIdx m k j ∧ keepDual m o k = o + j := by
  unfold keepDual
  split_ifs with h0 h2
  · exact ⟨2 * m + 1 + 2 * (m - 1), by unfold secIdx; split_ifs <;> omega, rfl⟩
  · exact ⟨m + 1, by unfold secIdx; split_ifs <;> omega, by omega⟩
  · exact ⟨3 * m - 1 + k, by unfold secIdx; split_ifs <;> omega, by omega⟩

/-- A sealed node lies below the nodes of its own sector only. -/
theorem seal_idx {m o k k' j j' : ℕ} (hk : k < m) (hk' : k' < m) (h : secIdx m k' j) (hr : rchIdx m j j')
    (hs : SealN m o k (o + j')) : k' = k := by
  unfold secIdx at h; unfold rchIdx at hr; unfold SealN keepNode keepDual at hs
  split_ifs at h hs <;> omega

/-- A sealed node lies below no item of its sector after its incidence leg. -/
theorem seal_tail_idx {m o k t j' : ℕ} (hk : k < m) (ht : tailIdx m k t) (hr : rchIdx m t j')
    (hs : SealN m o k (o + j')) : False := by
  unfold tailIdx at ht; unfold rchIdx at hr; unfold SealN keepNode keepDual at hs
  split_ifs at ht hs <;> omega

/-- A sealed node is no node of a crossing or a readout of its vertex. -/
theorem seal_side_idx {m o k j : ℕ} (hk : k < m) (hj : j < m) (hs : SealN m o k (o + j)) : False := by
  unfold SealN keepNode keepDual at hs
  split_ifs at hs <;> omega

/-- The nodes below the leaf of the wire `W_{s,1}` and below its dual are sealed. -/
theorem seal_of_keep {m o k j' : ℕ} (hk : k < m) (h1 : m = 1 ∨ k ≠ 0)
    (h : rchIdx m (keepNode m o k - o) j' ∨ rchIdx m (keepDual m o k - o) j') : SealN m o k (o + j') := by
  unfold rchIdx at h; unfold SealN; unfold keepNode keepDual at h ⊢
  split_ifs at h ⊢ <;> omega

/-- The nodes below the leaf of the class wire `W_{s,m}` and below its dual are sealed at the last corner. -/
theorem seal_of_last {m o k j' : ℕ} (hk : k + 1 = m) (h2 : 2 ≤ m) (h : rchIdx m m j' ∨ rchIdx m (2 * m) j') :
    SealN m o k (o + j') := by
  unfold rchIdx at h; unfold SealN
  right; omega

/-! ## The nodes of the program below a node of a vertex -/

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ) (K : RecordKit)
  (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem siteNode_not_cat (s : Bool) (w m o j a b : ℕ) : siteNode C s w m o j ≠ .cat a b := by
  unfold siteNode; split_ifs <;> simp

theorem siteNode_dual {s : Bool} {w m o j a : ℕ} (hj : j < nodesPerSite m) (hd : siteNode C s w m o j = .dual a) :
    ∃ t, rchIdx m j t ∧ a = o + t ∧ t < nodesPerSite m ∧ ∃ c b, siteNode C s w m o t = .letter c b := by
  have hnps : nodesPerSite m = 2 * m + 1 + 2 * (m - 1) + min 1 (m - 1) := rfl
  unfold siteNode at hd
  split_ifs at hd <;> cases hd <;>
    exact ⟨_, by unfold rchIdx; omega, rfl, by omega,
      by unfold siteNode; split_ifs <;> first | exact ⟨_, _, rfl⟩ | (exfalso; omega)⟩

/-- **The nodes below a node of a vertex.** -/
theorem reach_site (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (hj : j < nodesPerSite (halfDegree x v)) {q : ℕ}
    (h : ProgReach (entranceBase C x wt K banks).program (siteOffset x v + j) q) :
    ∃ j', rchIdx (halfDegree x v) j j' ∧ q = siteOffset x v + j' := by
  set m := halfDegree x v
  set o := siteOffset x v
  have hg := baseGetD_site C x wt banks (K := K) v j hj
  have leaf : ∀ t, t < nodesPerSite m → (∃ c b, siteNode C (shoreSide v) (C.readoutWire (wt v)) m o t = .letter c b) →
      ∀ q', ProgReach (entranceBase C x wt K banks).program (o + t) q' → q' = o + t := by
    intro t ht ⟨c, b, hc⟩ q' hr
    have hg' := baseGetD_site C x wt banks (K := K) v t ht
    rw [hc] at hg'
    exact (progReach_leaf_iff (fun a b h => by rw [hg'] at h; cases h) (fun a h => by rw [hg'] at h; cases h)).mp hr
  cases h with
  | refl => exact ⟨j, .inl rfl, rfl⟩
  | catL hc _ => rw [hg] at hc; exact absurd hc (siteNode_not_cat C _ _ _ _ _ _ _)
  | catR hc _ => rw [hg] at hc; exact absurd hc (siteNode_not_cat C _ _ _ _ _ _ _)
  | @dual _ a _ hd hr =>
    rw [hg] at hd
    obtain ⟨t, ht, rfl, htl, hlet⟩ := siteNode_dual C hj hd
    exact ⟨t, ht, leaf t htl hlet q hr⟩

/-- **The nodes of the sector of an unshaded dart.** -/
def DartNode (d : IDart x) (a : ℕ) : Prop :=
  ∃ j, secIdx (halfDegree x (dartSite x d)) (sectorIndex x d) j ∧ a = siteOffset x (dartSite x d) + j

/-- **The sealed nodes of an unshaded dart.** -/
def DartSeal (d : IDart x) (q : ℕ) : Prop :=
  SealN (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) q

theorem dartNode_lt {d : IDart x} (hd : icol x d = false) {a : ℕ} (h : DartNode x d a) :
    a < (entranceAt C x wt).program.length := by
  obtain ⟨j, hj, rfl⟩ := h
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  exact siteNode_lt (C := C) (wt := wt) _ (secIdx_lt_nodes hk hj)

/-- **The nodes of distinct sectors are distinct.** -/
theorem dartNode_inj {d d' : IDart x} (hd : icol x d = false) (hd' : icol x d' = false) {a : ℕ}
    (h : DartNode x d a) (h' : DartNode x d' a) : d = d' := by
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨j', hj', he⟩ := h'
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  have hk' : sectorIndex x d' < halfDegree x (dartSite x d') := ef_sectorIndex_lt x d' hd'
  have l1 := secIdx_lt_nodes hk hj
  have l2 := secIdx_lt_nodes hk' hj'
  by_cases hv : dartSite x d = dartSite x d'
  · refine ef_sectorIndex_inj x hd hd' hv ?_
    rw [hv] at hj l1 he hk
    have hjj : j = j' := by omega
    subst hjj
    exact secIdx_inj hk hk' hj hj'
  · rcases ef_siteOffset_disjoint x hv with h | h <;> omega

/-- **A sealed node lies below the nodes of its own sector only.** -/
theorem dartSeal_reach {d d' : IDart x} (hd : icol x d = false) (hd' : icol x d' = false) {q a : ℕ}
    (hs : DartSeal x d q) (ha : DartNode x d' a) (hr : ProgReach (entranceBase C x wt K banks).program a q) :
    d' = d := by
  obtain ⟨j, hj, rfl⟩ := ha
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  have hk' : sectorIndex x d' < halfDegree x (dartSite x d') := ef_sectorIndex_lt x d' hd'
  obtain ⟨j', hr', rfl⟩ := reach_site C x wt K banks _ (secIdx_lt_nodes hk' hj) hr
  have hlt : j' < nodesPerSite (halfDegree x (dartSite x d')) := by
    have := secIdx_lt_nodes hk' hj; unfold rchIdx at hr'; unfold nodesPerSite at this ⊢; omega
  by_cases hv : dartSite x d' = dartSite x d
  · refine ef_sectorIndex_inj x hd' hd hv ?_
    unfold DartSeal at hs
    rw [← hv] at hs hk
    exact seal_idx hk hk' hj hr' hs
  · exfalso
    unfold DartSeal at hs
    have hb : ∀ i, SealN (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) i →
        siteOffset x (dartSite x d) ≤ i ∧ i < siteOffset x (dartSite x d) + nodesPerSite (halfDegree x (dartSite x d)) := by
      intro i hi
      unfold SealN keepNode keepDual at hi; unfold nodesPerSite
      split_ifs at hi <;> omega
    have := hb _ hs
    rcases ef_siteOffset_disjoint x hv with h | h <;> omega

end Instance

end SymPlGH.Paper.Section14Record
