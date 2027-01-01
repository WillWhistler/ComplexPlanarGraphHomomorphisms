module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceRunFields

/-!
# The shared leaves of the entrance have no occurrence

Every leaf below a leg of a box of the entrance with forms lies below a port of the expressions or is the node of an
item of a reading (`ewf_box_roots`): the leaves of the wires `W_{s,1}` are closed by the pairs of sectors, the leaf of
`W_{s,m}` by the last sector of its vertex, and the other leaves are the nodes of the crossings and the readout of the
sector. So a shared leaf is the leaf of no box leg and of no readout; since every letter of an occurrence lies on the
run of an end and carries the leaf letter of the occurrence, a shared leaf has no occurrence in a content, and none at
an item, whose node does not reach it (`entrance_sharedNoOcc`, the field `sharedNoOcc` of `PlusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-- **The nodes of the program that a list of nodes of the expressions uses as ports.** -/
def exprPorts (es : List ENode) : List ℕ := es.flatMap ENode.portRoots

theorem exprPorts_mono {E E' : List ENode} (h : E <+: E') {z : ℕ} (hz : z ∈ exprPorts E) : z ∈ exprPorts E' := by
  obtain ⟨t, rfl⟩ := h
  unfold exprPorts at *
  rw [List.flatMap_append]
  exact List.mem_append_left _ hz

theorem Extends.prefix {r r' : Record} (h : Extends r r') : r.exprs <+: r'.exprs := by
  obtain ⟨es, rfl⟩ := h
  rw [Record.pushExprs_exprs]
  exact List.prefix_append _ _

theorem closeStep_port (i p : ℕ) (rf : Record × BVForm) : p ∈ exprPorts (closeStep i p rf).1.exprs := by
  show p ∈ exprPorts (rf.1.pushExprs _).exprs
  rw [Record.pushExprs_exprs]
  simp [exprPorts, ENode.portRoots]

section Instance

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- The sector of an unshaded dart is the last of its vertex, of half-degree at least `2`. -/
def LastSector (d : Fin (board D x).dartCount) : Prop :=
  halfDegree x (dartSite x d) ≠ 1 ∧ sectorIndex x d ≠ 0 ∧ ¬ sectorIndex x d + 1 < halfDegree x (dartSite x d)

/-- **The ports of the sector of a dart**: the leaf of its wire `W_{s,1}`, and in the last sector of a vertex of
half-degree `m ≥ 2` the leaf of `W_{s,m}`. -/
def DartPorts (E : List ENode) (d : Fin (board D x).dartCount) : Prop :=
  dartKeep x d ∈ exprPorts E ∧
    (LastSector x d → siteOffset x (dartSite x d) + halfDegree x (dartSite x d) ∈ exprPorts E)

theorem sectorStep_port (s : Bool) (key m o k : ℕ) (r : Record) (h1 : m ≠ 1) (h0 : k ≠ 0) (h2 : ¬ k + 1 < m) :
    o + m ∈ exprPorts (sectorStep C x wt ops B banks s key m o k r).1.exprs := by
  unfold sectorStep
  simp only [h1, h0, h2, if_false]
  exact closeStep_port _ _ _

theorem dartStep_port (d : Fin (board D x).dartCount) (r : Record) (h : LastSector x d) :
    siteOffset x (dartSite x d) + halfDegree x (dartSite x d) ∈
      exprPorts (dartStep C x wt ops B banks d r).1.exprs :=
  sectorStep_port C x wt ops B banks _ _ _ _ _ r h.1 h.2.1 h.2.2

theorem juxtStep_extends (f₁ : BVForm) (rf : Record × BVForm) :
    Extends rf.1 (juxtStep banks (bankBase C x wt) ops f₁ rf).1 :=
  ⟨_, (juxtStep_eq banks (bankBase C x wt) ops f₁ rf).1⟩

theorem pairStep_ports (dR dL : Fin (board D x).dartCount) (r : Record) {E : List ENode}
    (h : (pairStep C x wt ops B banks dR dL r).1.exprs <+: E) : DartPorts x E dR ∧ DartPorts x E dL := by
  have hd : ∀ (d : Fin (board D x).dartCount) (r : Record), Extends r (dartStep C x wt ops B banks d r).1 :=
    fun d r => (dartStep_val C x wt K ops B banks d r).1.1
  have hc : ∀ (i p : ℕ) (rf : Record × BVForm), Extends rf.1 (closeStep i p rf).1 := fun _ _ _ => ⟨_, rfl⟩
  have hr : ∀ (p : ℕ) (rf : Record × BVForm), Extends rf.1 (rotStep ops p 1 rf).1 := fun _ _ => ⟨_, rfl⟩
  have h6 := (Extends.prefix (hc (dartItems x dR).length (dartKeep x dL) _)).trans h
  have h5 := (Extends.prefix (juxtStep_extends C x wt ops banks _ _)).trans h6
  have h4 := (Extends.prefix (hd dL _)).trans h5
  have h3 := (Extends.prefix (hr (dartKeepDual x dL) _)).trans h4
  have h2 := (Extends.prefix (hc 1 (dartKeep x dR) _)).trans h3
  have h1 := (Extends.prefix (juxtStep_extends C x wt ops banks _ _)).trans h2
  exact ⟨⟨exprPorts_mono h3 (closeStep_port _ _ _), fun hl => exprPorts_mono h1 (dartStep_port C x wt ops B banks dR _ hl)⟩,
    ⟨exprPorts_mono h (closeStep_port _ _ _), fun hl => exprPorts_mono h5 (dartStep_port C x wt ops B banks dL _ hl)⟩⟩

/-- **The boxes of the pairs of a list of darts lie at pairs whose sectors have their ports.** -/
theorem pairsRest_ports : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm) {E : List ENode},
    (pairsRest C x wt ops B banks l rf).1.exprs <+: E → ∀ g ∈ pairsGs x l, ∃ dR ∈ l, ∃ dL ∈ l,
      DartPorts x E dR ∧ DartPorts x E dL ∧ g ∈ [dartKeep x dR, dartKeep x dL] :: (dartGs x dR ++ dartGs x dL)
  | dR :: dL :: l, rf, E, h, g, hg => by
    simp only [pairsRest] at h
    have hp : (pairStep C x wt ops B banks dR dL rf.1).1.exprs <+: E :=
      (Extends.prefix (juxtStep_extends C x wt ops banks _ _)).trans
        ((Extends.prefix (pairsRest_spec_ext C x wt ops B banks l _)).trans h)
    have hpp := pairStep_ports C x wt ops B banks dR dL rf.1 hp
    simp only [pairsGs, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨dR, by simp, dL, by simp, hpp.1, hpp.2, by simp⟩
    · rw [List.mem_append, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact ⟨dR, by simp, dL, by simp, hpp.1, hpp.2, by simp [hg]⟩
      · exact ⟨dR, by simp, dL, by simp, hpp.1, hpp.2, by simp [hg]⟩
      · obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := pairsRest_ports l _ h g hg
        exact ⟨a, by simp [ha], b, by simp [hb], h1, h2, h3⟩
  | [], _, _, _, g, hg => by simp [pairsGs] at hg
  | [_], _, _, _, g, hg => by simp [pairsGs] at hg

theorem faceStep_ports (d : Fin (board D x).dartCount) (r : Record) {E : List ENode}
    (h : (faceStep C x wt ops B banks d r).1.exprs <+: E) : ∀ g ∈ faceGs x d, g = [] ∨ ∃ dR ∈ faceWalk x d,
      ∃ dL ∈ faceWalk x d, DartPorts x E dR ∧ DartPorts x E dL ∧
        g ∈ [dartKeep x dR, dartKeep x dL] :: (dartGs x dR ++ dartGs x dL) := by
  intro g hg
  unfold faceStep at h
  unfold faceGs at hg
  have hw : ∀ e, e ∈ (faceWalk x d).reverse → e ∈ faceWalk x d := fun e he => List.mem_reverse.mp he
  revert h hg hw
  cases (faceWalk x d).reverse with
  | nil => intro _ hg _; simp at hg; exact Or.inl hg
  | cons dR l =>
    cases l with
    | nil => intro _ hg _; simp at hg; exact Or.inl hg
    | cons dL l =>
      intro h hg hw
      simp only at h hg
      have hp : (pairStep C x wt ops B banks dR dL r).1.exprs <+: E :=
        (Extends.prefix (pairsRest_spec_ext C x wt ops B banks l _)).trans h
      have hpp := pairStep_ports C x wt ops B banks dR dL r hp
      right
      simp only [pairsGs, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨dR, hw _ (by simp), dL, hw _ (by simp), hpp.1, hpp.2, by simp⟩
      · rw [List.mem_append, List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · exact ⟨dR, hw _ (by simp), dL, hw _ (by simp), hpp.1, hpp.2, by simp [hg]⟩
        · exact ⟨dR, hw _ (by simp), dL, hw _ (by simp), hpp.1, hpp.2, by simp [hg]⟩
        · obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := pairsRest_ports C x wt ops B banks l _ h g hg
          exact ⟨a, hw _ (by simp [ha]), b, hw _ (by simp [hb]), h1, h2, h3⟩

theorem facesStep_ports : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record) {E : List ENode},
    (facesStep C x wt ops B banks first ds r).1.exprs <+: E → ∀ d ∈ ds, ∀ g ∈ faceGs x d, g = [] ∨
      ∃ dR ∈ faceWalk x d, ∃ dL ∈ faceWalk x d, DartPorts x E dR ∧ DartPorts x E dL ∧
        g ∈ [dartKeep x dR, dartKeep x dL] :: (dartGs x dR ++ dartGs x dL)
  | _, [], _, _, _, d, hd => by simp at hd
  | first, d' :: ds, r, E, h, d, hd => by
    have hrest : (facesStep C x wt ops B banks false ds
        (if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d' r)
          else faceStep C x wt ops B banks d' r).1).1.exprs <+: E := h
    rcases List.mem_cons.mp hd with rfl | hd
    · have hf : (faceStep C x wt ops B banks d r).1.exprs <+: E := by
        refine List.IsPrefix.trans ?_ ((Extends.prefix (facesStep_ext C x wt ops B banks false ds _)).trans hrest)
        split_ifs
        · exact Extends.prefix (scalarsStep_ext _ _)
        · exact List.prefix_refl _
      exact faceStep_ports C x wt ops B banks d r hf
    · exact facesStep_ports false ds _ hrest d hd

theorem mem_sectorItems_node {o m k j : ℕ}
    (h : (1 ≤ k ∧ j = o + k) ∨ (k + 1 = m ∧ j = o) ∨ (k + 1 < m ∧ j = o + (k + 1))) :
    j ∈ (sectorItems o m k).map RItem.node := by
  unfold sectorItems
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · simp [h1]
  · simp [h1]
  · simp [h1]

theorem rootN_dartKeep (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    rootN (entranceBase C x wt K banks).program (dartKeep x d) = dartKeep x d := by
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  have hm := halfDegree_pos x (dartSite x d)
  unfold dartKeep keepNode
  split_ifs with h0
  · have hg := baseGetD_site (K := K) C x wt banks (dartSite x d) 1 (by unfold nodesPerSite; omega)
    unfold siteNode at hg
    rw [if_neg (by omega), if_pos hm] at hg
    exact rootN_letter hg
  · have hg := baseGetD_site (K := K) C x wt banks (dartSite x d)
      (2 * halfDegree x (dartSite x d) + sectorIndex x d) (by unfold nodesPerSite; omega)
    unfold siteNode at hg
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hg
    rw [show siteOffset x (dartSite x d) + 2 * halfDegree x (dartSite x d) + sectorIndex x d =
      siteOffset x (dartSite x d) + (2 * halfDegree x (dartSite x d) + sectorIndex x d) by omega]
    exact rootN_letter hg

/-- **The leaves below the legs of the boxes of the sector of a dart** are its ports or the nodes of its items. -/
theorem dartGs_roots (d : Fin (board D x).dartCount) (hd : icol x d = false) {E : List ENode} (hp : DartPorts x E d) :
    ∀ g ∈ dartGs x d, ∀ n ∈ g, rootN (entranceBase C x wt K banks).program n ∈ exprPorts E ∨
      rootN (entranceBase C x wt K banks).program n ∈ (dartItems x d).map RItem.node := by
  intro g hg n hn
  unfold dartGs secGs at hg
  have hdi : dartItems x d = sectorItems (siteOffset x (dartSite x d)) (halfDegree x (dartSite x d))
    (sectorIndex x d) := rfl
  rw [hdi]
  set v := dartSite x d
  set m := halfDegree x v
  set o := siteOffset x v
  set k := sectorIndex x d
  have hk : k < m := ef_sectorIndex_lt x d hd
  have hm := halfDegree_pos x v
  have hlet : ∀ j, j < nodesPerSite m → (j = 0 ∨ (1 ≤ j ∧ j ≤ m) ∨ (2 * m < j ∧ j < 3 * m)) →
      rootN (entranceBase C x wt K banks).program (o + j) = o + j := by
    intro j hj hc
    have hg := baseGetD_site (K := K) C x wt banks v j hj
    unfold siteNode at hg
    split_ifs at hg
    all_goals first | exact rootN_letter hg | omega
  have hcd : ∀ j, 1 ≤ j → j ≤ m → rootN (entranceBase C x wt K banks).program (o + (m + j)) = o + j := by
    intro j h1 h2
    rw [rootN_dual (baseGetD_classDual (K := K) C x wt banks v h1 h2) (by omega)]
    exact hlet j (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨h1, h2⟩))
  have hkn : rootN (entranceBase C x wt K banks).program (keepNode m o k) = keepNode m o k :=
    rootN_dartKeep C x wt banks (K := K) d hd
  have hkd : rootN (entranceBase C x wt K banks).program (keepDual m o k) = keepNode m o k := by
    rw [rootN_dual (baseGetD_keepDual (K := K) C x wt banks v hk) (by unfold keepDual keepNode; split_ifs <;> omega),
      hkn]
  have ho : rootN (entranceBase C x wt K banks).program o = o := by
    simpa using hlet 0 (by unfold nodesPerSite; omega) (Or.inl rfl)
  have hkeep : keepNode m o k ∈ exprPorts E := hp.1
  by_cases h1 : m = 1
  · have hk0 : k = 0 := by omega
    simp only [h1, if_true, List.mem_singleton] at hg
    subst hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · left
      rw [show o + 2 = o + (m + 1) by omega, hcd 1 le_rfl (by omega)]
      simpa [keepNode, hk0] using hkeep
    · right; rw [ho]; exact mem_sectorItems_node (Or.inr (Or.inl ⟨by omega, rfl⟩))
  · by_cases h0 : k = 0
    · simp [h1, h0] at hg
    · by_cases h2 : k + 1 < m
      · simp only [h1, h0, h2, if_false, if_true, List.mem_singleton] at hg
        subst hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · right
          rw [show o + k + 1 = o + (k + 1) by omega,
            hlet (k + 1) (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
          exact mem_sectorItems_node (Or.inr (Or.inr ⟨h2, rfl⟩))
        · left; rw [hkd]; exact hkeep
        · right
          rw [show o + m + k = o + (m + k) by omega, hcd k (by omega) (by omega)]
          exact mem_sectorItems_node (Or.inl ⟨by omega, rfl⟩)
      · have hl : LastSector x d := ⟨h1, h0, h2⟩
        have hom : o + m ∈ exprPorts E := hp.2 hl
        simp only [h1, h0, h2, if_false, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl | rfl
          · left
            rw [hlet m (by unfold nodesPerSite; omega) (Or.inr (Or.inl ⟨by omega, le_rfl⟩))]
            exact hom
          · left; rw [hkd]; exact hkeep
          · right
            rw [show o + 2 * m - 1 = o + (m + (m - 1)) by omega, hcd (m - 1) (by omega) (by omega)]
            exact mem_sectorItems_node (Or.inl ⟨by omega, by omega⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · left
            rw [show o + 2 * m = o + (m + m) by omega, hcd m (by omega) le_rfl]
            exact hom
          · right; rw [ho]; exact mem_sectorItems_node (Or.inr (Or.inl ⟨by omega, rfl⟩))

/-- **Every leaf below a leg of a box of the entrance** lies below a port of the expressions or is the node of an
item of a reading. -/
theorem ewf_box_roots : ∀ g ∈ boxGs (entranceWithForms C x wt ops B banks).exprs, ∀ n ∈ g,
    rootN (entranceWithForms C x wt ops B banks).program n ∈ exprPorts (entranceWithForms C x wt ops B banks).exprs ∨
      rootN (entranceWithForms C x wt ops B banks).program n ∈ Record.itemNodes (entranceWithForms C x wt ops B banks) := by
  intro g hg n hn
  rw [ewf_boxGs] at hg
  obtain ⟨d₀, hd₀, hg⟩ := List.mem_flatMap.mp hg
  have hE : (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1.exprs <+:
      (entranceWithForms C x wt ops B banks).exprs := List.prefix_refl _
  have hcol := icol_faceWalk x d₀ (start_props hd₀).1
  have hitem : ∀ d ∈ faceWalk x d₀, ∀ j ∈ (dartItems x d).map RItem.node,
      j ∈ Record.itemNodes (entranceWithForms C x wt ops B banks) := by
    intro d hd j hj
    obtain ⟨f, hf, hfe⟩ := forall₂_exists_left (ewf_faceShape C x wt ops B banks (K := K)) d₀ hd₀
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hj
    unfold Record.itemNodes
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ?_))
    unfold Record.allItems
    refine List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨dartItems x d, ?_, hit⟩⟩
    rw [hfe]; exact List.mem_map_of_mem hd
  rw [ewf_program C x wt ops B banks (K := K)]
  rcases facesStep_ports C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks) hE d₀ hd₀ g hg with
    rfl | ⟨dR, hR, dL, hL, pR, pL, hg⟩
  · simp at hn
  · simp only [List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | (hg | hg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      left
      rcases hn with rfl | rfl
      · rw [rootN_dartKeep C x wt banks (K := K) _ (hcol _ hR)]; exact pR.1
      · rw [rootN_dartKeep C x wt banks (K := K) _ (hcol _ hL)]; exact pL.1
    · rcases dartGs_roots C x wt banks (K := K) dR (hcol _ hR) pR g hg n hn with h | h
      · exact Or.inl h
      · exact Or.inr (hitem dR hR _ h)
    · rcases dartGs_roots C x wt banks (K := K) dL (hcol _ hL) pL g hg n hn with h | h
      · exact Or.inl h
      · exact Or.inr (hitem dL hL _ h)

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
  (hF : Cat.FlatCat) (hR : Cat.FlatReach)
include hC hcov hF hR

/-- **A shared leaf of the entrance has no occurrence** (the field `sharedNoOcc` of `PlusRunInvW`). -/
theorem entrance_sharedNoOcc : ∀ q < (entranceWithForms C x wt ops B banks).program.length,
    Record.SharedLeaf K (entranceWithForms C x wt ops B banks) q →
    ∀ p y, ¬ Record.WOcc Cat K (entranceWithForms C x wt ops B banks) q p y := by
  set rF := entranceWithForms C x wt ops B banks
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hb : Backward rF.program := backward_of_leaves _ hP
  intro q hq hsh p y hy
  have hfree : ∀ z, (z ∈ exprPorts rF.exprs ∨ z ∈ Record.itemNodes rF) → ¬ ProgReach rF.program z q := by
    rintro z (hz | hz)
    · exact hsh.portFree z hz
    · exact hsh.2 z hz
  have hself : ¬ (q ∈ exprPorts rF.exprs ∨ q ∈ Record.itemNodes rF) := fun h => hfree q h (.refl q)
  obtain ⟨c, o, hco, -⟩ := hsh.1
  cases y with
  | side κ c' k =>
    obtain ⟨-, -, p', hp', kd, hkd, -⟩ := hy
    have hn : p' ∈ Record.itemNodes rF := by
      rw [mem_itemNodes]
      rcases hp' with h | ⟨d, h⟩
      · exact Or.inr (Or.inl ⟨κ, h⟩)
      · exact Or.inr (Or.inr ⟨κ, d, h⟩)
    have hp'l : p' < rF.program.length := by
      have hlenB : (entranceAt C x wt).program.length ≤ rF.program.length := by
        rw [ewf_program C x wt ops B banks (K := K)]; simp [entranceBase]
      rcases hp' with h | ⟨d, h⟩
      · obtain ⟨v, j, h1, h2, -, rfl⟩ := entranceWithForms_crossing C x wt ops B banks h
        exact lt_of_lt_of_le (siteNode_lt (C := C) (wt := wt) v (by unfold nodesPerSite; omega)) hlenB
      · obtain ⟨v, -, rfl, -⟩ := entranceWithForms_readout C x wt ops B banks h
        have := siteNode_lt (C := C) (wt := wt) v (j := 0) (by unfold nodesPerSite; have := halfDegree_pos x v; omega)
        exact lt_of_lt_of_le (by simpa using this) hlenB
    rw [hR rF.program hb p' q hp'l hq (hfree p' (Or.inr hn))] at hkd
    simp at hkd
  | content f z =>
    obtain ⟨hf, hz⟩ := hy
    obtain ⟨d₀, -, -, hl⟩ := face_lab_trace C x wt ops B banks hC hcov hF hf
    obtain ⟨hlab, hrun⟩ := leafLab_occ (mk := legMk Cat rF) (none₀ := none) hb hP hF hR hl.1 hq hz
    have hlab' : ewfLab C x wt ops B banks Cat K (.content f z) = some (q, p) := by
      rw [show ewfLab C x wt ops B banks Cat K (.content f z) = Cat.traceLeaf rF.program (q + 1) q p from hlab,
        PlusCatalogue.traceLeaf, hco]
    have hRL := entrance_runLabels C x wt ops B banks hC hcov hF
    obtain ⟨a, ha, hza⟩ := hRL.cover (.content f z) ⟨hf, hrun⟩
    have hla : ewfLab C x wt ops B banks Cat K a = some (q, p) := (hRL.linked hza).symm.trans hlab'
    rcases ewf_end_cases C x wt ops B banks hC hcov hF a ha with ⟨f', e, rfl, -, -, hpair⟩ | ⟨κ, k, rfl, -, hκ⟩
    · rw [hla] at hpair
      have hm : some (q, p) ∈ (boxPairs Cat rF.program rF.exprs 0).map Prod.snd := List.mem_map_of_mem hpair
      rw [boxPairs_snd] at hm
      obtain ⟨g, hg, hgl⟩ := List.mem_flatMap.mp hm
      have hc1 : 0 < (blockLabels Cat rF.program g).count (some (q, p)) := List.count_pos_iff.mpr hgl
      have hc2 := count_blockLabels (Cat := Cat) hP (q, p) g
      have hmem : q ∈ g.map (rootN rF.program) := List.count_pos_iff.mp (lt_of_lt_of_le hc1 hc2)
      obtain ⟨n, hn, hnq⟩ := List.mem_map.mp hmem
      exact hself (hnq ▸ ewf_box_roots C x wt ops B banks g hg n hn)
    · rw [hla] at hκ
      simp only [Option.some.injEq, Prod.mk.injEq] at hκ
      obtain ⟨rfl, -⟩ := hκ
      obtain ⟨p', d, hp', -, -, -⟩ := ha
      obtain ⟨v, rfl, rfl, -⟩ := entranceWithForms_readout C x wt ops B banks hp'
      exact hself (Or.inr ((mem_itemNodes).mpr (Or.inr (Or.inr ⟨_, d, hp'⟩))))

end Instance

end SymPlGH.Paper.Section14Record
