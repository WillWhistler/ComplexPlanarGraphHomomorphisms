module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCross
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTree

/-!
# The box of a closed tree and the closings avoid a node (Lemma 14.40)

A node `q` of the program occurs in no port of a leaf of the expansion of a detached tree whose nodes do not reach
`q`: the local tensors with their legs read leaves of letters, the cups and identities read nodes of the tree, and
the crossings of the colour letter with a port carry the occurrences of the port, of which there are none
(`vacLeavesFree_treeMap`, `Record.vacFree_detached`). A closing of a node that avoids `q`, by a node that does not
reach `q`, avoids `q` too (`Record.vacFree_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section Ports

variable {W : WordProgram} {q : ℕ} (hB : Backward W) (hFR : Cat.FlatReach) (hq : q < W.length)

/-- A port without an occurrence of `q`. -/
abbrev SlPF (Cat : PlusCatalogue Pd) (W : WordProgram) (q : ℕ) (w : ℕ × Bool) : Prop :=
  portOccs (Cat.plusProgram W) (Cat.flatAddr W q) w = []

include hB hFR hq in
theorem slPF_node {p : ℕ} (hp : VacGood W q p) (b : Bool) : SlPF Cat W q (Cat.flatAddr W p, b) :=
  hFR W hB p q hp.1 hq hp.2 b

include hq in
theorem slPF_leaf {a : Letter} (ha : a ∈ Cat.letters) (b : Bool) : SlPF Cat W q (Cat.leafAddr W a, b) :=
  portOccs_leaf ha (Cat.flatAddr_lt W q hq) b

include hq in
theorem slPF_empty : SlPF Cat W q (Cat.emptyAddr W, false) := portOccs_emptyAddr (Cat := Cat) W hq

theorem leafAddr_lt_n1_sl {a : Letter} (ha : a ∈ Cat.letters) : Cat.leafAddr W a < Cat.n1 W := by
  unfold PlusCatalogue.leafAddr PlusCatalogue.n1
  have := List.idxOf_lt_length_of_mem ha
  omega

theorem vf_leaf {d : CExpr Pd.R.signature} (hl : leavesFrom d 0 = [(0, d)])
    (h : ∀ bp ∈ leafPorts (Cat.plusProgram W) d, SlPF Cat W q bp.2) : VacLeavesFree Cat W q d := by
  intro e he bp hbp
  rw [hl, List.mem_singleton] at he; subst he; exact h bp hbp

theorem vf_identity {w : ℕ × Bool} (h : SlPF Cat W q w) : VacLeavesFree Cat W q (.identity w) :=
  vf_leaf rfl fun bp hbp => by simp only [leafPorts, List.mem_singleton] at hbp; subst hbp; exact h

theorem vf_cup {w : ℕ × Bool} (h : SlPF Cat W q w) : VacLeavesFree Cat W q (.cup w) :=
  vf_leaf rfl fun bp hbp => by simp only [leafPorts, List.mem_singleton] at hbp; subst hbp; exact h

theorem vf_cap {w : ℕ × Bool} (h : SlPF Cat W q w) : VacLeavesFree Cat W q (.cap w) :=
  vf_leaf rfl fun bp hbp => by simp only [leafPorts, List.mem_singleton] at hbp; subst hbp; exact h

theorem vf_table {l : ℕ} {s t : ℕ × Bool} (hs : SlPF Cat W q s) (ht : SlPF Cat W q t) :
    VacLeavesFree Cat W q (.table l s t) :=
  vf_leaf rfl fun bp hbp => by
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · exact hs
    · exact ht

theorem vf_occ (k : Fin Pd.R.signature.coupons) : VacLeavesFree Cat W q (.occ k) :=
  vf_leaf rfl fun bp hbp => by simp [leafPorts] at hbp

include hq in
theorem vf_idPorts : ∀ ps : List (ℕ × Bool), (∀ w ∈ ps, SlPF Cat W q w) → VacLeavesFree Cat W q (Cat.idPorts W ps)
  | [], _ => vf_identity (slPF_empty hq)
  | [w], h => vf_identity (h w (by simp))
  | w :: v :: ps, h => (vf_identity (h w (by simp))).tensor
      (vf_idPorts (v :: ps) fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))

include hq in
theorem vf_readsAt (i j : ℕ) : ∀ (off : ℕ) (v : Word), (∀ a ∈ v, a ∈ Cat.letters) →
    VacLeavesFree Cat W q (Cat.readsAt W (Cat.legTag W i j) off v)
  | _, [], _ => vf_identity (slPF_empty hq)
  | off, a :: v, h => by
    have ha := h a List.mem_cons_self
    exact (vf_table (slPF_leaf hq ha true) (slPF_leaf hq ha true)).tensor
      (vf_readsAt i j (off + 1) v fun b hb => h b (List.mem_cons_of_mem _ hb))

include hq in
theorem vf_wrapOcc (i j : ℕ) (k : Fin Pd.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) : VacLeavesFree Cat W q (Cat.wrapOcc W (Cat.legTag W i j) k u v) :=
  (vf_readsAt hq i j 0 u hu).comp ((vf_occ k).comp (vf_readsAt hq i j _ v hv))

include hq in
theorem vf_occAt {i j : ℕ} {k : Option (Fin Pd.R.signature.coupons)} {u v : Word} {e : CExpr Pd.R.signature}
    (h : Cat.occAt W (Cat.legTag W) i j k u v = some e) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) : VacLeavesFree Cat W q e := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at h
  obtain ⟨k', -, rfl⟩ := h
  exact vf_wrapOcc hq i j k' u v hu hv

include hq in
theorem vf_crossP (sc cc : Bool) {w : ℕ × Bool} (hw : SlPF Cat W q w) (hn : w.1 < Cat.n1 W) :
    VacLeavesFree Cat W q (Cat.crossProgram W sc cc w) := by
  obtain ⟨h₁, h₂, -⟩ := crossP_occs (Cat := Cat) (ws := W) hn (Cat.flatAddr_lt W q hq) sc cc
  refine vf_table ?_ ?_
  · show portOccs _ _ _ = []; rw [h₁]; exact hw
  · show portOccs _ _ _ = []; rw [h₂, hw]; rfl

include hq in
theorem vf_crossPinv (sc cc : Bool) {p : ℕ × Bool} (h₁ : SlPF Cat W q p) (h₂ : SlPF Cat W q (p.1, !p.2))
    (hn : p.1 < Cat.n1 W) : VacLeavesFree Cat W q (Cat.crossPinv W sc cc p) := by
  have hc := slPF_leaf (W := W) hq (Cat.colourLetter_mem sc cc) false
  exact ((vf_cup h₁).tensor ((vf_identity hc).tensor (vf_identity h₁))).comp
    (((vf_identity h₁).tensor ((vf_crossP hq sc cc h₂ hn).tensor (vf_identity h₁))).comp
      ((vf_identity h₁).tensor ((vf_identity hc).tensor (vf_cap h₁))))

/-- A list of ports, each in both readings without an occurrence of `q`, on nodes before the duals. -/
def SlPortsOK (Cat : PlusCatalogue Pd) (W : WordProgram) (q : ℕ) (ps : List (ℕ × Bool)) : Prop :=
  ∀ w ∈ ps, SlPF Cat W q w ∧ SlPF Cat W q (w.1, !w.2) ∧ w.1 < Cat.n1 W

include hq in
theorem vf_crossRight (sc cc : Bool) : ∀ ps : List (ℕ × Bool), SlPortsOK Cat W q ps →
    VacLeavesFree Cat W q (Cat.crossRight W sc cc ps)
  | [], _ => vf_identity (slPF_leaf hq (Cat.colourLetter_mem sc cc) false)
  | p :: ps, h => by
    obtain ⟨h₁, h₂, hn⟩ := h p List.mem_cons_self
    have hr : SlPortsOK Cat W q ps := fun w hw => h w (List.mem_cons_of_mem _ hw)
    exact ((vf_crossPinv hq sc cc h₁ h₂ hn).tensor (vf_idPorts hq ps fun w hw => (hr w hw).1)).comp
      ((vf_identity h₁).tensor (vf_crossRight sc cc ps hr))

include hq in
theorem vf_crossLeftRev (sc cc : Bool) : ∀ ps : List (ℕ × Bool), SlPortsOK Cat W q ps →
    VacLeavesFree Cat W q (Cat.crossLeftRev W sc cc ps)
  | [], _ => vf_identity (slPF_leaf hq (Cat.colourLetter_mem sc cc) false)
  | p :: ps, h => by
    obtain ⟨h₁, -, hn⟩ := h p List.mem_cons_self
    have hr : SlPortsOK Cat W q ps := fun w hw => h w (List.mem_cons_of_mem _ hw)
    exact ((vf_idPorts hq _ fun w hw => (hr w (List.mem_reverse.mp hw)).1).tensor
      (vf_crossP hq sc cc h₁ hn)).comp ((vf_crossLeftRev sc cc ps hr).tensor (vf_identity h₁))

include hq in
theorem vf_crossLeft (sc cc : Bool) (ps : List (ℕ × Bool)) (h : SlPortsOK Cat W q ps) :
    VacLeavesFree Cat W q (Cat.crossLeft W sc cc ps) :=
  vf_crossLeftRev hq sc cc ps.reverse fun w hw => h w (List.mem_reverse.mp hw)

include hB hFR hq in
theorem slPortsOK_node {p : ℕ} (hp : VacGood W q p) (b : Bool) : SlPortsOK Cat W q [(Cat.flatAddr W p, b)] := by
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  exact ⟨slPF_node hB hFR hq hp b, slPF_node hB hFR hq hp _, flatAddr_lt_n1' hp.1⟩

include hB hFR hq in
theorem slPortsOK_ports {items : List Item} (h : ∀ i b, Item.node i b ∈ items → VacGood W q i) :
    SlPortsOK Cat W q (Cat.ports W items) := by
  intro w hw
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hw
  obtain ⟨it, hit, hw⟩ := hw
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hw
    subst hw
    have hg := h i b hit
    exact ⟨slPF_node hB hFR hq hg b, slPF_node hB hFR hq hg _, flatAddr_lt_n1' hg.1⟩
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    have hl' := Cat.wl_listed a l hl
    exact ⟨slPF_leaf hq hl' false, slPF_leaf hq hl' true, leafAddr_lt_n1_sl hl'⟩

/-! ## The map of a detached tree -/

include hB hFR hq in
/-- **A listed readout with absorbed crossings on a node that does not reach `q`** avoids `q`. -/
theorem vf_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (e : CExpr Pd.R.signature), Cat.readoutMap W (Cat.legTag W) i s k d p j = some e →
      VacGood W q p → VacLeavesFree Cat W q e
  | 0, p, j, e, he, _ => by
    simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at he
    exact vf_occAt hq he (by simp [Cat.colourLetter_mem s false]) (Cat.wl_listed _)
  | d + 1, p, j, e, he, hp => by
    simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨xz, hxz, inner, hinner, rfl⟩ := he
    unfold readoutSplit at hxz
    split at hxz
    · rename_i l x hl
      split at hxz
      · rename_i y z hz
        cases hxz
        have hx := slGood_catR hB hp hl
        have hz' := slGood_catR hB (slGood_catL hB hp hl) hz
        have ih := vf_readoutMap i s k d z j inner hinner hz'
        have hc := slPF_leaf (W := W) hq (Cat.colourLetter_mem s false) false
        have h₁ := slPF_node (Cat := Cat) hB hFR hq hx false
        have h₂ := slPF_node (Cat := Cat) hB hFR hq hx true
        exact ((vf_identity hc).tensor (vf_cup h₂)).comp
          (((vf_crossRight hq s false _ (slPortsOK_node hB hFR hq hx true)).tensor (vf_identity h₁)).comp
            ((vf_identity h₂).tensor (ih.tensor (vf_identity h₁))))
      · cases hxz
    · cases hxz

mutual
/-- **The map of a detached tree whose nodes do not reach `q`** avoids `q`. -/
theorem vf_treeMap (hB : Backward W) (hFR : Cat.FlatReach) (hq : q < W.length) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (e : CExpr Pd.R.signature) (j' : ℕ),
      Cat.treeMap W (Cat.legTag W) i s t j = some (e, j') → t.NodesOK (VacGood W q) → VacLeavesFree Cat W q e
  | .equality cs, j, e, j', h, hok => vf_forestMap hB hFR hq i s cs j e j' h hok
  | .crossing _ p inv c, j, e, j', h, hok => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨cj, hcj, he, -⟩ := h
    subst he
    have ih := vf_treeMap hB hFR hq i s c j cj.1 cj.2 hcj hok.2
    have hp := hok.1
    have hc := slPF_leaf (W := W) hq (Cat.colourLetter_mem s false) false
    have h₁ := slPF_node (Cat := Cat) hB hFR hq hp false
    have h₂ := slPF_node (Cat := Cat) hB hFR hq hp true
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ((vf_identity hc).tensor (vf_cup h₂)).comp
        (((vf_crossRight hq s false _ (slPortsOK_node hB hFR hq hp true)).tensor (vf_identity h₁)).comp
          ((vf_identity h₂).tensor (ih.tensor (vf_identity h₁))))
    · exact ((vf_identity hc).tensor (vf_cup h₁)).comp
        (((vf_crossRight hq s false _ (slPortsOK_node hB hFR hq hp false)).tensor (vf_identity h₂)).comp
          ((vf_identity h₁).tensor (ih.tensor (vf_identity h₂))))
  | .readout _ k p d, j, e, j', h, hok => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e0, he0, he, -⟩ := h
    subst he
    exact vf_readoutMap hB hFR hq i s k d p j e0 he0 hok
  | .corner _, j, e, j', h, _ => by simp [PlusCatalogue.treeMap] at h

/-- The map of a forest of a detached tree whose nodes do not reach `q` avoids `q`. -/
theorem vf_forestMap (hB : Backward W) (hFR : Cat.FlatReach) (hq : q < W.length) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (e : CExpr Pd.R.signature) (j' : ℕ),
      Cat.forestMap W (Cat.legTag W) i s cs j = some (e, j') → cs.NodesOK (VacGood W q) → VacLeavesFree Cat W q e
  | .nil, j, e, j', h, _ => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, j', h, hok => vf_treeMap hB hFR hq i s t j e j' h hok.1
  | .cons t (.cons t' r'), j, e, j', h, hok => by
    simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨dup, hdup, tj, htj, rj, hrj, he, -⟩ := h
    subst he
    have hD := vf_occAt hq hdup (by simp [Cat.colourLetter_mem s false]) (by simp [Cat.colourLetter_mem s false])
    have hR := vf_forestMap hB hFR hq i s (.cons t' r') tj.2 rj.1 rj.2 hrj hok.2
    have hT := vf_treeMap hB hFR hq i s t (j + 1) tj.1 tj.2 htj hok.1
    exact hD.comp (hR.tensor hT)
end

end Ports

/-! ## The nodes -/

section Nodes

variable {R : Record} {q : ℕ}

/-- **A detached tree whose nodes do not reach `q`** avoids `q`, in its expansion and in its items. -/
theorem Record.vacFree_detached (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length)
    {j : ℕ} {t : RTree} {w : ℕ} (he : R.exprs[j]? = some (.detached t w)) (ht : t.NodesOK (VacGood R.program q)) :
    R.VacNodeFree Cat K q j ∧ R.VacLegsFree K q j := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  constructor
  · intro x hx
    rw [plusAt_eq Cat _ K R j hj, hej] at hx
    simp only [PlusCatalogue.nodePlus] at hx
    split at hx
    · rename_i m hm
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
      obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, hl, rfl⟩ := hx
      have hcl : ∀ (s c : Bool), SlPF Cat R.program q (Cat.colourPort R.program s c) := fun s c =>
        slPF_leaf hq (Cat.colourLetter_mem s c) false
      have hI := vf_occAt hq hincl (Cat.wl_listed m) (by simp [Cat.colourLetter_mem])
      have hO := vf_occAt hq hone (by simp) (by simp [Cat.colourLetter_mem])
      have hT := vf_occAt hq htwo (by simp [Cat.colourLetter_mem]) (by simp)
      have hM := vf_treeMap hB hFR hq j _ t 2 tm.1 tm.2 htm ht
      have hY := slPortsOK_ports (Cat := Cat) hB hFR hq (items := dualItems l) fun i b hm => by
        obtain ⟨b', hb'⟩ := dualItems_node hm
        exact RTree.items_nodesOK t l hl ht i b' hb'
      exact hI.comp (((vf_identity (hcl _ true)).tensor ((hO.comp hM).tensor (vf_identity (hcl _ false)))).comp
        (((vf_identity (hcl _ true)).tensor (vf_crossLeft hq _ false _ hY)).comp
          (hT.tensor (vf_idPorts hq _ fun w hw => (hY w hw).1))))
    · cases hx
  · intro x hx i b hib
    rw [exprLegs_eq K R j hj, hej] at hx
    simp only [ENode.legs, Option.map_eq_some_iff] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    simp only [List.mem_append, List.mem_map] at hib
    rcases hib with ⟨a, -, ha⟩ | hib
    · cases ha
    · obtain ⟨b', hb'⟩ := dualItems_node hib
      exact RTree.items_nodesOK t l hl ht i b' hb'

/-- **A closing of a node that avoids `q`, by a node that does not reach `q`**, avoids `q`. -/
theorem Record.vacFree_close (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length)
    {j a n p : ℕ} (he : R.exprs[j]? = some (.close a n p)) (ha : a < j) (hp : VacGood R.program q p)
    (hfa : R.VacNodeFree Cat K q a) (hla : R.VacLegsFree K q a) :
    R.VacNodeFree Cat K q j ∧ R.VacLegsFree K q j := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  constructor
  · intro x hx
    rw [plusAt_eq Cat _ K R j hj, hej] at hx
    simp only [PlusCatalogue.nodePlus, ha, ite_true] at hx
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨la, hla', hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨c, hc, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨dd, hdd, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hsp := splitItems_append n la.2 c.1 c.2 hc
    have hsp' := splitItems_append _ c.2 dd.1 dd.2 hdd
    have hit : ∀ i b, Item.node i b ∈ c.1 ++ dd.2 → VacGood R.program q i := by
      intro i b h
      refine hla la hla' i b (List.mem_append_right _ ?_)
      rw [hsp]
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (by rw [hsp']; exact List.mem_append_right _ h)
    have hY₁ := slPortsOK_ports (Cat := Cat) hB hFR hq (items := c.1) fun i b h => hit i b (List.mem_append_left _ h)
    have hY₂ := slPortsOK_ports (Cat := Cat) hB hFR hq (items := dd.2) fun i b h => hit i b (List.mem_append_right _ h)
    exact (hfa y hy).comp ((vf_idPorts hq _ fun w hw => (hY₁ w hw).1).tensor
      ((vf_cap (slPF_node hB hFR hq hp true)).tensor (vf_idPorts hq _ fun w hw => (hY₂ w hw).1)))
  · intro x hx i b hib
    rw [exprLegs_eq K R j hj, hej] at hx
    simp only [ENode.legs, ha, ite_true] at hx
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨c, hc, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨dd, hdd, hx⟩ := Option.bind_eq_some_iff.mp hx
    split_ifs at hx
    cases hx
    have hsp := splitItems_append n y.2 c.1 c.2 hc
    have hsp' := splitItems_append _ c.2 dd.1 dd.2 hdd
    simp only [List.mem_append] at hib
    rcases hib with h | h | h
    · exact hla y hy i b (List.mem_append_left _ h)
    · exact hla y hy i b (List.mem_append_right _ (by rw [hsp]; exact List.mem_append_left _ h))
    · exact hla y hy i b (List.mem_append_right _ (by rw [hsp, hsp']; simp [h]))

end Nodes

end SymPlGH.Paper.Section14Record
