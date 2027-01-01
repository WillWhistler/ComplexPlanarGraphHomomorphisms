module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksReach
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh

/-!
# The chains through the box from the occurrences of its content (Lemma 14.40, (R3); Lemma 14.22)

For a tree put into a box (`Record.TreeBox`) whose box reads its target port by port, one port for each item of the
tree, the items backwards, each port carrying the occurrences of the far side of the fresh crossing of its item
(`Record.BoxPorts`), the chains through the box (`Record.TreeBoxBlocks`) follow from three facts about the content of
the box (`Record.TreeBox.treeBoxBlocks`): every occurrence of an old node is chained to one standing at the target;
at every port each occurrence of the port stands at the target; two occurrences standing letter by letter at places of
the target that the tree pairs are chained. An occurrence at the target is one step from the occurrence at the far
side of the fresh crossing of the item of its port, at the same letters (`box_far_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

/-- The ports of the target of the box: one for each item of the tree, the items backwards. -/
def boxPortList (t : RTree) (wp : ℕ → ℕ × Bool) : List (ℕ × Bool) := (List.range t.ritems.length).reverse.map wp

/-- **The box reads its target port by port** (see the head of the file), for the nodes below `n₀`. -/
structure Record.BoxPorts (Cat : PlusCatalogue P) (r : Record) (t : RTree) (wp : ℕ → ℕ × Bool) (n₀ : ℕ) : Prop where
  plen : ∀ i, i < t.ritems.length → Cat.plen r.program (wp i) = Record.itemLen Cat r (tItem t i).node
  occ : ∀ q, q < n₀ → ∀ i, i < t.ritems.length →
    portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (wp i) =
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program (tItem t i).node, !Record.sideDual r (tItem t i).key (tItem t i).sideCode)

/-- **Every occurrence chained to the target**, by bands and crossings: every occurrence of `Q` in `c` is chained to
one standing at the target, read as the ports `W`. -/
def FreshRepX (Cat : PlusCatalogue P) (ws : WordProgram) (c : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) :
    Prop :=
  ∀ B, OccAtO Cat ws c 0 Q B → ∃ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) c W Q TB L w R kd ∧
    ChainX Cat ws c 0 Q B TB

theorem FreshRepX.of_freshRep {ws : WordProgram} {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (h : FreshRep (Cat := Cat) (ws := ws) c (fun _ => False) W Q) : FreshRepX Cat ws c W Q := fun B hB => by
  rcases h B hB with ⟨_, hF, _⟩ | ⟨L, w, R, kd, TB, ht, hc⟩
  · exact hF.elim
  · exact ⟨L, w, R, kd, TB, ht, ChainX.of_chainO hc⟩

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

/-- **The places of the ports of the target**: the letter `m` of the port of the item at the place `j` of the ports
stands where the box face reads the far letter `m` of the fresh crossing of that item. -/
theorem boxSlots_port {wp : ℕ → ℕ × Bool} {n₀ : ℕ} (hP : Record.BoxPorts Cat r t wp n₀) {j m : ℕ}
    (hj : j < t.ritems.length) (hm : m < Cat.plen r.program ((boxPortList t wp)[j]'(by simp [boxPortList]; exact hj))) :
    (boxSlots Cat r t kf)[Cat.pLen r.program ((boxPortList t wp).take j) + m]? =
      some (kf (t.ritems.length - 1 - j), 1, m) := by
  set L := (List.range t.ritems.length).reverse with hLdef
  have hLl : L.length = t.ritems.length := by simp [hLdef]
  have hLj : L[j]'(by rw [hLl]; exact hj) = t.ritems.length - 1 - j := by
    simp [hLdef, List.getElem_reverse]
  set g : ℕ → List (ℕ × ℕ × ℕ) := fun i => (List.range (Record.itemLen Cat r (tItem t i).node)).map
    fun k => (kf i, 1, k) with hg
  have hbs : boxSlots Cat r t kf = L.flatMap g := rfl
  have hlen : Cat.pLen r.program ((boxPortList t wp).take j) = ((L.take j).flatMap g).length := by
    unfold PlusCatalogue.pLen boxPortList
    rw [← hLdef, ← List.map_take, List.map_map, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hin : i < t.ritems.length := by
      have := List.mem_of_mem_take hi; simp [hLdef] at this; exact this
    simp [hg, hP.plen i hin]
  have hgj : (g L[j]).length = Record.itemLen Cat r (tItem t (t.ritems.length - 1 - j)).node := by
    simp [hg, hLj]
  have hpj : (boxPortList t wp)[j]'(by simp [boxPortList]; exact hj) = wp (t.ritems.length - 1 - j) := by
    simp [boxPortList, List.getElem_reverse]
  rw [hpj, hP.plen _ (by omega)] at hm
  rw [hbs, hlen, getElem?_flatMap_at g L j (by rw [hLl]; exact hj) (by rw [hgj]; exact hm)]
  simp [hg, hLj, hm]

/-- **An occurrence standing at the target of the box is one step from the far side of the fresh crossing of the item
of its port**, at the same letters. -/
theorem box_far_step {wp : ℕ → ℕ × Bool} {n₀ : ℕ} (hP : Record.BoxPorts Cat r t wp n₀) {q : ℕ}
    (hq : q < r.program.length) {j : ℕ} (hj : j < t.ritems.length) {kd : ℕ × Bool} {TB : OccBlock}
    (ht : TgtBlockAt (Cat := Cat) (ws := r.program) (tbBox Cat K r r') (boxPortList t wp) (Cat.flatAddr r.program q) TB
      ((boxPortList t wp).take j) ((boxPortList t wp)[j]'(by simp [boxPortList]; exact hj))
      ((boxPortList t wp).drop (j + 1)) kd) :
    Record.WStep Cat K r' q (.content r.faces.length TB) (.side (kf (t.ritems.length - 1 - j)) 1 kd.1 kd.2) := by
  obtain ⟨-, hk, -, hlet⟩ := ht
  intro p hp
  have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by
    rw [H.tbItemLen_eq, itemLen_eq_qLen hq] at hp; exact hp
  have hx := hlet p hp'
  set pos := Cat.pLen r.program ((boxPortList t wp).take j) + Cat.occPos r.program (Cat.flatAddr r.program q) kd p
  have hm := runOccPos_lt Cat r.program _ hk hp'
  have hbs := H.boxSlots_port hP hj hm
  have hposl : pos < (tgtL (Cat.plusProgram r.program) (tbBox Cat K r r') 0).length :=
    (List.getElem?_eq_some_iff.mp hx).1
  have hpos : pos < mapTreeLen Cat r.program t := by
    rw [← H.tgt, ← length_tgtL, H.prog]; exact hposl
  have hJ := H.box_tgt_join hpos hbs
  have hg : (tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD pos (0, 0) =
      blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB p := by
    rw [tbW, H.prog, List.getD_eq_getElem?_getD, hx]; rfl
  rw [hg] at hJ
  simp only [Record.wLetter, H.prog, H.tbItemLen_eq]
  convert hJ using 3
  simp only [PlusCatalogue.occPos, PlusCatalogue.qLen, itemLen_eq_qLen hq]

omit H in
/-- A port of a list at its place: the ports before it and after it. -/
theorem boxPort_split {W L R : List (ℕ × Bool)} {w : ℕ × Bool} (h : W = L ++ w :: R) :
    ∃ hj : L.length < W.length, L = W.take L.length ∧ W[L.length] = w ∧ R = W.drop (L.length + 1) := by
  subst h
  exact ⟨by simp, by simp, by simp, by simp⟩

theorem port_wp {wp : ℕ → ℕ × Bool} {j : ℕ} (hj : j < t.ritems.length) :
    (boxPortList t wp)[j]'(by simp [boxPortList]; exact hj) = wp (t.ritems.length - 1 - j) := by
  simp [boxPortList, List.getElem_reverse]

/-- **An occurrence of an old node in the box is chained to the far side of a fresh crossing**, when the content
of the box chains it to an occurrence at its target. -/
theorem boxOld_of {wp : ℕ → ℕ × Bool} {n₀ : ℕ} (hP : Record.BoxPorts Cat r t wp n₀) (hn₀ : n₀ ≤ r.program.length)
    (hsdF : ∀ i, i < t.ritems.length →
      (Record.crossingInvs r').lookup (kf i) = some (!Record.sideDual r (tItem t i).key (tItem t i).sideCode))
    (hA : ∀ q, q < n₀ → 0 < Record.itemLen Cat r q →
      FreshRepX Cat r.program (tbBox Cat K r r') (boxPortList t wp) (Cat.flatAddr r.program q))
    {q : ℕ} (hq : q < n₀) (hn : 0 < Record.itemLen Cat r q) {B : OccBlock}
    (hB : Record.WBlockAt Cat K r' q (.content r.faces.length B)) :
    ∃ i off rev, i < t.ritems.length ∧ Record.WBlockAt Cat K r' q (.side (kf i) 1 off rev) ∧
      Record.WChainLinked Cat K r' q (.content r.faces.length B) (.side (kf i) 1 off rev) := by
  have hqr : q < r.program.length := by omega
  obtain ⟨hf, hocc⟩ := hB
  have hocc' : OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B := by
    have := hocc; rw [H.prog] at this; exact this
  obtain ⟨Lp, w, Rp, kd, TB, ht, hch⟩ := hA q hq hn B hocc'
  obtain ⟨hjW, hL, hw, hR⟩ := boxPort_split ht.1
  have hj : Lp.length < t.ritems.length := by simpa [boxPortList] using hjW
  have ht' : TgtBlockAt (Cat := Cat) (ws := r.program) (tbBox Cat K r r') (boxPortList t wp)
      (Cat.flatAddr r.program q) TB ((boxPortList t wp).take Lp.length)
      ((boxPortList t wp)[Lp.length]'(by simp [boxPortList]; exact hj)) ((boxPortList t wp).drop (Lp.length + 1)) kd := by
    rw [← hL, hw, ← hR]; exact ht
  set i := t.ritems.length - 1 - Lp.length with hi
  have hi' : i < t.ritems.length := by omega
  have hk : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program (tItem t i).node, !Record.sideDual r (tItem t i).key (tItem t i).sideCode) := by
    rw [← hP.occ q hq i hi', ← port_wp H (wp := wp) hj, hw]; exact ht.2.1
  have hFb := H.far_block hsdF hi' hk
  have hTB : Record.WBlockAt Cat K r' q (.content r.faces.length TB) :=
    ⟨hf, by have := ht.2.2.1; rw [← H.prog] at this; exact this⟩
  refine ⟨i, kd.1, kd.2, hi', hFb, ?_⟩
  have hc : ChainLinked (Cat.plusProgram r'.program) (tbBox Cat K r r') (Cat.flatAddr r'.program q) B TB := by
    have := hch.chainLinked; rw [← H.prog] at this; exact this
  exact (wChain_of_chainLinked Cat K hf hc).trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨hTB, hFb, H.box_far_step hP hqr hj ht'⟩)

/-- **A join of two sides of keys of `t` is a join of the letters of `t`.** -/
theorem tJoin_of_wJoin {κ c k κ' c' k' : ℕ} (hκ : κ ∈ t.keys)
    (h : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) : TJoin Cat r t (κ, c, k) (κ', c', k') := by
  obtain ⟨rfl, hor⟩ := h
  rcases hor with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩
  · exact .inl ⟨κ, p, H.ownC κ p hp hκ, k, hk, .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨κ, p, d, H.ownR κ p d hp hκ, k, k', rfl, rfl, .inl hpr⟩

/-- The item of a side of a key of `t` in the old record. -/
theorem item_of_side {q κ c off : ℕ} {rev : Bool} (hκ : κ ∈ t.keys)
    (hb : Record.WBlockAt Cat K r q (.side κ c off rev)) :
    tIdx t κ c < t.ritems.length ∧ (tItem t (tIdx t κ c)).key = κ ∧ (tItem t (tIdx t κ c)).sideCode = c := by
  obtain ⟨hm, -⟩ := hb
  have hit : ∃ it ∈ t.ritems, it.key = κ ∧ it.sideCode = c := by
    rcases hm with ⟨p', hp', hc⟩ | ⟨p', d, hp', hc⟩
    · obtain ⟨h0, h1⟩ := (RTree.items_of_kn t).1 _ _ (H.ownC _ _ hp' hκ)
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact ⟨_, h0, rfl, rfl⟩
      · exact ⟨_, h1, rfl, rfl⟩
    · exact ⟨_, (RTree.items_of_kn t).2 _ _ _ (H.ownR _ _ _ hp' hκ), rfl, by rw [hc]; rfl⟩
  obtain ⟨it, hit, rfl, rfl⟩ := hit
  obtain ⟨j, hj, rfl⟩ := idx_of_mem hit
  rw [H.tIdx_item hj]
  exact ⟨hj, rfl, rfl⟩

/-- **An occurrence at a side of a key of `t`, at the target of the box**: the near side of its fresh crossing is
chained to an occurrence of the box standing, letter by letter, at the places whose letters of `t` are the letters
of the occurrence. -/
theorem item_box {wp : ℕ → ℕ × Bool} {n₀ : ℕ} (hP : Record.BoxPorts Cat r t wp n₀)
    (hsdF : ∀ i, i < t.ritems.length →
      (Record.crossingInvs r').lookup (kf i) = some (!Record.sideDual r (tItem t i).key (tItem t i).sideCode))
    (hnd : ∀ i, i < t.ritems.length → (tItem t i).node < r.program.length)
    (hC : ∀ q, q < n₀ → ∀ j (hj : j < t.ritems.length), ∀ kd ∈ portOccs (Cat.plusProgram r.program)
      (Cat.flatAddr r.program q) ((boxPortList t wp)[j]'(by simp [boxPortList]; exact hj)), ∃ TB,
      TgtBlockAt (Cat := Cat) (ws := r.program) (tbBox Cat K r r') (boxPortList t wp) (Cat.flatAddr r.program q) TB
        ((boxPortList t wp).take j) ((boxPortList t wp)[j]'(by simp [boxPortList]; exact hj))
        ((boxPortList t wp).drop (j + 1)) kd)
    {q : ℕ} (hq : q < n₀) (hqr : q < r.program.length) {κ c off : ℕ} {rev : Bool} (hκ : κ ∈ t.keys)
    (hb : Record.WBlockAt Cat K r q (.side κ c off rev)) :
    ∃ TB, OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) TB ∧
      Record.WChainLinked Cat K r' q (.side (kf (tIdx t κ c)) 0 off rev) (.content r.faces.length TB) ∧
      ∀ p < Record.itemLen Cat r q, ∃ pos, pos < mapTreeLen Cat r.program t ∧
        (tgtL (Cat.plusProgram r.program) (tbBox Cat K r r') 0)[pos]? =
          some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB p) ∧
        tbSlot Cat r t pos = (κ, c, if rev then off + Record.itemLen Cat r q - 1 - p else off + p) := by
  obtain ⟨hi, hik, hic⟩ := H.item_of_side hκ hb
  set i := tIdx t κ c with hidef
  obtain ⟨-, p', hp', ho⟩ := hb
  have hpn : p' = (tItem t i).node := H.tkey_node hi (fun _ => by rw [hik]; exact hp')
  rw [hpn] at ho
  set Lq := Record.itemLen Cat r q
  set Li := Record.itemLen Cat r (tItem t i).node
  obtain ⟨hle, hfl⟩ := portOccs_flip_flat (Cat := Cat) hqr (hnd i hi) ho
  have hle' : off + Lq ≤ Li := hle
  set kd : ℕ × Bool := (Li - off - Lq, !rev) with hkd
  have hfl' : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program (tItem t i).node, !Record.sideDual r (tItem t i).key (tItem t i).sideCode) := by
    rw [hik, hic]; exact hfl
  set j := t.ritems.length - 1 - i with hjdef
  have hj : j < t.ritems.length := by omega
  have hij : t.ritems.length - 1 - j = i := by omega
  have hkW : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      ((boxPortList t wp)[j]'(by simp [boxPortList]; exact hj)) := by
    rw [port_wp H hj, hij, hP.occ q hq i hi]; exact hfl'
  obtain ⟨TB, ht⟩ := hC q hq j hj kd hkW
  have hst := H.box_far_step hP hqr hj ht
  rw [hij] at hst
  have hFb := H.far_block hsdF hi hfl'
  have hTB : Record.WBlockAt Cat K r' q (.content r.faces.length TB) :=
    ⟨by rw [H.flen]; omega, by have := ht.2.2.1; rw [← H.prog] at this; exact this⟩
  -- the near side
  have hNb : Record.WBlockAt Cat K r' q (.side (kf i) 0 off rev) := H.near_block hsdF hi (by rw [hik, hic]; exact ho)
  have hstep := H.fresh_step (q := q) (off := kd.1) (rev := kd.2) hi (by simp only [hkd]; omega)
  have hNe : (Li - kd.1 - Lq, !kd.2) = (off, rev) := by simp only [hkd, Bool.not_not]; ext <;> simp; omega
  simp only [Prod.mk.injEq] at hNe
  rw [hNe.1, hNe.2] at hstep
  refine ⟨TB, ht.2.2.1, (Relation.EqvGen.rel _ _ ⟨hNb, hFb, hstep⟩).trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hTB, hFb, hst⟩)), fun p hp => ?_⟩
  have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by
    simp only [PlusCatalogue.qLen]; rw [← itemLen_eq_qLen hqr]; exact hp
  have hx := ht.2.2.2 p hp'
  have hm := runOccPos_lt Cat r.program _ ht.2.1 hp'
  have hbs := H.boxSlots_port hP hj hm
  rw [hij] at hbs
  set pos := Cat.pLen r.program ((boxPortList t wp).take j) + Cat.occPos r.program (Cat.flatAddr r.program q) kd p
  have hposl : pos < (tgtL (Cat.plusProgram r.program) (tbBox Cat K r r') 0).length :=
    (List.getElem?_eq_some_iff.mp hx).1
  have hpos : pos < mapTreeLen Cat r.program t := by
    rw [← H.tgt, ← length_tgtL, H.prog]; exact hposl
  refine ⟨pos, hpos, hx, ?_⟩
  have hbl : pos < (boxSlots Cat r t kf).length := (List.getElem?_eq_some_iff.mp hbs).1
  obtain ⟨i', hi', k', hk', h1, h2⟩ := boxSlots_treeSlots (Cat := Cat) r t kf hbl
  have h1' : (boxSlots Cat r t kf)[pos]? = some (kf i', 1, k') := by
    rw [List.getElem?_eq_getElem hbl, ← List.getD_eq_getElem _ (0, 0, 0) hbl, h1]
  rw [hbs] at h1'
  simp only [Option.some.injEq, Prod.mk.injEq] at h1'
  obtain ⟨hki, -, hkk⟩ := h1'
  have hii : i = i' := H.freshInj i i' hi hi' hki
  subst hii
  rw [tbSlot, h2, hik, hic, ← hkk]
  simp only [PlusCatalogue.occPos, PlusCatalogue.qLen, ← itemLen_eq_qLen hqr, hkd, Prod.mk.injEq, true_and]
  cases rev <;> simp <;> omega

/-- **The chains through the box from the occurrences of its content** (see the head of the file). -/
theorem treeBoxBlocks {wp : ℕ → ℕ × Bool} {n₀ : ℕ} (hP : Record.BoxPorts Cat r t wp n₀) (hn₀ : n₀ ≤ r.program.length)
    (hsdF : ∀ i, i < t.ritems.length →
      (Record.crossingInvs r').lookup (kf i) = some (!Record.sideDual r (tItem t i).key (tItem t i).sideCode))
    (hnd : ∀ i, i < t.ritems.length → (tItem t i).node < r.program.length)
    (hA : ∀ q, q < n₀ → 0 < Record.itemLen Cat r q →
      FreshRepX Cat r.program (tbBox Cat K r r') (boxPortList t wp) (Cat.flatAddr r.program q))
    (hC : ∀ q, q < n₀ → ∀ j (hj : j < t.ritems.length), ∀ kd ∈ portOccs (Cat.plusProgram r.program)
      (Cat.flatAddr r.program q) ((boxPortList t wp)[j]'(by simp [boxPortList]; exact hj)), ∃ TB,
      TgtBlockAt (Cat := Cat) (ws := r.program) (tbBox Cat K r r') (boxPortList t wp) (Cat.flatAddr r.program q) TB
        ((boxPortList t wp).take j) ((boxPortList t wp)[j]'(by simp [boxPortList]; exact hj))
        ((boxPortList t wp).drop (j + 1)) kd)
    (hB : ∀ q, q < n₀ → 0 < Record.itemLen Cat r q → ∀ TB TB',
      OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) TB →
      OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) TB' →
      (∀ p < Record.itemLen Cat r q, ∃ j j', j < mapTreeLen Cat r.program t ∧ j' < mapTreeLen Cat r.program t ∧
        (tgtL (Cat.plusProgram r.program) (tbBox Cat K r r') 0)[j]? =
          some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB p) ∧
        (tgtL (Cat.plusProgram r.program) (tbBox Cat K r r') 0)[j']? =
          some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB' p) ∧
        mapTreePart Cat r.program t j = some j') →
      ChainLinked (Cat.plusProgram r.program) (tbBox Cat K r r') (Cat.flatAddr r.program q) TB TB')
    (hN : ∀ q, n₀ ≤ q → q < r'.program.length → ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' →
      Record.WChainLinked Cat K r' q B B') :
    Record.TreeBoxBlocks Cat K r r' t kf n₀ := by
  refine ⟨fun q hq hn B hB => H.boxOld_of hP hn₀ hsdF hA hq hn hB, ?_, hN⟩
  intro q hq hn κ c off rev κ' c' off' rev' hκ hκ' hb hb' hs
  have hqr : q < r.program.length := by omega
  obtain ⟨TB, hTBo, hch, hpos⟩ := H.item_box hP hsdF hnd hC hq hqr hκ hb
  obtain ⟨TB', hTBo', hch', hpos'⟩ := H.item_box hP hsdF hnd hC hq hqr hκ' hb'
  have hcl := hB q hq hn TB TB' hTBo hTBo' (fun p hp => by
    obtain ⟨j, hj, hx, hsj⟩ := hpos p hp
    obtain ⟨j', hj', hx', hsj'⟩ := hpos' p hp
    refine ⟨j, j', hj, hj', hx, hx', mapTreePart_of_tJoin (Cat := Cat) H.back H.slotOK H.tkeys hj hj' ?_⟩
    have hw := hs p hp
    simp only [Record.wLetter] at hw
    have := H.tJoin_of_wJoin hκ hw
    rw [tbSlot] at hsj hsj'
    rw [hsj, hsj']; exact this)
  have hcl' : ChainLinked (Cat.plusProgram r'.program) (tbBox Cat K r r') (Cat.flatAddr r'.program q) TB TB' := by
    rw [H.prog]; exact hcl
  exact hch.trans _ _ _ ((wChain_of_chainLinked Cat K (by rw [H.flen]; omega) hcl').trans _ _ _
    (Relation.EqvGen.symm _ _ hch'))

end Record.TreeBox

end SymPlGH.Paper.Section14Record
