module

public import SymPlGH.Paper.Section14RecordPlusRunsLinks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPieces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivMoved
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBlockAtoms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths

/-!
# Taking away a chain of cups and a block of crossings (Lemma 14.40)

The record `r` carries, in the content of the face `fa`, a chain of cups placed on the pieces `pn` at the cut `s` of the
content of the face `fa` of the record `r'` (`Cat.chainE`, `Cat.cupDatas`), and a block `Ks` of crossings, each a tree
of its own: the face `fa` of `r` reads `Pre Mv Kn Rest` (`lo = true`) or `Pre Kn Mv Rest` (`lo = false`), where `Kn`
are the near sides of the crossings in order, and the face `fW ≠ fa` reads `Pw Kf Qw`, where `Kf` are their far sides
in the reverse order. The record `r'` has the same program and expressions, no crossings of the block, the face `fa`
reading `Pre Rest` with the content before the cups, and the face `fW` reading `Pw Mv Qw` (`Record.UncupHyps`).

Every letter of the readings of `r` gets a label, a place of the readings of `r'`: the letters of `Pre` and `Rest` their
own places in `fa`, the moved letters and the near sides of the crossings the places of the moved letters in `fW`
(through the cups and the crossings), the far sides their own places in `fW` (`uncupLab`, `uncupFresh`). An old letter
is read at its label (`Record.UncupHyps.slotA`, `Record.UncupHyps.slotO`); the two sides of a crossing of the block
at one letter have one label (`uncupFresh_cross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The block of crossings -/

/-- The near side of a crossing of the block (key, node, inverse). -/
def uncupNear (k : ℕ × ℕ × Bool) : RItem := ⟨k.1, some false, k.2.1⟩

/-- The far side of a crossing of the block. -/
def uncupFar (k : ℕ × ℕ × Bool) : RItem := ⟨k.1, some true, k.2.1⟩

/-- The moved items and the near sides, in the order of the reading of `fa`. -/
def uncupHalves (lo : Bool) (Mv Kn : List RItem) : List RItem := if lo then Mv ++ Kn else Kn ++ Mv

variable (Cat) in
/-- The letters of the near sides of the block, in order. -/
def uncupKn (r : Record) (Ks : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ × ℕ) := Record.itemSlots Cat r (Ks.map uncupNear)

variable (Cat) in
/-- The letters of the far sides of the block, in the order of the reading of `fW`. -/
def uncupKf (r : Record) (Ks : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ × ℕ) :=
  Record.itemSlots Cat r (Ks.map uncupFar).reverse

theorem itemSlots_cons (r : Record) (it : RItem) (l : List RItem) :
    Record.itemSlots Cat r (it :: l) = slotG Cat r it ++ Record.itemSlots Cat r l := by
  simp [Record.itemSlots, slotG]

theorem itemSlots_nil (r : Record) : Record.itemSlots Cat r [] = [] := rfl

theorem length_slotG' (r : Record) (it : RItem) : (slotG Cat r it).length = Record.itemLen Cat r it.node := by
  simp [slotG]

theorem slotG_getElem? (r : Record) (it : RItem) (k : ℕ) :
    (slotG Cat r it)[k]? = if k < Record.itemLen Cat r it.node then some (it.key, it.sideCode, k) else none := by
  unfold slotG; split_ifs with h <;> simp [h]

theorem itemSlots_prog {r r' : Record} (hp : r'.program = r.program) : Record.itemSlots Cat r' = Record.itemSlots Cat r := by
  funext l; unfold Record.itemSlots Record.itemLen; rw [hp]

theorem itemLen_prog {r r' : Record} (hp : r'.program = r.program) : Record.itemLen Cat r' = Record.itemLen Cat r := by
  funext q; unfold Record.itemLen; rw [hp]

/-- **Items with distinct keys have distinct letters.** -/
theorem itemSlots_nodup_of_keys (r : Record) : ∀ (l : List RItem), (l.map RItem.key).Nodup →
    (Record.itemSlots Cat r l).Nodup
  | [], _ => by simp [Record.itemSlots]
  | it :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [itemSlots_cons, List.nodup_append]
    refine ⟨?_, itemSlots_nodup_of_keys r l h.2, ?_⟩
    · unfold slotG; exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
    · intro a ha b hb hab
      subst hab
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨it', hit', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨k', -, hk⟩ := List.mem_map.mp hb
      exact h.1 (List.mem_map.mpr ⟨it', hit', congrArg Prod.fst hk⟩)

theorem mem_itemSlots {r : Record} {l : List RItem} {t : ℕ × ℕ × ℕ} :
    t ∈ Record.itemSlots Cat r l ↔ ∃ it ∈ l, t.1 = it.key ∧ t.2.1 = it.sideCode ∧ t.2.2 < Record.itemLen Cat r it.node := by
  obtain ⟨κ, c, k⟩ := t
  unfold Record.itemSlots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨it, hit, h⟩
    obtain ⟨h1, h2, h3⟩ := (mem_slotG (Cat := Cat)).mp h
    exact ⟨it, hit, h1.symm, h2.symm, h3⟩
  · rintro ⟨it, hit, h1, h2, h3⟩
    exact ⟨it, hit, (mem_slotG (Cat := Cat)).mpr ⟨h1.symm, h2.symm, h3⟩⟩

theorem length_itemSlots (r : Record) (l : List RItem) :
    (Record.itemSlots Cat r l).length = (l.map fun it => Record.itemLen Cat r it.node).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => rw [itemSlots_cons, List.length_append, length_slotG', ih, List.map_cons, List.sum_cons]

theorem length_uncupKf (r : Record) (Ks : List (ℕ × ℕ × Bool)) :
    (uncupKf Cat r Ks).length = (uncupKn Cat r Ks).length := by
  unfold uncupKf uncupKn
  rw [length_itemSlots, length_itemSlots, List.map_reverse, List.sum_reverse, List.map_map, List.map_map]
  rfl

theorem uncupKn_cons (r : Record) (k : ℕ × ℕ × Bool) (Ks : List (ℕ × ℕ × Bool)) :
    uncupKn Cat r (k :: Ks) = slotG Cat r (uncupNear k) ++ uncupKn Cat r Ks := by
  unfold uncupKn; rw [List.map_cons, itemSlots_cons]

theorem uncupKf_cons (r : Record) (k : ℕ × ℕ × Bool) (Ks : List (ℕ × ℕ × Bool)) :
    uncupKf Cat r (k :: Ks) = uncupKf Cat r Ks ++ slotG Cat r (uncupFar k) := by
  unfold uncupKf; rw [List.map_cons, List.reverse_cons, itemSlots_append, itemSlots_cons, itemSlots_nil,
    List.append_nil]

/-- **The letter `i` of the near sides and the letter `N - 1 - i` of the far sides are the two sides of one crossing
at letters read reversed.** -/
theorem uncup_cross_index (r : Record) : ∀ (Ks : List (ℕ × ℕ × Bool)) (i : ℕ), i < (uncupKn Cat r Ks).length →
    ∃ k ∈ Ks, ∃ j < Record.itemLen Cat r k.2.1, (uncupKn Cat r Ks)[i]? = some (k.1, nearSide, j) ∧
      (uncupKf Cat r Ks)[(uncupKn Cat r Ks).length - 1 - i]? = some (k.1, farSide, Record.itemLen Cat r k.2.1 - 1 - j)
  | [], i, h => by simp [uncupKn, Record.itemSlots] at h
  | k :: Ks, i, h => by
    have hl := length_uncupKf (Cat := Cat) r Ks
    have hg : (slotG Cat r (uncupNear k)).length = Record.itemLen Cat r k.2.1 := length_slotG' r _
    have hg' : (slotG Cat r (uncupFar k)).length = Record.itemLen Cat r k.2.1 := length_slotG' r _
    rw [uncupKn_cons, List.length_append, hg] at h
    by_cases hi : i < Record.itemLen Cat r k.2.1
    · refine ⟨k, List.mem_cons_self, i, hi, ?_, ?_⟩
      · rw [uncupKn_cons, List.getElem?_append_left (by rw [hg]; exact hi), slotG_getElem?]
        simp [uncupNear, RItem.sideCode, nearSide, hi]
      · rw [uncupKf_cons, uncupKn_cons, List.length_append, hg, List.getElem?_append_right (by omega), hl,
          slotG_getElem?]
        have hc : Record.itemLen Cat r k.2.1 + (uncupKn Cat r Ks).length - 1 - i - (uncupKn Cat r Ks).length <
            Record.itemLen Cat r (uncupFar k).node := by show _ < Record.itemLen Cat r k.2.1; omega
        rw [if_pos hc]
        simp only [uncupFar, RItem.sideCode, Option.some.injEq, Prod.mk.injEq, true_and]
        omega
    · obtain ⟨k', hk', j, hj, h1, h2⟩ := uncup_cross_index r Ks (i - Record.itemLen Cat r k.2.1) (by omega)
      refine ⟨k', List.mem_cons_of_mem _ hk', j, hj, ?_, ?_⟩
      · rw [uncupKn_cons, List.getElem?_append_right (by omega), hg]; exact h1
      · rw [uncupKf_cons, uncupKn_cons, List.length_append, hg, List.getElem?_append_left (by omega)]
        rw [show Record.itemLen Cat r k.2.1 + (uncupKn Cat r Ks).length - 1 - i =
          (uncupKn Cat r Ks).length - 1 - (i - Record.itemLen Cat r k.2.1) by omega]
        exact h2

theorem uncupKn_nodup (r : Record) {Ks : List (ℕ × ℕ × Bool)} (hnd : (Ks.map Prod.fst).Nodup) :
    (uncupKn Cat r Ks).Nodup := by
  refine itemSlots_nodup_of_keys r _ ?_
  rw [List.map_map]; exact hnd

theorem uncupKf_nodup (r : Record) {Ks : List (ℕ × ℕ × Bool)} (hnd : (Ks.map Prod.fst).Nodup) :
    (uncupKf Cat r Ks).Nodup := by
  refine itemSlots_nodup_of_keys r _ ?_
  rw [List.map_reverse, List.map_map, List.nodup_reverse]; exact hnd

theorem mem_uncupKn {r : Record} {Ks : List (ℕ × ℕ × Bool)} {t : ℕ × ℕ × ℕ} (h : t ∈ uncupKn Cat r Ks) :
    t.1 ∈ Ks.map Prod.fst ∧ t.2.1 = nearSide := by
  obtain ⟨it, hit, h1, h2, -⟩ := (mem_itemSlots (Cat := Cat)).mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
  exact ⟨List.mem_map.mpr ⟨k, hk, h1.symm⟩, h2⟩

theorem mem_uncupKf {r : Record} {Ks : List (ℕ × ℕ × Bool)} {t : ℕ × ℕ × ℕ} (h : t ∈ uncupKf Cat r Ks) :
    t.1 ∈ Ks.map Prod.fst ∧ t.2.1 = farSide := by
  obtain ⟨it, hit, h1, h2, -⟩ := (mem_itemSlots (Cat := Cat)).mp h
  rw [List.mem_reverse] at hit
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
  exact ⟨List.mem_map.mpr ⟨k, hk, h1.symm⟩, h2⟩

theorem near_mem_uncupKn {r : Record} {Ks : List (ℕ × ℕ × Bool)} {k : ℕ × ℕ × Bool} (hk : k ∈ Ks) {j : ℕ}
    (hj : j < Record.itemLen Cat r k.2.1) : (k.1, nearSide, j) ∈ uncupKn Cat r Ks :=
  (mem_itemSlots (Cat := Cat)).mpr ⟨uncupNear k, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl, rfl, hj⟩

/-! ## The labels -/

/-- **The label of a letter of a side of the block**: the place in `fW` of the moved letter it stands for (`u` the
letters of `Pw`, `L` the moved letters). -/
def uncupFL (fW u L : ℕ) (Kn Kf : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  if t.2.1 = farSide then (fW, u + Kf.idxOf t) else (fW, u + (L - 1 - Kn.idxOf t))

variable (Cat) in
/-- The label of a letter of a side of the block, for the record `r`. -/
def uncupFresh (r : Record) (fW : ℕ) (Mv Pw : List RItem) (Ks : List (ℕ × ℕ × Bool)) (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  uncupFL fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length (uncupKn Cat r Ks) (uncupKf Cat r Ks) t

/-- The labels of the first halves of the cups: the moved letters, in order (`lo = true`) or reversed. -/
def uncupU (lo : Bool) (fW u L : ℕ) : List (ℕ × ℕ) := (List.range L).map fun i => (fW, u + if lo then i else L - 1 - i)

variable (Cat) in
/-- **The labels of the target of the content of `fa` after the cups**: the places of `fa` in `r'` before and after
the cups, the labels of the first halves of the cups and the same reversed. -/
def uncupLab (r : Record) (fa fW : ℕ) (lo : Bool) (Pre Mv Rest Pw : List RItem) : List (ℕ × ℕ) :=
  insL (Record.itemSlots Cat r Pre).length
    (uncupU lo fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length ++
      (uncupU lo fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length).reverse)
    ((List.range ((Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Rest).length)).map fun j => (fa, j))

theorem uncupU_getElem? (lo : Bool) (fW u L i : ℕ) :
    (uncupU lo fW u L)[i]? = if i < L then some (fW, u + if lo then i else L - 1 - i) else none := by
  simp only [uncupU, List.getElem?_map]
  by_cases h : i < L
  · rw [List.getElem?_eq_getElem (by simpa using h)]; simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]

@[simp] theorem length_uncupU (lo : Bool) (fW u L : ℕ) : (uncupU lo fW u L).length = L := by simp [uncupU]

/-- **The labels of the target of `fa`**, place by place. -/
theorem uncupLab_getElem? (r : Record) (fa fW : ℕ) (lo : Bool) (Pre Mv Rest Pw : List RItem) (j : ℕ) :
    (uncupLab Cat r fa fW lo Pre Mv Rest Pw)[j]? =
      if j < (Record.itemSlots Cat r Pre).length then some (fa, j)
      else if j < (Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Mv).length then
        some (fW, (Record.itemSlots Cat r Pw).length + if lo then j - (Record.itemSlots Cat r Pre).length
          else (Record.itemSlots Cat r Mv).length - 1 - (j - (Record.itemSlots Cat r Pre).length))
      else if j < (Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length then
        some (fW, (Record.itemSlots Cat r Pw).length + if lo then (Record.itemSlots Cat r Mv).length - 1 -
          (j - (Record.itemSlots Cat r Pre).length - (Record.itemSlots Cat r Mv).length)
          else j - (Record.itemSlots Cat r Pre).length - (Record.itemSlots Cat r Mv).length)
      else if j < 2 * (Record.itemSlots Cat r Mv).length + (Record.itemSlots Cat r Pre).length +
          (Record.itemSlots Cat r Rest).length then some (fa, j - 2 * (Record.itemSlots Cat r Mv).length)
      else none := by
  unfold uncupLab
  generalize (Record.itemSlots Cat r Pre).length = A
  generalize (Record.itemSlots Cat r Mv).length = L
  generalize (Record.itemSlots Cat r Rest).length = R
  generalize (Record.itemSlots Cat r Pw).length = u
  have hV0 : ∀ i, ((List.range (A + R)).map fun j => (fa, j))[i]? = if i < A + R then some (fa, i) else none := by
    intro i; rw [List.getElem?_map]; by_cases h : i < A + R
    · rw [List.getElem?_eq_getElem (by simpa using h)]; simp [h]
    · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]
  rw [insL_getElem? (by simp), hV0, hV0]
  simp only [List.length_append, length_uncupU, List.length_reverse]
  by_cases h1 : j < A
  · simp [h1, show j < A + R by omega]
  by_cases h2 : j < A + L
  · rw [if_neg h1, if_pos (by omega), if_neg h1, if_pos h2, List.getElem?_append_left (by simp; omega),
      uncupU_getElem?, if_pos (by omega)]
  by_cases h3 : j < A + 2 * L
  · rw [if_neg h1, if_pos (by omega), if_neg h1, if_neg h2, if_pos h3, List.getElem?_append_right (by simp; omega),
      List.getElem?_reverse (by simp; omega), uncupU_getElem?, if_pos (by simp; omega)]
    simp only [length_uncupU, Option.some.injEq, Prod.mk.injEq, true_and]
    split_ifs <;> omega
  · rw [if_neg h1, if_neg (by omega), if_neg h1, if_neg h2, if_neg h3]
    by_cases h4 : j < 2 * L + A + R
    · rw [if_pos (by omega), if_pos h4]; congr 2; omega
    · rw [if_neg (by omega), if_neg h4]

/-! ## The hypotheses -/

variable (Cat K) in
/-- **The hypotheses of taking away a chain of cups and a block of crossings** (see the head of the file). -/
structure Record.UncupHyps (r r' : Record) (fa fW : ℕ) (lo : Bool) (Pre Mv Rest Pw Qw : List RItem)
    (Ks : List (ℕ × ℕ × Bool)) (s : List Item × List Item) (pn : List ℕ) : Prop where
  prog : r'.program = r.program
  exprs : r'.exprs = r.exprs
  len : r'.faces.length = r.faces.length
  hfa : fa < r.faces.length
  hfW : fW < r.faces.length
  hne : fW ≠ fa
  readA : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ uncupHalves lo Mv (Ks.map uncupNear) ++ Rest
  readA' : Record.faceReading (r'.faces.getD fa ([], [], 0)) = Pre ++ Rest
  readW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ (Ks.map uncupFar).reverse ++ Qw
  readW' : Record.faceReading (r'.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw
  faceO : ∀ f, f ≠ fa → f ≠ fW → r'.faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0)
  contentW : Record.faceContent r' fW = Record.faceContent r fW
  htag : Record.nodeTagged Cat K r (Record.faceContent r fa) =
    Cat.chainE r.program (Record.nodeTagged Cat K r (Record.faceContent r' fa)) (Cat.cupDatas r.program s pn pn.length)
  hX : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r' fa)) 0).length =
    Cat.pLen r.program (Cat.ports r.program (s.1 ++ s.2))
  hA : Cat.pLen r.program (Cat.ports r.program s.1) = (Record.itemSlots Cat r Pre).length
  hRest : Cat.pLen r.program (Cat.ports r.program s.2) = (Record.itemSlots Cat r Rest).length
  hL : Cat.pLen r.program (Cat.ports r.program (fwdItems pn)) = (Record.itemSlots Cat r Mv).length
  hLK : (uncupKn Cat r Ks).length = (Record.itemSlots Cat r Mv).length
  tgtLen : ∀ f < r.faces.length,
    (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length
  cross : ∀ κ p, (κ, p) ∈ Record.crossingItems r ↔
    (κ, p) ∈ Record.crossingItems r' ∨ (κ, p) ∈ Ks.map fun k => (k.1, k.2.1)
  reads : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r ↔ (κ, p, d) ∈ Record.readoutItems r'
  keysNd : (Ks.map Prod.fst).Nodup
  freshC : ∀ k ∈ Ks, ∀ p, (k.1, p) ∉ Record.crossingItems r'
  freshR : ∀ k ∈ Ks, ∀ p d, (k.1, p, d) ∉ Record.readoutItems r'
  dual : ∀ κ c, κ ∉ Ks.map Prod.fst → Record.sideDual r' κ c = Record.sideDual r κ c
  freshS : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r' f, t.1 ∉ Ks.map Prod.fst
  keyNode : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r' ∨ ∃ d, (κ, p, d) ∈ Record.readoutItems r') →
    ((κ, p') ∈ Record.crossingItems r' ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r') → p = p'
  shared : ∀ q < r.program.length, (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)

namespace Record.UncupHyps

variable {r r' : Record} {fa fW : ℕ} {lo : Bool} {Pre Mv Rest Pw Qw : List RItem} {Ks : List (ℕ × ℕ × Bool)}
  {s : List Item × List Item} {pn : List ℕ}
  (H : Record.UncupHyps Cat K r r' fa fW lo Pre Mv Rest Pw Qw Ks s pn)
include H

theorem hfa' : fa < r'.faces.length := by rw [H.len]; exact H.hfa
theorem hfW' : fW < r'.faces.length := by rw [H.len]; exact H.hfW

theorem tagged : Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := nodeTagged_congr H.prog H.exprs

theorem slotsA : Record.readingSlots Cat r fa = Record.itemSlots Cat r Pre ++
    (if lo then Record.itemSlots Cat r Mv ++ uncupKn Cat r Ks else uncupKn Cat r Ks ++ Record.itemSlots Cat r Mv) ++
      Record.itemSlots Cat r Rest := by
  rw [readingSlots_eq_itemSlots, H.readA, itemSlots_append, itemSlots_append]
  unfold uncupHalves uncupKn
  cases lo <;> simp [itemSlots_append]

theorem slotsA' : Record.readingSlots Cat r' fa = Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Rest := by
  rw [readingSlots_eq_itemSlots, H.readA', itemSlots_prog H.prog, itemSlots_append]

theorem slotsW : Record.readingSlots Cat r fW =
    Record.itemSlots Cat r Pw ++ uncupKf Cat r Ks ++ Record.itemSlots Cat r Qw := by
  rw [readingSlots_eq_itemSlots, H.readW, itemSlots_append, itemSlots_append]; rfl

theorem slotsW' : Record.readingSlots Cat r' fW =
    Record.itemSlots Cat r Pw ++ Record.itemSlots Cat r Mv ++ Record.itemSlots Cat r Qw := by
  rw [readingSlots_eq_itemSlots, H.readW', itemSlots_prog H.prog, itemSlots_append, itemSlots_append]

theorem slotsO {f : ℕ} (h1 : f ≠ fa) (h2 : f ≠ fW) : Record.readingSlots Cat r' f = Record.readingSlots Cat r f := by
  rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, H.faceO f h1 h2, itemSlots_prog H.prog]

theorem contentO {f : ℕ} (h : f ≠ fa) : Record.faceContent r' f = Record.faceContent r f := by
  by_cases hW : f = fW
  · subst hW; exact H.contentW
  · unfold Record.faceContent; rw [H.faceO f h hW]

theorem tagO {f : ℕ} (h : f ≠ fa) : Record.tagF Cat K r' f = Record.tagF Cat K r f := by
  unfold Record.tagF; rw [H.tagged, H.contentO h]

/-- The expansion of the content of `fa` before the cups. -/
abbrev X₀ : CExpr P.R.signature := Record.tagF Cat K r' fa

theorem tagA : Record.tagF Cat K r fa = Cat.chainE r.program (Record.tagF Cat K r' fa)
    (Cat.cupDatas r.program s pn pn.length) := by
  unfold Record.tagF; rw [H.htag, H.tagged]

theorem hX' : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r' fa) 0).length =
    Cat.pLen r.program (Cat.ports r.program (s.1 ++ s.2)) := by
  unfold Record.tagF; rw [H.tagged]; exact H.hX

omit H in
theorem pLen_ports_append (ws : WordProgram) (l l' : List Item) :
    Cat.pLen ws (Cat.ports ws (l ++ l')) = Cat.pLen ws (Cat.ports ws l) + Cat.pLen ws (Cat.ports ws l') := by
  unfold PlusCatalogue.ports; rw [List.flatMap_append, pLen_append]

omit H in
theorem pLen_append' (ws : WordProgram) (l l' : List (ℕ × Bool)) :
    Cat.pLen ws (l ++ l') = Cat.pLen ws l + Cat.pLen ws l' := by rw [pLen_append]

theorem lenKf : (uncupKf Cat r Ks).length = (Record.itemSlots Cat r Mv).length := by
  rw [length_uncupKf, H.hLK]

/-- **The targets of the faces of `r'` are as long as their readings.** -/
theorem tgtLen' : ∀ f < r.faces.length,
    (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r' f) 0).length = (Record.readingSlots Cat r' f).length := by
  intro f hf
  by_cases hfa : f = fa
  · subst hfa
    rw [H.hX', pLen_ports_append, H.hA, H.hRest, H.slotsA', List.length_append]
  · rw [H.tagO hfa, H.tgtLen f hf]
    by_cases hW : f = fW
    · subst hW; rw [H.slotsW, H.slotsW']; simp [H.lenKf]
    · rw [H.slotsO hfa hW]

/-! ## Reading the labels -/

theorem fresh_of_Kn {t : ℕ × ℕ × ℕ} {n : ℕ} (h : (uncupKn Cat r Ks)[n]? = some t) :
    t.1 ∈ Ks.map Prod.fst ∧ uncupFresh Cat r fW Mv Pw Ks t =
      (fW, (Record.itemSlots Cat r Pw).length + ((Record.itemSlots Cat r Mv).length - 1 - n)) := by
  obtain ⟨hk, hc⟩ := mem_uncupKn (List.mem_of_getElem? h)
  refine ⟨hk, ?_⟩
  unfold uncupFresh uncupFL
  rw [if_neg (by rw [hc]; decide), PlusCatalogue.idxOf_of_getElem? (uncupKn_nodup r H.keysNd) h]

theorem fresh_of_Kf {t : ℕ × ℕ × ℕ} {n : ℕ} (h : (uncupKf Cat r Ks)[n]? = some t) :
    t.1 ∈ Ks.map Prod.fst ∧ uncupFresh Cat r fW Mv Pw Ks t = (fW, (Record.itemSlots Cat r Pw).length + n) := by
  obtain ⟨hk, hc⟩ := mem_uncupKf (List.mem_of_getElem? h)
  refine ⟨hk, ?_⟩
  unfold uncupFresh uncupFL
  rw [if_pos hc, PlusCatalogue.idxOf_of_getElem? (uncupKf_nodup r H.keysNd) h]

/-- **A letter of the reading of `fa` is read at its label**, or is a near side of the block with its label. -/
theorem slotA {j : ℕ} {t : ℕ × ℕ × ℕ} (h : (Record.readingSlots Cat r fa)[j]? = some t) :
    (t.1 ∈ Ks.map Prod.fst ∧ (uncupLab Cat r fa fW lo Pre Mv Rest Pw)[j]? = some (uncupFresh Cat r fW Mv Pw Ks t)) ∨
    (t.1 ∉ Ks.map Prod.fst ∧ ∃ f' j', (uncupLab Cat r fa fW lo Pre Mv Rest Pw)[j]? = some (f', j') ∧
      f' < r.faces.length ∧ (Record.readingSlots Cat r' f')[j']? = some t) := by
  have hKn : (uncupKn Cat r Ks).length = (Record.itemSlots Cat r Mv).length := H.hLK
  have hold' : ∀ f j', f < r.faces.length → (Record.readingSlots Cat r' f)[j']? = some t →
      t.1 ∉ Ks.map Prod.fst := fun f j' hf h' => H.freshS f hf t (List.mem_of_getElem? h')
  rw [H.slotsA] at h
  rw [uncupLab_getElem?]
  have hlen : j < (Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length +
      (Record.itemSlots Cat r Rest).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by cases lo <;> simp [hKn] <;> omega)] at h
    cases h
  by_cases h1 : j < (Record.itemSlots Cat r Pre).length
  · -- `Pre`
    rw [List.append_assoc, List.getElem?_append_left h1] at h
    have h' : (Record.readingSlots Cat r' fa)[j]? = some t := by
      rw [H.slotsA', List.getElem?_append_left h1]; exact h
    exact .inr ⟨hold' fa j H.hfa h', fa, j, by rw [if_pos h1], H.hfa, h'⟩
  rw [if_neg h1]
  by_cases h2 : j < (Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Mv).length
  · -- the first half
    rw [if_pos h2]
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at h
    cases lo with
    | true =>
      simp only [↓reduceIte, List.append_assoc] at h ⊢
      rw [List.getElem?_append_left (by omega)] at h
      have h' : (Record.readingSlots Cat r' fW)[(Record.itemSlots Cat r Pw).length +
          (j - (Record.itemSlots Cat r Pre).length)]? = some t := by
        rw [H.slotsW', List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by omega)]
        exact h
      exact .inr ⟨hold' fW _ H.hfW h', fW, _, rfl, H.hfW, h'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] at h ⊢
      rw [List.getElem?_append_left (by omega)] at h
      obtain ⟨hk, hf⟩ := H.fresh_of_Kn h
      exact .inl ⟨hk, by rw [hf]⟩
  rw [if_neg h2]
  by_cases h3 : j < (Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length
  · -- the second half
    rw [if_pos h3]
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at h
    cases lo with
    | true =>
      simp only [↓reduceIte, List.append_assoc] at h ⊢
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)] at h
      obtain ⟨hk, hf⟩ := H.fresh_of_Kn h
      exact .inl ⟨hk, by rw [hf]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] at h ⊢
      rw [List.getElem?_append_right (by omega), hKn, List.getElem?_append_left (by omega)] at h
      have h' : (Record.readingSlots Cat r' fW)[(Record.itemSlots Cat r Pw).length +
          (j - (Record.itemSlots Cat r Pre).length - (Record.itemSlots Cat r Mv).length)]? = some t := by
        rw [H.slotsW', List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by omega)]
        exact h
      exact .inr ⟨hold' fW _ H.hfW h', fW, _, rfl, H.hfW, h'⟩
  · -- `Rest`
    rw [if_neg h3, if_pos (by omega)]
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at h
    have e : (if lo then Record.itemSlots Cat r Mv ++ uncupKn Cat r Ks else
        uncupKn Cat r Ks ++ Record.itemSlots Cat r Mv).length = 2 * (Record.itemSlots Cat r Mv).length := by
      cases lo <;> simp [hKn] <;> omega
    rw [List.getElem?_append_right (by omega), e] at h
    have h' : (Record.readingSlots Cat r' fa)[j - 2 * (Record.itemSlots Cat r Mv).length]? = some t := by
      rw [H.slotsA', List.getElem?_append_right (by omega)]
      rw [show j - 2 * (Record.itemSlots Cat r Mv).length - (Record.itemSlots Cat r Pre).length =
        j - (Record.itemSlots Cat r Pre).length - 2 * (Record.itemSlots Cat r Mv).length by omega]
      exact h
    exact .inr ⟨hold' fa _ H.hfa h', fa, _, rfl, H.hfa, h'⟩

/-- **A letter of the reading of a face other than `fa` is read at its own place**, or is a far side of the block
in `fW` with its own place as label. -/
theorem slotO {f j : ℕ} (hf : f < r.faces.length) (hfa : f ≠ fa) {t : ℕ × ℕ × ℕ}
    (h : (Record.readingSlots Cat r f)[j]? = some t) :
    (t.1 ∈ Ks.map Prod.fst ∧ f = fW ∧ uncupFresh Cat r fW Mv Pw Ks t = (f, j)) ∨
    (t.1 ∉ Ks.map Prod.fst ∧ (Record.readingSlots Cat r' f)[j]? = some t) := by
  by_cases hW : f = fW
  · subst hW
    set u := (Record.itemSlots Cat r Pw).length with hu
    have hL := H.lenKf
    rw [H.slotsW] at h
    by_cases h1 : j < u
    · rw [List.append_assoc, List.getElem?_append_left h1] at h
      have h' : (Record.readingSlots Cat r' f)[j]? = some t := by
        rw [H.slotsW', List.append_assoc, List.getElem?_append_left h1]; exact h
      exact .inr ⟨H.freshS f hf t (List.mem_of_getElem? h'), h'⟩
    by_cases h2 : j < u + (Record.itemSlots Cat r Mv).length
    · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)] at h
      obtain ⟨hk, he⟩ := H.fresh_of_Kf h
      exact .inl ⟨hk, rfl, by rw [he, ← hu]; congr 1; omega⟩
    · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hL] at h
      have h' : (Record.readingSlots Cat r' f)[j]? = some t := by
        rw [H.slotsW', List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega)]; exact h
      exact .inr ⟨H.freshS f hf t (List.mem_of_getElem? h'), h'⟩
  · rw [← H.slotsO hfa hW] at h
    exact .inr ⟨H.freshS f hf t (List.mem_of_getElem? h), h⟩

/-- **The node of a key of the block.** -/
theorem cross_fresh {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems r) (hκ : κ ∈ Ks.map Prod.fst) :
    ∃ k ∈ Ks, k.1 = κ ∧ k.2.1 = p := by
  rcases (H.cross κ p).mp h with h | h
  · exfalso
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hκ
    exact H.freshC k hk p h
  · obtain ⟨k, hk, e⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at e
    exact ⟨k, hk, e.1, e.2⟩

theorem readout_old {κ p d : ℕ} (h : (κ, p, d) ∈ Record.readoutItems r) : κ ∉ Ks.map Prod.fst := by
  intro hκ
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hκ
  exact H.freshR k hk p d ((H.reads _ p d).mp h)

/-- **The two sides of a crossing of the block at one letter have one label.** -/
theorem fresh_cross {k : ℕ × ℕ × Bool} (hk : k ∈ Ks) {j : ℕ} (hj : j < Record.itemLen Cat r k.2.1) :
    uncupFresh Cat r fW Mv Pw Ks (k.1, nearSide, j) =
      uncupFresh Cat r fW Mv Pw Ks (k.1, farSide, Record.itemLen Cat r k.2.1 - 1 - j) := by
  obtain ⟨n, hn, hne⟩ := List.getElem_of_mem (near_mem_uncupKn (Cat := Cat) hk hj)
  have hn' : (uncupKn Cat r Ks)[n]? = some (k.1, nearSide, j) := by rw [List.getElem?_eq_getElem hn, hne]
  obtain ⟨k', hk', j', hj', h1, h2⟩ := uncup_cross_index r Ks n hn
  rw [hn'] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨e1, -, rfl⟩ := h1
  have e : k' = k := List.inj_on_of_nodup_map H.keysNd hk' hk e1.symm
  subst e
  rw [(H.fresh_of_Kn hn').2, (H.fresh_of_Kf h2).2, H.hLK]

end Record.UncupHyps

end SymPlGH.Paper.Section14Record
