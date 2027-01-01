module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.Step

/-!
# What one update preserves

See Section 15.

For a block of a cover and a corner word over the word (`CornerInv`), one update keeps the corner word
over the word (`stepFn_inv`), does not change the projected product of the cover containing the block
(`projected_stepFn`), does not increase the sum of the corner dimensions and keeps it only when nothing
changes (`measure_stepFn`), and changes nothing only when the compressed block has full marginals
(`full_of_stepFn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix Factor Compress ResCorners
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The facts of a block that fits a word. -/
theorem fit_props {m : ℕ} {sites : Fin m → List (Fin S.types)} {w : List (Fin S.types)} (β : Block m)
    (hfit : β.2.map (fun p => w[p]?) = (sites β.1).map some) :
    β.2.length = (sites β.1).length ∧ ∀ j (hj : j < β.2.length), ∃ hp : β.2[j] < w.length,
      ∃ hs : j < (sites β.1).length, w[β.2[j]] = (sites β.1)[j] := by
  have hlen : β.2.length = (sites β.1).length := by simpa using congrArg List.length hfit
  refine ⟨hlen, fun j hj => ?_⟩
  have hj' : j < (sites β.1).length := hlen ▸ hj
  have e := congrArg (fun l => l[j]?) hfit
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
    Option.map_some, Option.some.injEq] at e
  obtain ⟨hq, he⟩ := List.getElem?_eq_some_iff.mp e
  exact ⟨hq, hj', he⟩

/-- A pointwise smaller list has smaller sum, with equality only when the lists agree. -/
theorem sum_le_of_pointwise {α : Type} (f : α → ℕ) : ∀ (l1 l2 : List α), l1.length = l2.length →
    (∀ p (h1 : p < l1.length) (h2 : p < l2.length), f l1[p] ≤ f l2[p] ∧ (f l1[p] = f l2[p] → l1[p] = l2[p])) →
    (l1.map f).sum ≤ (l2.map f).sum ∧ ((l1.map f).sum = (l2.map f).sum → l1 = l2)
  | [], [], _, _ => ⟨le_rfl, fun _ => rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, h, hp => by
    have h' : l1.length = l2.length := by simpa using h
    have ih := sum_le_of_pointwise f l1 l2 h' fun p h1 h2 => hp (p + 1) (by simpa using h1) (by simpa using h2)
    have h0 := hp 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.map_cons, List.sum_cons]
    refine ⟨Nat.add_le_add h0.1 ih.1, fun heq => ?_⟩
    have e1 : f a = f b := by have := h0.1; have := ih.1; omega
    have e2 : (l1.map f).sum = (l2.map f).sum := by have := h0.1; have := ih.1; omega
    rw [h0.2 e1, ih.2 e2]

section Analysis

variable (C : ActualCollection L S conj) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
  (c0 : Fin (Kc C).S'.types)

/-- A corner word lies over a word of sites. -/
def CornerInv (w : List (Fin S.types)) (cw : List (Fin (Kc C).S'.types)) : Prop :=
  cw.length = w.length ∧ ∀ p (hp : p < cw.length) (hw : p < w.length), (Kc C).data.base cw[p] = w[p]

/-- The corner at a position. -/
def czOf (cw : List (Fin (Kc C).S'.types)) (p : ℕ) : Fin (Kc C).S'.types := cw[p]?.getD c0

/-- Under the corner invariant, the corner site at `p` lies over the site of the word at `p`. -/
theorem czOf_base {w : List (Fin S.types)} {cw : List (Fin (Kc C).S'.types)} (h : CornerInv C w cw) :
    ∀ (p : ℕ) (hp : p < w.length), (Kc C).data.base (czOf C c0 cw p) = w[p] := by
  intro p hp
  have hp' : p < cw.length := by rw [h.1]; exact hp
  rw [czOf, List.getElem?_eq_getElem hp', Option.getD_some]
  exact h.2 p hp' hp

variable {C spinors}

section Block

variable {w : List (Fin S.types)} {cw : List (Fin (Kc C).S'.types)} (hinv : CornerInv C w cw)
  (β : Block spinors.size) (hfit : β.2.map (fun p => w[p]?) = (spinors.sites β.1).map some)
  (nd : β.2.Nodup)

include hfit in
/-- Reading the corner word at the positions of a block gives the length of its sites. -/
theorem readC_length : (readC c0 cw β.2).length = (spinors.sites β.1).length := by
  rw [length_readC]; exact (fit_props β hfit).1

include hinv hfit in
/-- The corner read at a block position is the corner word there. -/
theorem readC_getElem (j : ℕ) (hj : j < (readC c0 cw β.2).length) :
    ∃ hp : β.2[j]'(by simpa [length_readC] using hj) < cw.length,
      (readC c0 cw β.2)[j] = cw[β.2[j]'(by simpa [length_readC] using hj)] := by
  have hj' : j < β.2.length := by simpa [length_readC] using hj
  obtain ⟨hq, -, -⟩ := (fit_props β hfit).2 j hj'
  have hq' : β.2[j] < cw.length := by rw [hinv.1]; exact hq
  refine ⟨hq', ?_⟩
  rw [getElem_readC, List.getElem?_eq_getElem hq', Option.getD_some]

include hinv hfit in
/-- The corners read for a block lie over its sites. -/
theorem compat_readC :
    Compat (Kc C).data (spinors.map (Kc C).ι) β.1
      (fun j => (readC c0 cw β.2)[j.val]'(by rw [readC_length (cw := cw) c0 β hfit]; exact j.2)) := by
  intro j
  have hj : j.val < (readC c0 cw β.2).length := by rw [readC_length (cw := cw) c0 β hfit]; exact j.2
  have hj' : j.val < β.2.length := by simpa [length_readC] using hj
  obtain ⟨hq, _hs, he⟩ := (fit_props β hfit).2 j hj'
  obtain ⟨hp, hr⟩ := readC_getElem c0 hinv β hfit j hj
  simp only
  rw [hr, hinv.2 _ hp hq, he]
  rfl

variable (spinors) in
/-- The compressed spinor of a block at the corners read from the corner word. -/
def blockKey (β : Block spinors.size) (hlen : (readC c0 cw β.2).length = (spinors.sites β.1).length) :
    Fin (chis C spinors).size :=
  keyFn C spinors β.1 (readC c0 cw β.2) hlen

include hfit in
/-- One update writes back the new corners of a block. -/
theorem stepFn_eq : stepFn C spinors hsp c0 cw β =
    writeBack β.2 (newList C spinors hsp (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit))) cw := by
  unfold stepFn tableFn
  split_ifs with h
  · rfl
  · exact absurd (readC_length (cw := cw) c0 β hfit) h

/-- The sites of the compressed spinor of a block key are the corners read at the block. -/
theorem sites_blockKey (hlen : (readC c0 cw β.2).length = (spinors.sites β.1).length) :
    (chis C spinors).sites (blockKey spinors c0 β hlen) = readC c0 cw β.2 :=
  sites_keyFn C spinors β.1 _ hlen

/-- The new corner list of a block has one entry per position. -/
theorem length_newList_blockKey (hlen : (readC c0 cw β.2).length = (spinors.sites β.1).length) :
    (newList C spinors hsp (blockKey spinors c0 β hlen)).length = β.2.length := by
  rw [length_newList, sites_blockKey, length_readC]

include hfit nd in
/-- After an update, a position of the block carries its new corner. -/
theorem stepFn_getElem_mem (j : ℕ) (hj : j < β.2.length)
    (h : β.2[j] < (stepFn C spinors hsp c0 cw β).length) :
    (stepFn C spinors hsp c0 cw β)[β.2[j]] =
      (newList C spinors hsp (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit)))[j]'(by
        rw [length_newList_blockKey]; exact hj) := by
  simp only [stepFn_eq hsp c0 β hfit]
  exact getElem_writeBack_of_mem _ _ _ (length_newList_blockKey hsp c0 β _) nd j hj _

include hfit in
/-- After an update, a position outside the block keeps its corner. -/
theorem stepFn_getElem_not_mem (p : ℕ) (hp : p ∉ β.2) (h : p < (stepFn C spinors hsp c0 cw β).length) :
    (stepFn C spinors hsp c0 cw β)[p] = cw[p]'(by rw [length_stepFn] at h; exact h) := by
  simp only [stepFn_eq hsp c0 β hfit]
  exact getElem_writeBack_of_not_mem _ _ _ (length_newList_blockKey hsp c0 β _) p _ hp

include hinv hfit in
/-- At a slot of the block: the old corner, the new corner, and their relation. -/
theorem slot_facts (j : ℕ) (hj : j < β.2.length) :
    ∃ hq : β.2[j] < cw.length, ∃ hl : j < ((chis C spinors).sites (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit))).length,
      ((chis C spinors).sites (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit)))[j] = cw[β.2[j]] := by
  have hjr : j < (readC c0 cw β.2).length := by rw [length_readC]; exact hj
  obtain ⟨hp, hr⟩ := readC_getElem c0 hinv β hfit j hjr
  have hl : j < ((chis C spinors).sites (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit))).length := by
    rw [sites_blockKey]; exact hjr
  refine ⟨hp, hl, ?_⟩
  have e : ∀ (l : List (Fin (Kc C).S'.types)) (hle : l = readC c0 cw β.2) (h1 : j < l.length), l[j] = cw[β.2[j]] := by
    intro l hle h1
    subst hle
    exact hr
  exact e _ (sites_blockKey c0 β _) hl

include hinv hfit nd in
/-- **An update keeps the corner word over the word.** -/
theorem stepFn_inv : CornerInv C w (stepFn C spinors hsp c0 cw β) := by
  refine ⟨by rw [length_stepFn]; exact hinv.1, fun p hp hw => ?_⟩
  by_cases hmem : p ∈ β.2
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    rw [stepFn_getElem_mem hsp c0 β hfit nd j hj hp]
    obtain ⟨hq, hl, he⟩ := slot_facts c0 hinv β hfit j hj
    rw [newList_base C spinors hsp _ j _ hl, ← hinv.2 _ hq hw]
    congr 1
  · rw [stepFn_getElem_not_mem hsp c0 β hfit p hmem hp]
    exact hinv.2 p _ hw

variable (C) in
/-- The sum of the dimensions of the corners of a corner word. -/
def cmeasure (cw : List (Fin (Kc C).S'.types)) : ℕ := (cw.map (Kc C).S'.spin).sum

include hinv hfit nd in
/-- **An update does not increase the sum of the corner dimensions, and keeps it only when it changes
nothing.** -/
theorem measure_stepFn : cmeasure C (stepFn C spinors hsp c0 cw β) ≤ cmeasure C cw ∧
    (cmeasure C (stepFn C spinors hsp c0 cw β) = cmeasure C cw → stepFn C spinors hsp c0 cw β = cw) := by
  apply sum_le_of_pointwise _ _ _ (length_stepFn _ _ _ _ _ _)
  intro p h1 h2
  by_cases hmem : p ∈ β.2
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    rw [stepFn_getElem_mem hsp c0 β hfit nd j hj h1]
    obtain ⟨hq, hl, he⟩ := slot_facts c0 hinv β hfit j hj
    have hs := newList_spin C spinors hsp _ j (by rw [length_newList]; exact hl) hl
    simp only [he] at hs
    exact hs
  · rw [stepFn_getElem_not_mem hsp c0 β hfit p hmem h1]
    exact ⟨le_rfl, fun _ => rfl⟩

include hinv hfit nd in
/-- **A block whose update changes nothing has full marginals at its corners.** -/
theorem full_of_stepFn (h : stepFn C spinors hsp c0 cw β = cw) :
    ∀ j : Fin ((chis C spinors).sites (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit))).length,
      ∃ c : (Kc C).E.K, blockMarginal (chis C spinors) (Kc C).conjE (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit)) j
        ((Kc C).S'.spin ((chis C spinors).sites (blockKey spinors c0 β (readC_length (cw := cw) c0 β hfit)))[j]) = c • 1 := by
  apply full_of_newList C spinors hsp
  apply List.ext_getElem (by rw [length_newList])
  intro j h1 h2
  have hj : j < β.2.length := by rw [length_newList_blockKey] at h1; exact h1
  obtain ⟨hq, hl, he⟩ := slot_facts c0 hinv β hfit j hj
  have e := stepFn_getElem_mem hsp c0 β hfit nd j hj (by rw [length_stepFn]; exact hq)
  rw [he]
  rw [← e]
  simp only [h]

end Block

/-- Distinct blocks of a cover have disjoint positions. -/
theorem disjoint_of_cover {m : ℕ} {bl : List (Block m)} (nd : (positions bl).Nodup) {β β' : Block m}
    (hβ : β ∈ bl) (hβ' : β' ∈ bl) (hne : β' ≠ β) : ∀ p ∈ β'.2, p ∉ β.2 := by
  have nd' : (bl.flatMap Prod.snd).Nodup := nd
  rw [List.nodup_flatMap] at nd'
  have hs : Std.Symm (Function.onFun List.Disjoint (Prod.snd : Block m → List ℕ)) :=
    ⟨fun a b h => List.Disjoint.symm h⟩
  have := nd'.2.forall hβ' hβ hne
  intro p hp hp'
  exact this hp hp'

/-- The letters of an assignment at a fitting block form a valid list. -/
theorem valid_of_assignment {w : List (Fin S.types)} {m : ℕ} {sites : Fin m → List (Fin S.types)}
    (β : Block m) (hfit : β.2.map (fun p => w[p]?) = (sites β.1).map some) (x : Assignment w) :
    β.2.map (letterAt x) ∈ validLists (sites β.1) := by
  rw [mem_validLists]
  obtain ⟨hlen, hall⟩ := fit_props β hfit
  refine ⟨by simp [hlen], fun j hj ht => ?_⟩
  have hj' : j < β.2.length := by simpa using hj
  obtain ⟨hq, hs, he⟩ := hall j hj'
  simp only [List.getElem_map, letterAt, hq, ↓reduceDIte]
  rw [← he]
  exact (x ⟨_, hq⟩).isLt

/-- **An update does not change the projected product of a cover containing the block.** -/
theorem projected_stepFn {w : List (Fin S.types)} {cw : List (Fin (Kc C).S'.types)} (hinv : CornerInv C w cw)
    (bl : List (Block spinors.size)) (cover : BlocksCover (spinors.map (Kc C).ι) w bl)
    {β : Block spinors.size} (hβ : β ∈ bl) (x : Assignment w) :
    ∑ x' : Assignment w, projEntry (D := (Kc C).data) (conj := (Kc C).conjE)
        (czOf C c0 (stepFn C spinors hsp c0 cw β)) x x' * productValue (spinors.map (Kc C).ι) bl x' =
      ∑ x' : Assignment w, projEntry (D := (Kc C).data) (conj := (Kc C).conjE) (czOf C c0 cw) x x' *
        productValue (spinors.map (Kc C).ι) bl x' := by
  have hfit : β.2.map (fun p => w[p]?) = (spinors.sites β.1).map some := cover.1.2 β hβ
  have nd : β.2.Nodup := by
    have nd' : (bl.flatMap Prod.snd).Nodup := cover.1.1
    exact (List.nodup_flatMap.mp nd').1 β hβ
  have hinv' := stepFn_inv hsp c0 hinv β hfit nd
  rw [sum_projEntry_product (Kc C).laws (spinors.map (Kc C).ι) bl cover
      (czOf C c0 (stepFn C spinors hsp c0 cw β)) (czOf_base C c0 hinv') x,
    sum_projEntry_product (Kc C).laws (spinors.map (Kc C).ι) bl cover (czOf C c0 cw) (czOf_base C c0 hinv) x]
  congr 2
  refine List.map_congr_left fun β' hβ' => ?_
  have hfit' : β'.2.map (fun p => w[p]?) = (spinors.sites β'.1).map some := cover.1.2 β' hβ'
  have hval := valid_of_assignment β' hfit' x
  by_cases heq : β' = β
  · subst heq
    set n := blockKey spinors c0 β' (readC_length (cw := cw) c0 β' hfit)
    have hkey : keyOf C spinors n = _ := keyOf_keyFn C spinors β'.1 _ _
    have hk : (keyOf C spinors n).1 = β'.1 := by rw [hkey]
    have hc : Compat (Kc C).data (spinors.map (Kc C).ι) (keyOf C spinors n).1 (keyOf C spinors n).2 := by
      rw [hkey]
      exact compat_readC c0 hinv β' hfit
    have key := kerApply_newList C spinors hsp n hc c0
    rw [hk] at key
    have hlen := (fit_props β' hfit).1
    calc kerApply (spinors.sites β'.1) (fun j => Kn (Kc C).data (Kc C).conjE
            (czOf C c0 (stepFn C spinors hsp c0 cw β') (β'.2.getD j 0)))
          (fun ℓ => (Kc C).ι (spinors.coeff β'.1 ℓ)) (β'.2.map (letterAt x))
        = kerApply (spinors.sites β'.1) (fun j => Kn (Kc C).data (Kc C).conjE
            ((newList C spinors hsp n).getD j c0))
          (fun ℓ => (Kc C).ι (spinors.coeff β'.1 ℓ)) (β'.2.map (letterAt x)) := by
          apply kerApply_congr
          intro i hi y _
          have hi' : i < β'.2.length := by omega
          obtain ⟨hq, hl, he⟩ := slot_facts c0 hinv β' hfit i hi'
          have hq' : β'.2[i] < (stepFn C spinors hsp c0 cw β').length := by rw [length_stepFn]; exact hq
          rw [czOf, List.getD_eq_getElem _ _ hi', List.getElem?_eq_getElem hq', Option.getD_some,
            stepFn_getElem_mem hsp c0 β' hfit nd i hi' hq',
            List.getD_eq_getElem (newList C spinors hsp n) c0 (by rw [length_newList_blockKey]; exact hi')]
      _ = kerApply (spinors.sites β'.1) (fun j => Kn (Kc C).data (Kc C).conjE
            (((chis C spinors).sites n).getD j c0))
          (fun ℓ => (Kc C).ι (spinors.coeff β'.1 ℓ)) (β'.2.map (letterAt x)) := key _ hval
      _ = _ := by
          apply kerApply_congr
          intro i hi y _
          have hi' : i < β'.2.length := by omega
          obtain ⟨hq, hl, he⟩ := slot_facts c0 hinv β' hfit i hi'
          rw [czOf, List.getD_eq_getElem _ _ hi', List.getElem?_eq_getElem hq, Option.getD_some,
            List.getD_eq_getElem _ _ hl, he]
  · have hdis := disjoint_of_cover cover.1.1 hβ hβ' heq
    apply kerApply_congr
    intro i hi y _
    have hlen := (fit_props β' hfit').1
    have hi2 : i < (spinors.sites β'.1).length := hi
    have hi' : i < β'.2.length := by omega
    have hp : β'.2[i] ∉ β.2 := hdis _ (List.getElem_mem hi')
    obtain ⟨hq, -⟩ := (fit_props β' hfit').2 i hi'
    have hq' : β'.2[i] < cw.length := by rw [hinv.1]; exact hq
    have hq'' : β'.2[i] < (stepFn C spinors hsp c0 cw β).length := by rw [length_stepFn]; exact hq'
    rw [List.getD_eq_getElem _ _ hi', czOf, czOf, List.getElem?_eq_getElem hq', List.getElem?_eq_getElem hq'',
      Option.getD_some, Option.getD_some, stepFn_getElem_not_mem hsp c0 β hfit _ hp hq'']

end Analysis

end Step1

end SymPlGH.Evaluation.Odd.Overlap
