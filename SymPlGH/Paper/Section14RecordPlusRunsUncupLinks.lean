module

public import SymPlGH.Paper.Section14RecordPlusRunsUncupHyps
public import SymPlGH.Paper.Section14RecordPlusRunsCupSubGeneric
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainSegs

/-!
# The runs after taking away a chain of cups and a block of crossings (Lemma 14.40)

For `Record.UncupHyps` (from the record `r` with the cups and the crossings to the record `r'` without them), every
letter of the diagram of `r` has an image in the diagram of `r'` (`uncupBack`): a letter of the content of `fa` the
old letter it traces to (`Cat.traceR`), or, for a letter of a cup, the letter of the target of `fW` at the label of the
cup; a letter of a side of the block the letter of the target of `fW` at its label; every other letter itself. A join
of `r` goes into a run of `r'` through the images (`Record.UncupHyps.joinBack`), and a join of `r'` into a run of `r`
(`Record.UncupHyps.joinFwd`): the moved letter read in `fW` is joined, through the far side, the crossing, the near
side and the cup, to its place in `fa`. The images fix the letters and the ends of `r'`, and the two records have the
same ends, auxiliary ends and starts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- The letter of the target of the face `ℓ.1` of `r'` at the place `ℓ.2`. -/
def uncupImg (r' : Record) (ℓ : ℕ × ℕ) : WPos := .content ℓ.1 ((Record.tgtF Cat K r' ℓ.1).getD ℓ.2 (0, 0))

variable (Cat K) in
/-- The trace of the letters of the content of `fa` of `r` (old letters, or the first letters of the cups). -/
def uncupTr (r r' : Record) (fa : ℕ) (s : List Item × List Item) (pn : List ℕ) : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  Cat.traceR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r' fa)
    (Cat.cupDatas r.program s pn pn.length).reverse

variable (Cat K) in
/-- The first letters of the cups. -/
def uncupCF (r r' : Record) (fa : ℕ) (s : List Item × List Item) (pn : List ℕ) : List (ℕ × ℕ) :=
  Cat.cupFwdR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r' fa)
    (Cat.cupDatas r.program s pn pn.length).reverse

variable (Cat K) in
/-- The image of a traced letter of the content of `fa`. -/
def uncupG (r r' : Record) (fa fW : ℕ) (lo : Bool) (Mv Pw : List RItem) (s : List Item × List Item) (pn : List ℕ) :
    (ℕ × ℕ) ⊕ (ℕ × ℕ) → WPos
  | .inl z => .content fa z
  | .inr q => uncupImg Cat K r' ((uncupU lo fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length).getD
      ((uncupCF Cat K r r' fa s pn).idxOf q) (0, 0))

variable (Cat K) in
/-- **The images of the letters of `r` in the diagram of `r'`** (see the head of the file). -/
def uncupBack (r r' : Record) (fa fW : ℕ) (lo : Bool) (Mv Pw : List RItem) (Ks : List (ℕ × ℕ × Bool))
    (s : List Item × List Item) (pn : List ℕ) : WPos → WPos
  | .content f y => if f = fa then uncupG Cat K r r' fa fW lo Mv Pw s pn (uncupTr Cat K r r' fa s pn y) else .content f y
  | .side κ c k => if κ ∈ Ks.map Prod.fst then uncupImg Cat K r' (uncupFresh Cat r fW Mv Pw Ks (κ, c, k)) else .side κ c k

theorem map_insL {α β : Type} (g : α → β) (A : ℕ) (B l : List α) : (insL A B l).map g = insL A (B.map g) (l.map g) := by
  unfold insL; simp [List.map_take, List.map_drop]

theorem map_idxOf_getD {α β : Type} [DecidableEq α] {l : List α} {U : List β} (hnd : l.Nodup) (hl : l.length = U.length)
    (d : β) : l.map (fun q => U.getD (l.idxOf q) d) = U := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getD_eq_getElem?_getD, hnd.idxOf_getElem, List.getElem?_eq_getElem h2]; rfl

namespace Record.UncupHyps

variable {r r' : Record} {fa fW : ℕ} {lo : Bool} {Pre Mv Rest Pw Qw : List RItem} {Ks : List (ℕ × ℕ × Bool)}
  {s : List Item × List Item} {pn : List ℕ}
  (H : Record.UncupHyps Cat K r r' fa fW lo Pre Mv Rest Pw Qw Ks s pn)
include H

/-! ## The trace -/

theorem trTgt : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map
      (fun vb => uncupTr Cat K r r' fa s pn vb.1) =
    insL (Record.itemSlots Cat r Pre).length
      ((uncupCF Cat K r r' fa s pn).map .inr ++ (uncupCF Cat K r r' fa s pn).reverse.map .inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r' fa) 0).map fun vb => .inl vb.1) := by
  have h := PlusCatalogue.chainR_tgt (progRename_id (Cat.plusProgram r.program)) (Record.tagF Cat K r' fa) s pn H.hX'
  rw [renameP_id] at h
  rw [H.tagA, ← H.hA]; exact h

omit H in
theorem cfNodup : (uncupCF Cat K r r' fa s pn).Nodup := PlusCatalogue.cupFwdR_nodup _ _

theorem cfLen : (uncupCF Cat K r r' fa s pn).length = (Record.itemSlots Cat r Mv).length := by
  unfold uncupCF; rw [PlusCatalogue.chainR_cfLen, H.hL]

theorem joinsA {a b : ℕ × ℕ} {φ : Bool} (h : RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0 a b φ) :
    uncupTr Cat K r r' fa s pn a = uncupTr Cat K r r' fa s pn b ∨
      (RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r' fa) 0 a b φ ∧
        uncupTr Cat K r r' fa s pn a = .inl a ∧ uncupTr Cat K r r' fa s pn b = .inl b) := by
  rw [H.tagA] at h
  have := PlusCatalogue.chainR_joins (progRename_id (Cat.plusProgram r.program)) (Record.tagF Cat K r' fa) s pn
    a b φ (by rw [renameP_id]; exact h)
  rw [renameP_id] at this
  exact this

theorem oldJoin {a b : ℕ × ℕ} {φ : Bool} (h : RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r' fa) 0 a b φ) :
    RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0 a b φ := by
  have := PlusCatalogue.chainR_oldJoin (progRename_id (Cat.plusProgram r.program)) (Record.tagF Cat K r' fa) s pn
    a b φ h
  rw [renameP_id] at this
  rw [H.tagA]; exact this

theorem linkA (y : ℕ × ℕ) : RunLinked (Cat.plusProgram r.program) (Record.tagF Cat K r fa) y
    (Sum.elim id id (uncupTr Cat K r r' fa s pn y)) := by
  rw [H.tagA]; exact PlusCatalogue.chainR_linked _ _ y

/-- A run of a content is a run of the diagram. -/
theorem liftR {f : ℕ} (hf : f < r.faces.length) {a b : ℕ × ℕ}
    (h : RunLinked (Cat.plusProgram r.program) (Record.tagF Cat K r f) a b) :
    Record.WLinked Cat K r (.content f a) (.content f b) := by
  induction h with
  | rel x y hxy => obtain ⟨φ, hφ⟩ := hxy; exact Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, hφ⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem lenOld : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r' fa) 0).length =
    (Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Rest).length := by
  rw [H.hX', pLen_ports_append, H.hA, H.hRest]

/-- **The trace of a letter of the target of `fa` after the cups.** -/
theorem trAt {p : ℕ} {y : ℕ × ℕ} {b : Bool}
    (h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[p]? = some (y, b)) :
    (insL (Record.itemSlots Cat r Pre).length
      ((uncupCF Cat K r r' fa s pn).map .inr ++ (uncupCF Cat K r r' fa s pn).reverse.map .inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r' fa) 0).map fun vb => .inl vb.1))[p]? =
      some (uncupTr Cat K r r' fa s pn y) := by
  rw [← H.trTgt, List.getElem?_map, h]; rfl

theorem trCup {p : ℕ} {y : ℕ × ℕ} {b : Bool}
    (h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[p]? = some (y, b))
    (h1 : (Record.itemSlots Cat r Pre).length ≤ p)
    (h2 : p < (Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length) :
    uncupTr Cat K r r' fa s pn y = .inr ((uncupCF Cat K r r' fa s pn).getD
      (if p < (Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Mv).length then
        p - (Record.itemSlots Cat r Pre).length
      else (Record.itemSlots Cat r Mv).length - 1 - (p - (Record.itemSlots Cat r Pre).length -
        (Record.itemSlots Cat r Mv).length)) (0, 0)) := by
  have e := H.trAt h
  have hcf := H.cfLen
  rw [insL_getElem? (by rw [List.length_map, H.lenOld]; omega), if_neg (by omega),
    if_pos (by simp [hcf]; omega)] at e
  split_ifs with h3
  · rw [List.getElem?_append_left (by simp [hcf]; omega), List.getElem?_map,
      List.getElem?_eq_getElem (by omega)] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [← e, List.getD_eq_getElem _ _ (by omega)]
  · rw [List.getElem?_append_right (by simp [hcf]; omega), List.getElem?_map, List.length_map, hcf,
      List.getElem?_reverse (by rw [hcf]; omega), List.getElem?_eq_getElem (by rw [hcf]; omega)] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [← e]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
    omega

theorem trOld {p : ℕ} {y : ℕ × ℕ} {b : Bool}
    (h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[p]? = some (y, b))
    {i : ℕ} (hi : (p < (Record.itemSlots Cat r Pre).length ∧ i = p) ∨
      ((Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length ≤ p ∧
        i = p - 2 * (Record.itemSlots Cat r Mv).length))
    {x : ℕ × ℕ} {b' : Bool} (hx : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r' fa) 0)[i]? = some (x, b')) :
    uncupTr Cat K r r' fa s pn y = .inl x := by
  have e := H.trAt h
  have hcf := H.cfLen
  rw [insL_getElem? (by rw [List.length_map, H.lenOld]; omega)] at e
  rcases hi with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [if_pos h1, List.getElem?_map, hx] at e
    simp only [Option.map_some, Option.some.injEq] at e
    exact e.symm
  · rw [if_neg (by omega), if_neg (by simp [hcf]; omega)] at e
    simp only [List.length_append, List.length_map, List.length_reverse, hcf] at e
    rw [show p - ((Record.itemSlots Cat r Mv).length + (Record.itemSlots Cat r Mv).length) =
      p - 2 * (Record.itemSlots Cat r Mv).length by omega, List.getElem?_map, hx] at e
    simp only [Option.map_some, Option.some.injEq] at e
    exact e.symm

/-! ## The images -/

theorem back_fa (y : ℕ × ℕ) : uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn (.content fa y) =
    uncupG Cat K r r' fa fW lo Mv Pw s pn (uncupTr Cat K r r' fa s pn y) := by
  simp [uncupBack]

theorem back_other {f : ℕ} (h : f ≠ fa) (y : ℕ × ℕ) :
    uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn (.content f y) = .content f y := by
  simp [uncupBack, h]

theorem back_fresh {κ c k : ℕ} (h : κ ∈ Ks.map Prod.fst) :
    uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn (.side κ c k) = uncupImg Cat K r' (uncupFresh Cat r fW Mv Pw Ks (κ, c, k)) := by
  simp only [uncupBack, if_pos h]

theorem back_old {κ c k : ℕ} (h : κ ∉ Ks.map Prod.fst) :
    uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn (.side κ c k) = .side κ c k := by
  simp only [uncupBack, if_neg h]

/-- **The images of the letters of the target of `fa` are the letters of the targets of `r'` at their labels.** -/
theorem imgTgt : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map
      fun vb => uncupG Cat K r r' fa fW lo Mv Pw s pn (uncupTr Cat K r r' fa s pn vb.1)) =
    (uncupLab Cat r fa fW lo Pre Mv Rest Pw).map (uncupImg Cat K r') := by
  have e1 : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map
      fun vb => uncupG Cat K r r' fa fW lo Mv Pw s pn (uncupTr Cat K r r' fa s pn vb.1)) =
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map
        (fun vb => uncupTr Cat K r r' fa s pn vb.1)).map (uncupG Cat K r r' fa fW lo Mv Pw s pn) := by
    rw [List.map_map]; rfl
  rw [e1, H.trTgt, map_insL, List.map_append, List.map_map, List.map_map]
  unfold uncupLab
  rw [map_insL, List.map_append]
  have hU : (uncupCF Cat K r r' fa s pn).map (uncupG Cat K r r' fa fW lo Mv Pw s pn ∘ Sum.inr) =
      (uncupU lo fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length).map (uncupImg Cat K r') := by
    have : (uncupCF Cat K r r' fa s pn).map (uncupG Cat K r r' fa fW lo Mv Pw s pn ∘ Sum.inr) =
        ((uncupCF Cat K r r' fa s pn).map fun q =>
          (uncupU lo fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length).getD
            ((uncupCF Cat K r r' fa s pn).idxOf q) (0, 0)).map (uncupImg Cat K r') := by
      rw [List.map_map]; rfl
    rw [this, map_idxOf_getD (l := uncupCF Cat K r r' fa s pn) (by unfold uncupCF; exact PlusCatalogue.cupFwdR_nodup _ _)
      (by rw [H.cfLen]; simp)]
  rw [List.map_reverse, hU, List.map_reverse]
  congr 1
  rw [List.map_map, List.map_map]
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, H.lenOld]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp, uncupG, uncupImg, Record.tgtF, H.prog]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h1)]
  rfl

theorem imgAt {j : ℕ} {y : ℕ × ℕ} {b : Bool}
    (h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[j]? = some (y, b)) :
    ∃ ℓ, (uncupLab Cat r fa fW lo Pre Mv Rest Pw)[j]? = some ℓ ∧
      uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn (.content fa y) = uncupImg Cat K r' ℓ := by
  have e := congrArg (fun l => l[j]?) H.imgTgt
  simp only [List.getElem?_map, h, Option.map_some] at e
  cases hl : (uncupLab Cat r fa fW lo Pre Mv Rest Pw)[j]? with
  | none => rw [hl] at e; cases e
  | some ℓ =>
    rw [hl] at e
    simp only [Option.map_some, Option.some.injEq] at e
    exact ⟨ℓ, rfl, by rw [H.back_fa]; exact e⟩

/-- **A letter of the target of `r'` at an old letter of the reading is joined to it.** -/
theorem img_join {f j : ℕ} (hf : f < r.faces.length) {t : ℕ × ℕ × ℕ}
    (h : (Record.readingSlots Cat r' f)[j]? = some t) :
    Record.WJoin Cat K r' (uncupImg Cat K r' (f, j)) (.side t.1 t.2.1 t.2.2) := by
  have hj : j < (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0).length := by
    rw [H.prog, H.tgtLen' f hf]; exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨by rw [H.len]; exact hf, j, ((runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0)[j]'hj).2,
    ?_, h⟩
  simp only [uncupImg, Record.tgtF]
  rw [List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem tgt_eq_O {f : ℕ} (hfa : f ≠ fa) :
    runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0 =
      runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0 := by
  rw [H.prog, H.tagO hfa]

/-- **A join of `r` goes into a run of `r'` through the images.** -/
theorem joinBack (a b : WPos) (hab : Record.WJoin Cat K r a b) :
    Record.WLinked Cat K r' (uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn a)
      (uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hf, φ, hj⟩ := hab
      by_cases hfa : f = fa
      · subst hfa
        rw [H.back_fa, H.back_fa]
        rcases H.joinsA hj with e | ⟨hj', e1, e2⟩
        · rw [e]; exact Relation.EqvGen.refl _
        · rw [e1, e2]
          exact Relation.EqvGen.rel _ _ ⟨rfl, H.hfa', φ, by rw [H.prog]; exact hj'⟩
      · rw [H.back_other hfa, H.back_other hfa]
        refine Relation.EqvGen.rel _ _ ⟨rfl, by rw [H.len]; exact hf, φ, ?_⟩
        show RunJoins (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0 x y φ
        rw [H.prog, H.tagO hfa]; exact hj
    | side κ c k =>
      obtain ⟨hf, j, bb, hx, hs⟩ := hab
      by_cases hfa : f = fa
      · subst hfa
        obtain ⟨ℓ, hℓ, e⟩ := H.imgAt hx
        rw [e]
        rcases H.slotA hs with ⟨hk, hV⟩ | ⟨hk, f', j', hV, hf', hs'⟩
        · rw [hℓ] at hV; cases hV
          rw [H.back_fresh hk]; exact Relation.EqvGen.refl _
        · rw [hℓ] at hV; cases hV
          rw [H.back_old hk]
          exact Relation.EqvGen.rel _ _ (H.img_join hf' hs')
      · rw [H.back_other hfa]
        rcases H.slotO hf hfa hs with ⟨hk, rfl, he⟩ | ⟨hk, hs'⟩
        · rw [H.back_fresh hk, he]
          have hj : j < (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length :=
            (List.getElem?_eq_some_iff.mp hx).1
          have : uncupImg Cat K r' (f, j) = .content f x := by
            simp only [uncupImg, Record.tgtF]
            rw [H.tgt_eq_O hfa, List.getD_eq_getElem?_getD, List.getElem?_map, hx]; rfl
          rw [this]; exact Relation.EqvGen.refl _
        · rw [H.back_old hk]
          refine Relation.EqvGen.rel _ _ ⟨by rw [H.len]; exact hf, j, bb, ?_, hs'⟩
          show (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0)[j]? = _
          rw [H.tgt_eq_O hfa]; exact hx
  | side κ c k =>
    cases b with
    | content f y => exact hab.elim
    | side κ' c' k' =>
      obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := hab
      · by_cases hκ : κ ∈ Ks.map Prod.fst
        · obtain ⟨k₀, hk₀, rfl, rfl⟩ := H.cross_fresh hp hκ
          have e := H.fresh_cross hk₀ hk
          simp only [nearSide, farSide] at e
          rw [H.back_fresh hκ, H.back_fresh hκ, e]
          exact Relation.EqvGen.refl _
        · rw [H.back_old hκ, H.back_old hκ]
          have hp' : (κ, p) ∈ Record.crossingItems r' := by
            rcases (H.cross κ p).mp hp with h | h
            · exact h
            · obtain ⟨k₀, hk₀, e⟩ := List.mem_map.mp h
              simp only [Prod.mk.injEq] at e
              exact absurd (List.mem_map.mpr ⟨k₀, hk₀, e.1⟩) hκ
          refine Relation.EqvGen.rel _ _ ⟨rfl, .inl ⟨p, hp', rfl, rfl, ?_, ?_⟩⟩
          · rw [itemLen_prog H.prog]; exact hk
          · rw [itemLen_prog H.prog]
      · have hκ := H.readout_old hp
        rw [H.back_old hκ, H.back_old hκ]
        refine Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨p, d, (H.reads κ p d).mp hp, rfl, rfl, ?_⟩⟩
        rw [readoutPairs_congr Cat H.prog]; exact hpr

/-- **The runs of `r` go into runs of `r'` through the images.** -/
theorem linkedBack {a b : WPos} (h : Record.WLinked Cat K r a b) :
    Record.WLinked Cat K r' (uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn a)
      (uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn b) := by
  induction h with
  | rel x y hxy => exact H.joinBack x y hxy
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ## The joins of `r'` -/

theorem tgtRLen : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
    (Record.readingSlots Cat r fa).length := H.tgtLen fa H.hfa

theorem slotsA_len : (Record.readingSlots Cat r fa).length = (Record.itemSlots Cat r Pre).length +
    2 * (Record.itemSlots Cat r Mv).length + (Record.itemSlots Cat r Rest).length := by
  rw [H.slotsA]; have := H.hLK; cases lo <;> simp <;> omega

theorem tgtR_at {p : ℕ} (hp : p < (Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length +
    (Record.itemSlots Cat r Rest).length) :
    ∃ y b, (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[p]? = some (y, b) := by
  have hl : p < (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length := by
    rw [H.tgtRLen, H.slotsA_len]; exact hp
  exact ⟨_, _, List.getElem?_eq_getElem hl⟩

/-- **A moved letter read in `fW` by `r'` is on the run of the letter of the target of `fW` at its place, in `r`.** -/
theorem moved_link {j : ℕ} {x : ℕ × ℕ} {bb : Bool}
    (hx : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fW) 0)[j]? = some (x, bb))
    (h1 : (Record.itemSlots Cat r Pw).length ≤ j)
    (h2 : j < (Record.itemSlots Cat r Pw).length + (Record.itemSlots Cat r Mv).length) {t : ℕ × ℕ × ℕ}
    (ht : (Record.itemSlots Cat r Mv)[j - (Record.itemSlots Cat r Pw).length]? = some t) :
    Record.WLinked Cat K r (.content fW x) (.side t.1 t.2.1 t.2.2) := by
  have hKn := H.hLK
  have hKf := H.lenKf
  set m := j - (Record.itemSlots Cat r Pw).length with hm
  set L := (Record.itemSlots Cat r Mv).length with hL
  set A := (Record.itemSlots Cat r Pre).length with hA
  obtain ⟨k, hk, jj, hjj, hn, hf⟩ := uncup_cross_index (Cat := Cat) r Ks (L - 1 - m) (by omega)
  rw [hKn, show L - 1 - (L - 1 - m) = m by omega] at hf
  -- the far side, read in `fW`
  have J1 : Record.WJoin Cat K r (.content fW x) (.side k.1 farSide (Record.itemLen Cat r k.2.1 - 1 - jj)) := by
    refine ⟨H.hfW, j, bb, hx, ?_⟩
    rw [H.slotsW, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    exact hf
  -- the crossing
  have J2 : Record.WJoin Cat K r (.side k.1 nearSide jj) (.side k.1 farSide (Record.itemLen Cat r k.2.1 - 1 - jj)) :=
    ⟨rfl, .inl ⟨k.2.1, (H.cross _ _).mpr (.inr (List.mem_map.mpr ⟨k, hk, rfl⟩)), rfl, rfl, hjj, rfl⟩⟩
  -- the places in `fa`
  set pN := if lo then A + L + (L - 1 - m) else A + (L - 1 - m) with hpN
  set pM := if lo then A + m else A + L + m with hpM
  have hsN : (Record.readingSlots Cat r fa)[pN]? = some (k.1, nearSide, jj) := by
    rw [H.slotsA, hpN]
    cases lo
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
      exact hn
    · simp only [↓reduceIte, List.append_assoc]
      rw [List.getElem?_append_right (by omega), show A + L + (L - 1 - m) - A = L + (L - 1 - m) by omega,
        List.getElem?_append_right (by omega), show L + (L - 1 - m) - L = L - 1 - m by omega,
        List.getElem?_append_left (by omega)]
      exact hn
  have hsM : (Record.readingSlots Cat r fa)[pM]? = some t := by
    rw [H.slotsA, hpM]
    cases lo
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      rw [List.getElem?_append_right (by omega), show A + L + m - A = L + m by omega,
        List.getElem?_append_right (by omega), hKn, show L + m - L = m by omega, List.getElem?_append_left (by omega)]
      exact ht
    · simp only [↓reduceIte, List.append_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
      exact ht
  obtain ⟨yN, bN, hyN⟩ := H.tgtR_at (p := pN) (by rw [hpN]; split <;> omega)
  obtain ⟨yM, bM, hyM⟩ := H.tgtR_at (p := pM) (by rw [hpM]; split <;> omega)
  have J3 : Record.WJoin Cat K r (.content fa yN) (.side k.1 nearSide jj) := ⟨H.hfa, pN, bN, hyN, hsN⟩
  have J4 : Record.WJoin Cat K r (.content fa yM) (.side t.1 t.2.1 t.2.2) := ⟨H.hfa, pM, bM, hyM, hsM⟩
  -- the cup
  have eN := H.trCup hyN (by rw [hpN]; split <;> omega) (by rw [hpN]; split <;> omega)
  have eM := H.trCup hyM (by rw [hpM]; split <;> omega) (by rw [hpM]; split <;> omega)
  have hidx : (if pN < A + L then pN - A else L - 1 - (pN - A - L)) =
      (if pM < A + L then pM - A else L - 1 - (pM - A - L)) := by
    rw [hpN, hpM]; cases lo <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
  rw [hidx, ← eM] at eN
  have hl1 := H.linkA yN
  have hl2 := H.linkA yM
  rw [eN] at hl1
  have hNM : Record.WLinked Cat K r (.content fa yN) (.content fa yM) := by
    refine H.liftR H.hfa (Relation.EqvGen.trans _ _ _ hl1 (Relation.EqvGen.symm _ _ ?_))
    rw [← eN] at hl2 ⊢
    exact hl2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ J1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ J2))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ J3))
        (Relation.EqvGen.trans _ _ _ hNM (Relation.EqvGen.rel _ _ J4))))

/-- **A join of `r'` goes into a run of `r`.** -/
theorem joinFwd (a b : WPos) (hab : Record.WJoin Cat K r' a b) : Record.WLinked Cat K r a b := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hf, φ, hj⟩ := hab
      rw [H.len] at hf
      by_cases hfa : f = fa
      · subst hfa
        refine Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, H.oldJoin ?_⟩
        rw [← H.prog]; exact hj
      · refine Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, ?_⟩
        show RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0 x y φ
        rw [← H.tagO hfa, ← H.prog]; exact hj
    | side κ c k =>
      obtain ⟨hf, j, bb, hx, hs⟩ := hab
      rw [H.len] at hf
      by_cases hfa : f = fa
      · subst hfa
        rw [H.slotsA'] at hs
        have hx' : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r' f) 0)[j]? = some (x, bb) := by
          rw [← H.prog]; exact hx
        have hjl : j < (Record.itemSlots Cat r Pre).length + (Record.itemSlots Cat r Rest).length := by
          have := (List.getElem?_eq_some_iff.mp hs).1; simpa using this
        set j₀ := if j < (Record.itemSlots Cat r Pre).length then j else j + 2 * (Record.itemSlots Cat r Mv).length
          with hj₀
        obtain ⟨y, b, hy⟩ := H.tgtR_at (p := j₀) (by rw [hj₀]; split <;> omega)
        have hi : (j₀ < (Record.itemSlots Cat r Pre).length ∧ j = j₀) ∨
            ((Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length ≤ j₀ ∧
              j = j₀ - 2 * (Record.itemSlots Cat r Mv).length) := by
          rw [hj₀]
          by_cases h : j < (Record.itemSlots Cat r Pre).length
          · rw [if_pos h]; exact .inl ⟨h, rfl⟩
          · rw [if_neg h]; exact .inr ⟨by omega, by omega⟩
        have htr := H.trOld hy hi hx'
        have hl := H.linkA y
        rw [htr] at hl
        have hs₀ : (Record.readingSlots Cat r f)[j₀]? = some (κ, c, k) := by
          rw [H.slotsA, hj₀]
          by_cases h : j < (Record.itemSlots Cat r Pre).length
          · rw [if_pos h, List.append_assoc, List.getElem?_append_left h]
            rw [List.getElem?_append_left h] at hs; exact hs
          · rw [if_neg h]
            have e : (Record.itemSlots Cat r Pre ++ (if lo then Record.itemSlots Cat r Mv ++ uncupKn Cat r Ks else
                uncupKn Cat r Ks ++ Record.itemSlots Cat r Mv)).length =
                (Record.itemSlots Cat r Pre).length + 2 * (Record.itemSlots Cat r Mv).length := by
              have := H.hLK; cases lo <;> simp <;> omega
            rw [List.getElem?_append_right (by omega), e]
            rw [List.getElem?_append_right (by omega)] at hs
            rw [show j + 2 * (Record.itemSlots Cat r Mv).length - ((Record.itemSlots Cat r Pre).length +
              2 * (Record.itemSlots Cat r Mv).length) = j - (Record.itemSlots Cat r Pre).length by omega]
            exact hs
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (H.liftR hf hl))
          (Relation.EqvGen.rel _ _ ⟨hf, j₀, b, hy, hs₀⟩)
      · have hx' : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[j]? = some (x, bb) := by
          rw [← H.tgt_eq_O hfa]; exact hx
        by_cases hW : f = fW
        · subst hW
          rw [H.slotsW'] at hs
          by_cases h1 : j < (Record.itemSlots Cat r Pw).length
          · refine Relation.EqvGen.rel _ _ ⟨hf, j, bb, hx', ?_⟩
            rw [H.slotsW, List.append_assoc, List.getElem?_append_left h1]
            rw [List.append_assoc, List.getElem?_append_left h1] at hs; exact hs
          by_cases h2 : j < (Record.itemSlots Cat r Pw).length + (Record.itemSlots Cat r Mv).length
          · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)] at hs
            exact H.moved_link hx' (by omega) h2 hs
          · refine Relation.EqvGen.rel _ _ ⟨hf, j, bb, hx', ?_⟩
            rw [H.slotsW, List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_right (by rw [H.lenKf]; omega), H.lenKf]
            rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at hs
            exact hs
        · refine Relation.EqvGen.rel _ _ ⟨hf, j, bb, hx', ?_⟩
          rw [← H.slotsO hfa hW]; exact hs
  | side κ c k =>
    cases b with
    | content f y => exact hab.elim
    | side κ' c' k' =>
      obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := hab
      · refine Relation.EqvGen.rel _ _ ⟨rfl, .inl ⟨p, (H.cross κ p).mpr (.inl hp), rfl, rfl, ?_, ?_⟩⟩
        · rw [← itemLen_prog (Cat := Cat) H.prog]; exact hk
        · rw [← itemLen_prog (Cat := Cat) H.prog]
      · refine Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨p, d, (H.reads κ p d).mpr hp, rfl, rfl, ?_⟩⟩
        rw [← readoutPairs_congr Cat H.prog]; exact hpr

/-! ## Letters and ends -/

/-- **The letters of `r'` are letters of `r`.** -/
theorem letter (x : WPos) (hx : Record.WLetter Cat K r' x) : Record.WLetter Cat K r x := by
  cases x with
  | content f y =>
    obtain ⟨hf, hy⟩ := hx
    rw [H.len] at hf
    refine ⟨hf, ?_⟩
    show RunLetter (Cat.plusProgram r.program) (Record.tagF Cat K r f) y
    have hy' : RunLetter (Cat.plusProgram r.program) (Record.tagF Cat K r' f) y := by rw [← H.prog]; exact hy
    by_cases hfa : f = fa
    · subst hfa
      rw [H.tagA]
      obtain ⟨e, he, h1, h2⟩ := hy'
      obtain ⟨rest, hrest, -⟩ := PlusCatalogue.leavesFrom_chainE_prefix (Cat := Cat) (ws := r.program)
        (Record.tagF Cat K r' f) (Cat.cupDatas r.program s pn pn.length)
      exact ⟨e, by rw [hrest]; exact List.mem_append_left _ he, h1, h2⟩
    · rw [← H.tagO hfa]; exact hy'
  | side κ c k =>
    rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, rfl, hk⟩
    · exact .inl ⟨p, (H.cross κ p).mpr (.inl hp), hc, by rw [← itemLen_prog (Cat := Cat) H.prog]; exact hk⟩
    · exact .inr ⟨p, d, (H.reads κ p d).mpr hp, rfl, by rw [← itemLen_prog (Cat := Cat) H.prog]; exact hk⟩

theorem key_old {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems r' ∨ ∃ d, (κ, p, d) ∈ Record.readoutItems r') :
    κ ∉ Ks.map Prod.fst := by
  intro hκ
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hκ
  rcases h with h | ⟨d, h⟩
  · exact H.freshC k hk p h
  · exact H.freshR k hk p d h

/-- **The images fix the letters of `r'`.** -/
theorem back_letter {x : WPos} (hx : Record.WLetter Cat K r' x) :
    uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn x = x := by
  cases x with
  | content f y =>
    obtain ⟨-, hy⟩ := hx
    by_cases hfa : f = fa
    · subst hfa
      rw [H.back_fa]
      obtain ⟨e, he, h1, -⟩ := hy
      have hlt := leavesFrom_lt _ _ e he
      have : uncupTr Cat K r r' f s pn y = .inl y :=
        PlusCatalogue.traceR_old _ _ _ y (by rw [← h1]; simpa using hlt)
      rw [this]; rfl
    · exact H.back_other hfa y
  | side κ c k =>
    rcases hx with ⟨p, hp, -, -⟩ | ⟨p, d, hp, -, -⟩
    · exact H.back_old (H.key_old (.inl hp))
    · exact H.back_old (H.key_old (.inr ⟨d, hp⟩))

theorem markersEq {f : ℕ} (hf : f < r.faces.length) :
    markers (Record.tagF Cat K r f) = markers (Record.tagF Cat K r' f) := by
  by_cases hfa : f = fa
  · subst hfa; rw [H.tagA, PlusCatalogue.markers_chainE]
  · rw [H.tagO hfa]

/-- **The two records have the same ends.** -/
theorem wend_iff (a : WPos) : Record.WEnd Cat K r a ↔ Record.WEnd Cat K r' a := by
  cases a with
  | content f x =>
    show (f < r.faces.length ∧ ∃ e ∈ markers (Record.tagF Cat K r f), x = (e.1, 0)) ↔
      (f < r'.faces.length ∧ ∃ e ∈ markers (Record.tagF Cat K r' f), x = (e.1, 0))
    rw [H.len]
    constructor
    · rintro ⟨hf, h⟩; exact ⟨hf, by rw [← H.markersEq hf]; exact h⟩
    · rintro ⟨hf, h⟩; exact ⟨hf, by rw [H.markersEq hf]; exact h⟩
  | side κ c k =>
    show (∃ p d, (κ, p, d) ∈ Record.readoutItems r ∧ c = 2 ∧ k < Record.itemLen Cat r p ∧
        ∀ ij ∈ Record.readoutPairs Cat r p d 0, k ≠ ij.1 ∧ k ≠ ij.2) ↔
      (∃ p d, (κ, p, d) ∈ Record.readoutItems r' ∧ c = 2 ∧ k < Record.itemLen Cat r' p ∧
        ∀ ij ∈ Record.readoutPairs Cat r' p d 0, k ≠ ij.1 ∧ k ≠ ij.2)
    rw [itemLen_prog H.prog, readoutPairs_congr Cat H.prog]
    simp only [H.reads]

/-- **The images fix the ends.** -/
theorem back_end {a : WPos} (ha : Record.WEnd Cat K r' a) : uncupBack Cat K r r' fa fW lo Mv Pw Ks s pn a = a := by
  cases a with
  | content f x =>
    obtain ⟨-, e, he, rfl⟩ := ha
    by_cases hfa : f = fa
    · subst hfa
      rw [H.back_fa]
      have : uncupTr Cat K r r' f s pn (e.1, 0) = .inl (e.1, 0) :=
        PlusCatalogue.traceR_old _ _ _ _ (markers_lt he)
      rw [this]; rfl
    · exact H.back_other hfa _
  | side κ c k =>
    obtain ⟨p, d, hp, -, -, -⟩ := ha
    exact H.back_old (H.key_old (.inr ⟨d, hp⟩))

theorem markerAux_eq : Record.markerAux Cat K r' = Record.markerAux Cat K r := by
  funext e; unfold Record.markerAux Record.legAux Record.legLetter Record.legWords; rw [H.prog, H.exprs]

theorem runStarts_eq : Record.runStarts Cat K r' = Record.runStarts Cat K r := by
  funext i j o
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter Record.legWords
  rw [H.prog, H.exprs]

theorem sideAux_iff (κ k : ℕ) : Record.WSideAux Cat r κ k ↔ Record.WSideAux Cat r' κ k := by
  unfold Record.WSideAux
  rw [itemLen_prog H.prog, readoutPairs_congr Cat H.prog, H.prog]
  simp only [H.reads]

theorem sideStart_iff (κ k : ℕ) : Record.WSideStart Cat r κ k ↔ Record.WSideStart Cat r' κ k := by
  unfold Record.WSideStart
  rw [itemLen_prog H.prog, readoutPairs_congr Cat H.prog, H.prog]
  simp only [H.reads]

theorem aux_iff (a : WPos) : Record.AuxAt Cat K r a ↔ Record.AuxAt Cat K r' a := by
  unfold Record.AuxAt Record.WAuxEnd
  rw [H.markerAux_eq, H.len]
  constructor
  · rintro (⟨f, y, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact .inl ⟨f, y, rfl, hf, by rw [← H.markersEq hf]; exact h⟩
    · exact .inr ⟨κ, k, rfl, (H.sideAux_iff κ k).mp h⟩
  · rintro (⟨f, y, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact .inl ⟨f, y, rfl, hf, by rw [H.markersEq hf]; exact h⟩
    · exact .inr ⟨κ, k, rfl, (H.sideAux_iff κ k).mpr h⟩

theorem start_iff (a : WPos) : Record.StartAt Cat K r a ↔ Record.StartAt Cat K r' a := by
  unfold Record.StartAt Record.WStart
  rw [H.runStarts_eq, H.len]
  constructor
  · rintro (⟨f, y, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact .inl ⟨f, y, rfl, hf, by rw [← H.markersEq hf]; exact h⟩
    · exact .inr ⟨κ, k, rfl, (H.sideStart_iff κ k).mp h⟩
  · rintro (⟨f, y, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact .inl ⟨f, y, rfl, hf, by rw [H.markersEq hf]; exact h⟩
    · exact .inr ⟨κ, k, rfl, (H.sideStart_iff κ k).mpr h⟩

/-- **The codes of the markers of `r'` are distinct**, as those of `r`. -/
theorem codes (hr : PlusRunInvW Cat K r) : ∀ f f' e e',
    e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
    f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro f f' e e' he he' hf hf' hc
  rw [H.len] at hf hf'
  have he₀ : e ∈ markers (Record.tagF Cat K r f) := by rw [H.markersEq hf]; exact he
  have he₀' : e' ∈ markers (Record.tagF Cat K r f') := by rw [H.markersEq hf']; exact he'
  exact hr.codes f f' e e' he₀ he₀' hf hf' hc

end Record.UncupHyps

end SymPlGH.Paper.Section14Record
