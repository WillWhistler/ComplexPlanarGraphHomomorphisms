module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters

/-!
# Letters read off by keys from a block over several components

See Lemma 17.27. The
letters of a plain role do not depend on the tags: at a label they act on the coordinates of every tag at once. The
block read is then the union of the blocks of the tags, whose nonzero entries need not agree off the carrier. They
agree in a weaker way: every letter but the carrier is a function, its output key determined by its input key
(`hfun`), and the input keys of a coordinate are determined by its input key at the carrier, among the strand lists
admitted by the readers (`hin`) and among the nonzero entries (`hinB`). With these, the block is the value of its
letters read off by keys at admitted coordinates (`block_eq_posVal_union`), and a nonzero value at admitted strand
lists comes from a nonzero entry (`exists_of_posVal_ne_union`).

When the blocks of the neutral algebra have size more than one, the input key at the carrier does not determine the
other input keys. The weaker condition is that the nonzero entries are keyed at the carrier on the admitted strand lists
(`KeyedOn`): there every choice of positions of nonzero entries at the letters is the positions of one nonzero entry,
and nonzero entries with one carrier position have values transferred along the other positions. The conditions above
imply it (`keyedOn_of_union`), and it gives the same two conclusions (`exists_of_posVal_ne_keyedOn`,
`block_eq_posVal_keyedOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators

section Union

variable {S O I : Type} {n m : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)
variable {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n} {c : Fin m} {B : O → I → ℂ} {sO : O → S}
  {sI : I → S}

/-- **A nonzero value of letters read off a block over several components comes from a nonzero entry** (Lemma 17.19):
when the condition and the positions determine the strand lists (`hdet`), the nonzero entries satisfy the condition
(`hpat`), every letter but the carrier reads its output key off its input key on the nonzero entries (`hfun`), and at
admitted strand lists the input key at the carrier determines the input keys of a nonzero entry (`hin`), admitted
strand lists with a nonzero value are those of a nonzero entry. -/
theorem exists_of_posVal_ne_union {adm : S → S → Prop}
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i))
    (hfun : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → ∀ j, j ≠ c →
      (pos j (sO o) (sI i)).2 = (pos j (sO o') (sI i')).2 → (pos j (sO o) (sI i)).1 = (pos j (sO o') (sI i')).1)
    (hin : ∀ ys xs o i, adm ys xs → B o i ≠ 0 → (pos c ys xs).2 = (pos c (sO o) (sI i)).2 → ∀ j, j ≠ c →
      (pos j ys xs).2 = (pos j (sO o) (sI i)).2)
    {ys xs : S} (hadm : adm ys xs) (h : posVal cond pos (keyLetters κ pos c B sO sI) ys xs ≠ 0) :
    ∃ o i, B o i ≠ 0 ∧ sO o = ys ∧ sI i = xs := by
  obtain ⟨hc, hj⟩ := posVal_ne_zero_iff.1 h
  have hcar := hj c
  rw [keyLetters, ite_eq_left rfl] at hcar
  obtain ⟨o, i, hne, h1, h2⟩ := keyMat_ne_zero κ hcar
  have hall : ∀ j, pos j (sO o) (sI i) = pos j ys xs := by
    intro j
    by_cases hjc : j = c
    · subst hjc
      exact Prod.ext h1 h2
    · have hs := hj j
      rw [keyLetters, ite_eq_right hjc] at hs
      obtain ⟨o', i', hne', h1', h2'⟩ := suppMat_ne_zero hs
      have hx : (pos j ys xs).2 = (pos j (sO o) (sI i)).2 := hin ys xs o i hadm hne h2.symm j hjc
      have hy := hfun o' i' o i hne' hne j hjc (h2'.trans hx)
      exact Prod.ext (hy.symm.trans h1') hx.symm
  obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o i hne) hc hall
  exact ⟨o, i, hne, hy, hx⟩

/-- **A block over several components is the value of its letters read off by keys** (Lemma 17.27): under the
hypotheses of `exists_of_posVal_ne_union`, when the input key at the carrier determines the input keys among the
nonzero entries (`hinB`), at an admitted pair of coordinates in sets `PO`, `PI` which contain those of the nonzero
entries (`hfitB`) and on which the strand lists determine the coordinates (`hinjO`, `hinjI`), when every entry is the
image of a field element. -/
theorem block_eq_posVal_union {adm : S → S → Prop}
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i))
    (hfun : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → ∀ j, j ≠ c →
      (pos j (sO o) (sI i)).2 = (pos j (sO o') (sI i')).2 → (pos j (sO o) (sI i)).1 = (pos j (sO o') (sI i')).1)
    (hin : ∀ ys xs o i, adm ys xs → B o i ≠ 0 → (pos c ys xs).2 = (pos c (sO o) (sI i)).2 → ∀ j, j ≠ c →
      (pos j ys xs).2 = (pos j (sO o) (sI i)).2)
    (hinB : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → (pos c (sO o) (sI i)).2 = (pos c (sO o') (sI i')).2 → ∀ j,
      j ≠ c → (pos j (sO o) (sI i)).2 = (pos j (sO o') (sI i')).2)
    {PO : O → Prop} {PI : I → Prop} (hinjO : ∀ o o', PO o → PO o' → sO o = sO o' → o = o')
    (hinjI : ∀ i i', PI i → PI i' → sI i = sI i' → i = i') (hfitB : ∀ o i, B o i ≠ 0 → PO o ∧ PI i)
    (hincl : ∀ o i, ∃ c', κ c' = B o i) (o : O) (i : I) (ho : PO o) (hi : PI i) (hadm : adm (sO o) (sI i)) :
    B o i = κ (posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i)) := by
  have hcst : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → pos c (sO o) (sI i) = pos c (sO o') (sI i') →
      ∀ j, pos j (sO o) (sI i) = pos j (sO o') (sI i') := by
    intro o i o' i' h h' hcar j
    by_cases hjc : j = c
    · subst hjc
      exact hcar
    · have hx := hinB o i o' i' h h' (congrArg Prod.snd hcar) j hjc
      exact Prod.ext (hfun o i o' i' h h' j hjc hx) hx
  have huniq : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → sO o = sO o' → sI i = sI i' → o = o' ∧ i = i' :=
    fun o i o' i' h h' hy hx => ⟨hinjO o o' (hfitB o i h).1 (hfitB o' i' h').1 hy,
      hinjI i i' (hfitB o i h).2 (hfitB o' i' h').2 hx⟩
  by_cases hne : B o i = 0
  · rw [hne]
    by_contra h
    have h' : posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i) ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨o', i', hne', hy, hx⟩ := exists_of_posVal_ne_union κ hdet hpat hfun hin hadm h'
    have e1 := hinjO o' o (hfitB o' i' hne').1 ho hy
    have e2 := hinjI i' i (hfitB o' i' hne').2 hi hx
    rw [e1, e2] at hne'
    exact hne' hne
  · have hval : posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i) = preK κ (B o i) := by
      classical
      unfold posVal
      rw [ite_eq_left (hpat o i hne), Finset.prod_eq_single c]
      · rw [keyLetters, ite_eq_left rfl]
        refine keyMat_apply_of_ne κ hne fun o' i' hne' h1 h2 => ?_
        obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o' i' hne') (hpat o i hne)
          (hcst o' i' o i hne' hne (Prod.ext h1 h2))
        obtain ⟨rfl, rfl⟩ := huniq o' i' o i hne' hne hy hx
        rfl
      · intro j _ hjc
        rw [keyLetters, ite_eq_right hjc]
        exact suppMat_apply_of_ne hne
      · intro h
        exact absurd (Finset.mem_univ c) h
    rw [hval, κ_preK κ (hincl o i)]

end Union

/-! ## Blocks keyed on admitted strand lists -/

section KeyedAdm

variable {S O I : Type} {n m : ℕ}

/-- **The nonzero entries of a block keyed at the letters `key` on the strand lists admitted by `adm`** (Lemma 17.27):
at admitted strand lists every choice of positions of nonzero entries at the letters is the positions of one nonzero
entry (`supp`), and of two nonzero entries with the same positions at the keys, a nonzero entry with the positions of
the second has the value of the first (`keep`). -/
structure KeyedOn (key : Fin m → Prop) (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S)
    (sI : I → S) (adm : S → S → Prop) : Prop where
  supp : ∀ ys xs, adm ys xs → (∀ j, ∃ o i, B o i ≠ 0 ∧ pos j (sO o) (sI i) = pos j ys xs) →
    ∃ o i, B o i ≠ 0 ∧ ∀ j, pos j (sO o) (sI i) = pos j ys xs
  keep : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → (∀ j, key j → pos j (sO o) (sI i) = pos j (sO o') (sI i')) →
    ∃ o'' i'', B o'' i'' = B o i ∧ ∀ j, pos j (sO o'') (sI i'') = pos j (sO o') (sI i')

variable {K : Type} [Field K] (κ : K →+* ℂ)
variable {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n} {c : Fin m} {B : O → I → ℂ} {sO : O → S}
  {sI : I → S} {adm : S → S → Prop}

/-- **Letters off the carrier reading their output keys off their input keys, with the input key at the carrier
determining the other input keys, are keyed on the admitted strand lists.** -/
theorem keyedOn_of_union
    (hfun : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → ∀ j, j ≠ c →
      (pos j (sO o) (sI i)).2 = (pos j (sO o') (sI i')).2 → (pos j (sO o) (sI i)).1 = (pos j (sO o') (sI i')).1)
    (hin : ∀ ys xs o i, adm ys xs → B o i ≠ 0 → (pos c ys xs).2 = (pos c (sO o) (sI i)).2 → ∀ j, j ≠ c →
      (pos j ys xs).2 = (pos j (sO o) (sI i)).2)
    (hinB : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → (pos c (sO o) (sI i)).2 = (pos c (sO o') (sI i')).2 → ∀ j,
      j ≠ c → (pos j (sO o) (sI i)).2 = (pos j (sO o') (sI i')).2) :
    KeyedOn (· = c) pos B sO sI adm where
  supp ys xs hadm h := by
    obtain ⟨o, i, hne, hc⟩ := h c
    refine ⟨o, i, hne, fun j => ?_⟩
    by_cases hjc : j = c
    · rw [hjc]
      exact hc
    · obtain ⟨o', i', hne', hj⟩ := h j
      have hx : (pos j ys xs).2 = (pos j (sO o) (sI i)).2 :=
        hin ys xs o i hadm hne (congrArg Prod.snd hc).symm j hjc
      have hy := hfun o' i' o i hne' hne j hjc ((congrArg Prod.snd hj).trans hx)
      exact Prod.ext (hy.symm.trans (congrArg Prod.fst hj)) hx.symm
  keep o i o' i' h h' hk := ⟨o, i, rfl, fun j => by
    by_cases hjc : j = c
    · rw [hjc]
      exact hk c rfl
    · have hx := hinB o i o' i' h h' (congrArg Prod.snd (hk c rfl)) j hjc
      exact Prod.ext (hfun o i o' i' h h' j hjc hx) hx⟩

/-- **A nonzero value of letters read off a block keyed on the admitted strand lists comes from a nonzero entry**
(Lemma 17.19): when the condition and the positions determine the strand lists (`hdet`) and the nonzero entries satisfy
the condition (`hpat`), admitted strand lists with a nonzero value are those of a nonzero entry. -/
theorem exists_of_posVal_ne_keyedOn
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedOn (· = c) pos B sO sI adm) {ys xs : S}
    (hadm : adm ys xs) (h : posVal cond pos (keyLetters κ pos c B sO sI) ys xs ≠ 0) :
    ∃ o i, B o i ≠ 0 ∧ sO o = ys ∧ sI i = xs := by
  obtain ⟨hc, hj⟩ := posVal_ne_zero_iff.1 h
  obtain ⟨o, i, hne, hall⟩ := hkey.supp ys xs hadm fun j => by
    have hj' := hj j
    by_cases hjc : j = c
    · subst hjc
      rw [keyLetters, ite_eq_left rfl] at hj'
      obtain ⟨o, i, hne, h1, h2⟩ := keyMat_ne_zero κ hj'
      exact ⟨o, i, hne, Prod.ext h1 h2⟩
    · rw [keyLetters, ite_eq_right hjc] at hj'
      obtain ⟨o, i, hne, h1, h2⟩ := suppMat_ne_zero hj'
      exact ⟨o, i, hne, Prod.ext h1 h2⟩
  obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o i hne) hc hall
  exact ⟨o, i, hne, hy, hx⟩

/-- **A block keyed on the admitted strand lists is the value of its letters read off by keys** (Lemma 17.27): under
the hypotheses of `exists_of_posVal_ne_keyedOn`, at an admitted pair of coordinates in sets `PO`, `PI` which contain
those of the nonzero entries (`hfitB`) and on which the strand lists determine the coordinates (`hinjO`, `hinjI`), when
every entry is the image of a field element. -/
theorem block_eq_posVal_keyedOn
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedOn (· = c) pos B sO sI adm)
    {PO : O → Prop} {PI : I → Prop} (hinjO : ∀ o o', PO o → PO o' → sO o = sO o' → o = o')
    (hinjI : ∀ i i', PI i → PI i' → sI i = sI i' → i = i') (hfitB : ∀ o i, B o i ≠ 0 → PO o ∧ PI i)
    (hincl : ∀ o i, ∃ c', κ c' = B o i) (o : O) (i : I) (ho : PO o) (hi : PI i) (hadm : adm (sO o) (sI i)) :
    B o i = κ (posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i)) := by
  have huniq : ∀ o' i', B o' i' ≠ 0 → sO o' = sO o → sI i' = sI i → o' = o ∧ i' = i :=
    fun o' i' h hy hx => ⟨hinjO o' o (hfitB o' i' h).1 ho hy, hinjI i' i (hfitB o' i' h).2 hi hx⟩
  by_cases hne : B o i = 0
  · rw [hne]
    by_contra h
    have h' : posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i) ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨o', i', hne', hy, hx⟩ := exists_of_posVal_ne_keyedOn κ hdet hpat hkey hadm h'
    obtain ⟨rfl, rfl⟩ := huniq o' i' hne' hy hx
    exact hne' hne
  · have hval : posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i) = preK κ (B o i) := by
      classical
      unfold posVal
      rw [ite_eq_left (hpat o i hne), Finset.prod_eq_single c]
      · rw [keyLetters, ite_eq_left rfl]
        refine keyMat_apply_of_ne κ hne fun o' i' hne' h1 h2 => ?_
        obtain ⟨o'', i'', hB, hall⟩ := hkey.keep o' i' o i hne' hne fun j hj => by
          obtain rfl : j = c := hj
          exact Prod.ext h1 h2
        have hne'' : B o'' i'' ≠ 0 := fun h0 => hne' (hB.symm.trans h0)
        obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o'' i'' hne'') (hpat o i hne) hall
        obtain ⟨rfl, rfl⟩ := huniq o'' i'' hne'' hy hx
        exact hB.symm
      · intro j _ hjc
        rw [keyLetters, ite_eq_right hjc]
        exact suppMat_apply_of_ne hne
      · intro h
        exact absurd (Finset.mem_univ c) h
    rw [hval, κ_preK κ (hincl o i)]

end KeyedAdm

end SymPlGH.Evaluation.Ordinary.TypedRecord
