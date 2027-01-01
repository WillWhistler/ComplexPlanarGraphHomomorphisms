module

public import SymPlGH.Geometry.ContourCorrectness

/-!
# A spanning forest by a greedy label scan

See Section 17.

Every dart carries a label, initially the least dart of its vertex. The scan visits the darts
in order; when a dart and its mate carry different labels, their edge becomes a tree edge and
the label class of the mate is renamed to the label of the dart (`forestStep`). Throughout
(`ForestInv`): the tree flags are closed under the pairing, two darts carry the same label
exactly when they are connected in the map cut along the off-tree edges, and
`V = T/2 + (number of labels)`. At the end every dart has the label of its mate, so the cut map
has the components of the map; this gives the two forest clauses (`forest_connects`,
`forest_acyclic`).
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation Equiv
open SymPlGH.Algorithm.Pfaffian

variable (M : MapCode)

/-- One step of the scan at dart `d`. -/
def forestStep (s : (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ)) (d : Fin M.dartCount) :
    (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ) :=
  if s.2 d = s.2 (M.pairing d) then s
  else (fun x => s.1 x || decide (x = d) || decide (x = M.pairing d),
    fun x => if s.2 x = s.2 (M.pairing d) then s.2 d else s.2 x)

/-- The initial state: no tree darts, each dart labelled by the least dart of its vertex. -/
def forestInit : (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ) :=
  (fun _ => false, fun x => (permutationOrbitId M.rotation x).val)

/-- The scan over all darts. -/
def forestScan : (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ) :=
  (List.finRange M.dartCount).foldl (forestStep M) (forestInit M)

/-- Connectedness in the map cut along the off-tree edges. -/
def CutConn (tree : Fin M.dartCount → Bool) (x y : Fin M.dartCount) : Prop :=
  Relation.EqvGen (treeMap M tree).ComponentStep x y

/-- The invariant of the scan. -/
structure ForestInv (s : (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ)) : Prop where
  closed : ∀ a, s.1 (M.pairing a) = s.1 a
  labels : ∀ x y, s.2 x = s.2 y ↔ CutConn M s.1 x y
  count : M.vertexCount = treeDartCount M s.1 / 2 + (Finset.univ.image s.2).card

variable {M}

variable (hM : M.WellFormed)

/-- The orbit minimum is the least dart of its cycle. -/
theorem isOrbitMin_iff_eq_orbitId (σ : Perm (Fin M.dartCount)) (d : Fin M.dartCount) :
    isOrbitMin (σ : Fin M.dartCount → Fin M.dartCount) d = true ↔ permutationOrbitId σ d = d := by
  rw [Permutation.isOrbitMin_iff_sameCycle_min σ σ (fun _ => rfl) d]
  constructor
  · intro h
    exact le_antisymm (permutationOrbitId_le σ d) (h _ (permutationOrbitId_sameCycle σ d))
  · intro h t ht
    rw [← h]
    exact permutationOrbitId_le_of_sameCycle σ d t ht

include hM in
/-- Connectedness in the uncut-free map (no tree darts) is the vertex relation. -/
theorem cutConn_false_iff (x y : Fin M.dartCount) :
    CutConn M (fun _ => false) x y ↔ (M.rotationPermutation hM).SameCycle x y := by
  constructor
  · intro h
    induction h with
    | rel a b hstep =>
      rcases hstep with h | h
      · exact ⟨1, by rw [zpow_one]; exact h⟩
      · have : a = b := by simpa [treeMap] using h
        subst this; exact Perm.SameCycle.refl _ _
    | refl a => exact Perm.SameCycle.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hw := (treeMap M fun _ => false).rotation_iterate_reflTransGen x k
    have : ((treeMap M fun _ => false).rotation^[k]) x = y := by
      rw [← hk]
      exact (Permutation.iterate_agree (M.rotationPermutation hM) (treeMap M fun _ => false).rotation
        (fun _ => rfl) k x).symm
    rw [this] at hw
    exact Relation.reflTransGen_le_eqvGen _ _ _ hw

include hM in
/-- **The initial state satisfies the invariant.** -/
theorem forestInv_init : ForestInv M (forestInit M) := by
  have hrot : (M.rotationPermutation hM : Fin M.dartCount → Fin M.dartCount) = M.rotation := rfl
  refine ⟨fun _ => rfl, fun x y => ?_, ?_⟩
  · simp only [forestInit]
    rw [cutConn_false_iff hM, ← permutationOrbitId_eq_iff_sameCycle, hrot, Fin.val_inj]
  · have hT : treeDartCount M (forestInit M).1 = 0 := by simp [treeDartCount, forestInit]
    rw [hT, Nat.zero_div, zero_add, vertexCount, countOrbits]
    simp only [forestInit]
    have himg : Finset.univ.image (fun x => (permutationOrbitId M.rotation x).val) =
        (Finset.univ.image (permutationOrbitId M.rotation)).image Fin.val := by
      rw [Finset.image_image]; rfl
    rw [himg, Finset.card_image_of_injective _ Fin.val_injective]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← hrot, isOrbitMin_iff_eq_orbitId]
    constructor
    · intro h; exact ⟨v, h⟩
    · rintro ⟨x, rfl⟩; exact permutationOrbitId_idempotent _ x

/-- Cutting along fewer tree edges connects less. -/
theorem cutConn_mono {t t' : Fin M.dartCount → Bool} (h : ∀ x, t x = true → t' x = true)
    {x y : Fin M.dartCount} (hc : CutConn M t x y) : CutConn M t' x y := by
  induction hc with
  | rel a b hstep =>
    rcases hstep with h1 | h1
    · exact Relation.EqvGen.rel _ _ (Or.inl h1)
    · simp only [treeMap] at h1
      by_cases ha : t a = true
      · simp only [ha, ↓reduceIte] at h1
        exact Relation.EqvGen.rel _ _ (Or.inr (by simp [treeMap, h a ha, h1]))
      · simp only [ha, ↓reduceIte, Bool.false_eq_true] at h1
        subst h1; exact Relation.EqvGen.refl _
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

include hM in
/-- **One step keeps the invariant**, joins the labels of the dart and its mate, and keeps
equal labels equal. -/
theorem forestInv_step {st : (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ)}
    (hs : ForestInv M st) (d : Fin M.dartCount) :
    ForestInv M (forestStep M st d) ∧
      (forestStep M st d).2 d = (forestStep M st d).2 (M.pairing d) ∧
      ∀ a b, st.2 a = st.2 b → (forestStep M st d).2 a = (forestStep M st d).2 b := by
  by_cases heq : st.2 d = st.2 (M.pairing d)
  · simp only [forestStep, heq, ↓reduceIte]
    exact ⟨hs, trivial, fun _ _ h => h⟩
  obtain ⟨t, lab⟩ := st
  simp only at heq hs
  have hinv := hM.2.1
  set t' : Fin M.dartCount → Bool := fun x => t x || decide (x = d) || decide (x = (M.pairing d))
  set lab' : Fin M.dartCount → ℕ := fun x => if lab x = lab (M.pairing d) then lab d else lab x
  have hstep : forestStep M (t, lab) d = (t', lab') := by
    simp only [forestStep, heq, ↓reduceIte]
    rfl
  rw [hstep]
  have hdpd : d ≠ (M.pairing d) := (hM.2.2 d).symm
  -- the new edge was not a tree edge
  have htd : t d = false := by
    by_contra h
    apply heq
    refine (hs.labels d (M.pairing d)).2 (Relation.EqvGen.rel _ _ (Or.inr ?_))
    simp [treeMap, h]
  have htpd : t (M.pairing d) = false := by
    have := hs.closed d; simp only at this; rw [this]; exact htd
  have hlab'_of : ∀ a b, lab a = lab b → lab' a = lab' b := fun a b h => by simp [lab', h]
  have hlab'd : lab' d = lab d := by simp [lab']
  have hlab'pd : lab' (M.pairing d) = lab d := by simp [lab']
  -- connectedness grows
  have hmono : ∀ x y, CutConn M t x y → CutConn M t' x y := fun x y =>
    cutConn_mono (fun x hx => by simp [t', hx])
  have hnew : CutConn M t' d (M.pairing d) :=
    Relation.EqvGen.rel _ _ (Or.inr (by simp [treeMap, t']))
  refine ⟨⟨fun a => ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩,
    by show lab' d = lab' (M.pairing d); rw [hlab'd, hlab'pd], hlab'_of⟩
  · -- closed
    have hca : t (M.pairing a) = t a := hs.closed a
    simp only [t', hca]
    have e1 : (M.pairing a = d) ↔ (a = (M.pairing d)) := ⟨fun e => by rw [← e, hinv], fun e => by
      rw [e, hinv]⟩
    have e2 : (M.pairing a = (M.pairing d)) ↔ (a = d) := ⟨fun e => hinv.injective e, fun e => by rw [e]⟩
    simp only [e1, e2]
    cases t a <;> cases decide (a = d) <;> cases decide (a = (M.pairing d)) <;> simp
  · -- equal labels are connected
    by_cases hx : lab x = lab (M.pairing d) <;> by_cases hy : lab y = lab (M.pairing d)
    · exact hmono _ _ ((hs.labels x y).1 (hx.trans hy.symm))
    · have hy' : lab y = lab d := by
        have := h; simp only [lab', hx, hy, ↓reduceIte] at this; exact this.symm
      have h1 := hmono _ _ ((hs.labels x (M.pairing d)).1 hx)
      have h2 := hmono _ _ ((hs.labels y d).1 hy')
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ hnew) (Relation.EqvGen.symm _ _ h2))
    · have hx' : lab x = lab d := by
        have := h; simp only [lab', hx, hy, ↓reduceIte] at this; exact this
      have h1 := hmono _ _ ((hs.labels x d).1 hx')
      have h2 := hmono _ _ ((hs.labels y (M.pairing d)).1 hy)
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hnew
        (Relation.EqvGen.symm _ _ h2))
    · have : lab x = lab y := by
        have := h; simp only [lab', hx, hy, ↓reduceIte] at this; exact this
      exact hmono _ _ ((hs.labels x y).1 this)
  · -- connected darts have equal labels
    show lab' x = lab' y
    induction h with
    | rel a b hab =>
      rcases hab with hr | hp
      · exact hlab'_of _ _ ((hs.labels a b).2 (Relation.EqvGen.rel _ _ (Or.inl hr)))
      · simp only [treeMap, t'] at hp
        by_cases ha : t a = true
        · simp only [ha, Bool.true_or, ↓reduceIte] at hp
          exact hlab'_of _ _ ((hs.labels a b).2 (Relation.EqvGen.rel _ _ (Or.inr (by
            simp [treeMap, ha, hp]))))
        · by_cases had : a = d
          · have hb : b = M.pairing a := by rw [← hp]; simp [had]
            rw [hb, had, hlab'd, hlab'pd]
          · by_cases hapd : a = (M.pairing d)
            · have hb : b = d := by rw [← hp]; simp [hapd, hinv d]
              rw [hb, hapd, hlab'd, hlab'pd]
            · simp only [ha, had, hapd, decide_false, Bool.or_false, Bool.false_eq_true,
                ↓reduceIte] at hp
              rw [hp]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · -- the count
    have hK : (Finset.univ.image lab').card + 1 = (Finset.univ.image lab).card := by
      have himg : Finset.univ.image lab' = (Finset.univ.image lab).erase (lab (M.pairing d)) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨x, rfl⟩
          by_cases hx : lab x = lab (M.pairing d)
          · simp only [lab', hx, ↓reduceIte]; exact ⟨heq, d, rfl⟩
          · simp only [lab', hx, ↓reduceIte]; exact ⟨hx, x, rfl⟩
        · rintro ⟨hv, x, rfl⟩
          exact ⟨x, by simp [lab', hv]⟩
      rw [himg, Finset.card_erase_add_one]
      exact Finset.mem_image.2 ⟨(M.pairing d), Finset.mem_univ _, rfl⟩
    have hT : treeDartCount M t' = treeDartCount M t + 2 := by
      have hset : (Finset.univ.filter fun x => t' x = true) =
          insert d (insert (M.pairing d) (Finset.univ.filter fun x => t x = true)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, t',
          Bool.or_eq_true, decide_eq_true_eq]
        tauto
      simp only [treeDartCount]
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
      · simp [htpd]
      · simp [hdpd, htd]
    have hc := hs.count
    simp only at hc ⊢
    rw [hT]
    omega

include hM in
/-- Folding the forest step over a list preserves the forest invariant, and every dart already done
    or in the list ends with the same label as its paired dart. -/
theorem forestFold_spec : ∀ (l done : List (Fin M.dartCount))
    (st : (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ)), ForestInv M st →
    (∀ d ∈ done, st.2 d = st.2 (M.pairing d)) →
    ForestInv M (l.foldl (forestStep M) st) ∧
      ∀ d ∈ done ++ l, (l.foldl (forestStep M) st).2 d = (l.foldl (forestStep M) st).2 (M.pairing d)
  | [], done, st, hs, hd => by simpa using ⟨hs, hd⟩
  | d :: l, done, st, hs, hd => by
    obtain ⟨hs', hdd, hkeep⟩ := forestInv_step hM hs d
    have := forestFold_spec l (done ++ [d]) _ hs' (by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hkeep _ _ (hd e he)
      · simp only [List.mem_singleton] at he; subst he; exact hdd)
    simpa using this

include hM in
/-- **The scan ends with every dart labelled like its mate.** -/
theorem forestScan_spec : ForestInv M (forestScan M) ∧
    ∀ d, (forestScan M).2 d = (forestScan M).2 (M.pairing d) := by
  have := forestFold_spec hM (List.finRange M.dartCount) [] (forestInit M) (forestInv_init hM)
    (by simp)
  exact ⟨this.1, fun d => this.2 d (by simp)⟩

include hM in
/-- After the scan the cut map is connected exactly like the map. -/
theorem cutConn_forestScan_iff (x y : Fin M.dartCount) :
    CutConn M (forestScan M).1 x y ↔ Relation.EqvGen M.ComponentStep x y := by
  obtain ⟨hs, hpair⟩ := forestScan_spec hM
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with h1 | h1
      · exact Relation.EqvGen.rel _ _ (Or.inl h1)
      · simp only [treeMap] at h1
        by_cases ha : (forestScan M).1 a = true
        · simp only [ha, ↓reduceIte] at h1
          exact Relation.EqvGen.rel _ _ (Or.inr h1)
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h1
          subst h1; exact Relation.EqvGen.refl _
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with h1 | h1
      · exact Relation.EqvGen.rel _ _ (Or.inl h1)
      · rw [← h1]; exact (hs.labels a (M.pairing a)).1 (hpair a)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

include hM in
/-- The pairing of the tree map is an involution. -/
theorem treeMap_pairing_involutive {t : Fin M.dartCount → Bool} (ht : ∀ a, t (M.pairing a) = t a) :
    Function.Involutive (treeMap M t).pairing := fun d => by
  have := congrArg (fun g : Perm (Fin M.dartCount) => g d) (flagPairing_mul_self M hM t ht true)
  exact this

include hM in
/-- **The scanned tree flags connect every component.** -/
theorem forest_connects :
    (treeMap M (forestScan M).1).componentCount = M.componentCount := by
  obtain ⟨hs, -⟩ := forestScan_spec hM
  rw [componentCount_eq_natCard' (treeMap M (forestScan M).1) hM.1 (treeMap_pairing_involutive hM hs.closed),
    componentCount_eq_natCard' M hM.1 hM.2.1]
  exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => cutConn_forestScan_iff hM x y)

include hM in
/-- **The scanned tree flags form a forest.** -/
theorem forest_acyclic :
    M.vertexCount = treeDartCount M (forestScan M).1 / 2 + M.componentCount := by
  obtain ⟨hs, -⟩ := forestScan_spec hM
  rw [hs.count, ← forest_connects hM,
    componentCount_eq_natCard' (treeMap M (forestScan M).1) hM.1 (treeMap_pairing_involutive hM hs.closed)]
  congr 1
  let lab := (forestScan M).2
  let F : (treeMap M (forestScan M).1).ComponentQuotient → (Finset.univ.image lab) :=
    Quotient.lift (fun x => ⟨lab x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      (fun x y h => Subtype.ext ((hs.labels x y).2 h))
  have hF : Function.Bijective F := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      apply Quotient.sound
      exact (hs.labels _ _).1 (congrArg Subtype.val hpq)
    · rintro ⟨v, hv⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The flag list of the scan. -/
def forestFlags (M : MapCode) : List Bool := List.ofFn (forestScan M).1

/-- The flags of the forest are the scanned flags. -/
theorem flagOf_forestFlags : flagOf M (forestFlags M) = (forestScan M).1 := by
  funext d
  simp [flagOf, forestFlags]

include hM in
/-- **The contour code of the scanned spanning forest is correct** on every well-formed planar
map. -/
theorem contourCorrect_forest (plane : M.IsPlanar) :
    ContourCorrect M (contourCodeFrom (forestFlags M)
      (numericSuccessorTable (contourStep M (forestScan M).1))
      (numericSuccessorTable M.pairing)) := by
  obtain ⟨hs, -⟩ := forestScan_spec hM
  have h := contourCorrect_of_forest (flags := forestFlags M) hM plane (by simp [forestFlags])
    (by rw [flagOf_forestFlags]; exact hs.closed)
    (by rw [flagOf_forestFlags]; exact forest_connects hM)
    (by rw [flagOf_forestFlags]; exact forest_acyclic hM)
  rw [flagOf_forestFlags] at h
  exact h

end SymPlGH.Geometry
