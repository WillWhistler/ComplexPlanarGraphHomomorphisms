module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupStep
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-!
# The runs of an expression composed with identities (Lemma 14.39(d), a subdivision)

An expression `E` composed with an expression `Q` whose source reads the same letters as its target, with no joins of
its own (the identities on a list of ports): every letter of `Q` lies on the run of the letter of the target of `E` at
its place. The map `regroupTr` takes the letters of `.comp E Q` back to those of `E`: a letter of `E` to itself, a
letter of `Q` to the letter of the target of `E` at its place. It takes letters to letters (`regroup_letter`), joins of
`.comp E Q` to joins of `E` or to one letter (`regroup_joins`), every letter to a letter on its run (`regroup_link`),
and the target of `.comp E Q` to that of `E` (`regroup_tgt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-! ## Ranges of the letters and the joins -/

theorem lettersAt_fst_rg {o m : ℕ} {b : Bool} {p : (ℕ × ℕ) × Bool} (h : p ∈ lettersAt o m b) : p.1.1 = o := by
  simp only [lettersAt, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, rfl⟩ := h
  rfl

theorem runTgt_range_rg : ∀ (c : CExpr S) (o : ℕ) (p : (ℕ × ℕ) × Bool), p ∈ runTgt W c o →
    o ≤ p.1.1 ∧ p.1.1 < o + leafCount c
  | .comp f g, o, p, h => by
      have := runTgt_range_rg g _ p h
      simp only [leafCount]; omega
  | .tensor f g, o, p, h => by
      simp only [runTgt, List.mem_append] at h
      rcases h with h | h
      · have := runTgt_range_rg f o p h
        simp only [leafCount]; omega
      · have := runTgt_range_rg g _ p h
        simp only [leafCount]; omega
  | .occ _, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .read _, o, p, h => by
      simp only [runTgt, List.mem_singleton] at h; subst h; simp [leafCount]
  | .select _, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .table _ _ _, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .identity _, o, p, h => by
      simp only [runTgt] at h
      rw [lettersAt_fst_rg h]; simp [leafCount]
  | .cup _, o, p, h => by
      simp only [runTgt, List.mem_append, List.mem_reverse] at h
      rcases h with h | h <;> (rw [lettersAt_fst_rg h]; simp [leafCount])
  | .cap _, o, p, h => by simp [runTgt] at h

theorem runSrc_range_rg : ∀ (c : CExpr S) (o : ℕ) (p : (ℕ × ℕ) × Bool), p ∈ runSrc W c o →
    o ≤ p.1.1 ∧ p.1.1 < o + leafCount c
  | .comp f _, o, p, h => by
      have := runSrc_range_rg f o p h
      simp only [leafCount]; omega
  | .tensor f g, o, p, h => by
      simp only [runSrc, List.mem_append] at h
      rcases h with h | h
      · have := runSrc_range_rg f o p h
        simp only [leafCount]; omega
      · have := runSrc_range_rg g _ p h
        simp only [leafCount]; omega
  | .occ _, o, p, h => by simp only [runSrc] at h; rw [lettersAt_fst_rg h]; simp [leafCount]
  | .read _, o, p, h => by simp only [runSrc] at h; rw [lettersAt_fst_rg h]; simp [leafCount]
  | .select _, o, p, h => by simp only [runSrc] at h; rw [lettersAt_fst_rg h]; simp [leafCount]
  | .table _ _ _, o, p, h => by simp only [runSrc] at h; rw [lettersAt_fst_rg h]; simp [leafCount]
  | .identity _, o, p, h => by simp only [runSrc] at h; rw [lettersAt_fst_rg h]; simp [leafCount]
  | .cup _, o, p, h => by simp [runSrc] at h
  | .cap _, o, p, h => by
      simp only [runSrc, List.mem_append, List.mem_reverse] at h
      rcases h with h | h <;> (rw [lettersAt_fst_rg h]; simp [leafCount])

theorem runJoins_range_rg : ∀ (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool), RunJoins W c o x y φ →
    x.1 < o + leafCount c ∧ y.1 < o + leafCount c
  | .read _, o, x, y, φ, h => by
      obtain ⟨rfl, rfl, -⟩ := h; simp [leafCount]
  | .select _, o, x, y, φ, h => by
      obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .table _ _ _, o, x, y, φ, h => by
      obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .comp f g, o, x, y, φ, h => by
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · have := runJoins_range_rg f o x y φ h; simp only [leafCount]; omega
      · have := runJoins_range_rg g _ x y φ h; simp only [leafCount]; omega
      · have h1 := runTgt_range_rg W f o _ (List.mem_of_getElem? hx)
        have h2 := runSrc_range_rg W g _ _ (List.mem_of_getElem? hy)
        simp only [leafCount] at h1 h2 ⊢; omega
  | .tensor f g, o, x, y, φ, h => by
      rcases h with h | h
      · have := runJoins_range_rg f o x y φ h; simp only [leafCount]; omega
      · have := runJoins_range_rg g _ x y φ h; simp only [leafCount]; omega
  | .occ _, _, _, _, _, h => h.elim
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim

/-- **A letter of the target is a letter of a leaf.** -/
theorem runTgt_leaf_rg : ∀ (c : CExpr S) (o : ℕ) (x : ℕ × ℕ), x ∈ (runTgt W c o).map Prod.fst →
    ∃ e ∈ leavesFrom c o, e.1 = x.1 ∧ (x ∈ (runSrc W e.2 e.1).map Prod.fst ∨ x ∈ (runTgt W e.2 e.1).map Prod.fst)
  | .comp f g, o, x, h => by
      obtain ⟨e, he, h1, h2⟩ := runTgt_leaf_rg g _ x h
      exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact .inr he, h1, h2⟩
  | .tensor f g, o, x, h => by
      simp only [runTgt, List.map_append, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨e, he, h1, h2⟩ := runTgt_leaf_rg f o x h
        exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact .inl he, h1, h2⟩
      · obtain ⟨e, he, h1, h2⟩ := runTgt_leaf_rg g _ x h
        exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact .inr he, h1, h2⟩
  | .occ k, o, x, h => ⟨(o, .occ k), by simp [leavesFrom], by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have h1 := runTgt_range_rg W _ o p hp; simp only [leafCount] at h1; simp only; omega, .inr h⟩
  | .read a, o, x, h => ⟨(o, .read a), by simp [leavesFrom], by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have h1 := runTgt_range_rg W _ o p hp; simp only [leafCount] at h1; simp only; omega, .inr h⟩
  | .select a, o, x, h => ⟨(o, .select a), by simp [leavesFrom], by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have h1 := runTgt_range_rg W _ o p hp; simp only [leafCount] at h1; simp only; omega, .inr h⟩
  | .table a b c, o, x, h => ⟨(o, .table a b c), by simp [leavesFrom], by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have h1 := runTgt_range_rg W _ o p hp; simp only [leafCount] at h1; simp only; omega, .inr h⟩
  | .identity a, o, x, h => ⟨(o, .identity a), by simp [leavesFrom], by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have h1 := runTgt_range_rg W _ o p hp; simp only [leafCount] at h1; simp only; omega, .inr h⟩
  | .cup a, o, x, h => ⟨(o, .cup a), by simp [leavesFrom], by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have h1 := runTgt_range_rg W _ o p hp; simp only [leafCount] at h1; simp only; omega, .inr h⟩
  | .cap a, o, x, h => by simp [runTgt] at h

theorem leavesFrom_lt_rg : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o, e.1 < o + leafCount c
  | .comp f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · have := leavesFrom_lt_rg f o e he; simp only [leafCount]; omega
      · have := leavesFrom_lt_rg g _ e he; simp only [leafCount]; omega
  | .tensor f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · have := leavesFrom_lt_rg f o e he; simp only [leafCount]; omega
      · have := leavesFrom_lt_rg g _ e he; simp only [leafCount]; omega
  | .occ _, o, e, he => by simp [leavesFrom] at he; subst he; simp [leafCount]
  | .read _, o, e, he => by simp [leavesFrom] at he; subst he; simp [leafCount]
  | .select _, o, e, he => by simp [leavesFrom] at he; subst he; simp [leafCount]
  | .table _ _ _, o, e, he => by simp [leavesFrom] at he; subst he; simp [leafCount]
  | .identity _, o, e, he => by simp [leavesFrom] at he; subst he; simp [leafCount]
  | .cup _, o, e, he => by simp [leavesFrom] at he; subst he; simp [leafCount]
  | .cap _, o, e, he => by simp [leavesFrom] at he; subst he; simp [leafCount]

/-! ## The map back -/

variable (E Q : CExpr S)

/-- **The letters of `.comp E Q` back**: a letter of `E` to itself, a letter of the source of `Q` to the letter of the
target of `E` at its place. -/
def regroupTr (y : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  .inl (if y.1 < leafCount E then y else
    ((runTgt W E 0).map Prod.fst).getD (((runSrc W Q (leafCount E)).map Prod.fst).idxOf y) y)

variable {W E Q}
variable (hQs : runSrc W Q (leafCount E) = runTgt W Q (leafCount E))
  (hQj : ∀ x y φ, ¬ RunJoins W Q (leafCount E) x y φ)
  (hQl : ∀ e ∈ leavesFrom Q (leafCount E), ∀ x, (x ∈ (runSrc W e.2 e.1).map Prod.fst ∨
    x ∈ (runTgt W e.2 e.1).map Prod.fst) → x ∈ (runSrc W Q (leafCount E)).map Prod.fst)
  (hQn : ((runSrc W Q (leafCount E)).map Prod.fst).Nodup)
  (hlen : (runTgt W E 0).length = (runSrc W Q (leafCount E)).length)

theorem regroup_old {y : ℕ × ℕ} (hy : y.1 < leafCount E) : regroupTr W E Q y = .inl y := by
  simp [regroupTr, hy]

include hQn hlen in
theorem regroup_src {k : ℕ} (hk : k < (runSrc W Q (leafCount E)).length) :
    regroupTr W E Q ((runSrc W Q (leafCount E))[k]'hk).1 = .inl ((runTgt W E 0)[k]'(by omega)).1 := by
  have hge := (runSrc_range_rg W Q _ _ (List.getElem_mem hk)).1
  unfold regroupTr
  rw [if_neg (by omega)]
  have hidx : ((runSrc W Q (leafCount E)).map Prod.fst).idxOf ((runSrc W Q (leafCount E))[k]'hk).1 = k := by
    have : ((runSrc W Q (leafCount E))[k]'hk).1 = ((runSrc W Q (leafCount E)).map Prod.fst)[k]'(by simpa using hk) := by
      simp
    rw [this, hQn.idxOf_getElem]
  rw [hidx, List.getD_eq_getElem _ _ (by simpa using (show k < (runTgt W E 0).length by omega))]
  simp

include hQl hQn hlen in
/-- **A letter of `.comp E Q` goes back to a letter of `E`.** -/
theorem regroup_letter {y : ℕ × ℕ} (h : RunLetter W (.comp E Q) y) :
    ∃ z, regroupTr W E Q y = .inl z ∧ RunLetter W E z := by
  obtain ⟨e, he, h1, h2⟩ := h
  simp only [leavesFrom, Nat.zero_add, List.mem_append] at he
  rcases he with he | he
  · have hlt := leavesFrom_lt_rg E 0 e he
    simp only [Nat.zero_add] at hlt
    exact ⟨y, regroup_old (by omega), e, he, h1, h2⟩
  · have hm := hQl e he y h2
    obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hm
    simp only [List.length_map] at hk
    simp only [List.getElem_map] at hky
    rw [← hky, regroup_src hQn hlen hk]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨e', he', h1', h2'⟩ := runTgt_leaf_rg W E 0 _ (List.mem_map_of_mem (List.getElem_mem (show k < (runTgt W E 0).length by omega)))
    exact ⟨e', he', h1', h2'⟩

include hQj hQn hlen in
/-- **A join of `.comp E Q` is a join of `E`, or joins two letters with one image.** -/
theorem regroup_joins {a b : ℕ × ℕ} {φ : Bool} (h : RunJoins W (.comp E Q) 0 a b φ) :
    regroupTr W E Q a = regroupTr W E Q b ∨
      (RunJoins W E 0 a b φ ∧ regroupTr W E Q a = .inl a ∧ regroupTr W E Q b = .inl b) := by
  rcases h with h | h | ⟨k, x, y, hx, hy, -⟩
  · obtain ⟨ha, hb⟩ := runJoins_range_rg W E 0 a b φ h
    simp only [Nat.zero_add] at ha hb
    exact .inr ⟨h, regroup_old ha, regroup_old hb⟩
  · exact absurd (by simpa using h) (hQj a b φ)
  · left
    simp only [Nat.zero_add] at hy
    obtain ⟨hk, hka⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hk', hkb⟩ := List.getElem?_eq_some_iff.mp hy
    have ha : a.1 < leafCount E := by
      have := (runTgt_range_rg W E 0 _ (List.mem_of_getElem? hx)).2; simpa using this
    rw [regroup_old ha]
    have hb : b = ((runSrc W Q (leafCount E))[k]'hk').1 := by rw [hkb]
    rw [hb, regroup_src hQn hlen hk', hka]

include hQn hlen in
/-- **Every letter lies on the run of its image.** -/
theorem regroup_link (y : ℕ × ℕ) : RunLinked W (.comp E Q) y (Sum.elim id id (regroupTr W E Q y)) := by
  by_cases hy : y.1 < leafCount E
  · rw [regroup_old hy]; exact Relation.EqvGen.refl _
  · by_cases hm : y ∈ (runSrc W Q (leafCount E)).map Prod.fst
    · obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hm
      simp only [List.length_map] at hk
      simp only [List.getElem_map] at hky
      rw [← hky, regroup_src hQn hlen hk]
      have hk2 : k < (runTgt W E 0).length := by omega
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, Or.inr (Or.inr ⟨k, ((runTgt W E 0)[k]'hk2).2,
        ((runSrc W Q (leafCount E))[k]'hk).2, ?_, ?_, rfl⟩)⟩)
      · simp [List.getElem?_eq_getElem hk2]
      · simp only [Nat.zero_add]; simp [List.getElem?_eq_getElem hk]
    · have hidx : ((runSrc W Q (leafCount E)).map Prod.fst).idxOf y = (runSrc W Q (leafCount E)).length := by
        rw [List.idxOf_eq_length hm]; simp
      unfold regroupTr
      rw [if_neg hy, hidx, List.getD_eq_default _ _ (by simp; omega)]
      exact Relation.EqvGen.refl _

include hQs hQn hlen in
/-- **The target of `.comp E Q`, back, is the target of `E`.** -/
theorem regroup_tgt : (runTgt W (.comp E Q) 0).map (fun vb => regroupTr W E Q vb.1) =
    (runTgt W E 0).map fun vb => .inl vb.1 := by
  simp only [runTgt, Nat.zero_add]
  rw [← hQs]
  apply List.ext_getElem (by simp [hlen])
  intro k h1 h2
  simp only [List.getElem_map]
  simp only [List.length_map] at h1
  rw [regroup_src hQn hlen h1]

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The identities on a list of ports -/

section Ids

variable {P : PlusData} (Cat : PlusCatalogue P) (ws W : WordProgram)

theorem idPorts_src_range : ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ x ∈ (runSrc W (Cat.idPorts ws ps) o).map Prod.fst,
    o ≤ x.1
  | [], o, x, hx => by
      simp only [PlusCatalogue.idPorts, runSrc, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx; rw [lettersAt_fst_rg hp]
  | [_], o, x, hx => by
      simp only [PlusCatalogue.idPorts, runSrc, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx; rw [lettersAt_fst_rg hp]
  | p :: q :: ps, o, x, hx => by
      simp only [PlusCatalogue.idPorts, runSrc, List.map_append, List.mem_append, leafCount] at hx
      rcases hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [lettersAt_fst_rg hy]
      · have := idPorts_src_range (q :: ps) (o + 1) x hx; omega

theorem lettersAt_nodup_rg (o m : ℕ) (b : Bool) : ((lettersAt o m b).map Prod.fst).Nodup := by
  simp only [lettersAt, List.map_map]
  refine List.Nodup.map (fun i j h => by simpa using h) List.nodup_range

theorem idPorts_src_nodup : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    ((runSrc W (Cat.idPorts ws ps) o).map Prod.fst).Nodup
  | [], o => by simp only [PlusCatalogue.idPorts, runSrc]; exact lettersAt_nodup_rg _ _ _
  | [_], o => by simp only [PlusCatalogue.idPorts, runSrc]; exact lettersAt_nodup_rg _ _ _
  | p :: q :: ps, o => by
      simp only [PlusCatalogue.idPorts, runSrc, List.map_append, leafCount]
      refine List.nodup_append.mpr ⟨lettersAt_nodup_rg _ _ _, idPorts_src_nodup (q :: ps) (o + 1), ?_⟩
      intro x hx y hy hxy
      subst hxy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      have h1 := lettersAt_fst_rg hz
      have h2 := idPorts_src_range Cat ws W (q :: ps) (o + 1) _ hy
      omega

theorem idPorts_leaf_letters : ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.idPorts ws ps) o, ∀ x,
    (x ∈ (runSrc W e.2 e.1).map Prod.fst ∨ x ∈ (runTgt W e.2 e.1).map Prod.fst) →
    x ∈ (runSrc W (Cat.idPorts ws ps) o).map Prod.fst
  | [], o, e, he, x, hx => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
      subst he; simpa [PlusCatalogue.idPorts, runSrc, runTgt] using hx
  | [_], o, e, he, x, hx => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
      subst he; simpa [PlusCatalogue.idPorts, runSrc, runTgt] using hx
  | p :: q :: ps, o, e, he, x, hx => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_append, List.mem_singleton, leafCount] at he
      simp only [PlusCatalogue.idPorts, runSrc, List.map_append, List.mem_append, leafCount]
      rcases he with rfl | he
      · left; simpa [runSrc, runTgt] using hx
      · right; exact idPorts_leaf_letters (q :: ps) (o + 1) e he x hx

end Ids

end SymPlGH.Paper.Section14Record
