module

public import SymPlGH.Paper.Section14RecordPlusRunsSimForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh

/-!
# The occurrences and chains of a composite and of a juxtaposition

The occurrences of `f ; g` and of `f ⊗ g` are those of `f` and those of `g` moved past its leaves (`occAt_tensor0`,
`occLetter_comp0`, `occLetter_tensor0`). A step of a chain of an arm is one of the whole, moved for the second arm
(`chainStep_comp_right0`, `chainStep_tensor_left0`, `chainStep_tensor_right0`); conversely a step of the whole between
two occurrences of a node with a nonempty word is a step of one arm, or, in a composite, a band from the target of the
first arm to the source of the second (`chainStep_comp0_cases`, `chainStep_tensor0_cases`). Chains map along maps of
the occurrences that send steps to chains (`chainLinked_map`). The letters of the target and of the source away from
the new letters split as the expressions do (`tgtN_comp0`, `srcN_comp0`, `tgtN_tensor0`, `srcN_tensor0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Parts

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- An occurrence moved back by `o` leaves. -/
def unshiftB (o : ℕ) (B : OccBlock) : OccBlock := ⟨B.leaf - o, B.port, B.off, B.rev⟩

theorem unshiftB_shiftB (o : ℕ) (B : OccBlock) : unshiftB o (shiftB o B) = B := by
  cases B; simp [unshiftB, shiftB]

theorem shiftB_unshiftB {o : ℕ} {B : OccBlock} (h : o ≤ B.leaf) : shiftB o (unshiftB o B) = B := by
  cases B; simp only [unshiftB, shiftB, OccBlock.mk.injEq, and_true]; exact Nat.sub_add_cancel h

theorem shiftB_leaf (o : ℕ) (B : OccBlock) : (shiftB o B).leaf = B.leaf + o := rfl

theorem unshiftB_leaf (o : ℕ) (B : OccBlock) : (unshiftB o B).leaf = B.leaf - o := rfl

theorem blockLetter_shift (Q o : ℕ) (B : OccBlock) (p : ℕ) :
    blockLetter W Q (shiftB o B) p = shiftL o (blockLetter W Q B p) := rfl

theorem blockLetter_unshift (Q o : ℕ) (B : OccBlock) (p : ℕ) :
    blockLetter W Q (unshiftB o B) p = unshiftL o (blockLetter W Q B p) := rfl

theorem blockLetter_fst (Q : ℕ) (B : OccBlock) (p : ℕ) : (blockLetter W Q B p).1 = B.leaf := rfl

theorem unshift_eq_with (o : ℕ) (B : OccBlock) : ({ B with leaf := B.leaf - o } : OccBlock) = unshiftB o B := rfl

variable (W)

theorem occAt_tensor0 (f g : CExpr S) (Q : ℕ) (B : OccBlock) :
    OccAt W (.tensor f g) Q B ↔ (B.leaf < leafCount f ∧ OccAt W f Q B) ∨
      (leafCount f ≤ B.leaf ∧ OccAt W g Q { B with leaf := B.leaf - leafCount f }) :=
  occAt_comp0 W f g Q B

variable {W}

theorem occAt_comp_left0 {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W f Q B) : OccAt W (.comp f g) Q B :=
  (occAt_comp0 W f g Q B).mpr (.inl ⟨occAt_leaf_lt W h, h⟩)

theorem occAt_tensor_left0 {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W f Q B) :
    OccAt W (.tensor f g) Q B :=
  (occAt_tensor0 W f g Q B).mpr (.inl ⟨occAt_leaf_lt W h, h⟩)

theorem occAt_comp_right0 {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W g Q B) :
    OccAt W (.comp f g) Q (shiftB (leafCount f) B) :=
  (occAt_comp0 W f g Q _).mpr (.inr ⟨by simp [shiftB], by rw [unshift_eq_with, unshiftB_shiftB]; exact h⟩)

theorem occAt_tensor_right0 {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W g Q B) :
    OccAt W (.tensor f g) Q (shiftB (leafCount f) B) :=
  (occAt_tensor0 W f g Q _).mpr (.inr ⟨by simp [shiftB], by rw [unshift_eq_with, unshiftB_shiftB]; exact h⟩)

/-- **The occurrences of a composite**, split by the arms. -/
theorem occAt_comp0' {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W (.comp f g) Q B) :
    (B.leaf < leafCount f ∧ OccAt W f Q B) ∨ (leafCount f ≤ B.leaf ∧ OccAt W g Q (unshiftB (leafCount f) B)) :=
  (occAt_comp0 W f g Q B).mp h

theorem occAt_tensor0' {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W (.tensor f g) Q B) :
    (B.leaf < leafCount f ∧ OccAt W f Q B) ∨ (leafCount f ≤ B.leaf ∧ OccAt W g Q (unshiftB (leafCount f) B)) :=
  (occAt_tensor0 W f g Q B).mp h

theorem occAt_comp_lt {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W (.comp f g) Q B)
    (hl : B.leaf < leafCount f) : OccAt W f Q B := by
  rcases occAt_comp0' h with ⟨-, h⟩ | ⟨h', -⟩
  · exact h
  · omega

theorem occAt_comp_ge {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W (.comp f g) Q B)
    (hl : leafCount f ≤ B.leaf) : OccAt W g Q (unshiftB (leafCount f) B) := by
  rcases occAt_comp0' h with ⟨h', -⟩ | ⟨-, h⟩
  · omega
  · exact h

theorem occAt_tensor_lt {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W (.tensor f g) Q B)
    (hl : B.leaf < leafCount f) : OccAt W f Q B := by
  rcases occAt_tensor0' h with ⟨-, h⟩ | ⟨h', -⟩
  · exact h
  · omega

theorem occAt_tensor_ge {f g : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W (.tensor f g) Q B)
    (hl : leafCount f ≤ B.leaf) : OccAt W g Q (unshiftB (leafCount f) B) := by
  rcases occAt_tensor0' h with ⟨h', -⟩ | ⟨-, h⟩
  · omega
  · exact h

/-- **The occurrence letters of a composite**, split by the arms. -/
theorem occLetter_comp0 {f g : CExpr S} {Q p : ℕ} {x : ℕ × ℕ} (h : OccLetter W (.comp f g) Q p x) :
    (x.1 < leafCount f ∧ OccLetter W f Q p x) ∨
      (leafCount f ≤ x.1 ∧ OccLetter W g Q p (unshiftL (leafCount f) x)) := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff W _ Q p x).mp h
  rcases occAt_comp0' hB with ⟨hl, hB⟩ | ⟨hl, hB⟩
  · exact .inl ⟨hl, (occLetter_iff W _ Q p _).mpr ⟨hp, B, hB, rfl⟩⟩
  · exact .inr ⟨hl, (occLetter_iff W _ Q p _).mpr ⟨hp, _, hB, rfl⟩⟩

theorem occLetter_tensor0 {f g : CExpr S} {Q p : ℕ} {x : ℕ × ℕ} (h : OccLetter W (.tensor f g) Q p x) :
    (x.1 < leafCount f ∧ OccLetter W f Q p x) ∨
      (leafCount f ≤ x.1 ∧ OccLetter W g Q p (unshiftL (leafCount f) x)) := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff W _ Q p x).mp h
  rcases occAt_tensor0' hB with ⟨hl, hB⟩ | ⟨hl, hB⟩
  · exact .inl ⟨hl, (occLetter_iff W _ Q p _).mpr ⟨hp, B, hB, rfl⟩⟩
  · exact .inr ⟨hl, (occLetter_iff W _ Q p _).mpr ⟨hp, _, hB, rfl⟩⟩

theorem occLetter_comp_left0 {f g : CExpr S} {Q p : ℕ} {x : ℕ × ℕ} (h : OccLetter W f Q p x) :
    OccLetter W (.comp f g) Q p x := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff W _ Q p x).mp h
  exact (occLetter_iff W _ Q p _).mpr ⟨hp, B, occAt_comp_left0 hB, rfl⟩

theorem occLetter_tensor_left0 {f g : CExpr S} {Q p : ℕ} {x : ℕ × ℕ} (h : OccLetter W f Q p x) :
    OccLetter W (.tensor f g) Q p x := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff W _ Q p x).mp h
  exact (occLetter_iff W _ Q p _).mpr ⟨hp, B, occAt_tensor_left0 hB, rfl⟩

theorem occLetter_comp_right0 {f g : CExpr S} {Q p : ℕ} {x : ℕ × ℕ} (h : OccLetter W g Q p x) :
    OccLetter W (.comp f g) Q p (shiftL (leafCount f) x) := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff W _ Q p x).mp h
  exact (occLetter_iff W _ Q p _).mpr ⟨hp, _, occAt_comp_right0 hB, rfl⟩

theorem occLetter_tensor_right0 {f g : CExpr S} {Q p : ℕ} {x : ℕ × ℕ} (h : OccLetter W g Q p x) :
    OccLetter W (.tensor f g) Q p (shiftL (leafCount f) x) := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff W _ Q p x).mp h
  exact (occLetter_iff W _ Q p _).mpr ⟨hp, _, occAt_tensor_right0 hB, rfl⟩

/-! ## Steps -/

theorem runJoins_table_shift {l : ℕ} {s t : ℕ × Bool} {o L : ℕ} {x y : ℕ × ℕ}
    (h : RunJoins W (CExpr.table (S := S) l s t) o x y false) :
    RunJoins W (CExpr.table (S := S) l s t) (o + L) (shiftL L x) (shiftL L y) false := by
  simp only [RunJoins, shiftL, Prod.ext_iff] at h ⊢
  obtain ⟨j, hj, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  exact ⟨j, hj, ⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩

theorem runJoins_table_unshift {l : ℕ} {s t : ℕ × Bool} {o L : ℕ} {x y : ℕ × ℕ} (hL : L ≤ o)
    (h : RunJoins W (CExpr.table (S := S) l s t) o x y false) :
    RunJoins W (CExpr.table (S := S) l s t) (o - L) (unshiftL L x) (unshiftL L y) false := by
  simp only [RunJoins, unshiftL, Prod.ext_iff] at h ⊢
  obtain ⟨j, hj, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  exact ⟨j, hj, ⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩

theorem mem_compPairs_shift {g : CExpr S} {L : ℕ} {T Sr : List (ℕ × ℕ)} (h : (T, Sr) ∈ compPairs W g 0) :
    (T.map (shiftL L), Sr.map (shiftL L)) ∈ compPairs W g L := by
  rw [compPairs_offset]; exact List.mem_map.mpr ⟨(T, Sr), h, rfl⟩

theorem getElem?_map_shiftL_of {T : List (ℕ × ℕ)} {L k : ℕ} {x : ℕ × ℕ} (h : T[k]? = some x) :
    (T.map (shiftL L))[k]? = some (shiftL L x) := by
  rw [List.getElem?_map, h]; rfl

/-- A step of the second arm of a composite is a step of the composite, moved. -/
theorem chainStep_comp_right0 (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainStep W g Q B B') :
    ChainStep W (.comp f g) Q (shiftB (leafCount f) B) (shiftB (leafCount f) B') := by
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, h⟩
  · refine Or.inl ⟨l, s, t, (mem_leavesFrom_comp0 f g _).mpr (Or.inr ⟨by simp [shiftB], ?_⟩), by simp [shiftB, h1],
      h2, h3, fun p hp => ?_⟩
    · simpa [shiftB] using hl
    · rw [blockLetter_shift, blockLetter_shift]; exact runJoins_table_shift (h4 p hp)
  · refine Or.inr ⟨T.map (shiftL (leafCount f)), Sr.map (shiftL (leafCount f)), ?_, fun p hp => ?_⟩
    · rw [compPairs_comp0]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_compPairs_shift hT))
    · obtain ⟨k, h1, h2⟩ := h p hp
      exact ⟨k, getElem?_map_shiftL_of h1, getElem?_map_shiftL_of h2⟩

theorem compPairs_tensor0 (f g : CExpr S) :
    compPairs W (.tensor f g) 0 = compPairs W f 0 ++ compPairs W g (leafCount f) := by
  simp [compPairs]

theorem chainStep_tensor_left0 (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainStep W f Q B B') :
    ChainStep W (.tensor f g) Q B B' := by
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, h⟩
  · exact Or.inl ⟨l, s, t, (mem_leavesFrom_comp0 f g _).mpr
      (Or.inl ⟨hl, by have := leavesFrom_bound f 0 _ hl; omega⟩), h1, h2, h3, h4⟩
  · refine Or.inr ⟨T, Sr, ?_, h⟩
    rw [compPairs_tensor0]; exact List.mem_append_left _ hT

theorem chainStep_tensor_right0 (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainStep W g Q B B') :
    ChainStep W (.tensor f g) Q (shiftB (leafCount f) B) (shiftB (leafCount f) B') := by
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, h⟩
  · refine Or.inl ⟨l, s, t, (mem_leavesFrom_comp0 f g _).mpr (Or.inr ⟨by simp [shiftB], ?_⟩), by simp [shiftB, h1],
      h2, h3, fun p hp => ?_⟩
    · simpa [shiftB] using hl
    · rw [blockLetter_shift, blockLetter_shift]; exact runJoins_table_shift (h4 p hp)
  · refine Or.inr ⟨T.map (shiftL (leafCount f)), Sr.map (shiftL (leafCount f)), ?_, fun p hp => ?_⟩
    · rw [compPairs_tensor0]
      exact List.mem_append_right _ (mem_compPairs_shift hT)
    · obtain ⟨k, h1, h2⟩ := h p hp
      exact ⟨k, getElem?_map_shiftL_of h1, getElem?_map_shiftL_of h2⟩

/-- **Chains map along a map of the occurrences that sends steps to chains.** -/
theorem chainLinked_map {c d : CExpr S} {Q Q' : ℕ} (F : OccBlock → OccBlock)
    (hF : ∀ B B', OccAt W c Q B → OccAt W c Q B' → ChainStep W c Q B B' → ChainLinked W d Q' (F B) (F B'))
    {B B' : OccBlock} (h : ChainLinked W c Q B B') : ChainLinked W d Q' (F B) (F B') := by
  induction h with
  | rel a b hab => exact hF a b hab.1 hab.2.1 hab.2.2
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem chainLinked_comp_right0 (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainLinked W g Q B B') :
    ChainLinked W (.comp f g) Q (shiftB (leafCount f) B) (shiftB (leafCount f) B') :=
  chainLinked_map (shiftB (leafCount f)) (fun _ _ h1 h2 h3 => Relation.EqvGen.rel _ _
    ⟨occAt_comp_right0 h1, occAt_comp_right0 h2, chainStep_comp_right0 f g h3⟩) h

theorem chainLinked_tensor_left0 (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainLinked W f Q B B') :
    ChainLinked W (.tensor f g) Q B B' :=
  chainLinked_map id (fun _ _ h1 h2 h3 => Relation.EqvGen.rel _ _
    ⟨occAt_tensor_left0 h1, occAt_tensor_left0 h2, chainStep_tensor_left0 f g h3⟩) h

theorem chainLinked_tensor_right0 (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainLinked W g Q B B') :
    ChainLinked W (.tensor f g) Q (shiftB (leafCount f) B) (shiftB (leafCount f) B') :=
  chainLinked_map (shiftB (leafCount f)) (fun _ _ h1 h2 h3 => Relation.EqvGen.rel _ _
    ⟨occAt_tensor_right0 h1, occAt_tensor_right0 h2, chainStep_tensor_right0 f g h3⟩) h

/-- The letters of a band at a composite of an expression lie within its leaves. -/
theorem compPairs_band_range {c : CExpr S} {o : ℕ} {T Sr : List (ℕ × ℕ)} (h : (T, Sr) ∈ compPairs W c o) {k : ℕ}
    {x y : ℕ × ℕ} (hx : T[k]? = some x) (hy : Sr[k]? = some y) :
    (o ≤ x.1 ∧ x.1 < o + leafCount c) ∧ (o ≤ y.1 ∧ y.1 < o + leafCount c) :=
  joinsAt_range (ws := W) c o (runJoins_of_compPairs W c o h hx hy)

theorem unshiftL_shiftL' {L : ℕ} {x y : ℕ × ℕ} (h : shiftL L y = x) : y = unshiftL L x := by
  subst h; simp [unshiftL, shiftL]

theorem getElem?_map_unshift {T : List (ℕ × ℕ)} {L k : ℕ} {x : ℕ × ℕ} (h : (T.map (shiftL L))[k]? = some x) :
    T[k]? = some (unshiftL L x) := by
  rw [List.getElem?_map] at h
  cases hk : T[k]? with
  | none => rw [hk] at h; cases h
  | some y => rw [hk] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [unshiftL_shiftL' h]

/-- **A step of a juxtaposition** between occurrences of a node with a nonempty word is a step of one of its arms. -/
theorem chainStep_tensor0_cases (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (hpos : 0 < (W.word Q).length)
    (h : ChainStep W (.tensor f g) Q B B') :
    (B.leaf < leafCount f ∧ B'.leaf < leafCount f ∧ ChainStep W f Q B B') ∨
    (leafCount f ≤ B.leaf ∧ leafCount f ≤ B'.leaf ∧
      ChainStep W g Q (unshiftB (leafCount f) B) (unshiftB (leafCount f) B')) := by
  set L := leafCount f
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, h⟩
  · rcases (mem_leavesFrom_comp0 f g _).mp hl with ⟨hl, hlt⟩ | ⟨hge, hl⟩
    · exact .inl ⟨hlt, by simp only at hlt; omega, Or.inl ⟨l, s, t, hl, h1, h2, h3, h4⟩⟩
    · simp only at hge hl
      refine .inr ⟨hge, by omega, Or.inl ⟨l, s, t, by simpa [unshiftB] using hl, by simp [unshiftB, h1], h2, h3,
        fun p hp => ?_⟩⟩
      rw [blockLetter_unshift, blockLetter_unshift]
      exact runJoins_table_unshift hge (h4 p hp)
  · rw [compPairs_tensor0] at hT
    obtain ⟨k, hk1, hk2⟩ := h 0 hpos
    rcases List.mem_append.mp hT with hT | hT
    · have hr := compPairs_band_range hT hk1 hk2
      simp only [blockLetter_fst, Nat.zero_add] at hr
      exact .inl ⟨hr.1.2, hr.2.2, Or.inr ⟨T, Sr, hT, h⟩⟩
    · have hr := compPairs_band_range hT hk1 hk2
      simp only [blockLetter_fst] at hr
      rw [compPairs_offset] at hT
      obtain ⟨⟨T0, S0⟩, hT0, e⟩ := List.mem_map.mp hT
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine .inr ⟨hr.1.1, hr.2.1, Or.inr ⟨T0, S0, hT0, fun p hp => ?_⟩⟩
      obtain ⟨k, h1, h2⟩ := h p hp
      exact ⟨k, by rw [blockLetter_unshift]; exact getElem?_map_unshift h1,
        by rw [blockLetter_unshift]; exact getElem?_map_unshift h2⟩

/-- **A step of a composite** between occurrences of a node with a nonempty word is a step of one of its arms, or a
band from the target of the first arm to the source of the second. -/
theorem chainStep_comp0_cases (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (hpos : 0 < (W.word Q).length)
    (h : ChainStep W (.comp f g) Q B B') :
    (B.leaf < leafCount f ∧ B'.leaf < leafCount f ∧ ChainStep W f Q B B') ∨
    (leafCount f ≤ B.leaf ∧ leafCount f ≤ B'.leaf ∧
      ChainStep W g Q (unshiftB (leafCount f) B) (unshiftB (leafCount f) B')) ∨
    (leafCount f ≤ B'.leaf ∧ ∀ p < (W.word Q).length, ∃ (k : ℕ) (a b : Bool),
      (runTgt W f 0)[k]? = some (blockLetter W Q B p, a) ∧
      (runSrc W g 0)[k]? = some (blockLetter W Q (unshiftB (leafCount f) B') p, b)) := by
  set L := leafCount f
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, h⟩
  · rcases (mem_leavesFrom_comp0 f g _).mp hl with ⟨hl, hlt⟩ | ⟨hge, hl⟩
    · exact .inl ⟨hlt, by simp only at hlt; omega, Or.inl ⟨l, s, t, hl, h1, h2, h3, h4⟩⟩
    · simp only at hge hl
      refine .inr (.inl ⟨hge, by omega, Or.inl ⟨l, s, t, by simpa [unshiftB] using hl, by simp [unshiftB, h1], h2, h3,
        fun p hp => ?_⟩⟩)
      rw [blockLetter_unshift, blockLetter_unshift]
      exact runJoins_table_unshift hge (h4 p hp)
  · rw [compPairs_comp0] at hT
    obtain ⟨k, hk1, hk2⟩ := h 0 hpos
    rcases List.mem_cons.mp hT with hT | hT
    · simp only [Prod.mk.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      have hs : ∀ {k : ℕ} {y : ℕ × ℕ}, ((runSrc W g (leafCount f)).map Prod.fst)[k]? = some y →
          ∃ b, (runSrc W g 0)[k]? = some (unshiftL L y, b) ∧ L ≤ y.1 := by
        intro k y hy
        rw [← Nat.zero_add (leafCount f), runSrc_zero_add, List.getElem?_map, List.getElem?_map] at hy
        cases hk : (runSrc W g 0)[k]? with
        | none => rw [hk] at hy; cases hy
        | some vb =>
          rw [hk] at hy
          simp only [Option.map_some, Option.some.injEq] at hy
          refine ⟨vb.2, ?_, ?_⟩
          · rw [← hy]; simp [shiftLB, shiftL, unshiftL, L]
          · rw [← hy]; simp [shiftLB, shiftL, L]
      have ht : ∀ {k : ℕ} {y : ℕ × ℕ}, ((runTgt W f 0).map Prod.fst)[k]? = some y →
          ∃ a, (runTgt W f 0)[k]? = some (y, a) := by
        intro k y hy
        rw [List.getElem?_map] at hy
        cases hk : (runTgt W f 0)[k]? with
        | none => rw [hk] at hy; cases hy
        | some vb => rw [hk] at hy; simp only [Option.map_some, Option.some.injEq] at hy; exact ⟨vb.2, by rw [← hy]⟩
      obtain ⟨-, -, hge⟩ := hs hk2
      refine .inr (.inr ⟨hge, fun p hp => ?_⟩)
      obtain ⟨k, h1, h2⟩ := h p hp
      obtain ⟨a, ha⟩ := ht h1
      obtain ⟨b, hb, -⟩ := hs h2
      exact ⟨k, a, b, ha, by rw [blockLetter_unshift]; exact hb⟩
    · rcases List.mem_append.mp hT with hT | hT
      · have hr := compPairs_band_range hT hk1 hk2
        simp only [blockLetter_fst, Nat.zero_add] at hr
        exact .inl ⟨hr.1.2, hr.2.2, Or.inr ⟨T, Sr, hT, h⟩⟩
      · have hr := compPairs_band_range hT hk1 hk2
        simp only [blockLetter_fst] at hr
        rw [compPairs_offset] at hT
        obtain ⟨⟨T0, S0⟩, hT0, e⟩ := List.mem_map.mp hT
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine .inr (.inl ⟨hr.1.1, hr.2.1, Or.inr ⟨T0, S0, hT0, fun p hp => ?_⟩⟩)
        obtain ⟨k, h1, h2⟩ := h p hp
        exact ⟨k, by rw [blockLetter_unshift]; exact getElem?_map_unshift h1,
          by rw [blockLetter_unshift]; exact getElem?_map_unshift h2⟩

/-- **A band from the target of the first arm of a composite to the source of the second** is a step. -/
theorem chainStep_comp_band (f g : CExpr S) {Q : ℕ} {B B' : OccBlock}
    (h : ∀ p < (W.word Q).length, ∃ (k : ℕ) (a b : Bool), (runTgt W f 0)[k]? = some (blockLetter W Q B p, a) ∧
      (runSrc W g 0)[k]? = some (blockLetter W Q B' p, b)) :
    ChainStep W (.comp f g) Q B (shiftB (leafCount f) B') := by
  refine Or.inr ⟨(runTgt W f 0).map Prod.fst, (runSrc W g (leafCount f)).map Prod.fst, ?_, fun p hp => ?_⟩
  · rw [compPairs_comp0]; exact List.mem_cons_self
  · obtain ⟨k, a, b, h1, h2⟩ := h p hp
    refine ⟨k, by rw [List.getElem?_map, h1]; rfl, ?_⟩
    rw [runSrc_offset W g (leafCount f), List.map_map, List.getElem?_map, h2]; rfl

/-! ## The letters of the target and of the source away from the new letters -/

theorem tgtN_comp0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    tgtN W (.comp f g) (newC (leafCount f) N₁ N₂) = (tgtN W g N₂).map (shiftL (leafCount f)) := by
  unfold tgtN
  show ((runTgt W g (0 + leafCount f)).filter _).map _ = _
  rw [runTgt_zero_add, filter_map_shift_keep, List.map_map, List.map_map]; rfl

theorem tgtN_tensor0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    tgtN W (.tensor f g) (newC (leafCount f) N₁ N₂) = tgtN W f N₁ ++ (tgtN W g N₂).map (shiftL (leafCount f)) := by
  unfold tgtN
  show ((runTgt W f 0 ++ runTgt W g (0 + leafCount f)).filter _).map _ = _
  have hc : ∀ vb ∈ runTgt W f 0, vb.1.1 < leafCount f := fun vb hvb => by
    have := letterAt_range (runTgt_letter (ws := W) f 0 vb hvb); simpa using this.2
  rw [List.filter_append, runTgt_zero_add, filter_map_shift_keep, List.map_append, List.map_map, List.map_map,
    List.filter_congr (p := keepP (newC (leafCount f) N₁ N₂)) (q := keepP N₁)
      (fun vb hvb => by simp only [keepP, newC_lt (hc vb hvb)])]
  rfl

theorem srcN_comp0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    srcN W (.comp f g) (newC (leafCount f) N₁ N₂) = srcN W f N₁ := by
  unfold srcN
  show ((runSrc W f 0).filter _).map _ = _
  have hc : ∀ vb ∈ runSrc W f 0, vb.1.1 < leafCount f := fun vb hvb => by
    have := letterAt_range (runSrc_letter (ws := W) f 0 vb hvb); simpa using this.2
  rw [List.filter_congr (p := keepP (newC (leafCount f) N₁ N₂)) (q := keepP N₁)
      (fun vb hvb => by simp only [keepP, newC_lt (hc vb hvb)])]

theorem srcN_tensor0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    srcN W (.tensor f g) (newC (leafCount f) N₁ N₂) = srcN W f N₁ ++ (srcN W g N₂).map (shiftL (leafCount f)) := by
  unfold srcN
  show ((runSrc W f 0 ++ runSrc W g (0 + leafCount f)).filter _).map _ = _
  have hc : ∀ vb ∈ runSrc W f 0, vb.1.1 < leafCount f := fun vb hvb => by
    have := letterAt_range (runSrc_letter (ws := W) f 0 vb hvb); simpa using this.2
  rw [List.filter_append, runSrc_zero_add, filter_map_shift_keep, List.map_append, List.map_map, List.map_map,
    List.filter_congr (p := keepP (newC (leafCount f) N₁ N₂)) (q := keepP N₁)
      (fun vb hvb => by simp only [keepP, newC_lt (hc vb hvb)])]
  rfl

theorem tgtN_lt {c : CExpr S} {N : ℕ × ℕ → Prop} {x : ℕ × ℕ} (h : x ∈ tgtN W c N) : x.1 < leafCount c := by
  unfold tgtN at h
  obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp h
  have := letterAt_range (runTgt_letter (ws := W) c 0 vb (List.mem_filter.mp hvb).1); simpa using this.2

theorem srcN_lt {c : CExpr S} {N : ℕ × ℕ → Prop} {x : ℕ × ℕ} (h : x ∈ srcN W c N) : x.1 < leafCount c := by
  unfold srcN at h
  obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp h
  have := letterAt_range (runSrc_letter (ws := W) c 0 vb (List.mem_filter.mp hvb).1); simpa using this.2

/-- The letters of a simulation away from the new letters are as many on both sides. -/
theorem RunSim.tgtN_length {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop}
    (h : RunSim W A B back NA NB) : (tgtN W A NA).length = (tgtN W B NB).length := by
  have := congrArg List.length h.tgt
  simpa [tgtN] using this

theorem RunSim.srcN_length {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop}
    (h : RunSim W A B back NA NB) : (srcN W A NA).length = (srcN W B NB).length := by
  have := congrArg List.length h.src
  simpa [srcN] using this

/-- **An entry of `l₁ ++ l₂.map (shiftL L)`** whose leaf is below `L` is an entry of `l₁`; one at or above `L`,
given that the entries of `l₁` lie below `L`, is an entry of `l₂` at the place moved back by its length. -/
theorem getElem?_append_shift {l₁ l₂ : List (ℕ × ℕ)} {L k : ℕ} {x : ℕ × ℕ} (h₁ : ∀ y ∈ l₁, y.1 < L)
    (h : (l₁ ++ l₂.map (shiftL L))[k]? = some x) :
    (x.1 < L ∧ l₁[k]? = some x) ∨ (L ≤ x.1 ∧ l₁.length ≤ k ∧ l₂[k - l₁.length]? = some (unshiftL L x)) := by
  by_cases hk : k < l₁.length
  · rw [List.getElem?_append_left hk] at h
    exact .inl ⟨h₁ x (List.mem_of_getElem? h), h⟩
  · rw [List.getElem?_append_right (by omega)] at h
    have hx := List.mem_of_getElem? h
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact .inr ⟨by simp [shiftL], by omega, getElem?_map_unshift h⟩

end Parts

end SymPlGH.Paper.Section14Record
