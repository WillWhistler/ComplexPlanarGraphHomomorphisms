module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegOps
public import SymPlGH.Evaluation.Frames.BlockBraid

/-!
# The exchange of two legs of a block opened by line merges

Theorem 13.16 (crossings extend to words by cabling. Interchanging disjoint crossings, the
braid relations and inverse cancellations give the permutation laws), Lemma 13.25 (exchange of slots), Lemma 13.28 (on
the free legs code COPY, symmetric exchanges and counit are used).

The crossing of the adjacent lines `i, i + 1` of a block (`slotCrossMat`: the code crossing `C` on the
coordinates of the two lines, the other lines unchanged) exchanges their legs (`lineTBO_cross`), when the
crossing is braided with the line merges (`LineMerges.Braided`) and keeps the sorts of the lines.
Composites of such crossings exchange any two legs (`lineMemberFrame_swap`): the permutations of the
legs realized by diagrams of members contain the adjacent transpositions and are closed under
composition. With the counit and the product of the codes on the last lines (`SlotLegOps`) these are the four
leg operations of the member frame (`lineMemberFrame_topLegOpsOf`). The merges need not commute.

For the slot readers `S` of a COPY family these are `slotTBO_cross`, `LegPermReach`, `legPermReach_one`,
`legPermReach_mul`, `legPermReach_adjacent`, `legPermReach_all`, `slotMemberFrame_swap` and
`slotMemberFrame_topLegOps`, the instances at `S.toLineMerges` (with the literal product and counit).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L)
  {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

section Lines

variable (S : LineMerges D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
  (C : Matrix (P × P) (P × P) ℂ)

/-- **The crossing of the adjacent lines `i, i + 1`** of a block: the code crossing `C` on their coordinates,
the other lines unchanged. -/
def slotCrossMat {p : ℕ} (τ : Fin (p + 2) → D.sorts) (i : Fin (p + 1)) :
    Matrix (SlotPB D sortP (T := T) (τ ∘ Equiv.swap i.castSucc i.succ)) (SlotPB D sortP (T := T) τ) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ a.2.1 = SlotReaders.crossLines b.2.1 i (a.2.1 i.castSucc) (a.2.1 i.succ)
    then C (a.2.1 i.castSucc, a.2.1 i.succ) (b.2.1 i.castSucc, b.2.1 i.succ) else 0

/-- The crossing keeps the sorts of the lines: the coordinate passing to the other line keeps its sort. -/
def CrossTyped : Prop :=
  ∀ a b a' b', C (b', a') (a, b) ≠ 0 → sortP b' = sortP b ∧ sortP a' = sortP a

/-- Crossing two adjacent lines of a typed tuple gives a tuple typed by the swapped sorts. -/
theorem crossLines_typed (hC : CrossTyped D sortP C) {p : ℕ} (τ : Fin (p + 2) → D.sorts) (i : Fin (p + 1))
    (x : TypedPoints D sortP τ) (b' a' : P)
    (h : C (b', a') (x.1 i.castSucc, x.1 i.succ) ≠ 0) :
    ∀ l, sortP (SlotReaders.crossLines x.1 i b' a' l) = (τ ∘ Equiv.swap i.castSucc i.succ) l := by
  obtain ⟨hb, ha⟩ := hC _ _ _ _ h
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  intro l
  simp only [SlotReaders.crossLines, Function.comp, Function.update_apply]
  by_cases hs : l = i.succ
  · subst hs
    simp only [ite_true, ha, x.2, Equiv.swap_apply_right]
  · by_cases hc : l = i.castSucc
    · subst hc
      simp only [hs, ite_false, ite_true, hb, x.2, Equiv.swap_apply_left]
    · simp only [hs, hc, ite_false, x.2]
      rw [Equiv.swap_apply_of_ne_of_ne hc hs]

/-- **Crossing two adjacent lines exchanges their legs** (Lemma 13.19): the opening at the
exchanged leg values. -/
theorem lineTBO_cross (hB : S.Braided C) (hC : CrossTyped D sortP C) {p : ℕ} (τ : Fin (p + 2) → D.sorts)
    (i : Fin (p + 1)) :
    lineTBO D S sortP slotOf ι (τ ∘ Equiv.swap i.castSucc i.succ) * slotCrossMat D sortP (T := T) C τ i =
      slotLegKernel D (τ ∘ Equiv.swap i.castSucc i.succ) τ
        (fun y x => if y = x ∘ Equiv.swap i.castSucc i.succ then 1 else 0) * lineTBO D S sortP slotOf ι τ := by
  classical
  ext ⟨r, y⟩ ⟨t, x⟩
  -- the right side: the leg tuple `y ∘ swap`
  have hy : ∀ l, (y.1 ∘ (Equiv.swap i.castSucc i.succ)) l ∈ slotLegs D (τ l) := by
    intro l
    have := y.2 ((Equiv.swap i.castSucc i.succ) l)
    simpa [Function.comp, Equiv.swap_apply_self] using this
  rw [Matrix.mul_apply (M := slotLegKernel D _ _ _), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ hr' => Finset.sum_eq_zero fun w _ => by
      simp [slotLegKernel, Ne.symm hr']) (by simp),
    Finset.sum_eq_single ⟨y.1 ∘ (Equiv.swap i.castSucc i.succ), hy⟩ (fun w _ hw => by
      have : ¬ y.1 = w.1 ∘ (Equiv.swap i.castSucc i.succ) := by
        intro e
        apply hw
        apply Subtype.ext
        funext l
        show w.1 l = y.1 ((Equiv.swap i.castSucc i.succ) l)
        rw [e]
        simp [Function.comp, Equiv.swap_apply_self]
      simp only [slotLegKernel, Matrix.of_apply, ite_true, this, ite_false, zero_mul]) (by simp)]
  have hyy : (y.1 ∘ (Equiv.swap i.castSucc i.succ)) ∘ (Equiv.swap i.castSucc i.succ) = y.1 := by
    funext l
    simp [Equiv.swap_apply_self]
  simp only [slotLegKernel, Matrix.of_apply, ite_true, hyy, one_mul, lineTBO_apply]
  have hjs : legSlots D slotOf τ ⟨y.1 ∘ (Equiv.swap i.castSucc i.succ), hy⟩ =
      legSlots D slotOf (τ ∘ (Equiv.swap i.castSucc i.succ)) y ∘ (Equiv.swap i.castSucc i.succ) := by
    funext l
    simp [legSlots, Function.comp]
  rw [hjs, ← S.lineProd_cross C hB i x.1]
  -- the left side: a sum over the crossed coordinates
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t (fun t' _ ht' => Finset.sum_eq_zero
    fun x' _ => by simp [slotCrossMat, ht']) (by simp)]
  simp only [slotCrossMat, Matrix.of_apply, true_and, lineTBO_apply, mul_ite, mul_zero]
  conv_rhs => rw [Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_product']
  have hcs : ∀ b' a', SlotReaders.crossLines x.1 i b' a' i.castSucc = b' := by
    intro b' a'
    simp only [SlotReaders.crossLines]
    rw [Function.update_of_ne Fin.castSucc_lt_succ.ne, Function.update_self]
  have hcu : ∀ b' a', SlotReaders.crossLines x.1 i b' a' i.succ = a' := by
    intro b' a'
    simp only [SlotReaders.crossLines, Function.update_self]
  refine Finset.sum_bij_ne_zero (fun x' _ _ => (x'.1 i.castSucc, x'.1 i.succ)) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro x₁ _ h₁ x₂ _ h₂ e
    simp only [Prod.mk.injEq] at e
    have c₁ : x₁.1 = SlotReaders.crossLines x.1 i (x₁.1 i.castSucc) (x₁.1 i.succ) := by
      by_contra hc; exact h₁ (by simp [hc])
    have c₂ : x₂.1 = SlotReaders.crossLines x.1 i (x₂.1 i.castSucc) (x₂.1 i.succ) := by
      by_contra hc; exact h₂ (by simp [hc])
    apply Subtype.ext
    rw [c₁, c₂, e.1, e.2]
  · rintro ⟨b', a'⟩ _ h
    have hC0 : C (b', a') (x.1 i.castSucc, x.1 i.succ) ≠ 0 := fun e => h (by simp [e])
    refine ⟨⟨SlotReaders.crossLines x.1 i b' a', crossLines_typed D sortP C hC τ i x b' a' hC0⟩,
      Finset.mem_univ _, ?_, ?_⟩
    · simp only [hcs, hcu, ite_true]
      rw [mul_comm]
      exact h
    · simp [hcs, hcu]
  · intro x' _ h
    have c : x'.1 = SlotReaders.crossLines x.1 i (x'.1 i.castSucc) (x'.1 i.succ) := by
      by_contra hc; exact h (by simp [hc])
    simp only [c.symm, ite_true]
    rw [mul_comm]

/-- The slot leg kernel of the identity permutation is the identity. -/
theorem slotLegKernel_one {p : ℕ} (τ : Fin p → D.sorts) :
    slotLegKernel D τ τ (fun y x => if y = x then 1 else 0) = 1 := by
  ext ⟨r, y⟩ ⟨r', y'⟩
  simp only [slotLegKernel, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : r = r'
  · subst h
    by_cases h' : y.1 = y'.1
    · have e : y = y' := Subtype.ext h'
      subst e
      simp
    · have e : ¬ y = y' := fun e => h' (congrArg Subtype.val e)
      simp [h', e]
  · simp [h]

/-- The slot leg kernels of permutations multiply as the permutations compose. -/
theorem slotLegKernel_mul {p : ℕ} (τ : Fin p → D.sorts) (π₁ π₂ : Equiv.Perm (Fin p)) :
    slotLegKernel D ((τ ∘ π₁) ∘ π₂) (τ ∘ π₁) (fun y x => if y = x ∘ π₂ then 1 else 0) *
        slotLegKernel D (τ ∘ π₁) τ (fun y x => if y = x ∘ π₁ then 1 else 0) =
      slotLegKernel D ((τ ∘ π₁) ∘ π₂) τ (fun y x => if y = x ∘ (π₁ * π₂) then 1 else 0) := by
  classical
  ext ⟨r, y⟩ ⟨r', x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r'' _ hr'' => Finset.sum_eq_zero fun w _ => by
      simp [slotLegKernel, Ne.symm hr'']) (by simp)]
  have hw : ∀ l, (x.1 ∘ π₁) l ∈ slotLegs D ((τ ∘ π₁) l) := fun l => x.2 (π₁ l)
  rw [Finset.sum_eq_single ⟨x.1 ∘ π₁, hw⟩ (fun w _ hw' => by
      have : ¬ w.1 = x.1 ∘ π₁ := fun e => hw' (Subtype.ext e)
      simp [slotLegKernel, this]) (by simp)]
  simp only [slotLegKernel, Matrix.of_apply, ite_true, Equiv.Perm.coe_mul]
  by_cases h : r = r'
  · subst h
    simp only [ite_true, mul_one]
    rfl
  · simp [h]

/-! ## Any exchange of legs from the adjacent crossings -/

variable (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MF" => lineMemberFrame D S sortP sortQ slotOf ι hι zero hslot typed Mem

/-- **The permutations of the legs realized by diagrams**: for every block of sorts `τ`, a diagram to the
block of sorts `τ ∘ π` whose opening is the opening of `τ` at the permuted leg values. -/
def LineLegPermReach {p : ℕ} (π : Equiv.Perm (Fin p)) : Prop :=
  ∀ τ : Fin p → D.sorts, ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord ((MF).toPhysical.top τ))
      ((MF).toPhysical.blockWord ((MF).toPhysical.top (τ ∘ π))),
    (MF).toPhysical.blockOpen ((MF).toPhysical.top (τ ∘ π)) * (MF).toPhysical.B.read' F =
      slotLegKernel D (τ ∘ π) τ (fun y x => if y = x ∘ π then 1 else 0) *
        (MF).toPhysical.blockOpen ((MF).toPhysical.top τ)

/-- The identity permutation of the line legs is reached. -/
theorem lineLegPermReach_one {p : ℕ} : LineLegPermReach D S sortP sortQ slotOf ι hι zero hslot typed Mem
    (1 : Equiv.Perm (Fin p)) := by
  intro τ
  refine ⟨.id _, ?_⟩
  have h := slotLegKernel_one D τ
  change lineBlockOpen D S sortP slotOf ι τ *
      (1 : Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) τ))) (Fin (Fintype.card (SlotPB D sortP (T := T) τ))) ℂ) =
    slotLegKernel D τ τ (fun y x => if y = x then 1 else 0) * lineBlockOpen D S sortP slotOf ι τ
  rw [h, Matrix.one_mul, Matrix.mul_one]

/-- Reached permutations of the line legs are closed under products. -/
theorem lineLegPermReach_mul {p : ℕ} {π₁ π₂ : Equiv.Perm (Fin p)}
    (h₁ : LineLegPermReach D S sortP sortQ slotOf ι hι zero hslot typed Mem π₁)
    (h₂ : LineLegPermReach D S sortP sortQ slotOf ι hι zero hslot typed Mem π₂) :
    LineLegPermReach D S sortP sortQ slotOf ι hι zero hslot typed Mem (π₁ * π₂) := by
  intro τ
  obtain ⟨F₁, e₁⟩ := h₁ τ
  obtain ⟨F₂, e₂⟩ := h₂ (τ ∘ π₁)
  refine ⟨.comp F₁ F₂, ?_⟩
  show (MF).toPhysical.blockOpen ((MF).toPhysical.top ((τ ∘ π₁) ∘ π₂)) *
      ((MF).toPhysical.B.read' F₂ * (MF).toPhysical.B.read' F₁) = _
  rw [← Matrix.mul_assoc, e₂, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc]
  exact congrArg (· * (MF).toPhysical.blockOpen ((MF).toPhysical.top τ)) (slotLegKernel_mul D τ π₁ π₂)

/-- **The crossing of two adjacent lines exchanges their legs** in the member frame, when it is a member. -/
theorem lineLegPermReach_adjacent (hB : S.Braided C) (hC : CrossTyped D sortP C) {q : ℕ}
    (mem : ∀ (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i)))
    (i : Fin (q + 1)) :
    LineLegPermReach D S sortP sortQ slotOf ι hι zero hslot typed Mem (Equiv.swap i.castSucc i.succ) := by
  intro τ
  refine ⟨(MF).gen _ (mem τ i), ?_⟩
  change lineBlockOpen D S sortP slotOf ι (τ ∘ Equiv.swap i.castSucc i.succ) *
      slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i) =
    slotLegKernel D (τ ∘ Equiv.swap i.castSucc i.succ) τ
      (fun y x => if y = x ∘ Equiv.swap i.castSucc i.succ then 1 else 0) * lineBlockOpen D S sortP slotOf ι τ
  rw [lineBlockOpen_mul_slotPBMat, mul_lineBlockOpen, lineTBO_cross D S sortP slotOf ι C hB hC τ i]

/-- **Every permutation of the legs is realized**, from the adjacent crossings. -/
theorem lineLegPermReach_all (hB : S.Braided C) (hC : CrossTyped D sortP C)
    (mem : ∀ {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i)))
    {p : ℕ} (π : Equiv.Perm (Fin p)) : LineLegPermReach D S sortP sortQ slotOf ι hι zero hslot typed Mem π := by
  match p, π with
  | 0, π =>
    have : π = 1 := Subsingleton.elim _ _
    rw [this]
    exact lineLegPermReach_one D S sortP sortQ slotOf ι hι zero hslot typed Mem
  | 1, π =>
    have : π = 1 := Subsingleton.elim _ _
    rw [this]
    exact lineLegPermReach_one D S sortP sortQ slotOf ι hι zero hslot typed Mem
  | q + 2, π =>
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin (q + 1) => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top π
    induction hπ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact lineLegPermReach_adjacent D S sortP sortQ slotOf ι C hι zero hslot typed Mem hB hC (mem (q := q)) i
    | one => exact lineLegPermReach_one D S sortP sortQ slotOf ι hι zero hslot typed Mem
    | mul x y _ _ hx hy => exact lineLegPermReach_mul D S sortP sortQ slotOf ι hι zero hslot typed Mem hx hy

/-- **The exchange of two legs** (the field `swap` of `TopLegOps`), from the adjacent crossings. -/
theorem lineMemberFrame_swap (hB : S.Braided C) (hC : CrossTyped D sortP C)
    (mem : ∀ {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i)))
    {p : ℕ} (τ : Fin p → D.sorts) (i j : Fin p) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord ((MF).toPhysical.top τ))
        ((MF).toPhysical.blockWord ((MF).toPhysical.top (τ ∘ Equiv.swap i j))),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top (τ ∘ Equiv.swap i j)) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top (τ ∘ Equiv.swap i j)))
          ((MF).toPhysical.blockSort ((MF).toPhysical.top τ))
          (fun y x => if y = x ∘ Equiv.swap i j then 1 else 0) * (MF).toPhysical.blockOpen ((MF).toPhysical.top τ) :=
  lineLegPermReach_all D S sortP sortQ slotOf ι C hι zero hslot typed Mem hB hC mem (Equiv.swap i j) τ

/-- **The four leg operations of the member frame opened by line merges** (`TopLegOps`, Section 13): the
code crossings braided with the merges and keeping the sorts, every slot of a sort carrying a leg value, the laws
of the merges of the codes with their product vanishing between sorts, and the crossings of adjacent lines, the
product of the code on the last two lines and the counit of the code on the last line members. -/
theorem lineMemberFrame_topLegOpsOf {m : Matrix P (P × P) ℂ} {η : P → ℂ} {κ : Matrix P P ℂ}
    (hL : S.FrobLaws m η κ) (hm : ∀ c a b, sortP c ≠ sortP a → m c (a, b) = 0)
    (hB : S.Braided C) (hC : CrossTyped D sortP C)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (sortQ j) ∧ slotOf u = j)
    (memCross : ∀ {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i)))
    (memMerge : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩)) (.letter (.inl ⟨p + 1, τ⟩))
        (slotPBMat D sortP τ (Fin.snoc τ (τ (Fin.last p))) (slotMergeMatOf D sortP (T := T) m τ)))
    (memCounit : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
        (slotPBMat D sortP (Fin.init τ) τ (slotCounitMatOf D sortP (T := T) η τ))) :
    TopLegOps (MF).toPhysical where
  rebracket β := lineMemberFrame_rebracket D S sortP sortQ slotOf ι hι zero hslot typed Mem β
  swap τ i j := lineMemberFrame_swap D S sortP sortQ slotOf ι C hι zero hslot typed Mem hB hC memCross τ i j
  merge τ := lineMemberFrame_mergeOf D S sortP sortQ slotOf ι hι zero hslot typed Mem hL hm τ (memMerge τ)
  counit τ := lineMemberFrame_counitOf D S sortP sortQ slotOf ι hι zero hslot typed Mem hL onto τ (memCounit τ)

end Lines

section Readers

variable (S : SlotReaders D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
  (C : Matrix (P × P) (P × P) ℂ)

variable (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MF" => slotMemberFrame D S sortP sortQ slotOf ι hι zero hslot typed Mem

/-- **The exchange of two legs** (the field `swap` of `TopLegOps`), from the adjacent crossings. -/
theorem slotMemberFrame_swap (hB : S.Braided C) (hC : CrossTyped D sortP C)
    (mem : ∀ {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i)))
    {p : ℕ} (τ : Fin p → D.sorts) (i j : Fin p) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord ((MF).toPhysical.top τ))
        ((MF).toPhysical.blockWord ((MF).toPhysical.top (τ ∘ Equiv.swap i j))),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top (τ ∘ Equiv.swap i j)) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top (τ ∘ Equiv.swap i j)))
          ((MF).toPhysical.blockSort ((MF).toPhysical.top τ))
          (fun y x => if y = x ∘ Equiv.swap i j then 1 else 0) * (MF).toPhysical.blockOpen ((MF).toPhysical.top τ) :=
  lineMemberFrame_swap D S.toLineMerges sortP sortQ slotOf ι C hι zero hslot typed Mem hB hC mem τ i j

/-- **The four leg operations of the member frame opened by slot readers** (`TopLegOps`, Section 13 and
Lemma 13.28): the code crossings braided with the slot readers and keeping the sorts, every slot of a sort
carrying a leg value, and the crossings of adjacent lines, the COPY product of the last two lines and
the counit of the last line members. -/
theorem slotMemberFrame_topLegOps (hB : S.Braided C) (hC : CrossTyped D sortP C)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (sortQ j) ∧ slotOf u = j)
    (memCross : ∀ {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ (slotCrossMat D sortP (T := T) C τ i)))
    (memMerge : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩)) (.letter (.inl ⟨p + 1, τ⟩))
        (slotPBMat D sortP τ (Fin.snoc τ (τ (Fin.last p))) (slotMergeMat D sortP (T := T) τ)))
    (memCounit : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
        (slotPBMat D sortP (Fin.init τ) τ (slotCounitMat D sortP (T := T) τ))) :
    TopLegOps (MF).toPhysical where
  rebracket β := slotMemberFrame_rebracket D S sortP sortQ slotOf ι hι zero hslot typed Mem β
  swap τ i j := slotMemberFrame_swap D S sortP sortQ slotOf ι C hι zero hslot typed Mem hB hC memCross τ i j
  merge τ := slotMemberFrame_merge D S sortP sortQ slotOf ι hι zero hslot typed Mem τ (memMerge τ)
  counit τ := slotMemberFrame_counit D S sortP sortQ slotOf ι hι zero hslot typed Mem onto τ (memCounit τ)

end Readers

end SymPlGH.Evaluation.Odd.Record
