module

public import SymPlGH.Statement.Classification
public import SymPlGH.Paper.NormalForm.TypesSheet
public import SymPlGH.Paper.Bits

/-!
# The vocabulary of the classification and the working definitions

Finite type by finitely many functions up to scalars, at distinct terminals and
over the algebraic numbers, is finite type by finitely many lines at repeated
terminals over any field of a presentation (`finiteType_iff_hasFiniteType`,
`finiteTypeBlock_iff_hasFiniteTypeBlock`). A matrix with twins given by pairs
`(a, k)` is a twinned Hadamard matrix given by a class map with fibres of one
size (`isTwinnedHadamard_iff`, `isTwinnedHadamardBlock_iff`). A presentation of
`double B` is the bipartite double of the block read off its own entries
(`eq_bipartiteDouble`). The block of a colour is the block of the support graph
(`blockOf_eq_supportBlock`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Structure (boolBit)
open SymPlGH.Paper (boolBit_decide boolBit_injective)

/-! ### Finitely many lines and finitely many functions -/

open Classical in
/-- A set of functions spans finitely many lines exactly when finitely many
functions have every member of the set as a scalar multiple. -/
theorem finite_span_image_iff {K X : Type} [Field K] (S : Set (X → K)) :
    ((fun T => Submodule.span K {T}) '' S).Finite ↔
      ∃ T : Finset (X → K), ∀ f ∈ S, ∃ g ∈ T, ∃ c : K, f = c • g := by
  constructor
  · intro hfin
    let gen : Submodule K (X → K) → (X → K) := fun ℓ =>
      if h : ∃ f ∈ S, Submodule.span K {f} = ℓ then h.choose else 0
    refine ⟨hfin.toFinset.image gen, fun f hf => ?_⟩
    have hex : ∃ f' ∈ S, Submodule.span K {f'} = Submodule.span K {f} := ⟨f, hf, rfl⟩
    refine ⟨gen (Submodule.span K {f}), Finset.mem_image_of_mem _ ?_, ?_⟩
    · exact hfin.mem_toFinset.2 ⟨f, hf, rfl⟩
    · have hg : gen (Submodule.span K {f}) = hex.choose := dite_eq_left hex
      have hspan := hex.choose_spec.2
      have hmem : f ∈ Submodule.span K {hex.choose} := by
        rw [hspan]
        exact Submodule.mem_span_singleton_self f
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      exact ⟨c, by rw [hg, hc]⟩
  · rintro ⟨T, hT⟩
    refine ((T.finite_toSet.image fun g => Submodule.span K {g}).insert ⊥).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, c, rfl⟩ := hT f hf
    by_cases hc : c = 0
    · left
      rw [hc, zero_smul]
      exact Submodule.span_singleton_eq_bot.2 rfl
    · right
      exact ⟨g, hg, (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) g).symm⟩

/-! ### Drawings -/

/-- A drawing of a gadget here is a drawing of a gadget of the working
definitions: the fields are the same. -/
def TerminalDrawing.toPaper {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}
    (d : SymPlGH.Classification.TerminalDrawing G) : SymPlGH.Paper.TerminalDrawing G where
  drawing := d.drawing
  terminal_axis := d.terminal_axis
  terminal_order := d.terminal_order
  inner_above := d.inner_above
  curve_above := d.curve_above

/-- The converse of `TerminalDrawing.toPaper`. -/
def TerminalDrawing.ofPaper {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}
    (d : SymPlGH.Paper.TerminalDrawing G) : SymPlGH.Classification.TerminalDrawing G where
  drawing := d.drawing
  terminal_axis := d.terminal_axis
  terminal_order := d.terminal_order
  inner_above := d.inner_above
  curve_above := d.curve_above

theorem nonempty_terminalDrawing_iff {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) :
    Nonempty (SymPlGH.Classification.TerminalDrawing G) ↔ Nonempty (SymPlGH.Paper.TerminalDrawing G) :=
  ⟨fun ⟨d⟩ => ⟨d.toPaper⟩, fun ⟨d⟩ => ⟨SymPlGH.Classification.TerminalDrawing.ofPaper d⟩⟩

/-! ### Finite type of a matrix -/

section Distinct

variable {K : Type} [Field K]

/-- Finite type of the working definitions is finiteness of the lines at
distinct terminals. -/
theorem paperFiniteType_iff_distinct {C : Type} [Fintype C] (M : Matrix C C K) :
    SymPlGH.Paper.FiniteType M ↔
      ∀ m, ((fun T => Submodule.span K {T}) '' SymPlGH.Paper.gadgetValues M m).Finite := by
  constructor
  · intro h m
    have := h m m id Function.surjective_id
    have hid : (SymPlGH.Paper.identifyTerminals (K := K) (D := C) (id : Fin m → Fin m)) = id :=
      funext fun T => SymPlGH.FiniteType.equalityPullback_id (K := K) (D := C) T
    rwa [hid, Set.image_id] at this
  · intro h n m occ _
    exact SymPlGH.finite_projectiveRay_image K
      (SymPlGH.FiniteType.equalityPullback (K := K) (D := C) occ) _ (h m)

/-- The same for bipartite blocks. -/
theorem paperFiniteTypeBlock_iff_distinct {L R : Type} [Fintype L] [Fintype R]
    (B : Matrix L R K) :
    SymPlGH.Paper.FiniteTypeBlock B ↔ ∀ m (word : Fin m → Fin 2),
      ((fun T => Submodule.span K {T}) '' SymPlGH.Paper.blockGadgetValues B word).Finite := by
  constructor
  · intro h m word
    have := h m m id Function.surjective_id word
    have hid : (SymPlGH.Paper.identifyTerminals (K := K) (D := L ⊕ R) (id : Fin m → Fin m)) =
        id := funext fun T => SymPlGH.FiniteType.equalityPullback_id (K := K) (D := L ⊕ R) T
    rwa [hid, Set.image_id] at this
  · intro h n m occ _ word
    exact SymPlGH.finite_projectiveRay_image K
      (SymPlGH.FiniteType.equalityPullback (K := K) (D := L ⊕ R) occ) _ (h m word)

end Distinct

theorem isGadgetValue_iff {C : Type} [Fintype C] (M : C → C → Qbar) (n : ℕ)
    (f : (Fin n → C) → Qbar) :
    IsGadgetValue M n f ↔ f ∈ SymPlGH.Paper.gadgetValues (Matrix.of M) n := by
  constructor
  · rintro ⟨V, E, _, _, G, d, rfl⟩
    exact ⟨V, E, _, _, G, (nonempty_terminalDrawing_iff G).1 d, rfl⟩
  · rintro ⟨V, E, _, _, G, d, rfl⟩
    exact ⟨V, E, _, _, G, (nonempty_terminalDrawing_iff G).2 d, rfl⟩

/-- **Finite type here is finite type of the working definitions**, over the
algebraic numbers. -/
theorem finiteType_iff_paper {C : Type} [Fintype C] (M : C → C → Qbar) :
    SymPlGH.Classification.FiniteType M ↔ SymPlGH.Paper.FiniteType (Matrix.of M) := by
  rw [paperFiniteType_iff_distinct]
  refine forall_congr' fun n => ?_
  rw [finite_span_image_iff]
  refine exists_congr fun S => forall_congr' fun f => ?_
  rw [isGadgetValue_iff]

/-- **Finite type of the matrix of a presentation** is finite type over the
field of the presentation. -/
theorem finiteType_iff_hasFiniteType {q : ℕ} (P : Presentation q) :
    SymPlGH.Classification.FiniteType P.denotation.table ↔ SymPlGH.Paper.HasFiniteType P := by
  rw [finiteType_iff_paper]
  exact SymPlGH.Paper.finiteType_map_iff (Matrix.of P.interaction.table) P.field.intoQbar

/-! ### Finite type of a bipartite block -/

theorem shore_eq_boolBit {L R : Type} (z : L ⊕ R) : SymPlGH.Paper.shore z = boolBit z.isRight := by
  cases z <;> rfl

theorem sumTable_eq_blockTable {L R : Type} (B : L → R → Qbar) (z w : L ⊕ R) :
    sumTable B z w = SymPlGH.Paper.blockTable (Matrix.of B) z w := by
  cases z <;> cases w <;> rfl

open Classical in
/-- The value of a gadget with sides is the value of the working definitions,
with the sides written in `Fin 2`. -/
theorem sidedGadgetValue_eq {L R V E : Type} [Fintype L] [Fintype R] [Fintype V] [Fintype E]
    {n : ℕ} (B : L → R → Qbar) (G : MultiGraph (Fin n ⊕ V) E) (side : Fin n ⊕ V → Bool) :
    sidedGadgetValue B G side =
      SymPlGH.Paper.blockGadgetValue (Matrix.of B) G (fun v => boolBit (side v)) := by
  funext x
  unfold sidedGadgetValue SymPlGH.Paper.blockGadgetValue
  rw [← Finset.sum_subtype (Finset.univ.filter fun f : Fin n ⊕ V → L ⊕ R =>
      ∀ v, SymPlGH.Paper.shore (f v) = boolBit (side v)) (fun f => by simp)
    (fun f => (∏ i, if f (.inl i) = x i then (1 : Qbar) else 0) *
      ∏ e, SymPlGH.Paper.blockTable (Matrix.of B) (f (G.src e)) (f (G.dst e))),
    Finset.sum_filter, ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    have hc : (∀ v, SymPlGH.Paper.shore
        ((Equiv.sumArrowEquivProdArrow _ _ _).symm (x, σ) v) = boolBit (side v)) ↔
        ∀ v, (Sum.elim x σ v).isRight = side v := by
      refine forall_congr' fun v => ?_
      rw [shore_eq_boolBit]
      exact boolBit_injective.eq_iff
    rw [if_congr hc rfl rfl]
    split_ifs
    · show _ = (∏ i, if Sum.elim x σ (.inl i) = x i then (1 : Qbar) else 0) *
        ∏ e, SymPlGH.Paper.blockTable (Matrix.of B) (Sum.elim x σ (G.src e))
          (Sum.elim x σ (G.dst e))
      simp only [Sum.elim_inl, ite_true, Finset.prod_const_one, one_mul]
      exact Finset.prod_congr rfl fun e _ => sumTable_eq_blockTable B _ _
    · rfl
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h0 : (∏ i, if (Equiv.sumArrowEquivProdArrow (Fin n) V (L ⊕ R)).symm (y, σ) (.inl i) = x i
        then (1 : Qbar) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [h0, zero_mul, ite_self]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem isSidedGadgetValue_iff {L R : Type} [Fintype L] [Fintype R] (B : L → R → Qbar) {n : ℕ}
    (sides : Fin n → Bool) (f : (Fin n → L ⊕ R) → Qbar) :
    IsSidedGadgetValue B sides f ↔
      f ∈ SymPlGH.Paper.blockGadgetValues (Matrix.of B) (fun i => boolBit (sides i)) := by
  constructor
  · rintro ⟨V, E, _, _, G, d, inner, rfl⟩
    refine ⟨V, E, ‹_›, ‹_›, G, (nonempty_terminalDrawing_iff G).1 d, fun v => boolBit (inner v), ?_⟩
    rw [sidedGadgetValue_eq]
    congr 1
    funext v
    cases v <;> rfl
  · rintro ⟨V, E, _, _, G, d, sort, rfl⟩
    refine ⟨V, E, ‹_›, ‹_›, G, (nonempty_terminalDrawing_iff G).2 d,
      fun v => decide (sort v = 1), ?_⟩
    rw [sidedGadgetValue_eq]
    congr 1
    funext v
    cases v
    · rfl
    · exact (boolBit_decide _).symm

/-- **Finite type of a bipartite block here is finite type of the working
definitions**, over the algebraic numbers. -/
theorem finiteTypeBlock_iff_paper {L R : Type} [Fintype L] [Fintype R] (B : L → R → Qbar) :
    SymPlGH.Classification.FiniteTypeBlock B ↔ SymPlGH.Paper.FiniteTypeBlock (Matrix.of B) := by
  rw [paperFiniteTypeBlock_iff_distinct]
  have key : ∀ n (sides : Fin n → Bool),
      (∃ S : Finset ((Fin n → L ⊕ R) → Qbar),
        ∀ f, IsSidedGadgetValue B sides f → ∃ g ∈ S, ∃ c : Qbar, f = c • g) ↔
      ((fun T => Submodule.span Qbar {T}) ''
        SymPlGH.Paper.blockGadgetValues (Matrix.of B) (fun i => boolBit (sides i))).Finite := by
    intro n sides
    rw [finite_span_image_iff]
    refine exists_congr fun S => forall_congr' fun f => ?_
    rw [isSidedGadgetValue_iff]
  constructor
  · intro h m word
    have hw : (fun i => boolBit (decide (word i = 1))) = word := funext fun i => boolBit_decide _
    have := (key m fun i => decide (word i = 1)).1 (h m _)
    rwa [hw] at this
  · intro h n sides
    exact (key n sides).2 (h n _)

/-- Finite type of a block over the field of a presentation is finite type of
its image in the algebraic numbers. -/
theorem finiteTypeBlock_iff_hasFiniteTypeBlock {l r : ℕ} (F : ExactFieldPresentation)
    (B₀ : Fin l → Fin r → F.K) :
    SymPlGH.Classification.FiniteTypeBlock (fun x y => F.intoQbar (B₀ x y)) ↔ SymPlGH.Paper.HasFiniteTypeBlock F B₀ := by
  rw [finiteTypeBlock_iff_paper]
  exact SymPlGH.Paper.finiteTypeBlock_map_iff (Matrix.of B₀) F.intoQbar

/-! ### The symmetric matrix of a block and the bipartite double -/

theorem double_castAdd_natAdd {l r : ℕ} (B : Fin l → Fin r → Qbar) (i : Fin l) (j : Fin r) :
    double B (Fin.castAdd r i) (Fin.natAdd l j) = B i j := by
  simp [double, sumTable]

theorem double_castAdd_castAdd {l r : ℕ} (B : Fin l → Fin r → Qbar) (i i' : Fin l) :
    double B (Fin.castAdd r i) (Fin.castAdd r i') = 0 := by
  simp [double, sumTable]

theorem double_natAdd_natAdd {l r : ℕ} (B : Fin l → Fin r → Qbar) (j j' : Fin r) :
    double B (Fin.natAdd l j) (Fin.natAdd l j') = 0 := by
  simp [double, sumTable]

/-- The block over the field of a presentation of `double B`, read off its
entries between a row and a column. -/
def blockOfDouble {l r : ℕ} (P : Presentation (l + r)) : Fin l → Fin r → P.field.K :=
  fun i j => P.interaction.table (Fin.castAdd r i) (Fin.natAdd l j)

theorem intoQbar_blockOfDouble {l r : ℕ} {B : Fin l → Fin r → Qbar} {P : Presentation (l + r)}
    (h : P.denotation.table = double B) :
    (fun i j => P.field.intoQbar (blockOfDouble P i j)) = B := by
  funext i j
  have := congrFun (congrFun h (Fin.castAdd r i)) (Fin.natAdd l j)
  rw [double_castAdd_natAdd] at this
  exact this

/-- **A presentation of `double B` is a bipartite double**: that of the block
read off its own entries. -/
theorem eq_bipartiteDouble {l r : ℕ} {B : Fin l → Fin r → Qbar} {P : Presentation (l + r)}
    (h : P.denotation.table = double B) :
    P = SymPlGH.Paper.bipartiteDouble P.field (blockOfDouble P) := by
  have zero : ∀ i j, P.field.intoQbar (P.interaction.table i j) = 0 →
      P.interaction.table i j = 0 := fun i j hz =>
    (map_eq_zero_iff P.field.intoQbar P.field.intoQbar.injective).1 hz
  have htab : ∀ i j, P.interaction.table i j = SymPlGH.Paper.blockTable
      (Matrix.of (blockOfDouble P)) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
    intro i j
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases u with
    | inl a =>
      cases w with
      | inl b =>
        refine zero _ _ ?_
        have := congrFun (congrFun h (Fin.castAdd r a)) (Fin.castAdd r b)
        rw [double_castAdd_castAdd] at this
        exact this
      | inr b => rfl
    | inr a =>
      cases w with
      | inl b => exact P.interaction.symmetric _ _
      | inr b =>
        refine zero _ _ ?_
        have := congrFun (congrFun h (Fin.natAdd l a)) (Fin.natAdd l b)
        rw [double_natAdd_natAdd] at this
        exact this
  obtain ⟨F, ⟨t, ht⟩⟩ := P
  simp only [SymPlGH.Paper.bipartiteDouble, Presentation.mk.injEq, heq_eq_eq, true_and]
  congr 1
  funext i j
  exact htab i j

/-! ### Twinned Hadamard matrices -/

/-- A class map with fibres of one size `t` numbers the colours as pairs of a
class and a number below `t`. -/
def fibreEquiv {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y) (t : ℕ)
    (h : ∀ k, Fintype.card {x // f x = k} = t) : X ≃ Y × Fin t :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun k => Fintype.equivFinOfCardEq (h k)).trans
      (Equiv.sigmaEquivProd Y (Fin t)))

theorem fibreEquiv_symm_class {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y) (t : ℕ)
    (h : ∀ k, Fintype.card {x // f x = k} = t) (p : Y × Fin t) :
    f ((fibreEquiv f t h).symm p) = p.1 :=
  ((Fintype.equivFinOfCardEq (h p.1)).symm p.2).2

/-- The pairs `(k, j)` with first coordinate `a` are as many as the `j`. -/
theorem card_fst_eq {m t : ℕ} {X : Type} [Fintype X] (c : X ≃ Fin m × Fin t) (a : Fin m) :
    Fintype.card {x // (c x).1 = a} = t := by
  rw [Fintype.card_congr (c.subtypeEquiv (p := fun x => (c x).1 = a) (q := fun p => p.1 = a)
    fun _ => Iff.rfl)]
  have e : {p : Fin m × Fin t // p.1 = a} ≃ Fin t :=
    { toFun := fun p => p.1.2
      invFun := fun j => ⟨(a, j), rfl⟩
      left_inv := fun ⟨⟨b, j⟩, hb⟩ => by subst hb; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- A matrix with twins given by pairs is a twinned Hadamard matrix of the
working definitions. -/
def Twinned.toPaper {q m : ℕ} {M : Fin q → Fin q → Qbar} {H : Fin m → Fin m → Qbar}
    (T : Twinned H M) (hm : 0 < m) (hH : IsHadamard H) (hsym : ∀ a b, H a b = H b a) :
    SymPlGH.Paper.TwinnedHadamard M where
  order := m
  order_pos := hm
  core := H
  core_hadamard := hH
  core_symmetric := hsym
  twinClass x := (T.colour x).1
  twinSize := T.twins
  twinSize_pos := T.twins_pos
  twinClass_card := card_fst_eq T.colour
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  phase x := T.phase (T.colour x).1 (T.colour x).2
  phase_root x := T.phase_root _ _
  entry x y := by
    have := T.entry (T.colour x).1 (T.colour x).2 (T.colour y).1 (T.colour y).2
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using this

/-- A twinned Hadamard matrix of the working definitions has twins given by
pairs. -/
def twinnedOfPaper {q : ℕ} {M : Fin q → Fin q → Qbar} (T : SymPlGH.Paper.TwinnedHadamard M) :
    Twinned T.core M where
  twins := T.twinSize
  twins_pos := T.twinSize_pos
  colour := fibreEquiv T.twinClass T.twinSize T.twinClass_card
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  phase a k := T.phase ((fibreEquiv T.twinClass T.twinSize T.twinClass_card).symm (a, k))
  phase_root a k := T.phase_root _
  entry a k a' k' := by
    rw [T.entry]
    simp only [fibreEquiv_symm_class T.twinClass T.twinSize T.twinClass_card]

/-- **Twinned Hadamard matrices**: here and in the working definitions. -/
theorem isTwinnedHadamard_iff {q : ℕ} (M : Fin q → Fin q → Qbar) :
    SymPlGH.Classification.IsTwinnedHadamard M ↔ Nonempty (SymPlGH.Paper.TwinnedHadamard M) := by
  constructor
  · rintro ⟨m, H, hm, hH, hsym, ⟨T⟩⟩
    exact ⟨T.toPaper hm hH hsym⟩
  · rintro ⟨T⟩
    exact ⟨T.order, T.core, T.order_pos, T.core_hadamard, T.core_symmetric, ⟨twinnedOfPaper T⟩⟩

/-- A rectangular matrix with twins given by pairs is a twinned Hadamard block
of the working definitions. -/
def TwinnedBlock.toPaper {l r m : ℕ} {B : Fin l → Fin r → Qbar} {H : Fin m → Fin m → Qbar}
    (T : TwinnedBlock H B) (hm : 0 < m) (hH : IsHadamard H) :
    SymPlGH.Paper.TwinnedHadamardBlock B where
  order := m
  order_pos := hm
  core := H
  core_hadamard := hH
  rowClass x := (T.rowColour x).1
  colClass y := (T.colColour y).1
  rowSize := T.rowTwins
  colSize := T.colTwins
  rowSize_pos := T.rowTwins_pos
  colSize_pos := T.colTwins_pos
  rowClass_card := card_fst_eq T.rowColour
  colClass_card := card_fst_eq T.colColour
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  rowPhase x := T.rowPhase (T.rowColour x).1 (T.rowColour x).2
  colPhase y := T.colPhase (T.colColour y).1 (T.colColour y).2
  rowPhase_root x := T.rowPhase_root _ _
  colPhase_root y := T.colPhase_root _ _
  entry x y := by
    have := T.entry (T.rowColour x).1 (T.rowColour x).2 (T.colColour y).1 (T.colColour y).2
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using this

/-- A twinned Hadamard block of the working definitions has twins given by
pairs. -/
def twinnedBlockOfPaper {l r : ℕ} {B : Fin l → Fin r → Qbar}
    (T : SymPlGH.Paper.TwinnedHadamardBlock B) : TwinnedBlock T.core B where
  rowTwins := T.rowSize
  colTwins := T.colSize
  rowTwins_pos := T.rowSize_pos
  colTwins_pos := T.colSize_pos
  rowColour := fibreEquiv T.rowClass T.rowSize T.rowClass_card
  colColour := fibreEquiv T.colClass T.colSize T.colClass_card
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  rowPhase a k := T.rowPhase ((fibreEquiv T.rowClass T.rowSize T.rowClass_card).symm (a, k))
  colPhase a k := T.colPhase ((fibreEquiv T.colClass T.colSize T.colClass_card).symm (a, k))
  rowPhase_root a k := T.rowPhase_root _
  colPhase_root a k := T.colPhase_root _
  entry a k a' k' := by
    rw [T.entry]
    simp only [fibreEquiv_symm_class T.rowClass T.rowSize T.rowClass_card,
      fibreEquiv_symm_class T.colClass T.colSize T.colClass_card]

/-- **Twinned Hadamard blocks**: here and in the working definitions. -/
theorem isTwinnedHadamardBlock_iff {l r : ℕ} (B : Fin l → Fin r → Qbar) :
    SymPlGH.Classification.IsTwinnedHadamardBlock B ↔ Nonempty (SymPlGH.Paper.TwinnedHadamardBlock B) := by
  constructor
  · rintro ⟨m, H, hm, hH, ⟨T⟩⟩
    exact ⟨T.toPaper hm hH⟩
  · rintro ⟨T⟩
    exact ⟨T.order, T.core, T.order_pos, T.core_hadamard, ⟨twinnedBlockOfPaper T⟩⟩

/-! ### Blocks -/

/-- **The block of a colour** is the block of the support graph, for a
symmetric matrix. -/
theorem blockOf_eq_supportBlock {X : Type} (M : X → X → Qbar) (hM : ∀ x y, M x y = M y x)
    (x : X) : blockOf M x = SymPlGH.Paper.supportBlock M x := by
  ext y
  change Relation.ReflTransGen _ x y ↔ (SymPlGH.Paper.supportAdjacency M).Reachable x y
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases hb : b = c
      · exact hb ▸ ih
      · exact ih.tail ⟨hb, Or.inl hbc⟩
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨_, h | h⟩ := hbc
      · exact ih.tail h
      · exact ih.tail (by rwa [hM])

end SymPlGH.Classification
