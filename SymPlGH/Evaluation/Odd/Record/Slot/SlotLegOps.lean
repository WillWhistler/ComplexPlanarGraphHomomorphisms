module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMemberFrame
public import SymPlGH.Evaluation.Odd.Record.PhysicalLegOps
public import SymPlGH.Evaluation.Frames.MergeLaws

/-!
# The code-line operations on the blocks of a member frame opened by line merges

Section 13 (a code `D` has an orthonormal basis with product `μ(e_i⊗e_j)=[i=j]e_i`, unit
`η=Σe_i`, and these maps are actual), Theorem 13.16 (a special dagger Frobenius algebra as a code), Lemma 13.19 (opened
points), Lemma 13.28 (on the free legs code COPY, symmetric exchanges and counit are used).

On the blocks opened by line merges (`lineBlockOpen`, `lineTBO`), two of the four leg operations of `TopLegOps`
are maps of the physical coordinates built from the structure of the codes, for line merges with the laws of the
merges of Frobenius codes (`LineMerges.FrobLaws`, with the product `m`, the unit `η` and the involution `κ` of
the codes in the line coordinates):

* the counit of the code on the last line (`slotCounitMatOf η`, the last line read by `η_c^*`) is the sum over
  the last leg value (`lineTBO_counitOf`): merged into all slots of its sort, a line gives its counit
  (`LineMerges.FrobLaws.sum_legs`), when every slot of the sort carries a leg value (`onto`);
* the product of the code on the last two lines (`slotMergeMatOf m`) is the merge of the last two legs
  (`lineTBO_mergeOf`): two lines merged into one slot merge their product
  (`LineMerges.FrobLaws.lineProd_mul_last`), the product vanishing between lines of distinct sorts.

`lineMemberFrame_rebracket`, `lineMemberFrame_counitOf`, `lineMemberFrame_mergeOf`: the corresponding fields of
`TopLegOps` for the member frame, given that the two maps are members.

For the slot readers `S` of a COPY family the two maps are the literal ones: the last point forgotten
(`slotCounitMat`, `slotCounitMat_eq`) and the last two points identified (`slotMergeMat`, `slotMergeMat_eq`).
The opening by slot readers (`slotTBO`) is the line form at `S.toLineMerges`, and `sum_legValues_z`,
`slotTBO_counit`, `slotTBO_merge`, `slotMemberFrame_rebracket`, `slotMemberFrame_counit` and
`slotMemberFrame_merge` are the instances at `SlotReaders.frobLaws`.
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

section Merges

variable (S : LineMerges D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)

/-- The opening of a block on typed lines at the slots of its legs. -/
abbrev lineTBO {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (D.Reg × TypedLegs (slotLegs D) τ) (SlotPB D sortP (T := T) τ) ℂ :=
  S.typedBlockOpen ι sortP τ (legSlots D slotOf τ)

/-- The entries of the line block opening are the products of the opened lines. -/
theorem lineTBO_apply {p : ℕ} (τ : Fin p → D.sorts) (r : D.Reg) (v : TypedLegs (slotLegs D) τ) (t : T)
    (x : TypedPoints D sortP τ) :
    lineTBO D S sortP slotOf ι τ (r, v) (t, x) = (S.lineProd x.1 (legSlots D slotOf τ v) * ιᴴ) r t :=
  rfl

/-- A literal map of the leg values, the identity on the regular summand. -/
def slotLegKernel {p p' : ℕ} (σ' : Fin p' → D.sorts) (σ : Fin p → D.sorts)
    (f : (Fin p' → Fin D.slotWidth) → (Fin p → Fin D.slotWidth) → ℂ) :
    Matrix (D.Reg × TypedLegs (slotLegs D) σ') (D.Reg × TypedLegs (slotLegs D) σ) ℂ :=
  Matrix.of fun r r' => if r.1 = r'.1 then f r.2.1 r'.2.1 else 0

/-! ## The counit of the last line -/

/-- **The counit of the last line**: the last point forgotten. -/
def slotCounitMat {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    Matrix (SlotPB D sortP (T := T) (Fin.init τ)) (SlotPB D sortP (T := T) τ) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ a.2.1 = Fin.init b.2.1 then 1 else 0

/-- **The counit of the code on the last line**: the last line read by the counit `η_c^*`. -/
def slotCounitMatOf (η : P → ℂ) {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    Matrix (SlotPB D sortP (T := T) (Fin.init τ)) (SlotPB D sortP (T := T) τ) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ a.2.1 = Fin.init b.2.1 then star (η (b.2.1 (Fin.last p))) else 0

/-- The last point forgotten is the counit of COPY on the last line. -/
theorem slotCounitMat_eq {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    slotCounitMat D sortP (T := T) τ = slotCounitMatOf D sortP (T := T) (fun _ => 1) τ := by
  ext a b
  simp only [slotCounitMat, slotCounitMatOf, Matrix.of_apply, star_one]

/-- The initial lines of a typed block are typed for the initial sorts. -/
def TypedPoints.init {p : ℕ} {τ : Fin (p + 1) → D.sorts} (x : TypedPoints D sortP τ) :
    TypedPoints D sortP (Fin.init τ) :=
  ⟨Fin.init x.1, fun l => x.2 l.castSucc⟩

/-- **The counit of the code on the last line is the sum over the last leg value.** -/
theorem lineTBO_counitOf {m : Matrix P (P × P) ℂ} {η : P → ℂ} {κ : Matrix P P ℂ} (hL : S.FrobLaws m η κ)
    (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
    (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (sortQ j) ∧ slotOf u = j) {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    lineTBO D S sortP slotOf ι (Fin.init τ) * slotCounitMatOf D sortP (T := T) η τ =
      slotLegKernel D (Fin.init τ) τ (fun y x => if y = Fin.init x then 1 else 0) *
        lineTBO D S sortP slotOf ι τ := by
  classical
  ext ⟨r, y⟩ ⟨t, x⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (t, TypedPoints.init D sortP x)]
  rotate_left
  · rintro ⟨t', x'⟩ _ h
    have : ¬ (t' = t ∧ x'.1 = Fin.init x.1) := by
      rintro ⟨rfl, e⟩
      exact h (by rw [Prod.mk.injEq]; exact ⟨rfl, Subtype.ext e⟩)
    simp [slotCounitMatOf, this]
  · simp
  simp only [slotCounitMatOf, Matrix.of_apply, TypedPoints.init, and_self, ite_true]
  rw [lineTBO_apply]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r (fun r' _ hr' => Finset.sum_eq_zero fun w _ => by
    simp [slotLegKernel, Ne.symm hr']) (by simp)]
  simp only [slotLegKernel, Matrix.of_apply, ite_true, lineTBO_apply, ite_mul, one_mul, zero_mul]
  -- the sum over the leg tuples extending `y`
  have hsplit : ∀ w : TypedLegs (slotLegs D) τ, y.1 = Fin.init w.1 →
      S.lineProd x.1 (legSlots D slotOf τ w) =
        S.z (x.1 (Fin.last p)) (slotOf (w.1 (Fin.last p))) * S.lineProd (Fin.init x.1)
          (legSlots D slotOf (Fin.init τ) y) := by
    intro w hw
    rw [S.lineProd_snoc]
    congr 2
    funext l
    simp [legSlots, hw, Fin.init]
  have hsum : ∑ w : TypedLegs (slotLegs D) τ, (if y.1 = Fin.init w.1 then
      (S.lineProd x.1 (legSlots D slotOf τ w) * ιᴴ) r t else 0) =
      ∑ u ∈ slotLegs D (τ (Fin.last p)),
        (S.z (x.1 (Fin.last p)) (slotOf u) * S.lineProd (Fin.init x.1) (legSlots D slotOf (Fin.init τ) y) *
          ιᴴ) r t := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun w _ => w.1 (Fin.last p)) (fun w _ => w.2 (Fin.last p)) ?_ ?_ ?_
    · intro w hw w' hw' e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
      apply Subtype.ext
      rw [← Fin.snoc_init_self w.1, ← Fin.snoc_init_self w'.1, ← hw, ← hw', e]
    · intro u hu
      refine ⟨⟨Fin.snoc (α := fun _ => Fin D.slotWidth) y.1 u, fun l => ?_⟩, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) l
        · simpa using hu
        · simp only [Fin.snoc_castSucc]
          exact y.2 i
      · simp
      · simp
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hsplit w hw]
  rw [hsum, ← Matrix.sum_apply]
  have e : ∑ u ∈ slotLegs D (τ (Fin.last p)), S.z (x.1 (Fin.last p)) (slotOf u) *
      S.lineProd (Fin.init x.1) (legSlots D slotOf (Fin.init τ) y) * ιᴴ =
      (∑ u ∈ slotLegs D (τ (Fin.last p)), S.z (x.1 (Fin.last p)) (slotOf u)) *
      S.lineProd (Fin.init x.1) (legSlots D slotOf (Fin.init τ) y) * ιᴴ := by
    rw [Finset.sum_mul, Matrix.sum_mul]
  rw [e, hL.sum_legs sortP sortQ (slotLegs D) slotOf zero hslot typed onto _ _ (x.2 (Fin.last p)),
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-! ## The product of the last two lines -/

/-- **The COPY product of the last two lines**: the last two points identified. -/
def slotMergeMat {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    Matrix (SlotPB D sortP (T := T) τ) (SlotPB D sortP (T := T) (Fin.snoc τ (τ (Fin.last p)))) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ Fin.snoc a.2.1 (a.2.1 (Fin.last p)) = b.2.1 then 1 else 0

/-- **The product of the code on the last two lines**: the last two lines multiplied into one. -/
def slotMergeMatOf (m : Matrix P (P × P) ℂ) {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    Matrix (SlotPB D sortP (T := T) τ) (SlotPB D sortP (T := T) (Fin.snoc τ (τ (Fin.last p)))) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ Fin.init a.2.1 = Fin.init (Fin.init b.2.1) then
    m (a.2.1 (Fin.last p)) (b.2.1 (Fin.last p).castSucc, b.2.1 (Fin.last (p + 1))) else 0

/-- A block of `p + 2` lines is the block of `p + 1` lines with its last line repeated exactly when its first
`p` lines are those of the shorter block and its last two lines are the last line of the shorter block. -/
theorem snoc_self_last_eq_iff {α : Type} {p : ℕ} (A : Fin (p + 1) → α) (B : Fin (p + 2) → α) :
    Fin.snoc A (A (Fin.last p)) = B ↔
      Fin.init A = Fin.init (Fin.init B) ∧ B (Fin.last p).castSucc = A (Fin.last p) ∧
        B (Fin.last (p + 1)) = A (Fin.last p) := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.init_snoc]
    · rw [Fin.snoc_castSucc]
    · rw [Fin.snoc_last]
  · rintro ⟨h1, h2, h3⟩
    have hB : Fin.init B = A := by
      rw [← Fin.snoc_init_self (Fin.init B), ← Fin.snoc_init_self A, ← h1]
      congr 1
    rw [← Fin.snoc_init_self B, hB, h3]

/-- The last two points identified is the product of COPY on the last two lines. -/
theorem slotMergeMat_eq {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    slotMergeMat D sortP (T := T) τ = slotMergeMatOf D sortP (T := T) (copyLineMul P) τ := by
  ext a b
  simp only [slotMergeMat, slotMergeMatOf, copyLineMul, Matrix.of_apply, snoc_self_last_eq_iff, ← and_assoc,
    ite_and]

/-- The lines of a block of `p + 2` lines, the first `p` lines with a given line appended, at the slots of a
block of `p + 1` legs whose last two legs are one slot. -/
theorem lineProd_snoc_snoc_eq {p : ℕ} (x : Fin (p + 2) → P) (js : Fin (p + 1) → Q) :
    S.lineProd x (Fin.snoc js (js (Fin.last p))) =
      S.lineProd (Fin.snoc (Fin.snoc (Fin.init (Fin.init x)) (x (Fin.last p).castSucc)) (x (Fin.last (p + 1))) :
          Fin (p + 2) → P)
        (Fin.snoc (Fin.snoc (Fin.init js) (js (Fin.last p))) (js (Fin.last p)) : Fin (p + 2) → Q) := by
  congr 1
  · rw [show x (Fin.last p).castSucc = Fin.init x (Fin.last p) from rfl, Fin.snoc_init_self, Fin.snoc_init_self]
  · rw [Fin.snoc_init_self]

/-- The COPY product vanishes between points of distinct sorts. -/
theorem copyLineMul_eq_zero_of_sort {σ : Type} (sortP : P → σ) (c a b : P) (h : sortP c ≠ sortP a) :
    copyLineMul P c (a, b) = 0 := by
  simp only [copyLineMul, Matrix.of_apply]
  rw [ite_eq_right]
  rintro ⟨rfl, -⟩
  exact h rfl

/-- **The product of the code on the last two lines is the merge of the last two legs**, for a product that
vanishes between lines of distinct sorts. -/
theorem lineTBO_mergeOf {m : Matrix P (P × P) ℂ} {η : P → ℂ} {κ : Matrix P P ℂ} (hL : S.FrobLaws m η κ)
    (hm : ∀ c a b, sortP c ≠ sortP a → m c (a, b) = 0) {p : ℕ} (τ : Fin (p + 1) → D.sorts) :
    lineTBO D S sortP slotOf ι τ * slotMergeMatOf D sortP (T := T) m τ =
      slotLegKernel D τ (Fin.snoc τ (τ (Fin.last p))) (fun y x => if x = Fin.snoc y (y (Fin.last p)) then 1 else 0) *
        lineTBO D S sortP slotOf ι (Fin.snoc τ (τ (Fin.last p))) := by
  classical
  ext ⟨r, y⟩ ⟨t, x⟩
  -- the right side: one leg tuple
  have hy : ∀ l, Fin.snoc (α := fun _ => Fin D.slotWidth) y.1 (y.1 (Fin.last p)) l ∈
      slotLegs D (Fin.snoc (α := fun _ => D.sorts) τ (τ (Fin.last p)) l) := by
    intro l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simpa using y.2 (Fin.last p)
    · simpa using y.2 i
  rw [Matrix.mul_apply (M := slotLegKernel D _ _ _), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ hr' => Finset.sum_eq_zero fun w _ => by
      simp [slotLegKernel, Ne.symm hr']) (by simp),
    Finset.sum_eq_single ⟨Fin.snoc (α := fun _ => Fin D.slotWidth) y.1 (y.1 (Fin.last p)), hy⟩ (fun w _ hw => by
      have : ¬ w.1 = Fin.snoc (α := fun _ => Fin D.slotWidth) y.1 (y.1 (Fin.last p)) := fun e => hw (Subtype.ext e)
      simp [slotLegKernel, this]) (by simp)]
  simp only [slotLegKernel, Matrix.of_apply, ite_true, one_mul, lineTBO_apply]
  -- the merges of the last two lines into the slot of the last leg
  have hjs : legSlots D slotOf (Fin.snoc τ (τ (Fin.last p)))
      ⟨Fin.snoc (α := fun _ => Fin D.slotWidth) y.1 (y.1 (Fin.last p)), hy⟩ =
      Fin.snoc (legSlots D slotOf τ y) (legSlots D slotOf τ y (Fin.last p)) := by
    funext l
    refine Fin.lastCases ?_ (fun i => ?_) l <;> simp [legSlots]
  rw [hjs, lineProd_snoc_snoc_eq, hL.lineProd_mul_last]
  simp only [Fin.snoc_init_self]
  rw [Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  -- the right side: the lines of the sort of the last leg
  have hsa : sortP (x.1 (Fin.last p).castSucc) = τ (Fin.last p) := by
    have := x.2 (Fin.last p).castSucc
    simpa using this
  have hRHS : ∑ c, m c (x.1 (Fin.last p).castSucc, x.1 (Fin.last (p + 1))) *
      (S.lineProd (Fin.snoc (Fin.init (Fin.init x.1)) c) (legSlots D slotOf τ y) * ιᴴ) r t =
      ∑ c ∈ Finset.univ.filter (fun c => sortP c = τ (Fin.last p)),
        m c (x.1 (Fin.last p).castSucc, x.1 (Fin.last (p + 1))) *
          (S.lineProd (Fin.snoc (Fin.init (Fin.init x.1)) c) (legSlots D slotOf τ y) * ιᴴ) r t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rfl
    · rw [hm c _ _ (by rw [hsa]; exact hc), zero_mul]
  rw [hRHS]
  -- the left side: the typed blocks extending the first lines
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t (fun t' _ ht' => Finset.sum_eq_zero
    fun x' _ => by simp [slotMergeMatOf, ht']) (by simp)]
  simp only [slotMergeMatOf, Matrix.of_apply, true_and, lineTBO_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x' _ => x'.1 (Fin.last p)) ?_ ?_ ?_ ?_
  · intro x' _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact x'.2 (Fin.last p)
  · intro x' hx' x'' hx'' e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' hx''
    apply Subtype.ext
    rw [← Fin.snoc_init_self x'.1, ← Fin.snoc_init_self x''.1, hx', hx'', e]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨⟨Fin.snoc (α := fun _ => P) (Fin.init (Fin.init x.1)) c, fun l => ?_⟩, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) l
      · simpa using hc
      · simp only [Fin.snoc_castSucc]
        have := x.2 i.castSucc.castSucc
        simpa [Fin.init] using this
    · simp
    · simp
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [mul_comm]
    congr 3
    rw [← hx', Fin.snoc_init_self]

end Merges

/-! ## The leg operations of the member frame -/

section Frame

variable (S : LineMerges D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
  (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

/-- The member frame opened by line merges. -/
local notation "MF" => lineMemberFrame D S sortP sortQ slotOf ι hι zero hslot typed Mem

/-- A physical matrix between two blocks, read on the numbered coordinates. -/
abbrev slotPBMat {p p' : ℕ} (τ' : Fin p' → D.sorts) (τ : Fin p → D.sorts)
    (M : Matrix (SlotPB D sortP (T := T) τ') (SlotPB D sortP (T := T) τ) ℂ) :
    Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) τ'))) (Fin (Fintype.card (SlotPB D sortP (T := T) τ))) ℂ :=
  M.submatrix (slotPB D sortP τ') (slotPB D sortP τ)

/-- The line block opening times the slot block matrix is the opening times `M`, reindexed. -/
theorem lineBlockOpen_mul_slotPBMat {p p' : ℕ} (τ' : Fin p' → D.sorts) (τ : Fin p → D.sorts)
    (M : Matrix (SlotPB D sortP (T := T) τ') (SlotPB D sortP (T := T) τ) ℂ) :
    lineBlockOpen D S sortP slotOf ι τ' * slotPBMat D sortP τ' τ M =
      (lineTBO D S sortP slotOf ι τ' * M).submatrix id (slotPB D sortP τ) :=
  submatrix_mul_equiv _ _ _ _ _

/-- `M` times the line block opening is the reindexed product. -/
theorem mul_lineBlockOpen {p : ℕ} (τ : Fin p → D.sorts) {X' : Type}
    (K : Matrix X' (D.Reg × TypedLegs (slotLegs D) τ) ℂ) :
    K * lineBlockOpen D S sortP slotOf ι τ = (K * lineTBO D S sortP slotOf ι τ).submatrix id (slotPB D sortP τ) := by
  have := submatrix_mul_equiv K (lineTBO D S sortP slotOf ι τ) id (Equiv.refl _) (slotPB D sortP τ)
  simp only [Equiv.coe_refl, submatrix_id_id] at this
  exact this

/-- **Any block to the top block of its sorts** (every block is a top block): the identity. -/
theorem lineMemberFrame_rebracket {p : ℕ} (β : (MF).toPhysical.Block p) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord β)
        ((MF).toPhysical.blockWord ((MF).toPhysical.top ((MF).toPhysical.blockSort β))),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top ((MF).toPhysical.blockSort β)) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top ((MF).toPhysical.blockSort β)))
          ((MF).toPhysical.blockSort β) (fun y x => if y = x then 1 else 0) * (MF).toPhysical.blockOpen β := by
  refine ⟨.id _, ?_⟩
  have hK : (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top ((MF).toPhysical.blockSort β)))
      ((MF).toPhysical.blockSort β) (fun y x => if y = x then 1 else 0) = 1 := by
    ext ⟨r, y⟩ ⟨r', y'⟩
    simp only [PhysicalFrame.legKernel, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : r = r'
    · subst h
      by_cases h' : y.1 = y'.1
      · have e : y = y' := Subtype.ext h'
        subst e
        simp
      · have e : ¬ y = y' := fun e => h' (congrArg Subtype.val e)
        simp [h', e]
    · simp [h]
  rw [hK, Matrix.one_mul]
  exact Matrix.mul_one _

/-- **The counit of the code on the last line** (Section 13), when it is a member. -/
theorem lineMemberFrame_counitOf {m : Matrix P (P × P) ℂ} {η : P → ℂ} {κ : Matrix P P ℂ}
    (hL : S.FrobLaws m η κ) (onto : ∀ j, ∃ u, u ∈ slotLegs D (sortQ j) ∧ slotOf u = j)
    {p : ℕ} (τ : Fin (p + 1) → D.sorts)
    (mem : Mem (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
      (slotPBMat D sortP (Fin.init τ) τ (slotCounitMatOf D sortP (T := T) η τ))) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord ((MF).toPhysical.top τ))
        ((MF).toPhysical.blockWord ((MF).toPhysical.top (Fin.init τ))),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top (Fin.init τ)) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top (Fin.init τ)))
          ((MF).toPhysical.blockSort ((MF).toPhysical.top τ))
          (fun y x => if y = Fin.init x then 1 else 0) * (MF).toPhysical.blockOpen ((MF).toPhysical.top τ) := by
  refine ⟨(MF).gen _ mem, ?_⟩
  change lineBlockOpen D S sortP slotOf ι (Fin.init τ) *
      slotPBMat D sortP (Fin.init τ) τ (slotCounitMatOf D sortP (T := T) η τ) =
    slotLegKernel D (Fin.init τ) τ (fun y x => if y = Fin.init x then 1 else 0) * lineBlockOpen D S sortP slotOf ι τ
  rw [lineBlockOpen_mul_slotPBMat, mul_lineBlockOpen,
    lineTBO_counitOf D S sortP sortQ slotOf ι hL zero hslot typed onto τ]

/-- **The product of the code on the last two lines** (Section 13), when it is a member. -/
theorem lineMemberFrame_mergeOf {m : Matrix P (P × P) ℂ} {η : P → ℂ} {κ : Matrix P P ℂ}
    (hL : S.FrobLaws m η κ) (hm : ∀ c a b, sortP c ≠ sortP a → m c (a, b) = 0) {p : ℕ} (τ : Fin (p + 1) → D.sorts)
    (mem : Mem (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩)) (.letter (.inl ⟨p + 1, τ⟩))
      (slotPBMat D sortP τ (Fin.snoc τ (τ (Fin.last p))) (slotMergeMatOf D sortP (T := T) m τ))) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord ((MF).toPhysical.top (Fin.snoc τ (τ (Fin.last p)))))
        ((MF).toPhysical.blockWord ((MF).toPhysical.top τ)),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top τ) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top τ))
          ((MF).toPhysical.blockSort ((MF).toPhysical.top (Fin.snoc τ (τ (Fin.last p)))))
          (fun y x => if x = Fin.snoc y (y (Fin.last p)) then 1 else 0) *
          (MF).toPhysical.blockOpen ((MF).toPhysical.top (Fin.snoc τ (τ (Fin.last p)))) := by
  refine ⟨(MF).gen _ mem, ?_⟩
  change lineBlockOpen D S sortP slotOf ι τ *
      slotPBMat D sortP τ (Fin.snoc τ (τ (Fin.last p))) (slotMergeMatOf D sortP (T := T) m τ) =
    slotLegKernel D τ (Fin.snoc τ (τ (Fin.last p))) (fun y x => if x = Fin.snoc y (y (Fin.last p)) then 1 else 0) *
      lineBlockOpen D S sortP slotOf ι (Fin.snoc τ (τ (Fin.last p)))
  rw [lineBlockOpen_mul_slotPBMat, mul_lineBlockOpen, lineTBO_mergeOf D S sortP slotOf ι hL hm]

end Frame

/-! ## The slot readers of a COPY family -/

section Copy

variable (S : SlotReaders D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)

variable (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

/-- The member frame opened by slot readers. -/
local notation "MF" => slotMemberFrame D S sortP sortQ slotOf ι hι zero hslot typed Mem

/-- **Any block to the top block of its sorts** (every block is a top block): the identity. -/
theorem slotMemberFrame_rebracket {p : ℕ} (β : (MF).toPhysical.Block p) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord β)
        ((MF).toPhysical.blockWord ((MF).toPhysical.top ((MF).toPhysical.blockSort β))),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top ((MF).toPhysical.blockSort β)) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top ((MF).toPhysical.blockSort β)))
          ((MF).toPhysical.blockSort β) (fun y x => if y = x then 1 else 0) * (MF).toPhysical.blockOpen β :=
  lineMemberFrame_rebracket D S.toLineMerges sortP sortQ slotOf ι hι zero hslot typed Mem β

/-- **The counit of the last line** (Section 13), when it is a member. -/
theorem slotMemberFrame_counit (onto : ∀ j, ∃ u, u ∈ slotLegs D (sortQ j) ∧ slotOf u = j)
    {p : ℕ} (τ : Fin (p + 1) → D.sorts)
    (mem : Mem (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
      (slotPBMat D sortP (Fin.init τ) τ (slotCounitMat D sortP (T := T) τ))) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord ((MF).toPhysical.top τ))
        ((MF).toPhysical.blockWord ((MF).toPhysical.top (Fin.init τ))),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top (Fin.init τ)) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top (Fin.init τ)))
          ((MF).toPhysical.blockSort ((MF).toPhysical.top τ))
          (fun y x => if y = Fin.init x then 1 else 0) * (MF).toPhysical.blockOpen ((MF).toPhysical.top τ) := by
  rw [slotCounitMat_eq] at mem
  exact lineMemberFrame_counitOf D S.toLineMerges sortP sortQ slotOf ι hι zero hslot typed Mem S.frobLaws onto τ
    mem

/-- **The COPY product of the last two lines** (Section 13), when it is a member. -/
theorem slotMemberFrame_merge {p : ℕ} (τ : Fin (p + 1) → D.sorts)
    (mem : Mem (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩)) (.letter (.inl ⟨p + 1, τ⟩))
      (slotPBMat D sortP τ (Fin.snoc τ (τ (Fin.last p))) (slotMergeMat D sortP (T := T) τ))) :
    ∃ F : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.blockWord ((MF).toPhysical.top (Fin.snoc τ (τ (Fin.last p)))))
        ((MF).toPhysical.blockWord ((MF).toPhysical.top τ)),
      (MF).toPhysical.blockOpen ((MF).toPhysical.top τ) * (MF).toPhysical.B.read' F =
        (MF).toPhysical.legKernel ((MF).toPhysical.blockSort ((MF).toPhysical.top τ))
          ((MF).toPhysical.blockSort ((MF).toPhysical.top (Fin.snoc τ (τ (Fin.last p)))))
          (fun y x => if x = Fin.snoc y (y (Fin.last p)) then 1 else 0) *
          (MF).toPhysical.blockOpen ((MF).toPhysical.top (Fin.snoc τ (τ (Fin.last p)))) := by
  rw [slotMergeMat_eq] at mem
  exact lineMemberFrame_mergeOf D S.toLineMerges sortP sortQ slotOf ι hι zero hslot typed Mem S.frobLaws
    (copyLineMul_eq_zero_of_sort sortP) τ mem

end Copy

end SymPlGH.Evaluation.Odd.Record
