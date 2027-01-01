module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LiveSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The index slots of a coherent matrix-unit gauge of type Q on the matrix parts

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q the core of a coordinate of `A` is its tag together with its multiplicity
number, on the typed `X` and its dual its blocks and multiplicity number; with the row and
the column index and the live coordinates these are the data of the index slots at the cut
(`CutGaugeQ.hex_q`, `hinj_aq`, `hinj_xq`), whose units are the units of the gauge (`CutGaugeQ.h_lq`, `h_rq`): the row and
column slots of the matrix-unit calculation (`cutRow`, `cutCol`). Moving an index keeps the core, hence the bit, and
commutes with the partner of a coordinate, which keeps the block and the indices (`CutGaugeQ.descends_row`,
`descends_col`). So the slots descend to slots of the matrix parts of the bit coordinates of the gauge
(`CutGaugeQ.srow`, `scol`), and their units split with the identity on the bits (`CutGaugeQ.posSplit_row`,
`posSplit_col`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ Notation.GQ

namespace CutGaugeQ

variable (hQ : GQ) (hσ : Function.Injective σ')
include hQ

/-! ## The data of the index slots -/

include hσ in
/-- **The indices of a live coordinate take every pair of values beside its core at live coordinates** in a coherent
matrix-unit gauge of type Q: on `A` beside its tag and multiplicity number, on a typed `X` beside its blocks and
multiplicity number. -/
theorem hex_q : ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
    LiveQ _ l l' c = true → ∃ c' : R.Idx (.letter (someL σ' x)) l l', LiveQ _ l l' c' = true ∧
      FamQ _ l l' c' = FamQ _ l l' c ∧
      BlkQ _ l l' c' = BlkQ _ l l' c ∧ MultQ _ l l' c' = MultQ _ l l' c ∧ RowQ _ l l' c' = r ∧
      ColQ _ l l' c' = q := by
  rintro x (rfl | ⟨b, rfl⟩) l l' c r q hl
  · obtain ⟨c₁, h1, h2, h3, h4⟩ := hQ.rowsA l l' c r
    obtain ⟨c₂, h5, h6, h7, h8⟩ := hQ.colsA l l' c₁ q
    refine ⟨c₂, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mergeAX_A]
    · rw [h5, h6, h1, h2]
    · rw [h5, h1]
    · rw [h7, h3]
    · exact h8
  · have hlX : liveX b l l' c = true := by
      have e := hl
      rw [show LiveQ (letterX ρ σ' b) = liveX b from mergeAX_X ρ σ' _ _ _ hσ b] at e
      exact e
    obtain ⟨c₁, hl1, h1, h2, h3, h4⟩ := hQ.rowsX b l l' c r hlX
    obtain ⟨c₂, hl2, h5, h6, h7, h8⟩ := hQ.colsX b l l' c₁ q hl1
    refine ⟨c₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show LiveQ (letterX ρ σ' b) = liveX b from mergeAX_X ρ σ' _ _ _ hσ b]
      exact hl2
    · show FamQ (letterX ρ σ' b) l l' c₂ = FamQ (letterX ρ σ' b) l l' c
      rw [mergeAX_X ρ σ' _ _ _ hσ b]
    · show BlkQ (letterX ρ σ' b) l l' c₂ = BlkQ (letterX ρ σ' b) l l' c
      rw [mergeAX_X ρ σ' _ _ _ hσ b, h5, h1]
    · show MultQ (letterX ρ σ' b) l l' c₂ = MultQ (letterX ρ σ' b) l l' c
      rw [mergeAX_X ρ σ' _ _ _ hσ b]
      simp only [h8, h4]
    · show RowQ (letterX ρ σ' b) l l' c₂ = r
      rw [mergeAX_X ρ σ' _ _ _ hσ b, h6, h2]
    · show ColQ (letterX ρ σ' b) l l' c₂ = q
      rw [mergeAX_X ρ σ' _ _ _ hσ b, h7]

/-- **The tag, the multiplicity number and the indices determine a coordinate of `A`.** -/
theorem hinj_aq (l l' : J₀) (i j : R.Idx (.letter LA) l l') (hf : FamQ _ l l' i = FamQ _ l l' j)
    (hr : RowQ _ l l' i = RowQ _ l l' j) (hc : ColQ _ l l' i = ColQ _ l l' j) : i = j := by
  simp only [mergeAX_A, Option.some.injEq, Prod.mk.injEq] at hf hr hc
  exact hQ.injA l l' i j hf.1 hf.2 hr hc

include hσ in
/-- **The blocks, the indices and the multiplicity number determine a coordinate of a typed `X`.** -/
theorem hinj_xq (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (letterX ρ σ' b)) l l')
    (hb : BlkQ _ l l' i = BlkQ _ l l' j) (hr : RowQ _ l l' i = RowQ _ l l' j) (hc : ColQ _ l l' i = ColQ _ l l' j)
    (hm : MultQ _ l l' i = MultQ _ l l' j) : i = j := by
  rw [mergeAX_X ρ σ' _ _ _ hσ b] at hb hr hc hm
  exact hQ.injX b l l' i j hb hr hc (Fin.castSucc_injective _ hm)

include hσ in
/-- **The left units in a coherent matrix-unit gauge of type Q are the indicators of the moves of the row indices of the
live coordinates.** -/
theorem h_lq : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    (FibreGauge.ofLetters R V hQ.unitary).U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b *
        ((FibreGauge.ofLetters R V hQ.unitary).U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if LiveQ _ a b c = true ∧ (BlkQ _ a b c).1 = i ∧ RowQ _ a b c = s ∧
        LiveQ _ a b c' = true ∧ FamQ _ a b c' = FamQ _ a b c ∧ BlkQ _ a b c' = BlkQ _ a b c ∧
        MultQ _ a b c' = MultQ _ a b c ∧ ColQ _ a b c' = ColQ _ a b c ∧ RowQ _ a b c' = r then 1 else 0 := by
  rintro x (rfl | ⟨o, rfl⟩) i r s a b
  · show V LA a b * ML LA i r s a b * (V LA a b)ᴴ = _
    rw [hQ.leftA i r s a b]
    ext c' c
    simp only [Matrix.of_apply, mergeAX_A, Option.some.injEq, Prod.mk.injEq]
    refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨trivial, h1, h2, trivial, ⟨h3, h4⟩, by rw [h3], trivial, h6, h5⟩,
      fun ⟨_, h1, h2, _, ⟨h3, h4⟩, _, _, h6, h5⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩ rfl rfl
  · show V (letterX ρ σ' o) a b * ML (letterX ρ σ' o) i r s a b * (V (letterX ρ σ' o) a b)ᴴ = _
    rw [hQ.leftX o i r s a b]
    ext c' c
    simp only [Matrix.of_apply]
    rw [mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o,
      mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o]
    refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ =>
        ⟨l1, h1, h2, l2, rfl, h3, by rw [h6], h5, h4⟩,
      fun ⟨l1, h1, h2, l2, _, h3, h6, h5, h4⟩ => ⟨l1, h1, h2, l2, h3, h4, h5, Fin.castSucc_injective _ h6⟩⟩ rfl rfl

include hσ in
/-- **The right units in a coherent matrix-unit gauge of type Q are the indicators of the moves of the column indices of
the live coordinates.** -/
theorem h_rq : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    (FibreGauge.ofLetters R V hQ.unitary).U (.letter (someL σ' x)) a b * MR (someL σ' x) i r s a b *
        ((FibreGauge.ofLetters R V hQ.unitary).U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if LiveQ _ a b c = true ∧ (BlkQ _ a b c).2 = i ∧ ColQ _ a b c = r ∧
        LiveQ _ a b c' = true ∧ FamQ _ a b c' = FamQ _ a b c ∧ BlkQ _ a b c' = BlkQ _ a b c ∧
        MultQ _ a b c' = MultQ _ a b c ∧ RowQ _ a b c' = RowQ _ a b c ∧ ColQ _ a b c' = s then 1 else 0 := by
  rintro x (rfl | ⟨o, rfl⟩) i r s a b
  · show V LA a b * MR LA i r s a b * (V LA a b)ᴴ = _
    rw [hQ.rightA i r s a b]
    ext c' c
    simp only [Matrix.of_apply, mergeAX_A, Option.some.injEq, Prod.mk.injEq]
    refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨trivial, h1, h2, trivial, ⟨h3, h4⟩, by rw [h3], trivial, h5, h6⟩,
      fun ⟨_, h1, h2, _, ⟨h3, h4⟩, _, _, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩ rfl rfl
  · show V (letterX ρ σ' o) a b * MR (letterX ρ σ' o) i r s a b * (V (letterX ρ σ' o) a b)ᴴ = _
    rw [hQ.rightX o i r s a b]
    ext c' c
    simp only [Matrix.of_apply]
    rw [mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o,
      mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o]
    refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ =>
        ⟨l1, h1, h2, l2, rfl, h3, by rw [h6], h4, h5⟩,
      fun ⟨l1, h1, h2, l2, _, h3, h6, h4, h5⟩ => ⟨l1, h1, h2, l2, h3, h4, h5, Fin.castSucc_injective _ h6⟩⟩ rfl rfl

/-! ## The partners of the coordinates and the core -/

variable (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

include hσ in
/-- **The partner of a coordinate keeps its block and its indices.** -/
theorem tog_blk_idx (x : Fin T.letters) (hx : ActsT ρ x) (a b : J₀) (c : R.Idx (.letter (someL σ' x)) a b)
    (hl : LiveQ _ a b c = true) :
    BlkQ _ a b (hQ.togY σ' hlA2 hlX2 _ a b c) = BlkQ _ a b c ∧
      RowQ _ a b (hQ.togY σ' hlA2 hlX2 _ a b c) = RowQ _ a b c ∧
      ColQ _ a b (hQ.togY σ' hlA2 hlX2 _ a b c) = ColQ _ a b c := by
  rcases hx with rfl | ⟨o, rfl⟩
  · simp only [togY, mergeEnd_A, mergeAX_A]
    obtain ⟨h1, -, h3, h4⟩ := hQ.togA_spec hlA2 a b c
    exact ⟨by rw [h1], h3, h4⟩
  · have hl' : liveX o a b c = true := by
      rw [show LiveQ (letterX ρ σ' o) = liveX o from mergeAX_X ρ σ' _ _ _ hσ o] at hl
      exact hl
    simp only [togY, mergeEnd_X ρ σ' _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ]
    obtain ⟨-, h1, h3, h4, -⟩ := hQ.togX_spec hlX2 o a b c hl'
    exact ⟨h1, h3, h4⟩

include hσ in
/-- **The partners of coordinates of one core have one core.** -/
theorem tog_core (x : Fin T.letters) (hx : ActsT ρ x) (a b : J₀) (c c' : R.Idx (.letter (someL σ' x)) a b)
    (hl : LiveQ _ a b c = true) (hl' : LiveQ _ a b c' = true) (hf : FamQ _ a b c = FamQ _ a b c')
    (hm : MultQ _ a b c = MultQ _ a b c') :
    FamQ _ a b (hQ.togY σ' hlA2 hlX2 _ a b c) = FamQ _ a b (hQ.togY σ' hlA2 hlX2 _ a b c') ∧
      MultQ _ a b (hQ.togY σ' hlA2 hlX2 _ a b c) = MultQ _ a b (hQ.togY σ' hlA2 hlX2 _ a b c') := by
  rcases hx with rfl | ⟨o, rfl⟩
  · simp only [togY, mergeEnd_A, mergeAX_A, Option.some.injEq, Prod.mk.injEq, and_true] at hf ⊢
    obtain ⟨h1, h2, -, -⟩ := hQ.togA_spec hlA2 a b c
    obtain ⟨h1', h2', -, -⟩ := hQ.togA_spec hlA2 a b c'
    rw [h1, h2, h1', h2', hf.1, hf.2]
    exact ⟨rfl, rfl⟩
  · have e : ∀ c₀ : R.Idx (.letter (letterX ρ σ' o)) a b, LiveQ _ a b c₀ = true → liveX o a b c₀ = true := by
      intro c₀ h
      rw [show LiveQ (letterX ρ σ' o) = liveX o from mergeAX_X ρ σ' _ _ _ hσ o] at h
      exact h
    simp only [togY, mergeEnd_X ρ σ' _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ] at hm ⊢
    rw [(hQ.togX_spec hlX2 o a b c (e c hl)).2.2.2.2, (hQ.togX_spec hlX2 o a b c' (e c' hl')).2.2.2.2,
      Fin.castSucc_injective _ hm]
    exact ⟨trivial, rfl⟩

include hσ in
/-- **The bit of a coordinate is read off its core.** -/
theorem bit_core (x : Fin T.letters) (hx : ActsT ρ x) (a b : J₀) (c c' : R.Idx (.letter (someL σ' x)) a b)
    (hf : FamQ _ a b c = FamQ _ a b c') (hm : MultQ _ a b c = MultQ _ a b c') :
    bitY σ' (multA := multA) (multX := multX) (Mq := Mq) _ a b c =
      bitY σ' (multA := multA) (multX := multX) (Mq := Mq) _ a b c' := by
  rcases hx with rfl | ⟨o, rfl⟩
  · simp only [bitY, mergeAX_A, Option.some.injEq, Prod.mk.injEq] at hf ⊢
    exact hf.2
  · simp only [bitY, mergeAX_X ρ σ' _ _ _ hσ] at hm ⊢
    rw [Fin.castSucc_injective _ hm]

end CutGaugeQ

/-! ## The slots at the cut and their descent to the matrix parts -/

open scoped Notation.GG_2_strands Notation.CRow Notation.CCol Notation.CoreQ

set_option hygiene false in
local notation "RowTQ" => rowT P (FibreGauge.ofLetters R V hQ.unitary) σ' RowQ

set_option hygiene false in
local notation "ColTQ" => colT P (FibreGauge.ofLetters R V hQ.unitary) σ' ColQ

set_option hygiene false in
local notation "TG" x:max o:max => totEquiv P.fibre (someL σ') x (hQ.togT hlA2 hlX2 x (decK x o))

namespace CutGaugeQ

variable (hQ : GQ) (hσ : Function.Injective σ') (hlA2 : ∀ l m, lA l m * lA l m = 1)
  (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
include hQ

/-- The core of a total coordinate. -/
theorem coreQ_tot (x : Fin T.letters) (u : TotW P.fibre (.letter (someL σ' x))) :
    CoreQ x (totEquiv P.fibre (someL σ') x u) = (u.1, FamQ _ _ _ u.2, BlkQ _ _ _ u.2, MultQ _ _ _ u.2) :=
  coreT_tot P _ σ' _ _ _ x u

/-- The row of a total coordinate. -/
theorem rowQ_tot (x : Fin T.letters) (u : TotW P.fibre (.letter (someL σ' x))) :
    RowTQ x (totEquiv P.fibre (someL σ') x u) = RowQ _ _ _ u.2 :=
  rowT_tot P _ σ' _ x u

/-- The column of a total coordinate. -/
theorem colQ_tot (x : Fin T.letters) (u : TotW P.fibre (.letter (someL σ' x))) :
    ColTQ x (totEquiv P.fibre (someL σ') x u) = ColQ _ _ _ u.2 :=
  colT_tot P _ σ' _ x u

/-- A total coordinate is live iff its fibre index is live. -/
theorem liveK_tot (x : Fin T.letters) (u : TotW P.fibre (.letter (someL σ' x))) :
    LiveK (P := P) (liveX := liveX) x (totEquiv P.fibre (someL σ') x u) ↔ LiveQ _ _ _ u.2 = true := by
  unfold LiveK
  rw [decK, Equiv.symm_apply_apply]

/-- The toggle of a total coordinate. -/
theorem tog_tot (x : Fin T.letters) (u : TotW P.fibre (.letter (someL σ' x))) :
    TG x (totEquiv P.fibre (someL σ') x u) = totEquiv P.fibre (someL σ') x ⟨u.1, hQ.togY σ' hlA2 hlX2 _ _ _ u.2⟩ := by
  rw [decK, Equiv.symm_apply_apply]
  rfl

include hσ in
/-- **The partners of live coordinates of one core have one core.** -/
theorem coreQ_tog (x : Fin T.letters) (hx : ActsT ρ x) (o o' : Fin (pdim P.fibre (someL σ') x))
    (hl : LiveK (P := P) (liveX := liveX) x o) (hl' : LiveK (P := P) (liveX := liveX) x o')
    (hc : CoreQ x o = CoreQ x o') : CoreQ x (TG x o) = CoreQ x (TG x o') := by
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (totEquiv P.fibre (someL σ') x).surjective o
  obtain ⟨⟨⟨a', b'⟩, c'⟩, rfl⟩ := (totEquiv P.fibre (someL σ') x).surjective o'
  rw [hQ.liveK_tot] at hl hl'
  rw [hQ.coreQ_tot, hQ.coreQ_tot] at hc
  simp only [Prod.mk.injEq] at hc
  obtain ⟨⟨rfl, rfl⟩, hf, hb, hm⟩ := hc
  rw [hQ.tog_tot hlA2 hlX2, hQ.tog_tot hlA2 hlX2, hQ.coreQ_tot, hQ.coreQ_tot]
  obtain ⟨e1, e2⟩ := hQ.tog_core hσ hlA2 hlX2 x hx a b c c' hl hl' hf hm
  simp only [e1, e2, (hQ.tog_blk_idx hσ hlA2 hlX2 x hx a b c hl).1, (hQ.tog_blk_idx hσ hlA2 hlX2 x hx a b c' hl').1, hb]

include hσ in
/-- **The partner of a live coordinate keeps its blocks and its indices.** -/
theorem rowQ_tog (x : Fin T.letters) (hx : ActsT ρ x) (o : Fin (pdim P.fibre (someL σ') x))
    (hl : LiveK (P := P) (liveX := liveX) x o) :
    RowTQ x (TG x o) = RowTQ x o ∧ ColTQ x (TG x o) = ColTQ x o ∧ (CoreQ x (TG x o)).2.2.1 = (CoreQ x o).2.2.1 := by
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (totEquiv P.fibre (someL σ') x).surjective o
  rw [hQ.liveK_tot] at hl
  rw [hQ.tog_tot hlA2 hlX2, hQ.coreQ_tot, hQ.coreQ_tot, hQ.rowQ_tot, hQ.rowQ_tot, hQ.colQ_tot, hQ.colQ_tot]
  obtain ⟨e1, e2, e3⟩ := hQ.tog_blk_idx hσ hlA2 hlX2 x hx a b c hl
  exact ⟨e2, e3, e1⟩

include hσ in
/-- **The bit of a coordinate is read off its core.** -/
theorem bitK_core (x : Fin T.letters) (hx : ActsT ρ x) (o o' : Fin (pdim P.fibre (someL σ') x))
    (hc : CoreQ x o = CoreQ x o') :
    bitK (multA := multA) (multX := multX) (Mq := Mq) x o = bitK (multA := multA) (multX := multX) (Mq := Mq) x o' := by
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (totEquiv P.fibre (someL σ') x).surjective o
  obtain ⟨⟨⟨a', b'⟩, c'⟩, rfl⟩ := (totEquiv P.fibre (someL σ') x).surjective o'
  rw [hQ.coreQ_tot, hQ.coreQ_tot] at hc
  simp only [Prod.mk.injEq] at hc
  obtain ⟨⟨rfl, rfl⟩, hf, -, hm⟩ := hc
  unfold bitK
  rw [decK, decK, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hQ.bit_core hσ x hx a b c c' hf hm

open Classical

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC Notation.K₀ Notation.LK

include hσ in
/-- **The row slots descend to the matrix parts** of the bit coordinates of the gauge: moving the row index keeps the
core, hence the bit, and commutes with the partner of a coordinate, which keeps the blocks and the indices. -/
theorem descends_row (x : Fin T.letters) (h : ActsT ρ x) :
    IdxShift.Descends (CRow x h) (LK x) (liveSplit K₀ LK QC x) (fun _ => Iff.rfl) := by
  refine descends_ofTog K₀ LK (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
    (fun x t => bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1)
    (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
    (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) (CRow x h) (fun _ => Iff.rfl) (fun _ t r => ?_) (fun _ t r => ?_)
    (fun _ t => ?_)
  · exact hQ.bitK_core hσ x h _ _ (cutRow_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq
      (hQ.hinj_xq hσ) x h t.1 r)
  · apply Subtype.ext
    have hs := IdxShift.setL (CRow x h) (LK x) (fun _ => Iff.rfl) t r
    have e1 := hQ.rowQ_tog hσ hlA2 hlX2 x h _ (IdxShift.setL (CRow x h) (LK x) (fun _ => Iff.rfl) t r).2
    have e2 := hQ.rowQ_tog hσ hlA2 hlX2 x h _ t.2
    refine ((cutRow_eq_set_iff ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) x h
      _ _ r (hQ.togK hlA2 hlX2 hσ x t).2).2 ⟨(hQ.togK hlA2 hlX2 hσ x _).2, ⟨?_, ?_⟩, ?_⟩)
    · exact hQ.coreQ_tog hσ hlA2 hlX2 x h _ _ (IdxShift.setL (CRow x h) (LK x) (fun _ => Iff.rfl) t r).2 t.2
        (cutRow_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) x h t.1 r)
    · exact e1.2.1.trans ((cutRow_col_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq
        (hQ.hinj_xq hσ) x h t.1 r).trans e2.2.1.symm)
    · exact e1.1.trans ((CRow x h).idx_set t.1 r t.2)
  · have e2 := hQ.rowQ_tog hσ hlA2 hlX2 x h _ t.2
    exact ⟨congrArg Prod.fst e2.2.2, e2.1⟩

include hσ in
/-- **The column slots descend to the matrix parts** of the bit coordinates of the gauge. -/
theorem descends_col (x : Fin T.letters) (h : ActsT ρ x) :
    IdxShift.Descends (CCol x h) (LK x) (liveSplit K₀ LK QC x) (fun _ => Iff.rfl) := by
  refine descends_ofTog K₀ LK (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
    (fun x t => bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1)
    (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
    (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) (CCol x h) (fun _ => Iff.rfl) (fun _ t r => ?_) (fun _ t r => ?_)
    (fun _ t => ?_)
  · exact hQ.bitK_core hσ x h _ _ (cutCol_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq
      (hQ.hinj_xq hσ) x h t.1 r)
  · apply Subtype.ext
    have e1 := hQ.rowQ_tog hσ hlA2 hlX2 x h _ (IdxShift.setL (CCol x h) (LK x) (fun _ => Iff.rfl) t r).2
    have e2 := hQ.rowQ_tog hσ hlA2 hlX2 x h _ t.2
    refine ((cutCol_eq_set_iff ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) x h
      _ _ r (hQ.togK hlA2 hlX2 hσ x t).2).2 ⟨(hQ.togK hlA2 hlX2 hσ x _).2, ⟨?_, ?_⟩, ?_⟩)
    · exact hQ.coreQ_tog hσ hlA2 hlX2 x h _ _ (IdxShift.setL (CCol x h) (LK x) (fun _ => Iff.rfl) t r).2 t.2
        (cutCol_core_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) x h t.1 r)
    · exact e1.1.trans ((cutCol_row_set ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq
        (hQ.hinj_xq hσ) x h t.1 r).trans e2.1.symm)
    · exact e1.2.1.trans ((CCol x h).idx_set t.1 r t.2)
  · have e2 := hQ.rowQ_tog hσ hlA2 hlX2 x h _ t.2
    exact ⟨congrArg Prod.snd e2.2.2, e2.2.1⟩

/-- The bit zero of a letter. -/
def bit₀ (x : Fin T.letters) : Fin ((QC).μx x) :=
  ⟨0, by rw [qCoords_μx]; split <;> norm_num⟩

/-- **The row slots of the matrix parts** of the bit coordinates of a coherent matrix-unit gauge of type Q. -/
def srow : ∀ x, ActsT ρ x → IdxShift (Fin ((QC).dim₀ x)) Blk B :=
  descendSlots (K := K₀) (live := LK) (C := QC) (ActsT ρ) (fun x h => CRow x h) (fun _ _ _ => Iff.rfl)
    (hQ.descends_row hσ hlA2 hlX2) (hQ.bit₀ hσ hlA2 hlX2)

/-- **The column slots of the matrix parts** of the bit coordinates of a coherent matrix-unit gauge of type Q. -/
def scol : ∀ x, ActsT ρ x → IdxShift (Fin ((QC).dim₀ x)) Blk B :=
  descendSlots (K := K₀) (live := LK) (C := QC) (ActsT ρ) (fun x h => CCol x h) (fun _ _ _ => Iff.rfl)
    (hQ.descends_col hσ hlA2 hlX2) (hQ.bit₀ hσ hlA2 hlX2)

/-- **The units of the row slots at a position split with the identity on the bits.** -/
theorem posSplit_row (m : ℕ) (i : Blk) (r s : Fin B) :
    PosSplit (K := K₀) (live := LK) (C := QC) (PosFam.single m (letterOps (ActsT ρ) (fun x h => CRow x h) i r s))
      (PosFam.single m (letterOps (ActsT ρ) (hQ.srow hσ hlA2 hlX2) i r s)) (PosFam.single m 1) :=
  posSplit_letterOps (K := K₀) (live := LK) (C := QC) (ActsT ρ) (fun x h => CRow x h) (fun _ _ _ => Iff.rfl)
    (hQ.descends_row hσ hlA2 hlX2) (hQ.bit₀ hσ hlA2 hlX2) m i r s

/-- **The units of the column slots at a position split with the identity on the bits.** -/
theorem posSplit_col (m : ℕ) (i : Blk) (r s : Fin B) :
    PosSplit (K := K₀) (live := LK) (C := QC) (PosFam.single m (letterOps (ActsT ρ) (fun x h => CCol x h) i r s))
      (PosFam.single m (letterOps (ActsT ρ) (hQ.scol hσ hlA2 hlX2) i r s)) (PosFam.single m 1) :=
  posSplit_letterOps (K := K₀) (live := LK) (C := QC) (ActsT ρ) (fun x h => CCol x h) (fun _ _ _ => Iff.rfl)
    (hQ.descends_col hσ hlA2 hlX2) (hQ.bit₀ hσ hlA2 hlX2) m i r s

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
