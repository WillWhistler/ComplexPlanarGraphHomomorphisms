module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The bit coordinates of a coherent matrix-unit gauge of type Q

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q every coordinate of `A` has a partner, the coordinate of the same tag, row and
column and the other multiplicity number, and every live coordinate of the typed `X` or its dual one, of the same block,
row and column and the toggled multiplicity number (`CutGaugeQ.exists_partnerA`, `exists_partnerX`): the toggles are
involutions. The partners form an involution of the coordinates of the letters (`gaugeTog`) toggling the bit
(`gaugeBit`) and keeping the live coordinates (`gaugeLive`), so the live Kronecker coordinates of the fibre carry bit
coordinates (`CutGaugeQ.qCoords`): two bits on `A`, the typed `X` and its dual, one on the other letters.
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

/-- **An entry of the square of a matrix of zeros and units off a condition**: a row index with a nonzero diagonal entry
of the square has a column partner satisfying the condition. -/
theorem exists_of_sq_ne_zero {α : Type} [Fintype α] (C : α → α → Prop) [∀ a b, Decidable (C a b)] (s : α → α → ℂ)
    (c : α) (h : ((Matrix.of fun c' c => if C c' c then s c' c else 0) *
      (Matrix.of fun c' c => if C c' c then s c' c else 0)) c c ≠ 0) : ∃ c', C c' c := by
  rw [Matrix.mul_apply] at h
  obtain ⟨c', -, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨c', ?_⟩
  by_contra hn
  apply hc'
  simp only [of_apply, ite_eq_right hn, mul_zero]

/-- A conjugation by a unitary of a product is the product of the conjugations. -/
theorem conj_sq {α : Type} [Fintype α] [DecidableEq α] (U M : Matrix α α ℂ) (hU : Uᴴ * U = 1) :
    U * (M * M) * Uᴴ = (U * M * Uᴴ) * (U * M * Uᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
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

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)
include hQ

/-- **Every coordinate of `A` has a partner** of the same tag, row and column and the other multiplicity number, when
the left multiplication by the odd generator is an involution. -/
theorem exists_partnerA (hlA2 : ∀ l m, lA l m * lA l m = 1) (l m : J₀) (c : R.Idx (.letter LA) l m) :
    ∃ c', famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧ rowA l m c' = rowA l m c ∧
      colA l m c' = colA l m c := by
  classical
  have hsq := conj_sq (V LA l m) (lA l m) (hQ.unitary LA l m).1
  rw [hlA2, Matrix.mul_one, (hQ.unitary LA l m).2, hQ.leftQA] at hsq
  have h1 := congrFun (congrFun hsq c) c
  rw [one_apply_eq] at h1
  exact exists_of_sq_ne_zero (fun c' c => famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧
    rowA l m c' = rowA l m c ∧ colA l m c' = colA l m c) (fun _ _ => 1) c (by rw [← h1]; exact one_ne_zero)

/-- **Every live coordinate of the typed `X` or its dual has a live partner** of the same block, row and column and
the toggled multiplicity number, when the square of the left multiplication by the odd generator is the read
projection. -/
theorem exists_partnerX (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m) (b : Bool) (l m : J₀)
    (c : R.Idx (.letter (letterX ρ σ' b)) l m) (hc : liveX b l m c = true) :
    ∃ c', liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧
      colX b l m c' = colX b l m c ∧ multX b l m c' = Mq.tog (multX b l m c) := by
  classical
  have hsq := conj_sq (V (letterX ρ σ' b) l m) (lX b l m) (hQ.unitary _ l m).1
  rw [hlX2, hQ.projX, hQ.leftQX] at hsq
  have h1 := congrFun (congrFun hsq c) c
  rw [diagonal_apply_eq, ite_eq_left hc] at h1
  obtain ⟨c', hc'⟩ := exists_of_sq_ne_zero (fun c' c => liveX b l m c = true ∧ liveX b l m c' = true ∧
    blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧ colX b l m c' = colX b l m c ∧
    multX b l m c' = Mq.tog (multX b l m c)) (fun _ c => qSign Mq false b (multX b l m c)) c
    (by rw [← h1]; exact one_ne_zero)
  exact ⟨c', hc'.2⟩

end CutGaugeQ

section Merge

variable (ρ σ')

set_option hygiene false in
local notation "XT" => (letterX ρ σ' true)

set_option hygiene false in
local notation "XF" => (letterX ρ σ' false)

open Classical in
/-- **A map of the coordinates of `A` and of the typed `X` and its dual to themselves**, the identity on the other
letters. -/
def mergeEnd (fA : ∀ l m : J₀, R.Idx (.letter LA) l m → R.Idx (.letter LA) l m)
    (fX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → R.Idx (.letter (letterX ρ σ' b)) l m) :
    ∀ y (l m : J₀), R.Idx (.letter y) l m → R.Idx (.letter y) l m :=
  fun y => if hA : y = LA then by subst hA; exact fA
    else if hT : y = XT then by subst hT; exact fX true
    else if hF : y = XF then by subst hF; exact fX false
    else fun _ _ c => c

variable (fA : ∀ l m : J₀, R.Idx (.letter LA) l m → R.Idx (.letter LA) l m)
  (fX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → R.Idx (.letter (letterX ρ σ' b)) l m)

/-- The merged end family at the strand letter is `fA`. -/
theorem mergeEnd_A : mergeEnd ρ σ' fA fX LA = fA := by
  unfold mergeEnd
  exact dite_eq_left rfl

/-- The merged end family at the odd letter of orientation `b` is `fX b`. -/
theorem mergeEnd_X (hσ : Function.Injective σ') (b : Bool) : mergeEnd ρ σ' fA fX (letterX ρ σ' b) = fX b := by
  unfold mergeEnd
  cases b
  · rw [dite_eq_right (letterX_ne_A ρ σ' hσ false), dite_eq_right (letterX_false_ne_true ρ σ' hσ)]
    exact dite_eq_left rfl
  · rw [dite_eq_right (letterX_ne_A ρ σ' hσ true)]
    exact dite_eq_left rfl

/-- At a letter that is neither the strand nor an odd letter, the merged end family is the
    identity. -/
theorem mergeEnd_other {y : Option ι} (hA : y ≠ LA) (hT : y ≠ XT) (hF : y ≠ XF) :
    mergeEnd ρ σ' fA fX y = fun _ _ c => c := by
  unfold mergeEnd
  rw [dite_eq_right hA, dite_eq_right hT, dite_eq_right hF]

end Merge

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

/-- **The partner of a coordinate of `A`.** -/
def togA (l m : J₀) (c : R.Idx (.letter LA) l m) : R.Idx (.letter LA) l m :=
  Classical.choose (hQ.exists_partnerA hlA2 l m c)

open Classical in
/-- **The partner of a live coordinate of the typed `X` or its dual**, a dead coordinate kept. -/
def togX (b : Bool) (l m : J₀) (c : R.Idx (.letter (letterX ρ σ' b)) l m) : R.Idx (.letter (letterX ρ σ' b)) l m :=
  if h : liveX b l m c = true then Classical.choose (hQ.exists_partnerX hlX2 b l m c h) else c

/-- `x + 1 + 1 = x` in `Fin 2`. -/
theorem fin2_add_one_add_one (x : Fin 2) : x + 1 + 1 = x := by
  fin_cases x <;> rfl

/-- The toggle at the strand letter preserves the family and flips the multiplicity bit. -/
theorem togA_spec (l m : J₀) (c : R.Idx (.letter LA) l m) :
    famA l m (hQ.togA hlA2 l m c) = famA l m c ∧ multA l m (hQ.togA hlA2 l m c) = multA l m c + 1 ∧
      rowA l m (hQ.togA hlA2 l m c) = rowA l m c ∧ colA l m (hQ.togA hlA2 l m c) = colA l m c :=
  Classical.choose_spec (hQ.exists_partnerA hlA2 l m c)

/-- Toggling at the strand letter is an involution. -/
theorem togA_togA (l m : J₀) (c : R.Idx (.letter LA) l m) : hQ.togA hlA2 l m (hQ.togA hlA2 l m c) = c := by
  obtain ⟨f1, m1, r1, c1⟩ := hQ.togA_spec hlA2 l m c
  obtain ⟨f2, m2, r2, c2⟩ := hQ.togA_spec hlA2 l m (hQ.togA hlA2 l m c)
  refine hQ.injA l m _ _ (f2.trans f1) ?_ (r2.trans r1) (c2.trans c1)
  rw [m2, m1, fin2_add_one_add_one]

/-- The toggle at an odd letter preserves liveness and flips the bit. -/
theorem togX_spec (b : Bool) (l m : J₀) (c : R.Idx (.letter (letterX ρ σ' b)) l m) (hc : liveX b l m c = true) :
    liveX b l m (hQ.togX hlX2 b l m c) = true ∧ blkX b l m (hQ.togX hlX2 b l m c) = blkX b l m c ∧
      rowX b l m (hQ.togX hlX2 b l m c) = rowX b l m c ∧ colX b l m (hQ.togX hlX2 b l m c) = colX b l m c ∧
      multX b l m (hQ.togX hlX2 b l m c) = Mq.tog (multX b l m c) := by
  unfold togX
  rw [dite_eq_left hc]
  exact Classical.choose_spec (hQ.exists_partnerX hlX2 b l m c hc)

/-- Toggling at an odd letter is an involution on live indices. -/
theorem togX_togX (b : Bool) (l m : J₀) (c : R.Idx (.letter (letterX ρ σ' b)) l m) (hc : liveX b l m c = true) :
    hQ.togX hlX2 b l m (hQ.togX hlX2 b l m c) = c := by
  obtain ⟨h1, b1, r1, c1, m1⟩ := hQ.togX_spec hlX2 b l m c hc
  obtain ⟨-, b2, r2, c2, m2⟩ := hQ.togX_spec hlX2 b l m _ h1
  refine hQ.injX b l m _ _ (b2.trans b1) (r2.trans r1) (c2.trans c1) ?_
  rw [m2, m1, Mq.tog_tog]

variable (σ')

/-- The live coordinates of every letter: the live ones on the typed `X` and its dual, all on the others. -/
abbrev liveY : ∀ y (l m : J₀), R.Idx (.letter y) l m → Bool :=
  mergeAX ρ σ' (fun _ _ _ => true) liveX true

/-- The bit of a coordinate of every letter: the multiplicity number on `A`, the bit of the multiplicity number on the
typed `X` and its dual, zero on the others. -/
abbrev bitY : ∀ y (l m : J₀), R.Idx (.letter y) l m → Fin 2 :=
  mergeAX ρ σ' multA (fun b l m c => Mq.bit (multX b l m c)) 0

/-- The partner of a coordinate of every letter. -/
abbrev togY : ∀ y (l m : J₀), R.Idx (.letter y) l m → R.Idx (.letter y) l m :=
  mergeEnd ρ σ' (hQ.togA hlA2) (hQ.togX hlX2)

variable {σ'}

/-- The letters of type Q: `A`, the typed `X` and its dual. -/
def IsQY (y : Option ι) : Prop := y = LA ∨ y = letterX ρ σ' true ∨ y = letterX ρ σ' false

/-- Toggling preserves liveness. -/
theorem togY_live (hσ : Function.Injective σ') (y : Option ι) (l m : J₀) (c : R.Idx (.letter y) l m)
    (hc : liveY σ' (liveX := liveX) y l m c = true) :
    liveY σ' (liveX := liveX) y l m (hQ.togY σ' hlA2 hlX2 y l m c) = true := by
  by_cases hA : y = LA
  · subst hA
    simp only [liveY, mergeAX_A]
  by_cases hT : y = letterX ρ σ' true
  · subst hT
    simp only [liveY, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ] at hc ⊢
    exact (hQ.togX_spec hlX2 true l m c hc).1
  by_cases hF : y = letterX ρ σ' false
  · subst hF
    simp only [liveY, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ] at hc ⊢
    exact (hQ.togX_spec hlX2 false l m c hc).1
  · simp only [togY, mergeEnd_other ρ σ' _ _ hA hT hF]
    exact hc

/-- Toggling at a type Y letter is an involution. -/
theorem togY_togY (hσ : Function.Injective σ') {y : Option ι} (hy : IsQY (ρ := ρ) (σ' := σ') y) (l m : J₀)
    (c : R.Idx (.letter y) l m) (hc : liveY σ' (liveX := liveX) y l m c = true) :
    hQ.togY σ' hlA2 hlX2 y l m (hQ.togY σ' hlA2 hlX2 y l m c) = c := by
  rcases hy with rfl | rfl | rfl
  · simp only [togY, mergeEnd_A]
    exact hQ.togA_togA hlA2 l m c
  · simp only [liveY, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ] at hc ⊢
    exact hQ.togX_togX hlX2 true l m c hc
  · simp only [liveY, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ] at hc ⊢
    exact hQ.togX_togX hlX2 false l m c hc

/-- Toggling at a type Y letter flips the bit. -/
theorem bitY_togY (hσ : Function.Injective σ') {y : Option ι} (hy : IsQY (ρ := ρ) (σ' := σ') y) (l m : J₀)
    (c : R.Idx (.letter y) l m) (hc : liveY σ' (liveX := liveX) y l m c = true) :
    bitY σ' (multA := multA) (multX := multX) (Mq := Mq) y l m (hQ.togY σ' hlA2 hlX2 y l m c) =
      bitY σ' (multA := multA) (multX := multX) (Mq := Mq) y l m c + 1 := by
  rcases hy with rfl | rfl | rfl
  · simp only [bitY, togY, mergeAX_A, mergeEnd_A]
    exact (hQ.togA_spec hlA2 l m c).2.1
  · simp only [liveY, bitY, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ] at hc ⊢
    rw [(hQ.togX_spec hlX2 true l m c hc).2.2.2.2, Mq.bit_tog]
  · simp only [liveY, bitY, togY, mergeAX_X ρ σ' _ _ _ hσ, mergeEnd_X ρ σ' _ _ hσ] at hc ⊢
    rw [(hQ.togX_spec hlX2 false l m c hc).2.2.2.2, Mq.bit_tog]

/-- The coordinate of the fibre at a Kronecker coordinate of a letter. -/
abbrev decK (x : Fin T.letters) (t : Fin (pdim P.fibre (someL σ') x)) : TotW P.fibre (.letter (someL σ' x)) :=
  (totEquiv P.fibre (someL σ') x).symm t

/-- **The live Kronecker coordinates**: the live coordinates on the typed `X` and its dual, all on the other letters. -/
def LiveK (x : Fin T.letters) (t : Fin (pdim P.fibre (someL σ') x)) : Prop :=
  liveY σ' (liveX := liveX) (someL σ' x) (decK x t).1.1 (decK x t).1.2 (decK x t).2 = true

/-- The bit of a Kronecker coordinate. -/
def bitK (x : Fin T.letters) (t : Fin (pdim P.fibre (someL σ') x)) : Fin 2 :=
  bitY σ' (multA := multA) (multX := multX) (Mq := Mq) (someL σ' x) (decK x t).1.1 (decK x t).1.2 (decK x t).2

/-- The letters of type Q among the letters of the tables. -/
def qK (x : Fin T.letters) : Prop := IsQY (ρ := ρ) (σ' := σ') (someL σ' x)

/-- The partner of a coordinate of the fibre of a letter, at the same labels. -/
def togT (x : Fin T.letters) (s : TotW P.fibre (.letter (someL σ' x))) : TotW P.fibre (.letter (someL σ' x)) :=
  ⟨s.1, hQ.togY σ' hlA2 hlX2 (someL σ' x) s.1.1 s.1.2 s.2⟩

/-- **The partner of a live Kronecker coordinate.** -/
def togK (hσ : Function.Injective σ') (x : Fin T.letters) (t : {t // LiveK (P := P) (liveX := liveX) x t}) :
    {t // LiveK (P := P) (liveX := liveX) x t} :=
  ⟨totEquiv P.fibre (someL σ') x (hQ.togT hlA2 hlX2 x (decK x t.1)), by
    show liveY σ' (liveX := liveX) (someL σ' x) (decK x _).1.1 (decK x _).1.2 (decK x _).2 = true
    rw [decK, Equiv.symm_apply_apply]
    exact hQ.togY_live hlA2 hlX2 hσ _ _ _ _ t.2⟩

/-- Toggling twice is the identity. -/
theorem togK_togK (hσ : Function.Injective σ') (x : Fin T.letters) (hx : qK (ρ := ρ) (σ' := σ') x)
    (t : {t // LiveK (P := P) (liveX := liveX) x t}) :
    hQ.togK hlA2 hlX2 hσ x (hQ.togK hlA2 hlX2 hσ x t) = t := by
  apply Subtype.ext
  show totEquiv P.fibre (someL σ') x (hQ.togT hlA2 hlX2 x ((totEquiv P.fibre (someL σ') x).symm
    (totEquiv P.fibre (someL σ') x (hQ.togT hlA2 hlX2 x (decK x t.1))))) = t.1
  rw [Equiv.symm_apply_apply]
  have e : hQ.togT hlA2 hlX2 x (hQ.togT hlA2 hlX2 x (decK x t.1)) = decK x t.1 :=
    congrArg (Sigma.mk (decK x t.1).1) (hQ.togY_togY hlA2 hlX2 hσ hx _ _ _ t.2)
  rw [e, decK, Equiv.apply_symm_apply]

/-- Decoding commutes with toggling: the decoded coordinate of the toggle `togK` is the toggle
    `togT` of the decoded coordinate. -/
theorem decK_togK (hσ : Function.Injective σ') (x : Fin T.letters) (t : {t // LiveK (P := P) (liveX := liveX) x t}) :
    (totEquiv P.fibre (someL σ') x).symm (hQ.togK hlA2 hlX2 hσ x t).1 = hQ.togT hlA2 hlX2 x (decK x t.1) :=
  Equiv.symm_apply_apply _ _

/-- Toggling flips the bit. -/
theorem bitK_togK (hσ : Function.Injective σ') (x : Fin T.letters) (hx : qK (ρ := ρ) (σ' := σ') x)
    (t : {t // LiveK (P := P) (liveX := liveX) x t}) :
    bitK (multA := multA) (multX := multX) (Mq := Mq) x (hQ.togK hlA2 hlX2 hσ x t).1 =
      bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1 + 1 := by
  simp only [bitK, decK]
  rw [hQ.decK_togK hlA2 hlX2 hσ x t]
  exact hQ.bitY_togY hlA2 hlX2 hσ hx _ _ _ t.2

/-- Toggling preserves the labels. -/
theorem lab_togK (hσ : Function.Injective σ') (x : Fin T.letters) (t : {t // LiveK (P := P) (liveX := liveX) x t}) :
    (fullCoords P.fibre (someL σ')).lab x (hQ.togK hlA2 hlX2 hσ x t).1 = (fullCoords P.fibre (someL σ')).lab x t.1 := by
  show ((totEquiv P.fibre (someL σ') x).symm (totEquiv P.fibre (someL σ') x (hQ.togT hlA2 hlX2 x (decK x t.1)))).1 =
    (decK x t.1).1
  rw [Equiv.symm_apply_apply]
  rfl

open Classical in
/-- **The bit coordinates of a coherent matrix-unit gauge of type Q** on the live Kronecker coordinates of the fibre
(Lemma 17.27): on `A`, the
typed `X` and its dual a live coordinate is its partner of bit zero and its bit, on the other letters the coordinate
and the trivial bit. -/
def qCoords (hσ : Function.Injective σ') :
    QCoordsK (liveCoords (fullCoords P.fibre (someL σ')) (LiveK (P := P) (liveX := liveX))) :=
  qCoordsOfTog (fullCoords P.fibre (someL σ')) (LiveK (P := P) (liveX := liveX)) (qK (ρ := ρ) (σ' := σ'))
    (hQ.togK hlA2 hlX2 hσ) (fun x t => bitK (multA := multA) (multX := multX) (Mq := Mq) x t.1)
    (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
    (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t)

open Classical in
/-- **Two bits on `A`, the typed `X` and its dual, one on the other letters.** -/
theorem qCoords_μx (hσ : Function.Injective σ') (x : Fin T.letters) :
    (hQ.qCoords hlA2 hlX2 hσ).μx x = if qK (ρ := ρ) (σ' := σ') x then 2 else 1 := rfl

omit hQ in
/-- A compiled letter is of type Y iff it is the strand or an odd letter. -/
theorem isQY_letter_iff (hσ : Function.Injective σ') (z : CompiledLetter N) :
    IsQY (ρ := ρ) (σ' := σ') (someL σ' (ρ.letter z)) ↔ z = .even ∨ z = .odd true ∨ z = .odd false := by
  have inj : ∀ z z' : CompiledLetter N, someL σ' (ρ.letter z) = someL σ' (ρ.letter z') ↔ z = z' := fun z z' =>
    ⟨fun h => ρ.letter_injective (hσ (Option.some.inj h)), fun h => h ▸ rfl⟩
  unfold IsQY letterX
  simp only [inj]

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
