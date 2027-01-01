module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLabelMoves
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyRead

/-!
# Shaped inputs moved by a slot permutation (Section 15, the form at every cut)

A slot permutation `g` moves a shaped input by conjugating each of its slot labels by `g` and moving
the reader slot of each reader by `g` (`ShapedInput.moved`); its word, tree state and cap system are
kept. The moves form an action of the slot permutations. The gate, being read at every position and
the domain of the images of the inputs with natural letter caps at the datum with the wire adjoined
are kept by the moves:

* `ShapedInput.isRead_moved`: the tree state is kept, so being read at every position is kept;
* `ShapedInput.gate_moved`: the top label of a moved part is the conjugate of its top label;
* `wembInput_moved`: the image of a moved input is the moved image;
* `wembLetterDom_moved`: the domain of the images of the inputs with natural letter caps is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open Bend (castExpr)

variable {L : ExactFieldPresentation}

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- Moving the labels commutes with a cast of the words. -/
theorem Labels.mapL_castExpr (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a))
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (c : Labels G readers e = Labels G readers (castExpr hu hv e)) (ℓ : Labels G readers e) :
    Labels.mapL φ ψ (castExpr hu hv e) (cast c ℓ) = cast c (Labels.mapL φ ψ e ℓ) := by
  subst hu hv
  rfl

end Expr

namespace VerificationInput

variable {R : RecordDatum L}

/-- **The top label of an expression with moved labels is the conjugate of its top label.** -/
theorem topLabel_movedLabels (g : R.Perms) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      R.topLabel e (movedLabels g e ℓ) = g * R.topLabel e ℓ * g⁻¹
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp _ _, _ => rfl
  | _, _, .tensor _ _, _ => rfl

/-- **The labels moved by the unit are kept.** -/
theorem movedLabels_one : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), movedLabels (1 : R.Perms) e ℓ = ℓ
  | _, _, .coupon _, h => by show 1 * h * 1⁻¹ = h; simp
  | _, _, .id _, h => by show 1 * h * 1⁻¹ = h; simp
  | _, _, .read a, ℓ => by
    show (1 * ℓ.1 * 1⁻¹, R.readerAct 1 a ℓ.2) = ℓ
    rw [R.readerAct_one]; simp
  | _, _, .comp f g, ℓ => by
    show (1 * ℓ.1 * 1⁻¹, movedLabels 1 f ℓ.2.1, movedLabels 1 g ℓ.2.2) = ℓ
    rw [movedLabels_one f, movedLabels_one g]; simp
  | _, _, .tensor f g, ℓ => by
    show (1 * ℓ.1 * 1⁻¹, movedLabels 1 f ℓ.2.1, movedLabels 1 g ℓ.2.2) = ℓ
    rw [movedLabels_one f, movedLabels_one g]; simp

/-- **Moving the labels by `g` and then by `g'` is moving them by `g' g`.** -/
theorem movedLabels_movedLabels (g g' : R.Perms) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e),
    movedLabels g' e (movedLabels g e ℓ) = movedLabels (g' * g) e ℓ
  | _, _, .coupon _, h => by show g' * (g * h * g⁻¹) * g'⁻¹ = g' * g * h * (g' * g)⁻¹; simp [mul_assoc]
  | _, _, .id _, h => by show g' * (g * h * g⁻¹) * g'⁻¹ = g' * g * h * (g' * g)⁻¹; simp [mul_assoc]
  | _, _, .read a, ℓ => by
    show (g' * (g * ℓ.1 * g⁻¹) * g'⁻¹, R.readerAct g' a (R.readerAct g a ℓ.2)) =
      (g' * g * ℓ.1 * (g' * g)⁻¹, R.readerAct (g' * g) a ℓ.2)
    rw [R.readerAct_mul]; simp [mul_assoc]
  | _, _, .comp f f', ℓ => by
    show (g' * (g * ℓ.1 * g⁻¹) * g'⁻¹, movedLabels g' f (movedLabels g f ℓ.2.1),
      movedLabels g' f' (movedLabels g f' ℓ.2.2)) = (g' * g * ℓ.1 * (g' * g)⁻¹, _, _)
    rw [movedLabels_movedLabels g g' f, movedLabels_movedLabels g g' f']
    exact Prod.ext (by simp [mul_assoc]) rfl
  | _, _, .tensor f f', ℓ => by
    show (g' * (g * ℓ.1 * g⁻¹) * g'⁻¹, movedLabels g' f (movedLabels g f ℓ.2.1),
      movedLabels g' f' (movedLabels g f' ℓ.2.2)) = (g' * g * ℓ.1 * (g' * g)⁻¹, _, _)
    rw [movedLabels_movedLabels g g' f, movedLabels_movedLabels g g' f']
    exact Prod.ext (by simp [mul_assoc]) rfl

end VerificationInput

open VerificationInput (movedLabels)

namespace ShapedInput

variable {R : RecordDatum L}

/-- **A shaped input moved by a slot permutation**: the same word, tree state and cap system, the root
label and every slot label conjugated by `g`, the reader slot of every reader moved by `g`. -/
def moved (g : R.Perms) (x : ShapedInput R) : ShapedInput R where
  word := x.word
  tree := x.tree
  caps := x.caps
  isTree := x.isTree
  isCaps := x.isCaps
  rootLabel := g * x.rootLabel * g⁻¹
  treeLabels := movedLabels g x.tree x.treeLabels
  capLabels := movedLabels g x.caps x.capLabels

@[simp] theorem moved_word (g : R.Perms) (x : ShapedInput R) : (x.moved g).word = x.word := rfl

@[simp] theorem moved_tree (g : R.Perms) (x : ShapedInput R) : (x.moved g).tree = x.tree := rfl

@[simp] theorem moved_caps (g : R.Perms) (x : ShapedInput R) : (x.moved g).caps = x.caps := rfl

/-- **The unit moves no input.** -/
theorem moved_one (x : ShapedInput R) : x.moved 1 = x := by
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  simp only [moved, VerificationInput.movedLabels_one, one_mul, inv_one, mul_one]

/-- **The moves form an action**: moving by `g` and then by `g'` is moving by `g' g`. -/
theorem moved_moved (g g' : R.Perms) (x : ShapedInput R) : (x.moved g).moved g' = x.moved (g' * g) := by
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  simp only [moved, VerificationInput.movedLabels_movedLabels, mul_inv_rev, mul_assoc]

/-- Moving by `g⁻¹` undoes the move by `g`. -/
theorem moved_inv_moved (g : R.Perms) (x : ShapedInput R) : (x.moved g).moved g⁻¹ = x := by
  rw [moved_moved, inv_mul_cancel, moved_one]

/-- Moving by `g` undoes the move by `g⁻¹`. -/
theorem moved_moved_inv (g : R.Perms) (x : ShapedInput R) : (x.moved g⁻¹).moved g = x := by
  rw [moved_moved, mul_inv_cancel, moved_one]

/-- **Being read at every position is kept by the moves**: it is a condition on the tree state alone. -/
theorem isRead_moved (g : R.Perms) (x : ShapedInput R) : (x.moved g).IsRead ↔ x.IsRead :=
  Iff.rfl

/-- **The gate is kept by the moves**: the root label and the product of the two top labels are
conjugated by `g`. -/
theorem gate_moved (g : R.Perms) (x : ShapedInput R) : (x.moved g).gate ↔ x.gate := by
  show (g * x.rootLabel * g⁻¹ = 1 ∧ R.topLabel x.caps (movedLabels g x.caps x.capLabels) *
      R.topLabel x.tree (movedLabels g x.tree x.treeLabels) = 1) ↔
    (x.rootLabel = 1 ∧ R.topLabel x.caps x.capLabels * R.topLabel x.tree x.treeLabels = 1)
  rw [VerificationInput.topLabel_movedLabels, VerificationInput.topLabel_movedLabels]
  have key : ∀ a : R.Perms, g * a * g⁻¹ = 1 ↔ a = 1 := fun a => by
    constructor
    · intro h
      have := congrArg (fun b => g⁻¹ * b * g) h
      simpa [mul_assoc] using this
    · rintro rfl; simp
  have hp : g * R.topLabel x.caps x.capLabels * g⁻¹ * (g * R.topLabel x.tree x.treeLabels * g⁻¹) =
      g * (R.topLabel x.caps x.capLabels * R.topLabel x.tree x.treeLabels) * g⁻¹ := by
    simp [mul_assoc]
  rw [hp, key, key]

/-- **The natural letter caps are kept by the moves**: they are a condition on the cap system alone. -/
theorem letterCapInput_moved (laws : R.Laws) (g : R.Perms) (x : ShapedInput R) :
    R.LetterCapInput laws (x.moved g) ↔ R.LetterCapInput laws x :=
  Iff.rfl

end ShapedInput

section Wire

variable {R : RecordDatum L} (W : R.WireLetters)

/-- **The images of moved labels are the moved images of the labels**: the slot permutations of `R`
and of `R⁺` are the same, and the reader slots of an old letter move in `R⁺` as in `R`. -/
theorem wembLabels_movedLabels (g : R.Perms) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      wembLabels W e (movedLabels g e ℓ) =
        movedLabels (R := R.adjoinWire W) g (wembExpr W e) (wembLabels W e ℓ)
  | _, _, .coupon k, h =>
    (Expr.Labels.mapL_castExpr (fun h => g * h * g⁻¹) (VerificationInput.slotMove (R := R.adjoinWire W) g)
      (input_wembCoupon W k) (output_wembCoupon W k) (.coupon (wembCoupon W k))
      (Expr.labels_castExpr _ _ _ _ (.coupon (wembCoupon W k))).symm h).symm
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g', ℓ => by
    show (_, wembLabels W f (movedLabels g f ℓ.2.1), wembLabels W g' (movedLabels g g' ℓ.2.2)) = _
    rw [wembLabels_movedLabels g f, wembLabels_movedLabels g g']
    rfl
  | _, _, .tensor f g', ℓ => by
    show cast _ (_, wembLabels W f (movedLabels g f ℓ.2.1), wembLabels W g' (movedLabels g g' ℓ.2.2)) = _
    rw [wembLabels_movedLabels g f, wembLabels_movedLabels g g']
    exact (Expr.Labels.mapL_castExpr (fun h => g * h * g⁻¹)
      (VerificationInput.slotMove (R := R.adjoinWire W) g) _ _ (.tensor (wembExpr W f) (wembExpr W g'))
      (Expr.labels_castExpr _ _ _ _ (.tensor (wembExpr W f) (wembExpr W g'))).symm
      (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g' ℓ.2.2)).symm

/-- **The image of a moved input is the moved image** (`ShapedInput.moved`). -/
theorem wembInput_moved (g : R.Perms) (x : ShapedInput R) :
    wembInput W (x.moved g) = (wembInput W x).moved (R := R.adjoinWire W) g := by
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  show wembInput W ⟨word, tree, caps, isTree, isCaps, g * rootLabel * g⁻¹, movedLabels g tree treeLabels,
    movedLabels g caps capLabels⟩ = _
  unfold wembInput ShapedInput.moved
  rw [wembLabels_movedLabels W g tree, wembLabels_movedLabels W g caps]

variable {W}

/-- **The domain of the images of the inputs with natural letter caps is kept by the moves.** -/
theorem wembLetterDom_moved (laws : R.Laws) (g : R.Perms) (y : ShapedInput (R.adjoinWire W)) :
    wembLetterDom W laws (y.moved (R := R.adjoinWire W) g) ↔ wembLetterDom W laws y := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x.moved g⁻¹, (ShapedInput.letterCapInput_moved laws g⁻¹ x).2 hx, ?_⟩
    rw [wembInput_moved, hxy, ShapedInput.moved_inv_moved]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.moved g, (ShapedInput.letterCapInput_moved laws g x).2 hx, wembInput_moved W g x⟩

end Wire

end SymPlGH.Evaluation.Odd.Record
