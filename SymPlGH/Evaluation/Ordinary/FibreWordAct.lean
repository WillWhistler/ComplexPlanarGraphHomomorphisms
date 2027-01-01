module

public import SymPlGH.Evaluation.Ordinary.FermionPairOdd
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairShape

/-!
# Multiplication by a fibre vector at the ends of a word

Lemma 17.27 (left and right multiplication by the two odd generators), Theorem 17.23 (in a fibre the tensor
product joins equal intermediate labels); Lemma 17.16.

On a regular fibre a left action `μ : N ⊗ Y → Y` of a word on the head letter of a word `Y ⊗ W` acts on the whole word
through the inverse associator (`headAct`), and a right action on its last letter through the associators and the
right unitor (`tailAct`). Multiplication through them by a vector of `N` is the operator at the head, respectively the
last, position of the word with the multiplication on that letter (`shapeAt_head`, `shapeAt_tail`). A generated map
intertwining these actions on its input and output words therefore commutes, on the fibre, with the multiplications
at those positions (`map_leftMulMat`, `map_rightMulMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- The inverse associator as a generated map. -/
def assocInv (X Y Z : Word L) : F.homSpan (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z) :=
  ⟨(ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)))ᴴ,
    F.adjoint_mem (F.read_mem (.assoc X Y Z))⟩

/-- The inverse right unitor as a generated map. -/
def unitRInv (X : Word L) : F.homSpan X (.tensor X .empty) :=
  ⟨(ofEquiv (Equiv.prodUnique (Index F.dim X) Unit))ᴴ, F.adjoint_mem (F.read_mem (.unitR X))⟩

/-- The fibre map of the inverse of a reindexing equivalence inverts the fibre map of the
    equivalence. -/
theorem map_ofEquiv_inv_mul {X Y : Word L} (e : Index F.dim X ≃ Index F.dim Y) (he : ofEquiv e ∈ F.homSpan X Y)
    (a b : Lab) : R.map ⟨(ofEquiv e)ᴴ, F.adjoint_mem he⟩ a b * R.map ⟨ofEquiv e, he⟩ a b = 1 := by
  rw [← R.map_comp, show (⟨(ofEquiv e)ᴴ * ofEquiv e, _⟩ : F.homSpan X X) = ⟨1, F.one_mem X⟩ from
    Subtype.ext (RegularFermionFibre.ofEquiv_unitary e).1, R.map_one]

/-- The inverse associator regroups joined vectors. -/
theorem assocInv_mulVec (X Y Z : Word L) (a b c d : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ)
    (z : R.Idx Z c d → ℂ) :
    R.map (assocInv X Y Z) a d *ᵥ (R.J X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.J Y Z b d *ᵥ relTensorVec c y z)) =
      R.J (.tensor X Y) Z a d *ᵥ relTensorVec c (R.J X Y a c *ᵥ relTensorVec b x y) z := by
  rw [← R.J_assoc X Y Z a b c d x y z, mulVec_mulVec]
  erw [R.map_ofEquiv_inv_mul _ (F.read_mem (.assoc X Y Z)) a d]
  rw [one_mulVec]

/-- The inverse right unitor joins the unit point. -/
theorem unitRInv_mulVec (X : Word L) (a c : Lab) (x : R.Idx X a c → ℂ) :
    R.map (unitRInv X) a c *ᵥ x = R.J X .empty a c *ᵥ relTensorVec c x (Pi.single (R.unitPt c) 1) := by
  conv_lhs => rw [← R.J_unitR X a c x]
  rw [mulVec_mulVec]
  erw [R.map_ofEquiv_inv_mul _ (F.read_mem (.unitR X)) a c]
  rw [one_mulVec]

/-- **The left action on the head letter of a word**: `μ ⊗ 1` after the inverse associator. -/
def headAct {N Y : Word L} (μ : F.homSpan (.tensor N Y) Y) (W : Word L) :
    F.homSpan (.tensor N (.tensor Y W)) (.tensor Y W) :=
  ⟨(μ.1 ⊗ₖ (1 : Mat F.dim W W)) * (assocInv N Y W).1,
    F.comp_mem (assocInv N Y W).2 (F.tensor_mem μ.2 (F.one_mem W))⟩

/-- Multiplication through the head action multiplies the head factor. -/
theorem leftMul_headAct {N Y : Word L} (μ : F.homSpan (.tensor N Y) Y) (W : Word L) {a m : Lab}
    (u : R.Idx N a m → ℂ) (b c : Lab) (v : R.Idx Y m b → ℂ) (w : R.Idx W b c → ℂ) :
    R.leftMul (headAct μ W) u c (R.J Y W m c *ᵥ relTensorVec b v w) =
      R.J Y W a c *ᵥ relTensorVec b (R.leftMul μ u b v) w := by
  simp only [leftMul]
  have e := R.map_comp (assocInv N Y W)
    (⟨μ.1 ⊗ₖ (1 : Mat F.dim W W), F.tensor_mem μ.2 (F.one_mem W)⟩ :
      F.homSpan (.tensor (.tensor N Y) W) (.tensor Y W)) a c
  erw [e, ← mulVec_mulVec, R.assocInv_mulVec N Y W a m b c u v w, R.j_natural μ ⟨1, F.one_mem W⟩ a c b,
    R.map_one, one_mulVec]

/-- **The right action on the last letter of a word of one letter**: through the right unitor. -/
def tailOne {N Y : Word L} (ν : F.homSpan (.tensor Y N) Y) :
    F.homSpan (.tensor (.tensor Y .empty) N) (.tensor Y .empty) :=
  ⟨(unitRInv Y).1 * (ν.1 * (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit) ⊗ₖ (1 : Mat F.dim N N))),
    F.comp_mem (F.comp_mem (F.tensor_mem (F.read_mem (.unitR Y)) (F.one_mem N)) ν.2) (unitRInv Y).2⟩

/-- **The right action on the last letter of a word with a letter in front**: through the associator. -/
def tailCons {N W : Word L} (X : Word L) (ν : F.homSpan (.tensor W N) W) :
    F.homSpan (.tensor (.tensor X W) N) (.tensor X W) :=
  ⟨((1 : Mat F.dim X X) ⊗ₖ ν.1) * ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim W) (Index F.dim N)),
    F.comp_mem (F.read_mem (.assoc X W N)) (F.tensor_mem (F.one_mem X) ν.2)⟩

/-- Right multiplication through the one-letter tail of `ν`, applied to `v` tensored with the unit
    point, is the right multiplication of `v` by `ν`, tensored with the unit point. -/
theorem rightMul_tailOne {N Y : Word L} (ν : F.homSpan (.tensor Y N) Y) {m b : Lab} (x : R.Idx N m b → ℂ) (a : Lab)
    (v : R.Idx Y a m → ℂ) :
    R.rightMul (tailOne ν) x a (R.J Y .empty a m *ᵥ relTensorVec m v (Pi.single (R.unitPt m) 1)) =
      R.J Y .empty a b *ᵥ relTensorVec b (R.rightMul ν x a v) (Pi.single (R.unitPt b) 1) := by
  simp only [rightMul]
  have hT : ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit) ⊗ₖ (1 : Mat F.dim N N) ∈
      F.homSpan (.tensor (.tensor Y .empty) N) (.tensor Y N) := F.tensor_mem (F.read_mem (.unitR Y)) (F.one_mem N)
  rw [show R.map (tailOne ν) a b = _ from R.map_comp ⟨_, F.comp_mem hT ν.2⟩ (unitRInv Y) a b]
  rw [R.map_comp ⟨_, hT⟩ ν a b, ← mulVec_mulVec, ← mulVec_mulVec]
  have hn := R.j_natural (X := .tensor Y .empty) (X' := Y) (Y := N) (Y' := N)
    ⟨ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit), F.read_mem (.unitR Y)⟩ ⟨1, F.one_mem N⟩ a b m
    (R.J Y .empty a m *ᵥ relTensorVec m v (Pi.single (R.unitPt m) 1)) x
  rw [R.J_unitR Y a m v, R.map_one, one_mulVec] at hn
  rw [hn, R.unitRInv_mulVec]

/-- Right multiplication through the tail `tailCons X ν`, applied to `v` tensored with `t`, is `v`
    tensored with the right multiplication of `t` through `ν`. -/
theorem rightMul_tailCons {N W : Word L} (X : Word L) (ν : F.homSpan (.tensor W N) W) {m c : Lab}
    (x : R.Idx N m c → ℂ) (a b : Lab) (v : R.Idx X a b → ℂ) (t : R.Idx W b m → ℂ) :
    R.rightMul (tailCons X ν) x a (R.J X W a m *ᵥ relTensorVec b v t) =
      R.J X W a c *ᵥ relTensorVec b v (R.rightMul ν x b t) := by
  simp only [rightMul]
  have e := R.map_comp
    (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim W) (Index F.dim N)), F.read_mem (.assoc X W N)⟩ :
      F.homSpan (.tensor (.tensor X W) N) (.tensor X (.tensor W N)))
    (⟨(1 : Mat F.dim X X) ⊗ₖ ν.1, F.tensor_mem (F.one_mem X) ν.2⟩ : F.homSpan (.tensor X (.tensor W N)) (.tensor X W))
    a c
  erw [e, ← mulVec_mulVec, R.J_assoc X W N a b m c v t x, R.j_natural ⟨1, F.one_mem X⟩ ν a c b, R.map_one,
    one_mulVec]

/-- **A generated map intertwining two left actions intertwines the left multiplications**, between two words. -/
theorem map_leftMulMat {N A A' : Word L} (μ : F.homSpan (.tensor N A) A) (μ' : F.homSpan (.tensor N A') A')
    (g : F.homSpan A A') (h : g.1 * μ.1 = μ'.1 * ((1 : Mat F.dim N N) ⊗ₖ g.1)) {a : Lab} (u : R.Idx N a a → ℂ)
    (b : Lab) : R.leftMulMat μ' u b * R.map g a b = R.map g a b * R.leftMulMat μ u b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, R.leftMul_natural μ μ' g h]

/-- **A generated map intertwining two right actions intertwines the right multiplications**, between two words. -/
theorem map_rightMulMat {N A A' : Word L} (ν : F.homSpan (.tensor A N) A) (ν' : F.homSpan (.tensor A' N) A')
    (g : F.homSpan A A') (h : g.1 * ν.1 = ν'.1 * (g.1 ⊗ₖ (1 : Mat F.dim N N))) {b : Lab} (u : R.Idx N b b → ℂ)
    (a : Lab) : R.rightMulMat ν' u a * R.map g a b = R.map g a b * R.rightMulMat ν u a := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, rightMulMat_mulVec, rightMulMat_mulVec, R.rightMul_natural ν ν' g h]

/-- A vector on the unit fibre at equal labels is a multiple of the unit point. -/
theorem unit_vec_eq (b : Lab) (p : R.Idx .empty b b → ℂ) : p = p (R.unitPt b) • Pi.single (R.unitPt b) 1 := by
  have card : Fintype.card (R.Idx .empty b b) = 1 := by rw [R.unit_dim]; simp
  have sub : Subsingleton (R.Idx .empty b b) := Fintype.card_le_one_iff_subsingleton.mp card.le
  funext i
  rw [Subsingleton.elim i (R.unitPt b)]
  simp

/-- A vector on the unit fibre at distinct labels is zero. -/
theorem unit_vec_zero {b c : Lab} (h : b ≠ c) (p : R.Idx .empty b c → ℂ) : p = 0 := by
  have card : Fintype.card (R.Idx .empty b c) = 0 := by rw [R.unit_dim]; simp [h]
  have : IsEmpty (R.Idx .empty b c) := Fintype.card_eq_zero_iff.mp card
  funext i
  exact isEmptyElim i

section Shape

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)

/-- **The operator at the head of a word with a left multiplication on the head letter** is the multiplication
through the head action. -/
theorem shapeAt_head {N : Word L} (x : Fin n) (w : List (Fin n))
    (μ : F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x)))
    (u : ∀ a, R.Idx N a a → ℂ) (hH : ∀ a b, H x a b = R.leftMulMat μ (u a) b) (a c : Lab) :
    shapeAt Pp.fibre σ H (x :: w) 0 a c = R.leftMulMat (headAct μ (ofList σ w)) (u a) c := by
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v t => ?_
  erw [RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H x w a c b v t, R.leftMulMat_mulVec,
    R.leftMul_headAct μ _ (u a) b c v t,
    hH, R.leftMulMat_mulVec]

/-- **The right action on the last letter of a word** `w ++ [x]`. -/
def tailAct {N : Word L} (x : Fin n) (ν : F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x))) :
    ∀ w : List (Fin n), F.homSpan (.tensor (ofList σ (w ++ [x])) N) (ofList σ (w ++ [x]))
  | [] => tailOne ν
  | y :: w => tailCons (.letter (σ y)) (tailAct x ν w)

/-- **The operator at the last position of a word with a right multiplication on the last letter** is the
multiplication through the tail action. -/
theorem shapeAt_tail {N : Word L} (x : Fin n) (ν : F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (u : ∀ a, R.Idx N a a → ℂ) (hH : ∀ a b, H x a b = R.rightMulMat ν (u b) a) :
    ∀ (w : List (Fin n)) (a c : Lab),
      shapeAt Pp.fibre σ H (w ++ [x]) w.length a c = R.rightMulMat (tailAct σ x ν w) (u c) a
  | [], a, c => by
    refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v p => ?_
    erw [RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H x [] a c b v p]
    by_cases hb : b = c
    · subst hb
      rw [R.unit_vec_eq b p, RegularFermionFibre.relTensorVec_smul_right,
        RegularFermionFibre.relTensorVec_smul_right, mulVec_smul, mulVec_smul,
        mulVec_smul, R.rightMulMat_mulVec]
      erw [R.rightMul_tailOne ν (u b) a v, hH, R.rightMulMat_mulVec]
    · rw [R.unit_vec_zero hb p, RegularFermionFibre.relTensorVec_zero_right,
        RegularFermionFibre.relTensorVec_zero_right]
      simp only [mulVec_zero]
  | y :: w, a, c => by
    refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v t => ?_
    erw [RegularFermionFibre.shapeAt_cons_succ_mulVec Pp.fibre σ H y (w ++ [x]) w.length a c b v t,
      shapeAt_tail x ν u hH w b c,
      R.rightMulMat_mulVec, R.rightMulMat_mulVec]
    exact (R.rightMul_tailCons (.letter (σ y)) (tailAct σ x ν w) (u c) a b v t).symm

end Shape

end RegularFibre

end SymPlGH.Evaluation.Ordinary
