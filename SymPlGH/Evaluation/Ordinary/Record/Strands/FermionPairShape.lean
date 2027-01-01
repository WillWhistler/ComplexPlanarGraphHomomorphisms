module

public import SymPlGH.Evaluation.Ordinary.FermionJ0Fibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LegPositions

/-!
# Operators at a position of a word on the fibre over the pairs

See Lemmas 17.16 and 17.27.

A family of operators on the coordinates of a word at the labels of the regular fibre with the move of a fermion is
read on the fibre over the pairs block by block in the exponent of the right label (`liftPair`). When the family
commutes with the move (`MoveEquivariant`), the tensor structure of the fibre over the pairs carries the relative
tensor product of two such families to their relative tensor product on the regular fibre (`fermionJ_liftPair`), and
an operator at a position of a word on the fibre over the pairs is the operator at that position on the regular fibre,
read block by block (`shapeAt_pair`); it commutes with the move again (`shapeAt_moveEquivariant`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)

/-- **A family on the regular fibre read on the fibre over the pairs**: block by block in the exponent of the right
label, at the first label of the left pair. -/
def liftPair {X Y : Word L} (H : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ) (a c : J₀) :
    Matrix (R.fermionIdx Y a c) (R.fermionIdx X a c) ℂ :=
  blockDiagonal' fun s : Bool => H (a, false) (c, s)

/-- **A family commuting with the move of the fermion.** -/
def MoveEquivariant {X Y : Word L} (H : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ) : Prop :=
  ∀ a c, H (flipLabel a) (flipLabel c) * R.move X a c = R.move Y a c * H a c

/-- The lift of operators to the fibre over pairs acts on each part. -/
theorem liftPair_mulVec {X Y : Word L} (H : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ) (a c : J₀)
    (x : R.fermionIdx X a c → ℂ) (s : Bool) :
    (fun i => (R.liftPair H a c *ᵥ x) ⟨s, i⟩) = H (a, false) (c, s) *ᵥ fun i => x ⟨s, i⟩ := by
  funext i
  exact blockDiagonal'_mulVec _ _ _ _

/-- The lift of operators to the fibre over pairs acts on each part, entrywise. -/
theorem liftPair_apply_mulVec {X Y : Word L} (H : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ)
    (a c : J₀) (x : R.fermionIdx X a c → ℂ) (s : Bool) (i : R.Idx Y (a, false) (c, s)) :
    (R.liftPair H a c *ᵥ x) ⟨s, i⟩ = (H (a, false) (c, s) *ᵥ fun i => x ⟨s, i⟩) i :=
  congrFun (R.liftPair_mulVec H a c x s) i

/-- The move of the first factor's fermion commutes with a family commuting with the move. -/
theorem moveBy_equivariant {X Y : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ}
    (hH : R.MoveEquivariant H) (b c : J₀) (s u : Bool) (y : R.fermionIdx X b c → ℂ) :
    (fun j => (R.moveBy Y c (b, s) *ᵥ (R.liftPair H b c *ᵥ y)) ⟨u, j⟩) =
      H (b, s) (c, u) *ᵥ fun j => (R.moveBy X c (b, s) *ᵥ y) ⟨u, j⟩ := by
  cases s with
  | false =>
    simp only [moveBy, one_mulVec]
    exact R.liftPair_mulVec H b c y u
  | true =>
    cases u with
    | false =>
      funext j
      simp only [moveBy]
      rw [moveBlock_mulVec_false, R.liftPair_mulVec H b c y true, mulVec_mulVec]
      have e : (fun j => (R.moveBlock X c b *ᵥ y) ⟨false, j⟩) =
          R.move X (b, false) (c, true) *ᵥ fun i => y ⟨true, i⟩ := by
        funext j'
        exact R.moveBlock_mulVec_false X c b y j'
      rw [e, mulVec_mulVec]
      exact congrFun (congrArg (fun M => M *ᵥ fun i => y ⟨true, i⟩) (hH (b, false) (c, true)).symm) j
    | true =>
      funext j
      simp only [moveBy]
      rw [moveBlock_mulVec_true, R.liftPair_mulVec H b c y false, mulVec_mulVec]
      have e : (fun j => (R.moveBlock X c b *ᵥ y) ⟨true, j⟩) =
          R.move X (b, false) (c, false) *ᵥ fun i => y ⟨false, i⟩ := by
        funext j'
        exact R.moveBlock_mulVec_true X c b y j'
      rw [e, mulVec_mulVec]
      exact congrFun (congrArg (fun M => M *ᵥ fun i => y ⟨false, i⟩) (hH (b, false) (c, false)).symm) j

section Algebra

/-- Lifting to the fibre over pairs is multiplicative. -/
theorem liftPair_mul {X Y Z : Word L} (H : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ)
    (K : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ) (a c : J₀) :
    R.liftPair (fun a c => H a c * K a c) a c = R.liftPair H a c * R.liftPair K a c :=
  blockDiagonal'_mul (fun s => H (a, false) (c, s)) (fun s => K (a, false) (c, s))

variable {W : Word L} (H K : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)

/-- Lifting to the fibre over pairs is additive. -/
theorem liftPair_add (a c : J₀) :
    R.liftPair (fun a c => H a c + K a c) a c = R.liftPair H a c + R.liftPair K a c :=
  blockDiagonal'_add _ _

/-- Lifting identities gives the identity. -/
theorem liftPair_one (a c : J₀) : R.liftPair (X := W) (Y := W) (fun _ _ => 1) a c = 1 :=
  blockDiagonal'_one

/-- Lifting zero gives zero. -/
theorem liftPair_zero (a c : J₀) : R.liftPair (X := W) (Y := W) (fun _ _ => 0) a c = 0 :=
  blockDiagonal'_zero

/-- Lifting is homogeneous. -/
theorem liftPair_smul (r : ℂ) (a c : J₀) : R.liftPair (fun a c => r • H a c) a c = r • R.liftPair H a c :=
  blockDiagonal'_smul r (fun s => H (a, false) (c, s))

/-- Lifting is additive over finite sums. -/
theorem liftPair_sum {ι : Type} (s : Finset ι) (G : ι → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (a c : J₀) : R.liftPair (fun a c => ∑ i ∈ s, G i a c) a c = ∑ i ∈ s, R.liftPair (G i) a c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact R.liftPair_zero a c
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [R.liftPair_add, ih]

/-- Lifting commutes with adjoints. -/
theorem liftPair_conjTranspose (a c : J₀) :
    R.liftPair (fun a c => (H a c)ᴴ) a c = (R.liftPair H a c)ᴴ :=
  (blockDiagonal'_conjTranspose _).symm

/-- **An identity of families at every label of the regular fibre holds on the fibre over the pairs.** -/
theorem liftPair_congr (h : ∀ a c, H a c = K a c) (a c : J₀) : R.liftPair H a c = R.liftPair K a c := by
  simp only [liftPair, h]

/-- The fibres of the generated maps on the fibre over the pairs are block by block. -/
theorem pairFibre_map_liftPair {X Y : Word L} (f : F.homSpan X Y) (a c : J₀) :
    R.pairFibre.map f a c = R.liftPair (fun a c => R.map f a c) a c :=
  rfl

end Algebra

section Shape

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (P₀ : PlainPalette R.pairFibre line neutral evenSort reader)
  (Pr : PlainPalette R.toRegularFibre line neutral evenSort reader)

/-- **Two operators on a tensor word agreeing on joined vectors are equal.** -/
theorem matrix_ext_joined {L' : Type} {F' : Alphabet L'} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {ln nt es : L' → Prop} {rd : ∀ W : Word L', Set (Mat F'.dim W W)} (Φ : LabelledSuperFibre F' Lab ln nt es rd)
    {X Y : Word L'} {a c : Lab} {α : Type} (M M' : Matrix α (Φ.Idx (.tensor X Y) a c) ℂ)
    (h : ∀ b (x : Φ.Idx X a b → ℂ) (y : Φ.Idx Y b c → ℂ),
      M *ᵥ (Φ.J X Y a c *ᵥ relTensorVec b x y) = M' *ᵥ (Φ.J X Y a c *ᵥ relTensorVec b x y)) : M = M' := by
  have hJ : M * Φ.J X Y a c = M' * Φ.J X Y a c := by
    refine Matrix.ext_of_mulVec_single fun p => ?_
    obtain ⟨b, i, j⟩ := p
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← relTensorVec_single Φ b i j]
    exact h b _ _
  calc M = M * Φ.J X Y a c * (Φ.J X Y a c)ᴴ := by rw [Matrix.mul_assoc, (Φ.j_unitary X Y a c).2, Matrix.mul_one]
    _ = M' * Φ.J X Y a c * (Φ.J X Y a c)ᴴ := by rw [hJ]
    _ = M' := by rw [Matrix.mul_assoc, (Φ.j_unitary X Y a c).2, Matrix.mul_one]

/-- An operator at a position of a word acts on joined vectors: at the head on the head factor, further on on the
rest. -/
theorem shapeAt_cons_zero_mulVec {L' : Type} {F' : Alphabet L'} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {ln nt es : L' → Prop} {rd : ∀ W : Word L', Set (Mat F'.dim W W)} (Φ : LabelledSuperFibre F' Lab ln nt es rd)
    {n : ℕ} (σ : Fin n → L')
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (u : List (Fin n)) (a c b : Lab) (v : Φ.Idx (.letter (σ x)) a b → ℂ)
    (w : Φ.Idx (ofList σ u) b c → ℂ) :
    shapeAt Φ σ H (x :: u) 0 a c *ᵥ (Φ.J (.letter (σ x)) (ofList σ u) a c *ᵥ relTensorVec b v w) =
      Φ.J (.letter (σ x)) (ofList σ u) a c *ᵥ relTensorVec b (H x a b *ᵥ v) w := by
  simp only [shapeAt]
  rw [J_conj_mulVec, relKron_mulVec_relTensorVec, one_mulVec]

/-- The shape at a later position of `x :: w` acts through the shape on `w`. -/
theorem shapeAt_cons_succ_mulVec {L' : Type} {F' : Alphabet L'} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {ln nt es : L' → Prop} {rd : ∀ W : Word L', Set (Mat F'.dim W W)} (Φ : LabelledSuperFibre F' Lab ln nt es rd)
    {n : ℕ} (σ : Fin n → L')
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (u : List (Fin n)) (m : ℕ) (a c b : Lab) (v : Φ.Idx (.letter (σ x)) a b → ℂ)
    (w : Φ.Idx (ofList σ u) b c → ℂ) :
    shapeAt Φ σ H (x :: u) (m + 1) a c *ᵥ (Φ.J (.letter (σ x)) (ofList σ u) a c *ᵥ relTensorVec b v w) =
      Φ.J (.letter (σ x)) (ofList σ u) a c *ᵥ relTensorVec b v (shapeAt Φ σ H u m b c *ᵥ w) := by
  simp only [shapeAt]
  rw [J_conj_mulVec, relKron_mulVec_relTensorVec, one_mulVec]

variable {n : ℕ} (σ : Fin n → L)
  (H : ∀ x : Fin n, ∀ a c : J₀ × Bool, Matrix (R.Idx (.letter (σ x)) a c) (R.Idx (.letter (σ x)) a c) ℂ)

/-- **An operator at a position of a word commutes with the move** when its blocks on the letters do. -/
theorem shapeAt_moveEquivariant (hH : ∀ x, R.MoveEquivariant (H x)) :
    ∀ (u : List (Fin n)) (m : ℕ), R.MoveEquivariant (shapeAt Pr.fibre σ H u m)
  | [], _ => fun a c => by
    show 1 * R.move _ a c = R.move _ a c * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | x :: u, 0 => fun a c => by
    refine matrix_ext_joined Pr.fibre _ _ fun b v w => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    erw [R.move_J (.letter (σ x)) (ofList σ u) a b c v w]
    erw [shapeAt_cons_zero_mulVec Pr.fibre σ H x u (flipLabel a) (flipLabel c) (flipLabel b),
      shapeAt_cons_zero_mulVec Pr.fibre σ H x u a c b]
    erw [R.move_J (.letter (σ x)) (ofList σ u) a b c]
    rw [mulVec_mulVec, mulVec_mulVec, hH x a b]
  | x :: u, m + 1 => fun a c => by
    refine matrix_ext_joined Pr.fibre _ _ fun b v w => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    erw [R.move_J (.letter (σ x)) (ofList σ u) a b c v w]
    erw [shapeAt_cons_succ_mulVec Pr.fibre σ H x u m (flipLabel a) (flipLabel c) (flipLabel b),
      shapeAt_cons_succ_mulVec Pr.fibre σ H x u m a c b]
    erw [R.move_J (.letter (σ x)) (ofList σ u) a b c]
    rw [mulVec_mulVec, mulVec_mulVec, shapeAt_moveEquivariant hH u m b c]

/-- **An operator at a position of a word on the fibre over the pairs is the operator on the regular fibre, block by
block** (Lemma 17.16), when its blocks on the letters commute with the move. -/
theorem shapeAt_pair (hH : ∀ x, R.MoveEquivariant (H x)) :
    ∀ (u : List (Fin n)) (m : ℕ) (a c : J₀),
      shapeAt P₀.fibre σ (fun x => R.liftPair (H x)) u m a c = R.liftPair (shapeAt Pr.fibre σ H u m) a c
  | [], _, a, c => by
    exact blockDiagonal'_one.symm
  | x :: u, 0, a, c => by
    refine matrix_ext_joined P₀.fibre _ _ fun b v w => ?_
    erw [shapeAt_cons_zero_mulVec P₀.fibre σ _ x u a c b]
    funext ⟨t, o⟩
    erw [R.liftPair_apply_mulVec, R.fermionJ_mulVec', R.fermionJ_mulVec]
    rw [mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    erw [shapeAt_cons_zero_mulVec Pr.fibre σ H x u (a, false) (c, t) (b, s)]
    erw [R.liftPair_mulVec (H x) a b v s]
  | x :: u, m + 1, a, c => by
    refine matrix_ext_joined P₀.fibre _ _ fun b v w => ?_
    erw [shapeAt_cons_succ_mulVec P₀.fibre σ _ x u m a c b]
    rw [shapeAt_pair hH u m b c]
    funext ⟨t, o⟩
    erw [R.liftPair_apply_mulVec, R.fermionJ_mulVec', R.fermionJ_mulVec]
    rw [mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    erw [shapeAt_cons_succ_mulVec Pr.fibre σ H x u m (a, false) (c, t) (b, s)]
    erw [R.moveBy_equivariant (R.shapeAt_moveEquivariant Pr σ H hH u m) b c s t w]

end Shape

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
