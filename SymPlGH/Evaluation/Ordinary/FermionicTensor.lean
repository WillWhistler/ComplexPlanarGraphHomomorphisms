module

public import SymPlGH.Evaluation.Ordinary.FermionicFibre

/-!
# Naturality of the tensor structure of the fermionic fibre

Lemma 17.16: the functor is natural, `c_(f,-)` being natural for every morphism. The move of the first factor's
fermion commutes with every generated map on the second factor
(`moveBy_natural`), so the tensor structure `fermionJ` is natural
(`fermionJ_natural`). It is associative (`fermionJ_assoc`) and satisfies the
unit constraints at the unit point of exponent `0` (`fermionJ_unitL`,
`fermionJ_unitR`); the right one uses that the move of the fermion through the
unit word fixes the unit point (`move_unitPt`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)

/-- The fermionic fibre map acts on each exponent part through the fibre map into that exponent. -/
theorem fermionMap_mulVec {X Y : Word L} (f : F.homSpan X Y) (a b : J₀)
    (x : R.fermionIdx X a b → ℂ) (s : Bool) :
    (fun i => (R.fermionMap f a b *ᵥ x) ⟨s, i⟩) = R.map f (a, false) (b, s) *ᵥ fun i => x ⟨s, i⟩ := by
  funext i
  exact blockDiagonal'_mulVec _ _ _ _

/-- The move of the first factor's fermion is natural for generated maps on
the second factor. -/
theorem moveBy_natural {Y Y' : Word L} (g : F.homSpan Y Y') (b c : J₀) (s u : Bool)
    (y : R.fermionIdx Y b c → ℂ) :
    (fun j => (R.moveBy Y' c (b, s) *ᵥ (R.fermionMap g b c *ᵥ y)) ⟨u, j⟩) =
      R.map g (b, s) (c, u) *ᵥ fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩ := by
  cases s with
  | false =>
    simp only [moveBy, one_mulVec]
    exact R.fermionMap_mulVec g b c y u
  | true =>
    cases u with
    | false =>
      funext j
      simp only [moveBy]
      rw [moveBlock_mulVec_false, R.fermionMap_mulVec g b c y true, mulVec_mulVec]
      have nat := R.move_natural g (b, false) (c, true)
      have e : (fun j => (R.moveBlock Y c b *ᵥ y) ⟨false, j⟩) =
          R.move Y (b, false) (c, true) *ᵥ fun i => y ⟨true, i⟩ := by
        funext j'
        exact R.moveBlock_mulVec_false Y c b y j'
      rw [e, mulVec_mulVec]
      exact congrFun (congrArg (fun M => M *ᵥ fun i => y ⟨true, i⟩) nat.symm) j
    | true =>
      funext j
      simp only [moveBy]
      rw [moveBlock_mulVec_true, R.fermionMap_mulVec g b c y false, mulVec_mulVec]
      have nat := R.move_natural g (b, false) (c, false)
      have e : (fun j => (R.moveBlock Y c b *ᵥ y) ⟨true, j⟩) =
          R.move Y (b, false) (c, false) *ᵥ fun i => y ⟨false, i⟩ := by
        funext j'
        exact R.moveBlock_mulVec_true Y c b y j'
      rw [e, mulVec_mulVec]
      exact congrFun (congrArg (fun M => M *ᵥ fun i => y ⟨false, i⟩) nat.symm) j

/-- The tensor structure on pure tensors, as a vector. -/
theorem fermionJ_mulVec' (X Y : Word L) (a b c : J₀) (x : R.fermionIdx X a b → ℂ)
    (y : R.fermionIdx Y b c → ℂ) (u : Bool) :
    (fun o => (R.fermionJ X Y a c *ᵥ relTensorVec b x y) ⟨u, o⟩) =
      ∑ s : Bool, R.J X Y (a, false) (c, u) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx X (a, false) bs) (I₂ := fun bs => R.Idx Y bs (c, u))
          (b, s) (fun i => x ⟨s, i⟩) (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩) := by
  funext o
  rw [R.fermionJ_mulVec, Finset.sum_apply]

/-- **The tensor structure is natural** (Lemma 17.16). -/
theorem fermionJ_natural {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y')
    (a c b : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ) :
    R.fermionMap ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ
        (R.fermionJ X Y a c *ᵥ relTensorVec b x y) =
      R.fermionJ X' Y' a c *ᵥ
        relTensorVec b (R.fermionMap f a b *ᵥ x) (R.fermionMap g b c *ᵥ y) := by
  funext ⟨u, o⟩
  rw [show (R.fermionMap ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ
      (R.fermionJ X Y a c *ᵥ relTensorVec b x y)) ⟨u, o⟩ =
      (R.map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ (a, false) (c, u) *ᵥ
        fun o' => (R.fermionJ X Y a c *ᵥ relTensorVec b x y) ⟨u, o'⟩) o from
    blockDiagonal'_mulVec _ _ _ _]
  rw [R.fermionJ_mulVec', R.fermionJ_mulVec, mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.j_natural f g (a, false) (c, u) (b, s), R.fermionMap_mulVec f a b x s,
    R.moveBy_natural g b c s u y]

/-- The sign of an exponent. -/
def expSign (s : Bool) : ℂ := if s then -1 else 1

/-- The sign of an exclusive or is the product of the signs. -/
theorem expSign_xor (s u : Bool) : expSign (Bool.xor s u) = expSign s * expSign u := by
  cases s <;> cases u <;> simp [expSign]

/-- The relative tensor of vectors is homogeneous in its left factor. -/
theorem relTensorVec_smul_left {Lab : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (r : ℂ) (x : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (r • x) y = r • relTensorVec b x y := by
  funext p
  simp only [relTensorVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_assoc]

/-- The relative tensor of vectors is homogeneous in its right factor. -/
theorem relTensorVec_smul_right {Lab : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (r : ℂ) (x : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b x (r • y) = r • relTensorVec b x y := by
  funext p
  simp only [relTensorVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The fermion parity acts on the part of exponent `s` by the sign of `s`. -/
theorem fermionParity_mulVec (W : Word L) (a b : J₀) (x : R.fermionIdx W a b → ℂ) (s : Bool) :
    (fun i => (R.fermionParity W a b *ᵥ x) ⟨s, i⟩) = expSign s • fun i => x ⟨s, i⟩ := by
  funext i
  rw [fermionParity, blockDiagonal'_mulVec, smul_mulVec, one_mulVec]
  rfl

/-- The components of an eigenvector of the parity. -/
theorem parity_component {W : Word L} {a b : J₀} {x : R.fermionIdx W a b → ℂ} {r : ℂ}
    (hx : R.fermionParity W a b *ᵥ x = r • x) (s : Bool) :
    expSign s • (fun i => x ⟨s, i⟩) = r • fun i => x ⟨s, i⟩ := by
  rw [← R.fermionParity_mulVec, hx]
  rfl

/-- The moved second factor has the parity of the output exponent times the
exponent of the first factor. -/
theorem moveBy_parity {Y : Word L} {b c : J₀} {y : R.fermionIdx Y b c → ℂ} {t : ℂ}
    (hy : R.fermionParity Y b c *ᵥ y = t • y) (s u : Bool) :
    expSign (Bool.xor s u) • (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩) =
      t • fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩ := by
  have comp := R.parity_component hy
  cases s with
  | false =>
    simp only [moveBy, one_mulVec, Bool.false_xor]
    exact comp u
  | true =>
    cases u with
    | false =>
      have e : (fun j => (R.moveBy Y c (b, true) *ᵥ y) ⟨false, j⟩) =
          R.move Y (b, false) (c, true) *ᵥ fun i => y ⟨true, i⟩ := by
        funext j; exact R.moveBlock_mulVec_false Y c b y j
      rw [e, ← mulVec_smul, ← mulVec_smul]
      simp only [Bool.true_xor, Bool.not_false]
      rw [comp true]
    | true =>
      have e : (fun j => (R.moveBy Y c (b, true) *ᵥ y) ⟨true, j⟩) =
          R.move Y (b, false) (c, false) *ᵥ fun i => y ⟨false, i⟩ := by
        funext j; exact R.moveBlock_mulVec_true Y c b y j
      rw [e, ← mulVec_smul, ← mulVec_smul]
      simp only [Bool.true_xor, Bool.not_true]
      rw [comp false]

/-- **The tensor structure is even** (Lemma 17.16). -/
theorem fermionJ_even (X Y : Word L) (a c b : J₀) (x : R.fermionIdx X a b → ℂ)
    (y : R.fermionIdx Y b c → ℂ) (s t : ℂ) (hx : R.fermionParity X a b *ᵥ x = s • x)
    (hy : R.fermionParity Y b c *ᵥ y = t • y) :
    R.fermionParity (.tensor X Y) a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y) =
      (s * t) • (R.fermionJ X Y a c *ᵥ relTensorVec b x y) := by
  funext ⟨u, o⟩
  have lhs := congrFun (R.fermionParity_mulVec (.tensor X Y) a c
    (R.fermionJ X Y a c *ᵥ relTensorVec b x y) u) o
  rw [lhs, Pi.smul_apply, Pi.smul_apply]
  have hJ := congrFun (R.fermionJ_mulVec' X Y a b c x y u) o
  rw [hJ, Finset.sum_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have key : expSign u = expSign s' * expSign (Bool.xor s' u) := by
    rw [expSign_xor, ← mul_assoc]
    cases s' <;> simp [expSign]
  rw [key, ← smul_smul, ← Pi.smul_apply (expSign (Bool.xor s' u)), ← mulVec_smul,
    ← relTensorVec_smul_right, R.moveBy_parity hy s' u, ← Pi.smul_apply (expSign s'),
    ← mulVec_smul, ← relTensorVec_smul_left, R.parity_component hx s', relTensorVec_smul_left,
    relTensorVec_smul_right, mulVec_smul, mulVec_smul, smul_smul]
  rfl

/-- The relative tensor of vectors is additive over finite sums in its left factor. -/
theorem relTensorVec_sum_left {Lab ι : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (S : Finset ι) (x : ι → I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (∑ k ∈ S, x k) y = ∑ k ∈ S, relTensorVec b (x k) y := by
  funext p
  simp only [relTensorVec, Finset.sum_apply]
  split_ifs with h
  · subst h; simp [Finset.sum_mul]
  · simp

/-- The relative tensor of vectors is additive over finite sums in its right factor. -/
theorem relTensorVec_sum_right {Lab ι : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (S : Finset ι) (x : I₁ b → ℂ) (y : ι → I₂ b → ℂ) :
    relTensorVec b x (∑ k ∈ S, y k) = ∑ k ∈ S, relTensorVec b x (y k) := by
  funext p
  simp only [relTensorVec, Finset.sum_apply]
  split_ifs with h
  · subst h; simp [Finset.mul_sum]
  · simp

/-- The move of a fermion through the tensor structure of the fermionic
fibre: it moves through both factors (the half-braiding axiom with the
contraction `move ∘ move = 1`). -/
theorem moveBy_J (Y Z : Word L) (b c d : J₀) (y : R.fermionIdx Y b c → ℂ)
    (z : R.fermionIdx Z c d → ℂ) (s u : Bool) :
    (fun j => (R.moveBy (.tensor Y Z) d (b, s) *ᵥ (R.fermionJ Y Z b d *ᵥ relTensorVec c y z)) ⟨u, j⟩) =
      ∑ v : Bool, R.J Y Z (b, s) (d, u) *ᵥ
        relTensorVec (I₁ := fun cs => R.Idx Y (b, s) cs) (I₂ := fun cs => R.Idx Z cs (d, u)) (c, v)
          (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨v, j⟩) (fun k => (R.moveBy Z d (c, v) *ᵥ z) ⟨u, k⟩) := by
  have mt : ∀ (W : Word L) (p q : J₀) (w : R.fermionIdx W p q → ℂ),
      (fun j => (R.moveBy W q (p, true) *ᵥ w) ⟨true, j⟩) =
        R.move W (p, false) (q, false) *ᵥ fun i => w ⟨false, i⟩ := fun W p q w => by
    funext j; exact R.moveBlock_mulVec_true W q p w j
  have mf : ∀ (W : Word L) (p q : J₀) (w : R.fermionIdx W p q → ℂ),
      (fun j => (R.moveBy W q (p, true) *ᵥ w) ⟨false, j⟩) =
        R.move W (p, false) (q, true) *ᵥ fun i => w ⟨true, i⟩ := fun W p q w => by
    funext j; exact R.moveBlock_mulVec_false W q p w j
  have m0 : ∀ (W : Word L) (p q : J₀) (w : R.fermionIdx W p q → ℂ) (v : Bool),
      (fun j => (R.moveBy W q (p, false) *ᵥ w) ⟨v, j⟩) = fun i => w ⟨v, i⟩ := fun W p q w v => by
    funext j; simp [moveBy]
  cases s with
  | false =>
    rw [m0, R.fermionJ_mulVec']
    simp only [m0]
  | true =>
    cases u with
    | false =>
      rw [mf, R.fermionJ_mulVec', mulVec_sum, Fintype.sum_bool, Fintype.sum_bool]
      simp only [mt, mf, m0]
      conv_rhs => rw [add_comm]
      congr 1
      · have hF := R.move_J Y Z (b, false) (c, true) (d, true) (fun i => y ⟨true, i⟩)
          (R.move Z (c, false) (d, false) *ᵥ fun i => z ⟨false, i⟩)
        refine hF.trans ?_
        have mm := R.move_move_ff Z c d (fun i => z ⟨false, i⟩)
        exact congrArg (fun w => R.J Y Z (b, true) (d, false) *ᵥ
          relTensorVec (I₁ := fun cs => R.Idx Y (b, true) cs) (I₂ := fun cs => R.Idx Z cs (d, false))
            (c, false) (R.move Y (b, false) (c, true) *ᵥ fun i => y ⟨true, i⟩) w) mm
      · exact R.move_J Y Z (b, false) (c, false) (d, true) (fun i => y ⟨false, i⟩)
          (fun i => z ⟨true, i⟩)
    | true =>
      rw [mt, R.fermionJ_mulVec', mulVec_sum, Fintype.sum_bool, Fintype.sum_bool]
      simp only [mt, mf, m0]
      conv_rhs => rw [add_comm]
      congr 1
      · have hF := R.move_J Y Z (b, false) (c, true) (d, false) (fun i => y ⟨true, i⟩)
          (R.move Z (c, false) (d, true) *ᵥ fun i => z ⟨true, i⟩)
        refine hF.trans ?_
        have mm := R.move_move_ft Z c d (fun i => z ⟨true, i⟩)
        exact congrArg (fun w => R.J Y Z (b, true) (d, true) *ᵥ
          relTensorVec (I₁ := fun cs => R.Idx Y (b, true) cs) (I₂ := fun cs => R.Idx Z cs (d, true))
            (c, false) (R.move Y (b, false) (c, true) *ᵥ fun i => y ⟨true, i⟩) w) mm
      · exact R.move_J Y Z (b, false) (c, false) (d, false) (fun i => y ⟨false, i⟩)
          (fun i => z ⟨false, i⟩)

/-- **The tensor structure is associative** (Lemma 17.16: in each of the two composites `f^s` crosses
`Y` and `Z`, and `f^t` crosses `Z`). -/
theorem fermionJ_assoc (X Y Z : Word L) (a b c d : J₀) (x : R.fermionIdx X a b → ℂ)
    (y : R.fermionIdx Y b c → ℂ) (z : R.fermionIdx Z c d → ℂ) :
    R.fermionMap ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
        F.read_mem (.assoc X Y Z)⟩ a d *ᵥ
      (R.fermionJ (.tensor X Y) Z a d *ᵥ relTensorVec c (R.fermionJ X Y a c *ᵥ relTensorVec b x y) z) =
      R.fermionJ X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.fermionJ Y Z b d *ᵥ relTensorVec c y z) := by
  funext ⟨u, o⟩
  rw [show (R.fermionMap ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
        F.read_mem (.assoc X Y Z)⟩ a d *ᵥ
      (R.fermionJ (.tensor X Y) Z a d *ᵥ
        relTensorVec c (R.fermionJ X Y a c *ᵥ relTensorVec b x y) z)) ⟨u, o⟩ =
      (R.map ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
        F.read_mem (.assoc X Y Z)⟩ (a, false) (d, u) *ᵥ fun o' =>
          (R.fermionJ (.tensor X Y) Z a d *ᵥ
            relTensorVec c (R.fermionJ X Y a c *ᵥ relTensorVec b x y) z) ⟨u, o'⟩) o from
    blockDiagonal'_mulVec _ _ _ _]
  rw [R.fermionJ_mulVec' (.tensor X Y) Z a c d, R.fermionJ_mulVec]
  simp only [R.fermionJ_mulVec' X Y a b c x y, relTensorVec_sum_left, mulVec_sum, R.moveBy_J,
    relTensorVec_sum_right, Finset.sum_apply, R.J_assoc]
  exact Finset.sum_comm

/-- The relative tensor with a zero left factor is zero. -/
theorem relTensorVec_zero_left {Lab : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (y : I₂ b → ℂ) : relTensorVec (I₁ := I₁) b 0 y = 0 := by
  funext p
  simp [relTensorVec]

/-- The relative tensor with a zero right factor is zero. -/
theorem relTensorVec_zero_right {Lab : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (x : I₁ b → ℂ) : relTensorVec (I₂ := I₂) b x 0 = 0 := by
  funext p
  simp [relTensorVec]

/-- A vector on the unit fibre at equal labels is a multiple of the unit
point. -/
theorem eq_smul_unitPt (p : J₀ × Bool) (v : R.Idx .empty p p → ℂ) :
    v = v (R.unitPt p) • Pi.single (R.unitPt p) 1 := by
  have card : Fintype.card (R.Idx .empty p p) = 1 := by rw [R.unit_dim]; simp
  have sub : Subsingleton (R.Idx .empty p p) := Fintype.card_le_one_iff_subsingleton.mp card.le
  funext i
  rw [Subsingleton.elim i (R.unitPt p)]
  simp

/-- **The move of the fermion through the unit word fixes the unit point**:
`move(1) = λ 1'` with `λ ≠ 0` by unitarity, and the left unit constraint at the
empty word, moved through `J` (`move_J`) and through the unitor
(`move_natural`), gives `λ = λ²`. -/
theorem move_unitPt (p : J₀ × Bool) :
    R.move .empty p p *ᵥ Pi.single (R.unitPt p) 1 = Pi.single (R.unitPt (flipLabel p)) 1 := by
  set u : R.Idx .empty p p → ℂ := Pi.single (R.unitPt p) 1
  set u' : R.Idx .empty (flipLabel p) (flipLabel p) → ℂ := Pi.single (R.unitPt (flipLabel p)) 1
  set lam := (R.move .empty p p *ᵥ u) (R.unitPt (flipLabel p))
  have hm : R.move .empty p p *ᵥ u = lam • u' := R.eq_smul_unitPt (flipLabel p) _
  have hne : lam ≠ 0 := by
    intro h0
    have z : R.move .empty p p *ᵥ u = 0 := by rw [hm, h0, zero_smul]
    have back : u = 0 := by
      have := congrArg (fun w => (R.move .empty p p)ᴴ *ᵥ w) z
      simp only [mulVec_mulVec, (R.move_unitary .empty p p).1, one_mulVec, mulVec_zero] at this
      exact this
    have := congrFun back (R.unitPt p)
    simp [u] at this
  let lu : F.homSpan (.tensor .empty .empty) .empty :=
    ⟨ofEquiv (Equiv.uniqueProd (Index F.dim (.empty : Word L)) Unit), F.read_mem (.unitL .empty)⟩
  have unitL := R.J_unitL .empty p p u
  have unitL' := R.J_unitL .empty (flipLabel p) (flipLabel p) u'
  have nat : ∀ w, R.map lu (flipLabel p) (flipLabel p) *ᵥ (R.move (.tensor .empty .empty) p p *ᵥ w) =
      R.move .empty p p *ᵥ (R.map lu p p *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, R.move_natural lu p p]
  have mv := R.move_J .empty .empty p p p u u
  have key : lam • u' = (lam * lam) • u' := by
    calc lam • u' = R.move .empty p p *ᵥ u := hm.symm
      _ = R.move .empty p p *ᵥ (R.map lu p p *ᵥ
          (R.J .empty .empty p p *ᵥ relTensorVec p u u)) := by rw [unitL]
      _ = R.map lu (flipLabel p) (flipLabel p) *ᵥ (R.move (.tensor .empty .empty) p p *ᵥ
          (R.J .empty .empty p p *ᵥ relTensorVec p u u)) := (nat _).symm
      _ = R.map lu (flipLabel p) (flipLabel p) *ᵥ (R.J .empty .empty (flipLabel p) (flipLabel p) *ᵥ
          relTensorVec (flipLabel p) (lam • u') (lam • u')) := by rw [mv, hm]
      _ = (lam * lam) • u' := by
        rw [relTensorVec_smul_left, relTensorVec_smul_right, smul_smul, mulVec_smul, mulVec_smul,
          unitL']
  have e := congrFun key (R.unitPt (flipLabel p))
  simp only [Pi.smul_apply, smul_eq_mul, u', Pi.single_eq_same, mul_one] at e
  have : lam = 1 := by
    have h2 : lam * (lam - 1) = 0 := by rw [mul_sub, ← e]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)
  rw [hm, this, one_smul]

/-- The unit point of the fermionic fibre: exponent `0`. -/
def fermionUnitPt (b : J₀) : R.fermionIdx .empty b b := ⟨false, R.unitPt (b, false)⟩

/-- The even part of the fermionic unit is the unit of the even fibre. -/
theorem fermionUnit_false (b : J₀) :
    (fun i : R.Idx .empty (b, false) (b, false) => (Pi.single (R.fermionUnitPt b) (1 : ℂ) :
      R.fermionIdx .empty b b → ℂ) ⟨false, i⟩) = Pi.single (R.unitPt (b, false)) 1 := by
  funext i
  by_cases hi : i = R.unitPt (b, false)
  · subst hi; simp [fermionUnitPt]
  · rw [Pi.single_eq_of_ne (fun h => hi (by cases h; rfl)), Pi.single_eq_of_ne hi]

/-- The odd part of the fermionic unit is zero. -/
theorem fermionUnit_true (b : J₀) :
    (fun i : R.Idx .empty (b, false) (b, true) => (Pi.single (R.fermionUnitPt b) (1 : ℂ) :
      R.fermionIdx .empty b b → ℂ) ⟨true, i⟩) = 0 := by
  funext i
  exact Pi.single_eq_of_ne (fun h => by cases h) _

/-- **The left unit constraint of the fermionic fibre.** -/
theorem fermionJ_unitL (X : Word L) (a c : J₀) (x : R.fermionIdx X a c → ℂ) :
    R.fermionMap ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ a c *ᵥ
      (R.fermionJ .empty X a c *ᵥ relTensorVec a (Pi.single (R.fermionUnitPt a) 1) x) = x := by
  funext ⟨u, o⟩
  refine (congrFun (R.fermionMap_mulVec _ a c _ u) o).trans ?_
  rw [R.fermionJ_mulVec', Fintype.sum_bool, R.fermionUnit_false, R.fermionUnit_true,
    relTensorVec_zero_left, mulVec_zero, zero_add]
  simp only [moveBy, one_mulVec]
  exact congrFun (R.J_unitL X (a, false) (c, u) fun j => x ⟨u, j⟩) o

/-- **The right unit constraint of the fermionic fibre**: on the exponent `1`
the fermion moves through the unit word, which fixes the unit point
(`move_unitPt`). -/
theorem fermionJ_unitR (X : Word L) (a c : J₀) (x : R.fermionIdx X a c → ℂ) :
    R.fermionMap ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ a c *ᵥ
      (R.fermionJ X .empty a c *ᵥ relTensorVec c x (Pi.single (R.fermionUnitPt c) 1)) = x := by
  funext ⟨u, o⟩
  refine (congrFun (R.fermionMap_mulVec _ a c _ u) o).trans ?_
  rw [R.fermionJ_mulVec', Fintype.sum_bool]
  have m0 : (fun j => (R.moveBy .empty c (c, false) *ᵥ
      (Pi.single (R.fermionUnitPt c) 1 : R.fermionIdx .empty c c → ℂ)) ⟨u, j⟩) =
      fun j => (Pi.single (R.fermionUnitPt c) 1 : R.fermionIdx .empty c c → ℂ) ⟨u, j⟩ := by
    funext j
    simp only [moveBy, one_mulVec]
  rw [m0]
  cases u with
  | false =>
    have m1 : (fun j => (R.moveBy .empty c (c, true) *ᵥ
        (Pi.single (R.fermionUnitPt c) 1 : R.fermionIdx .empty c c → ℂ)) ⟨false, j⟩) = 0 := by
      funext j
      simp only [moveBy]
      rw [moveBlock_mulVec_false, R.fermionUnit_true, mulVec_zero]
    rw [m1, R.fermionUnit_false, relTensorVec_zero_right, mulVec_zero, zero_add]
    exact congrFun (R.J_unitR X (a, false) (c, false) fun j => x ⟨false, j⟩) o
  | true =>
    have m1 : (fun j => (R.moveBy .empty c (c, true) *ᵥ
        (Pi.single (R.fermionUnitPt c) 1 : R.fermionIdx .empty c c → ℂ)) ⟨true, j⟩) =
        Pi.single (R.unitPt (c, true)) 1 := by
      funext j
      simp only [moveBy]
      rw [moveBlock_mulVec_true, R.fermionUnit_false]
      exact congrFun (R.move_unitPt (c, false)) j
    rw [m1, R.fermionUnit_true, relTensorVec_zero_right, mulVec_zero, add_zero]
    exact congrFun (R.J_unitR X (a, false) (c, true) fun j => x ⟨true, j⟩) o

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
