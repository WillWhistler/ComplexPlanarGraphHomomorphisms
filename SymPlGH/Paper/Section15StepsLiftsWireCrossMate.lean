module

public import SymPlGH.Paper.Section15StepsLiftsWireCross
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws
public import SymPlGH.Paper.Section15StepsStringsMaps
public import SymPlGH.Paper.Section15StepsStringsAssoc

/-!
# Section 15.11, Lemma 15.54 (PR4): the lift of a single wire passes the dual leg by the mate

The lift `P` passes the cup of `Vᵛ V` unchanged; by (L1) its passage through `Vᵛ V` is made letter by letter,
`(1 ⊗ R_V)(R_{Vᵛ} ⊗ 1)`, and `R_V^* R_V` is the balancing projection. Hence
`(R_{Vᵛ} ⊗ 1)(1 ⊗ coev) = (1 ⊗ R_V^*)(coev ⊗ 1)`, and the cap of `V Vᵛ` with the snake identity of the leg gives
`R_{Vᵛ} = (1 ⊗ 1 ⊗ ev)(1 ⊗ R_V^* ⊗ 1)(coev ⊗ 1 ⊗ 1)`, the mate of the passage through `V`.

* `balance_absorbs_passage`, `balance_absorbs_letters`, `letterPass_cup_eq`, `cupPass_coords`, `mate_core`: the
  algebra, in the coordinates: `∑ₐ σ(a, c) R_{Vᵛ}(a'', a) = ∑_b σ(a'', b) R_V(b, c)^*`.
* `mateOf`, `mateOf_eq`: the mate is the passage through `Vᵛ` followed by the snake of the leg.
* `legCupSplit`, `legCapJoin`, `legSnake`, `cap'_eq_kron`, `cupMap_eq_kron`, `appendCap_mul_appendCup`,
  `legSnake_eq_one`: the snake of the leg is the identity.
* `liftR_dual_eq_mate`, `liftR_dual_mate`: (PR4).
* `wireCross`: **Lemma 15.54** (`wireCross_statement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Core

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {L A B : Type} [Fintype L] [DecidableEq L]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "G" => F.Tup sort

theorem balanceWith_apply' {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (rX : (G → ℂ) → Matrix X X ℂ) (lX' : (G → ℂ) → Matrix X' X' ℂ) (x y : X) (x' y' : X') :
    balanceWith sort rX lX' (x, x') (y, y') =
      ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p *
        (rX (Pi.single p.1 1) x y * lX' (Pi.single p.2 1) x' y') := by
  simp only [balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]

/-- **The balancing absorbs the passage through the leg**: with `R (1 ⊗ r_A(η)) = (1 ⊗ r(η)) R` and a balanced
vector `σ`, `∑ r(y_i) ⊗ l_B(y'_i)` fixes `(l'', b) ↦ ∑ₐ σ(a, b) R(a'', l''; l, a)`. -/
theorem balance_absorbs_passage (RA : Matrix (A × L) (L × A) ℂ) (σ : A × B → ℂ)
    (r : (G → ℂ) → Matrix L L ℂ) (rA : (G → ℂ) → Matrix A A ℂ) (lB : (G → ℂ) → Matrix B B ℂ)
    (hRr : ∀ η, RA * ((1 : Matrix L L ℂ) ⊗ₖ rA η) = ((1 : Matrix A A ℂ) ⊗ₖ r η) * RA)
    (hσ : balanceWith sort rA lB *ᵥ σ = σ) (a'' : A) :
    balanceWith sort r lB * (Matrix.of fun (x : L × B) (l : L) => ∑ a, σ (a, x.2) * RA (a'', x.1) (l, a)) =
      Matrix.of fun (x : L × B) (l : L) => ∑ a, σ (a, x.2) * RA (a'', x.1) (l, a) := by
  have hr : ∀ η l3 l a, ∑ l'', r η l3 l'' * RA (a'', l'') (l, a) = ∑ a1, RA (a'', l3) (l, a1) * rA η a1 a := by
    intro η l3 l a
    have e := congrFun (congrFun (hRr η) (a'', l3)) (l, a)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e.symm
  ext ⟨l3, c⟩ l
  have hs := congrFun hσ
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, balanceWith_apply']
  calc ∑ l'', ∑ b, (∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p *
          (r (Pi.single p.1 1) l3 l'' * lB (Pi.single p.2 1) c b)) * ∑ a, σ (a, b) * RA (a'', l'') (l, a)
      = ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p * ∑ b, ∑ a, lB (Pi.single p.2 1) c b * σ (a, b) *
          ∑ l'', r (Pi.single p.1 1) l3 l'' * RA (a'', l'') (l, a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, l'', 2, b]; rw [Finset.sum_comm]
        conv_lhs => enter [2, l'']; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, p]; rw [Finset.sum_comm]
        conv_lhs => enter [2, p, 2, b]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun l'' _ => by ring
    _ = ∑ a1, RA (a'', l3) (l, a1) * ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p *
          ∑ a, ∑ b, rA (Pi.single p.1 1) a1 a * lB (Pi.single p.2 1) c b * σ (a, b) := by
        simp only [hr]
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, p, 2, b]; rw [Finset.sum_comm]
        conv_lhs => enter [2, p]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, a1, 2, p]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, σ (a, c) * RA (a'', l3) (l, a) := by
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [← hs (a1, c), mul_comm ((balanceWith sort rA lB *ᵥ σ) (a1, c))]
        congr 1
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, balanceWith_apply']
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, g1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, g1, 2, a]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, a]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g1 _ =>
          Finset.sum_congr rfl fun g2 _ => by ring

/-- **The mate, in the coordinates** (Lemma 15.54, (PR4)): if `R_B (∑ₐ σ(a, ·) R_A(a'', ·)) = b_{r_B, l} (σ(a'', ·) ⊗ 1)`,
with `R_B^* R_B = b_{r, l_B}`, `R_B^* b_{r_B, l} = R_B^*`, `R_A (1 ⊗ r_A(η)) = (1 ⊗ r(η)) R_A` and `σ` balanced, then
`∑ₐ σ(a, c) R_A(a'', l₃; l, a) = ∑_b σ(a'', b) R_B(b, l; l₃, c)^*`. -/
theorem mate_core (RA : Matrix (A × L) (L × A) ℂ) (RB : Matrix (B × L) (L × B) ℂ) (σ : A × B → ℂ)
    (r l : (G → ℂ) → Matrix L L ℂ) (rA : (G → ℂ) → Matrix A A ℂ) (lB rB : (G → ℂ) → Matrix B B ℂ)
    (hQ : RBᴴ * RB = balanceWith sort r lB) (hRBb : RBᴴ * balanceWith sort rB l = RBᴴ)
    (hRr : ∀ η, RA * ((1 : Matrix L L ℂ) ⊗ₖ rA η) = ((1 : Matrix A A ℂ) ⊗ₖ r η) * RA)
    (hσ : balanceWith sort rA lB *ᵥ σ = σ) (a'' : A)
    (h1 : RB * (Matrix.of fun (x : L × B) (l : L) => ∑ a, σ (a, x.2) * RA (a'', x.1) (l, a)) =
      balanceWith sort rB l * Matrix.of fun (x : B × L) (l' : L) => σ (a'', x.1) * if x.2 = l' then 1 else 0)
    (l3 : L) (c : B) (l' : L) :
    ∑ a, σ (a, c) * RA (a'', l3) (l', a) = ∑ b, σ (a'', b) * star (RB (b, l') (l3, c)) := by
  have k : RBᴴ * (RB * (Matrix.of fun (x : L × B) (l : L) => ∑ a, σ (a, x.2) * RA (a'', x.1) (l, a))) =
      RBᴴ * (balanceWith sort rB l * Matrix.of fun (x : B × L) (l' : L) => σ (a'', x.1) * if x.2 = l' then 1 else 0) := by
    rw [h1]
  rw [← Matrix.mul_assoc, hQ, balance_absorbs_passage sort RA σ r rA lB hRr hσ a'', ← Matrix.mul_assoc, hRBb] at k
  have e := congrFun (congrFun k (l3, c)) l'
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [e]
  exact Finset.sum_congr rfl fun b _ => by ring

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The passage through `Vᵛ V`, letter by letter, applied to the cup**, in coordinates:
`(ε ⊗ 1)(1 ⊗ R_B)(R_A ⊗ 1)(1 ⊗ s) ι = (ε ⊗ 1) Ξ`, with `Ξ(a', b', l'; l) = ∑ R_B(b', l'; l'', b) σ(a, b) R_A(a', l''; l, a)`. -/
theorem letterPass_cup_eq (ε : Matrix W (A × B) ℂ) (RA : Matrix (A × L) (L × A) ℂ) (RB : Matrix (B × L) (L × B) ℂ)
    (s : Matrix (A × B) G ℂ) :
    (ε ⊗ₖ (1 : Matrix L L ℂ)).submatrix id (Equiv.prodAssoc A B L).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ RB).submatrix id (Equiv.prodAssoc A L B) *
        (RA ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc L A B).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ s) * (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0) =
      (ε ⊗ₖ (1 : Matrix L L ℂ)) * Matrix.of fun (x : (A × B) × L) (l : L) =>
        ∑ l'', ∑ b, RB (x.1.2, x.2) (l'', b) * ∑ a, (s *ᵥ fun _ => 1) (a, b) * RA (x.1.1, l'') (l, a) := by
  ext ⟨w, l'⟩ l
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.mulVec,
    dotProduct, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.1, x.2.2.2.2.2, x.2.2.2.2.1, x.2.2.1, x.2.1, x.1),
    fun y => (y.2.2.2.2.2, y.2.2.2.2.1, y.2.2.2.1, y.1, y.2.2.1, y.2.1), fun x => rfl, fun y => rfl⟩ _ _
    (fun x => by simp only [Equiv.coe_fn_mk]; ring)

/-- **The balancing on `Vᵛ ⊗ V` absorbs the passage through the two letters**: with `R_B (l(η) ⊗ 1) = (l_B(η) ⊗ 1) R_B`
and `b_{r_A, l} R_A = R_A`, `(b_{r_A, l_B} ⊗ 1) Ξ = Ξ`. -/
theorem balance_absorbs_letters (RA : Matrix (A × L) (L × A) ℂ) (RB : Matrix (B × L) (L × B) ℂ) (σ : A × B → ℂ)
    (l : (G → ℂ) → Matrix L L ℂ) (rA : (G → ℂ) → Matrix A A ℂ) (lB : (G → ℂ) → Matrix B B ℂ)
    (hRl : ∀ η, RB * (l η ⊗ₖ (1 : Matrix B B ℂ)) = (lB η ⊗ₖ (1 : Matrix L L ℂ)) * RB)
    (hRA : balanceWith sort rA l * RA = RA) :
    (balanceWith sort rA lB ⊗ₖ (1 : Matrix L L ℂ)) * (Matrix.of fun (x : (A × B) × L) (l' : L) =>
        ∑ l'', ∑ b, RB (x.1.2, x.2) (l'', b) * ∑ a, σ (a, b) * RA (x.1.1, l'') (l', a)) =
      Matrix.of fun (x : (A × B) × L) (l' : L) =>
        ∑ l'', ∑ b, RB (x.1.2, x.2) (l'', b) * ∑ a, σ (a, b) * RA (x.1.1, l'') (l', a) := by
  have hRl_e : ∀ η b'' l' l'' b, ∑ b', lB η b'' b' * RB (b', l') (l'', b) = ∑ l4, RB (b'', l') (l4, b) * l η l4 l'' := by
    intro η b'' l' l'' b
    have e := congrFun (congrFun (hRl η) (b'', l')) (l'', b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e.symm
  have hRA_e : ∀ a'' l4 l' a, ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p *
      ∑ a', ∑ l'', rA (Pi.single p.1 1) a'' a' * l (Pi.single p.2 1) l4 l'' * RA (a', l'') (l', a) =
        RA (a'', l4) (l', a) := by
    intro a'' l4 l' a
    have e := congrFun (congrFun hRA (a'', l4)) (l', a)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [balanceWith_apply'] at e
    rw [← e]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l'' _ => Finset.sum_congr rfl fun p _ => by ring
  ext ⟨⟨a'', b''⟩, l'⟩ l0
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, balanceWith_apply']
  calc ∑ a', ∑ b', (∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p *
          (rA (Pi.single p.1 1) a'' a' * lB (Pi.single p.2 1) b'' b')) *
          ∑ l'', ∑ b, RB (b', l') (l'', b) * ∑ a, σ (a, b) * RA (a', l'') (l0, a)
      = ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p * ∑ a', ∑ l'', ∑ b,
          rA (Pi.single p.1 1) a'' a' * (∑ b', lB (Pi.single p.2 1) b'' b' * RB (b', l') (l'', b)) *
            ∑ a, σ (a, b) * RA (a', l'') (l0, a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.2.2, x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.1),
          fun y => (y.2.1, y.2.2.2.2.2, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.1), fun x => rfl, fun y => rfl⟩ _ _
          (fun x => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ l4, ∑ b, RB (b'', l') (l4, b) * ∑ a, σ (a, b) * ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p *
          ∑ a', ∑ l'', rA (Pi.single p.1 1) a'' a' * l (Pi.single p.2 1) l4 l'' * RA (a', l'') (l0, a) := by
        simp only [hRl_e]
        simp only [Finset.mul_sum, Finset.sum_mul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.2.2, x.2.2.2.1, x.2.2.2.2.1, x.1, x.2.1, x.2.2.1),
          fun y => (y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, y.2.1, y.2.2.1, y.1), fun x => rfl, fun y => rfl⟩ _ _
          (fun x => by simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by simp only [hRA_e]

/-- **The passage through `Vᵛ V` applied to the cup, after the adjoint of the concatenation** (Lemma 15.54, (PR4)):
from `(ε ⊗ 1) Ξ = (κ ⊗ 1) b_{r_𝒩, l} ι'` with `ε^* κ = s`, `ε^* ε = b_{r_A, l_B}` and `s r_𝒩(η) = (1 ⊗ r_B(η)) s`,
`R_B (∑ₐ σ(a, ·) R_A(a'', ·)) = b_{r_B, l} (σ(a'', ·) ⊗ 1)` for `σ = s 𝟙`. -/
theorem cupPass_coords (ε : Matrix W (A × B) ℂ) (RA : Matrix (A × L) (L × A) ℂ) (RB : Matrix (B × L) (L × B) ℂ)
    (s : Matrix (A × B) G ℂ) (κ : Matrix W G ℂ) (l : (G → ℂ) → Matrix L L ℂ) (rA : (G → ℂ) → Matrix A A ℂ)
    (lB rB : (G → ℂ) → Matrix B B ℂ) (lr : (G → ℂ) → Matrix G G ℂ)
    (hE1 : (ε ⊗ₖ (1 : Matrix L L ℂ)).submatrix id (Equiv.prodAssoc A B L).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ RB).submatrix id (Equiv.prodAssoc A L B) *
        (RA ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc L A B).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ s) * (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0) =
      (κ ⊗ₖ (1 : Matrix L L ℂ)) * balanceWith sort lr l *
        (Matrix.of fun (p : G × L) (x : L) => if p.2 = x then (1 : ℂ) else 0))
    (hκ : εᴴ * κ = s) (hεε : εᴴ * ε = balanceWith sort rA lB)
    (hs : ∀ η, s * lr η = ((1 : Matrix A A ℂ) ⊗ₖ rB η) * s)
    (hRl : ∀ η, RB * (l η ⊗ₖ (1 : Matrix B B ℂ)) = (lB η ⊗ₖ (1 : Matrix L L ℂ)) * RB)
    (hRA : balanceWith sort rA l * RA = RA) (a'' : A) :
    RB * (Matrix.of fun (x : L × B) (l' : L) => ∑ a, (s *ᵥ fun _ => 1) (a, x.2) * RA (a'', x.1) (l', a)) =
      balanceWith sort rB l * Matrix.of fun (x : B × L) (l' : L) =>
        (s *ᵥ fun _ => 1) (a'', x.1) * if x.2 = l' then 1 else 0 := by
  rw [letterPass_cup_eq] at hE1
  have k := congrArg (fun X => (εᴴ ⊗ₖ (1 : Matrix L L ℂ)) * X) hE1
  simp only at k
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hεε,
    balance_absorbs_letters sort RA RB _ l rA lB hRl hRA, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hκ] at k
  have hb : (s ⊗ₖ (1 : Matrix L L ℂ)) * balanceWith sort lr l =
      balanceWith sort (fun η => (1 : Matrix A A ℂ) ⊗ₖ rB η) l * (s ⊗ₖ (1 : Matrix L L ℂ)) := by
    simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hs]
  rw [hb] at k
  ext ⟨b'', l'⟩ l0
  have e := congrFun (congrFun k ((a'', b''), l')) l0
  rw [Matrix.of_apply] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  refine e.trans ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, balanceWith_apply', Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2), fun y => (y.2.1, y.1, y.2.2.1, y.2.2.2),
    fun x => rfl, fun y => rfl⟩ _ _ (fun x => by simp only [Equiv.coe_fn_mk])

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **The mate of a passage through `B`** (the shape of `liftMate`): `(1 ⊗ absorb)(1 ⊗ 1 ⊗ ev)(1 ⊗ R_B^* ⊗ 1)((s ⊗ 1) ins ⊗ 1)`. -/
def mateOf (RB : Matrix (B × L) (L × B) ℂ) (s : Matrix (A × B) G ℂ) (ev : Matrix E (B × A) ℂ)
    (absorbR : Matrix L (L × E) ℂ) : Matrix (A × L) (L × A) ℂ :=
  let insL : Matrix (G × L) L ℂ := Matrix.of fun p x => if p.2 = x then 1 else 0
  let M1 : Matrix ((((A × B) × L) × A)) (L × A) ℂ := ((s ⊗ₖ (1 : Matrix L L ℂ)) * insL) ⊗ₖ (1 : Matrix A A ℂ)
  let M2 : Matrix (A × ((L × B) × A)) (A × ((B × L) × A)) ℂ := (1 : Matrix A A ℂ) ⊗ₖ (RBᴴ ⊗ₖ (1 : Matrix A A ℂ))
  let M3 : Matrix (A × (L × E)) (A × (L × (B × A))) ℂ := (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ ev)
  ((1 : Matrix A A ℂ) ⊗ₖ absorbR) *
    (M3 * ((M2 * M1.submatrix (fun x : A × ((B × L) × A) => (((x.1, x.2.1.1), x.2.1.2), x.2.2)) id).submatrix
      (fun x : A × (L × (B × A)) => (x.1, ((x.2.1, x.2.2.1), x.2.2.2))) id))

/-- **The mate is the passage followed by the snake** (Lemma 15.54, (PR4)): from the coordinates of the mate
(`mate_core`) and `R_A (1 ⊗ r_A(η)) = (1 ⊗ r(η)) R_A`, the mate is `R_A (1 ⊗ Y)`, with
`Y = (absorb)(1 ⊗ ev)(σ ⊗ 1)` the snake of the leg. -/
theorem mateOf_eq (RA : Matrix (A × L) (L × A) ℂ) (RB : Matrix (B × L) (L × B) ℂ) (s : Matrix (A × B) G ℂ)
    (ev : Matrix E (B × A) ℂ) (r : (G → ℂ) → Matrix L L ℂ) (rA : (G → ℂ) → Matrix A A ℂ) (νE : E → G → ℂ)
    (hcore : ∀ a'' c l3 l', ∑ a, (s *ᵥ fun _ => 1) (a, c) * RA (a'', l3) (l', a) =
      ∑ b, (s *ᵥ fun _ => 1) (a'', b) * star (RB (b, l') (l3, c)))
    (hRr : ∀ η, RA * ((1 : Matrix L L ℂ) ⊗ₖ rA η) = ((1 : Matrix A A ℂ) ⊗ₖ r η) * RA) :
    mateOf sort RB s ev (Matrix.of fun x' (p : L × E) => r (νE p.2) x' p.1) =
      RA * ((1 : Matrix L L ℂ) ⊗ₖ Matrix.of fun a3 a => ∑ e, ∑ a1, rA (νE e) a3 a1 *
        ∑ b, (s *ᵥ fun _ => 1) (a1, b) * ev e (b, a)) := by
  have hr : ∀ η a' l' l a1, ∑ l'', r η l' l'' * RA (a', l'') (l, a1) = ∑ a3, RA (a', l') (l, a3) * rA η a3 a1 := by
    intro η a' l' l a1
    have e := congrFun (congrFun (hRr η) (a', l')) (l, a1)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e.symm
  ext ⟨a', l'⟩ ⟨l, a⟩
  simp only [mateOf, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.conjTranspose_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  have h1 : ∀ l'' b, (∑ b', star (RB (b', l) (l'', b)) * ∑ g, s (a', b') g) =
      ∑ a1, (s *ᵥ fun _ => 1) (a1, b) * RA (a', l'') (l, a1) := by
    intro l'' b
    rw [hcore a' b l'' l]
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [h1]
  calc ∑ l'', ∑ e, r (νE e) l' l'' * ∑ b, ev e (b, a) * ∑ a1, (s *ᵥ fun _ => 1) (a1, b) * RA (a', l'') (l, a1)
      = ∑ e, ∑ b, ∑ a1, ev e (b, a) * (s *ᵥ fun _ => 1) (a1, b) * ∑ l'', r (νE e) l' l'' * RA (a', l'') (l, a1) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1), fun y => (y.2.2.2, y.1, y.2.1, y.2.2.1),
          fun x => rfl, fun y => rfl⟩ _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ e, ∑ b, ∑ a1, ev e (b, a) * (s *ᵥ fun _ => 1) (a1, b) * ∑ a3, RA (a', l') (l, a3) * rA (νE e) a3 a1 := by
        simp only [hr]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2.2, x.1, x.2.2.1, x.2.1), fun y => (y.2.1, y.2.2.2, y.2.2.1, y.1),
          fun x => rfl, fun y => rfl⟩ _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

end Core

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ar" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Br" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]

variable (M sort) in
/-- The cup of `Vᵛ V` split by the concatenation, `s = ε^* cup : 𝒩 → (𝒩 ⊗ Vᵛ) ⊗ (𝒩 ⊗ V)`. -/
abbrev legCupSplit : Matrix (Ar × Br) G ℂ :=
  (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl)ᴴ * cupMap (shoreFamily M) sort

variable (M sort) in
/-- The cap of `V Vᵛ` after the concatenation, `ev = cap' ε : (𝒩 ⊗ V) ⊗ (𝒩 ⊗ Vᵛ) → 𝒩 ⊗ ∅`. -/
abbrev legCapJoin : Matrix (G × strType q []) (Br × Ar) ℂ :=
  cap' M sort * strConcatTo (shoreKindCharts M) sort [true] [false] [true, false] rfl

variable (M sort) in
/-- **The snake of the leg** `Vᵛ → Vᵛ`: the cup of `Vᵛ V` beside the unit, the cap of `V Vᵛ`, and the right action
of the list left over. -/
def legSnake : Matrix Ar Ar ℂ :=
  Matrix.of fun a3 a => ∑ e : G × strType q [], ∑ a1,
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single e.1 1) a3 a1 *
      ∑ b, (legCupSplit M sort *ᵥ fun _ => 1) (a1, b) * legCapJoin M sort e (b, a)

/-- **(PR4) from the snake** (Lemma 15.54): with (L1) and the cup of `Vᵛ V` passed unchanged, the passage of the
lift through `Vᵛ` is the mate of its passage through `V`, followed by the snake of the leg. -/
theorem liftR_dual_eq_mate (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Pw)
    (hcup : LiftPassesUnchanged Pw [false, true] (cupMap (shoreFamily M) sort)) :
    liftMate Pw = Pw.R [false] * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ legSnake M sort) := by
  obtain ⟨hRRA, hRRA', hRlA, hRrA, -⟩ := Pw.isPass [false]
  obtain ⟨hRRB, hRRB', hRlB, hRrB, -⟩ := Pw.isPass [true]
  set ε := strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl with hε
  have hco : ε * εᴴ = 1 := strConcatTo_coisometry _ _ _ _ _ _
  have hεε : εᴴ * ε = balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]))
      (adjLeft (Y := strType q [true]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ (shoreKindCharts M) sort [false] [true]
  have hcupε : cupMap (shoreFamily M) sort = ε * legCupSplit M sort := by
    rw [legCupSplit, ← Matrix.mul_assoc, hco, Matrix.one_mul]
  -- the cup passed, letter by letter
  have hE1 : Pw.R [false, true] * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ε) = _ := liftR_concat Pw hL1 [false] [true]
  have hc := hcup
  unfold LiftPassesUnchanged at hc
  rw [hcupε, show (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (ε * legCupSplit M sort) =
      ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ε) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ legCupSplit M sort) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc] at hc
  rw [hE1, ← hcupε] at hc
  have hs : ∀ η, legCupSplit M sort * listRight (shoreFamily M) sort η =
      ((1 : Matrix Ar Ar ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) *
        legCupSplit M sort := by
    intro η
    rw [legCupSplit, Matrix.mul_assoc, cupMap_listRight, ← Matrix.mul_assoc]
    rw [show ε ᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false, true]) η =
      ((1 : Matrix Ar Ar ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) * εᴴ from
      strConcat_adjoint_adjRight (M := M) [false] [true] η, Matrix.mul_assoc]
  have hRA : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false])) Pw.Λ.bim.l *
      Pw.R [false] = Pw.R [false] := by
    rw [← hRRA', Matrix.mul_assoc, hRRA, liftR_mul_balance]
  have hRBb : (Pw.R [true])ᴴ * balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
      Pw.Λ.bim.l = (Pw.R [true])ᴴ :=
    mul_balance_of_gram _ _ (by rw [Matrix.conjTranspose_conjTranspose, hRRB'])
      (balanceWith_idem (isRightActionOf_adjRight _) Pw.Λ.bim.isLeftActionOf)
  have hσ : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]))
      (adjLeft (Y := strType q [true]) (shoreFamily M) sort) *ᵥ (legCupSplit M sort *ᵥ fun _ => 1) =
      legCupSplit M sort *ᵥ fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, ← hεε, legCupSplit, Matrix.mul_assoc, ← Matrix.mul_assoc ε, hco, Matrix.one_mul]
  have hh1 := fun a'' => cupPass_coords sort ε (Pw.R [false]) (Pw.R [true]) (legCupSplit M sort)
    (cupMap (shoreFamily M) sort) Pw.Λ.bim.l
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]))
    (adjLeft (Y := strType q [true]) (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) (listRight (shoreFamily M) sort)
    hc rfl hεε hs hRlB hRA a''
  have hcore := fun a'' c l3 l' => mate_core sort (Pw.R [false]) (Pw.R [true]) (legCupSplit M sort *ᵥ fun _ => 1)
    Pw.Λ.bim.r Pw.Λ.bim.l (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]))
    (adjLeft (Y := strType q [true]) (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) hRRB hRBb hRrA hσ a'' (hh1 a'') l3 c l'
  exact mateOf_eq sort (Pw.R [false]) (Pw.R [true]) (legCupSplit M sort) (legCapJoin M sort) Pw.Λ.bim.r
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false])) (fun e => Pi.single e.1 1) hcore hRrA

/-! ### The snake of the leg -/

theorem cap'_eq_kron :
    cap' M sort = (1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q []) (strType q [true, false]) ℂ from legCapVec q) := by
  ext ⟨g, u⟩ ⟨g', t⟩
  change star (cupMap' (shoreFamily M) (q := q) sort (g', t) g) =
    (1 : Matrix G G ℂ) g g' * (if t.1 = t.2.1 then (1 : ℂ) else 0)
  simp only [cupMap', insertVec, Matrix.of_apply, Matrix.one_apply]
  obtain ⟨y, z, v⟩ := t
  simp only [legCupVec]
  rcases eq_or_ne g' g with rfl | h
  · by_cases h' : y = z <;> simp [h']
  · simp [h, Ne.symm h]

theorem cupMap_eq_kron :
    cupMap (shoreFamily M) (q := q) sort =
      ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ)) *
        emptyIns (M := M) (sort := sort) (q := q) := by
  ext ⟨g, ⟨y, z, v⟩⟩ g'
  simp only [cupMap, insertVec, legCupVec, emptyIns, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  rw [legCapVec_conj_apply]
  by_cases h : g = g' <;> simp [h]

/-- **The snake of the leg in the coordinates of the strings**: `(1 ⊗ ev)(cup ⊗ 1) = 1` on `Vᵛ`. -/
theorem appendCap_mul_appendCup :
    (show Matrix (strType q [false]) (strType q [false, true, false]) ℂ from
        appendRightMap (q := q) [false] (S := [true, false]) (S' := []) (legCapVec q)) *
      (show Matrix (strType q [false, true, false]) (strType q [false]) ℂ from
        appendLeftMap (q := q) (S := []) (S' := [false, true]) [false] (legCapVec q)ᴴ) = 1 := by
  ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
  change ∑ k : Fin q × (Fin q × (Fin q × Unit)),
      ((1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) ⊗ₖ legCapVec q) ((x, ()), ()) ((k.1, ()), k.2) *
        (((legCapVec q)ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) ((k.1, (k.2.1, ())), (k.2.2.1, ()))
          ((), (x', ()))) = (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) (x, ()) (x', ())
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, legCapVec, Matrix.of_apply, Prod.mk.injEq, and_true, apply_ite star, star_one,
    star_zero]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The snake of the leg is the identity** (Lemma 15.54, (PR4)): the cup of `Vᵛ V`, the cap of `V Vᵛ` and the
absorption of the list are, through the concatenations, `(1 ⊗ ev)(cup ⊗ 1) = 1` on the coordinates of `Vᵛ`. -/
theorem legSnake_eq_one : legSnake M sort = 1 := by
  set K := shoreKindCharts M with hK
  set e0 := strConcatTo K sort [false] [] [false] rfl with he0
  set e1 := strConcatTo K sort [false] [true] [false, true] rfl with he1
  set e2 := strConcatTo K sort [true] [false] [true, false] rfl with he2
  set eL := strConcatTo K sort [false] [true, false] [false, true, false] rfl with heL
  set eR := strConcatTo K sort [false, true] [false] [false, true, false] rfl with heR
  set eN := strConcatTo K sort [] [false] [false] rfl with heN
  set aR : Matrix (strType q [false]) (strType q [false, true, false]) ℂ :=
    appendRightMap (q := q) [false] (S := [true, false]) (S' := []) (legCapVec q) with haR
  set aL : Matrix (strType q [false, true, false]) (strType q [false]) ℂ :=
    appendLeftMap (q := q) (S := []) (S' := [false, true]) [false] (legCapVec q)ᴴ with haL
  set σ := legCupSplit M sort *ᵥ fun _ => 1 with hσdef
  set insA : Matrix (G × Ar) Ar ℂ := Matrix.of fun p a => if p.2 = a then 1 else 0 with hinsA
  set Vσ : Matrix (Ar × (Br × Ar)) Ar ℂ := Matrix.of fun x a => σ (x.1, x.2.1) * if x.2.2 = a then 1 else 0 with hVσ
  -- the concatenation with the empty string on the right is the right action
  have hF9 : ∀ g t r1 (r2 : G × strType q []), e0 (g, t) (r1, r2) =
      adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single r2.1 1) (g, t) r1 := by
    intro g t r1 r2
    rw [he0, strConcatTo_apply, ite_eq_left (Subsingleton.elim _ _), mul_one]
    rfl
  -- the snake through the concatenations
  have hS1 : ∀ ev : Matrix (G × strType q []) (Br × Ar) ℂ,
      (Matrix.of fun a3 a => ∑ e : G × strType q [], ∑ a1,
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (Pi.single e.1 1) a3 a1 *
          ∑ b, σ (a1, b) * ev e (b, a)) = e0 * ((1 : Matrix Ar Ar ℂ) ⊗ₖ ev) * Vσ := by
    intro ev
    ext ⟨g, t⟩ a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, hVσ, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, hF9]
    simp only [Finset.mul_sum, Finset.sum_mul]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1, x.2.1),
      fun y => (y.2.2.2.2.1, y.2.2.2.2.2, y.1, y.2.1, y.2.2.1, y.2.2.2.1), fun x => rfl, fun y => rfl⟩ _ _
      (fun x => by simp only [Equiv.coe_fn_mk]; ring)
  have hV : Vσ = ((legCupSplit M sort ⊗ₖ (1 : Matrix Ar Ar ℂ)) * insA).submatrix (Equiv.prodAssoc Ar Br Ar).symm id := by
    ext ⟨a1, b, a2⟩ a
    simp only [hVσ, hσdef, hinsA, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Equiv.prodAssoc_symm_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mulVec,
      dotProduct, mul_one, mul_ite, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hσbal : balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [false]))
      (adjLeft (Y := strType q [true]) (shoreFamily M) sort) *ᵥ σ = σ := by
    have hεε : e1ᴴ * e1 = balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [false]))
        (adjLeft (Y := strType q [true]) (shoreFamily M) sort) := strConcat_adjoint_mul_succ K sort [false] [true]
    have hco : e1 * e1ᴴ = 1 := strConcatTo_coisometry _ _ _ _ _ _
    rw [hσdef, Matrix.mulVec_mulVec, ← hεε, legCupSplit, Matrix.mul_assoc, ← Matrix.mul_assoc e1, hco,
      Matrix.one_mul]
  have hBV : balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [false]))
      (fun η => adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Ar Ar ℂ)) * Vσ = Vσ := by
    ext ⟨a1, b, a2⟩ a
    have e := congrFun hσbal (a1, b)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, balanceWith_apply'] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [balanceWith_apply', hVσ, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    split_ifs with h
    · refine Eq.trans ?_ e
      simp only [adjLeft, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero]
    · rfl
  have hF8 : eN * ((emptyIns (M := M) (sort := sort) (q := q)) ⊗ₖ (1 : Matrix Ar Ar ℂ)) * insA = 1 := by
    have hM : ((emptyIns (M := M) (sort := sort) (q := q)) ⊗ₖ (1 : Matrix Ar Ar ℂ)) * insA =
        Matrix.of fun (p : (G × strType q []) × Ar) (a : Ar) => (1 : ℂ) * (if p.2 = a then 1 else 0) := by
      ext ⟨⟨g, u⟩, a2⟩ a
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [hinsA, emptyIns, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_ite_irrel, Finset.sum_const_zero]
    ext x a
    have key := congrFun (strConcat_nil_mulVec (shoreKindCharts M) sort [false] (fun _ => (1 : ℂ))
      (fun p => if p = a then 1 else 0)) x
    rw [Matrix.mul_assoc, hM]
    refine Eq.trans key ?_
    have hu : adjLeft (Y := strType q [false]) (shoreFamily M) sort (fun _ => 1) = 1 := adjLeft_unit _ _
    rw [hu, Matrix.one_mulVec, Matrix.one_apply]
  have hεL : eLᴴ * eL = balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [false]))
      (adjLeft (Y := strType q [true, false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ K sort [false] [true, false]
  have hint : ((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [false]))
      (fun η => adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Ar Ar ℂ)) =
      balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [false]))
        (adjLeft (Y := strType q [true, false]) (shoreFamily M) sort) * ((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) :=
    balanceWith_intertwine_right _ _ _ e2 fun g => strConcat_adjLeft (K := K) [true] [false] _
  have hE2V : ((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * Vσ = eLᴴ * (eL * (((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * Vσ)) := by
    calc ((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * Vσ
        = ((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [false]))
            (fun η => adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Ar Ar ℂ)) * Vσ) := by
          rw [hBV]
      _ = eLᴴ * (eL * (((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * Vσ)) := by
          rw [← Matrix.mul_assoc, hint, ← hεL]
          simp only [Matrix.mul_assoc]
  have hA : eL * ((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) =
      (eR * (e1 ⊗ₖ (1 : Matrix Ar Ar ℂ))).submatrix id (Equiv.prodAssoc Ar Br Ar).symm :=
    strConcat_assoc K sort [false] [true] [false] [false, true, false] rfl rfl
  have hcup1 : e1 * legCupSplit M sort = cupMap (shoreFamily M) sort := by
    rw [legCupSplit, ← Matrix.mul_assoc, strConcatTo_coisometry, Matrix.one_mul]
  have hR1 : eL * (((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * Vσ) = eR * (cupMap (shoreFamily M) sort ⊗ₖ (1 : Matrix Ar Ar ℂ)) * insA := by
    rw [← Matrix.mul_assoc, hA, hV, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.mul_assoc eR,
      ← Matrix.mul_assoc (e1 ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hcup1, Matrix.mul_assoc]
  have hF2 : ((1 : Matrix G G ℂ) ⊗ₖ aL) * eN =
      eR * (((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ)) ⊗ₖ (1 : Matrix Ar Ar ℂ)) :=
    strConcat_mapFirst K sort [false] (S := []) (S' := [false, true]) (legCapVec q)ᴴ (legCap_hom M).adjoint
  have hL : eR * (cupMap (shoreFamily M) sort ⊗ₖ (1 : Matrix Ar Ar ℂ)) * insA = (1 : Matrix G G ℂ) ⊗ₖ aL := by
    rw [cupMap_eq_kron, show (((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ)) *
        emptyIns (M := M) (sort := sort) (q := q)) ⊗ₖ (1 : Matrix Ar Ar ℂ) =
      (((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ)) ⊗ₖ
        (1 : Matrix Ar Ar ℂ)) * (emptyIns (M := M) (sort := sort) (q := q) ⊗ₖ (1 : Matrix Ar Ar ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, ← hF2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc eN, hF8, Matrix.mul_one]
  have hF1 : ((1 : Matrix G G ℂ) ⊗ₖ aR) * eL =
      e0 * ((1 : Matrix Ar Ar ℂ) ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q []) (strType q [true, false]) ℂ from legCapVec q))) :=
    strConcat_mapSecond K sort [false] (S := [true, false]) (S' := []) (legCapVec q)
  have hcoL : eL * eLᴴ = 1 := strConcatTo_coisometry _ _ _ _ _ _
  have hRt : e0 * ((1 : Matrix Ar Ar ℂ) ⊗ₖ cap' M sort) * eLᴴ = (1 : Matrix G G ℂ) ⊗ₖ aR := by
    rw [cap'_eq_kron, ← hF1, Matrix.mul_assoc, hcoL, Matrix.mul_one]
  have hsn : aR * aL = 1 := appendCap_mul_appendCup
  have hS := hS1 (legCapJoin M sort)
  calc legSnake M sort = e0 * ((1 : Matrix Ar Ar ℂ) ⊗ₖ (cap' M sort * e2)) * Vσ := hS
    _ = e0 * ((1 : Matrix Ar Ar ℂ) ⊗ₖ cap' M sort) * (((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * Vσ) := by
        rw [show (1 : Matrix Ar Ar ℂ) ⊗ₖ (cap' M sort * e2) =
          ((1 : Matrix Ar Ar ℂ) ⊗ₖ cap' M sort) * ((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = (e0 * ((1 : Matrix Ar Ar ℂ) ⊗ₖ cap' M sort) * eLᴴ) * (eL * (((1 : Matrix Ar Ar ℂ) ⊗ₖ e2) * Vσ)) := by
        conv_lhs => rw [hE2V]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix G G ℂ) ⊗ₖ aR) * ((1 : Matrix G G ℂ) ⊗ₖ aL) := by rw [hRt, hR1, hL]
    _ = 1 := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hsn, Matrix.one_kronecker_one]

/-- **Lemma 15.54 (PR4)**: with (L1) and the cup of `Vᵛ V` passed unchanged, the lift passes the dual leg by the mate
of its passage through the leg, `R_{Vᵛ} = (1 ⊗ 1 ⊗ ev)(1 ⊗ R_V^* ⊗ 1)(coev ⊗ 1 ⊗ 1)` on `X^♮ ⊗_𝒩 (𝒩 ⊗ Vᵛ)`. -/
theorem liftR_dual_mate (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Pw)
    (hcup : LiftPassesUnchanged Pw [false, true] (cupMap (shoreFamily M) sort)) :
    Pw.R [false] = liftMate Pw * balanceWith sort Pw.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort) := by
  rw [liftR_dual_eq_mate Pw hL1 hcup, legSnake_eq_one, Matrix.one_kronecker_one, Matrix.mul_one, liftR_mul_balance]

end Shore

section Statement

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}

/-- **Lemma 15.54 ((10j) One single-wire lift passes another).** For the lift `P` of a single wire at the place `c`
(with (L1), the range rule (10i), the caps of the leg uncut (10h) for the passages of Lemma 15.39 with their seeds
and host, and the lifted unit of `P` passing `T_Q`), and the lift `Q` of a single wire at the place `c'` with a
realisation that carries its lifted unit to a positive multiple of `𝗎_{c'}`, the passage `c_{P,Q}` has the laws
of Lemma 15.54 and (PR1)–(PR4). -/
theorem wireCross {N : ℕ} {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    [Nonempty pair.rightSupport]
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc') (h39 : FinePasses39 M d sort pc FPc)
    (hsh : Corner.FinePassesSeedHost M d sort pc FPc)
    (hcaps : capsUncut_statement (FP := fun T => FPc (padded T)) FPc)
    (b b' : Bool) (Pw : LiftedString (FP := fun T => FPc (padded T)) [(b, false)])
    (Qw : LiftedString (FP := FP') [(b', false)])
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ)
    (hrange : rangeRule_statement b Pw) (hL1 : rule_L1 Pw)
    (hvec : ∀ uP, IsLiftedVector Pw (fun _ => 1) uP → LiftedVectorPasses Pw uP (realPow 1)) :
    wireCross_statement b b' Pw Qw ρ ν := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  intro hρ hU c
  obtain ⟨-, hall⟩ := hcaps hsh
  obtain ⟨hcupP, hcup'P, -, -, hunits⟩ := hall b Pw
  have : Nonempty (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) := by
    obtain ⟨⟨g, t⟩, -⟩ : ∃ p, ((FPc [true, false]).seed : _ → ℂ) p ≠ 0 := by
      by_contra h; push Not at h; exact (FPc [true, false]).seed_ne (funext h)
    exact ⟨(g, (t.2.1, ()))⟩
  obtain ⟨-, l1, l2, l3, l4, pr1⟩ := wireCross_laws hpc hpc' Pw Qw hrange hL1 (hunits pc' hpc') hvec ρ ν hρ hU
  exact ⟨l1, l2, l3, l4, pr1,
    fun L L' Y Y' f fl hf hfl => wireCross_pass_natural hpc h39 Qw ρ ν L L' Y Y' f fl hf hfl,
    fun X Y Yx il hil => wireCross_range xfer conj keep hpc Qw ρ ν X Y Yx il hil,
    liftR_dual_mate Pw hL1 hcupP, hcupP, hcup'P, hL1⟩

end Statement

end SymPlGH.Paper.Section15Steps
