module

public import SymPlGH.Paper.Section17StepsSlidingPassages
/-!
# Lemma 17.13: maps of `𝒩 ⊗ Y` in coordinates, and their two properties

A *wire* is a carrier of the family of codes (`Wire`). A map of `𝒩 ⊗ Y` to `𝒩 ⊗ Y'` that commutes with the left
action of `𝒩` is given by elements `t a b ∈ 𝒩`, one for each pair of labels `a` of `Y'` and `b` of `Y`: it sends
`x ⊗ e_b` to `∑_a x t_{ab} ⊗ e_a` (its blocks are the right multiplications by the `t a b`).

The two properties of the proof of Lemma 17.13, read on the elements `t`:

* `CommutesRight`: the map commutes with the right action of `𝒩`, through the passages back through `Y` and `Y'`;
* `Slides c`: the map commutes with the passage of all its wires, the numbering included, through one further
  colour wire `c` on the right.

`Good` collects them, with `t a b ∈ 𝒩`. They are kept by composition (`good_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- **A wire of the family**: a carrier `Y`, passed by every code. -/
structure Wire where
  /-- The coordinates. -/
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  /-- The passages of the codes. -/
  P : F.Carrier Y

attribute [instance] Wire.fin Wire.dec

variable {F}

/-- The passage back through the wire: `P_{𝒩Y}⁻¹(e_b ⊗ w) = ∑_a pv a b w ⊗ e_a`. -/
abbrev Wire.pv (A : Wire F) (a b : A.Y) (w : H → ℂ) : H → ℂ := passVec F s n (A.P.pass s) a b w

/-- The passage of the wire through the colour wire `c`, `Y ⊗ C → C ⊗ Y`, in entries:
`e_y ⊗ e_u ↦ ∑ wp c u' y' y u e_{u'} ⊗ e_{y'}`. -/
def Wire.wp (A : Wire F) (c : σ) (u' : F.X c) (y' y : A.Y) (u : F.X c) : ℂ := wirePass F A.P c (u', y') (y, u)

variable (F)

/-- **The map commutes with the right action of `𝒩`**:
`∑_c pv_Y(c, b, w) t_{ac} = ∑_c t_{cb} pv_{Y'}(a, c, w)` for `w ∈ 𝒩`. -/
def CommutesRight (A B : Wire F) (t : B.Y → A.Y → H → ℂ) : Prop :=
  ∀ w, InN F s n w → ∀ a b, ∑ c, prod F s n (A.pv s n c b w) (t a c) = ∑ c, prod F s n (t c b) (B.pv s n a c w)

/-- **The map slides through the wire `K`**, the wires passing `K` by the inverses of the passages `S_Y`, `S_{Y'}` of
`K` through them: it commutes with the passage of `𝒩 ⊗ Y` through `K`,
`∑_{y'} W_Y(u'', y'; y, u) t_{a'y'} = ∑_{a, u'} W_{Y'}(u', a'; a, u) (t_{ay})_{u''u'}`. -/
def SlidesK {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) {A B : Wire F}
    (SA : Matrix (A.Y × YK) (YK × A.Y) ℂ) (SB : Matrix (B.Y × YK) (YK × B.Y) ℂ) (t : B.Y → A.Y → H → ℂ) : Prop :=
  ∀ (u'' : YK) (a' : B.Y) (y : A.Y) (u : YK),
    ∑ y', passK SA u'' y' y u • t a' y' =
      ∑ a, ∑ u', passK SB u' a' a u • colPassK F s n K u'' u' (t a y)

/-- **The map slides through the colour wire `c`**: it commutes with the passage of `𝒩 ⊗ Y` through `c`,
`∑_{y'} W_Y(u'', y'; y, u) t_{a'y'} = ∑_{a, u'} W_{Y'}(u', a'; a, u) (t_{ay})_{u''u'}`. -/
abbrev Slides (A B : Wire F) (t : B.Y → A.Y → H → ℂ) (c : σ) : Prop :=
  SlidesK F s n (F.lineCarrier c) (A.P.pass c) (B.P.pass c) t

/-- **The two properties of the maps of Lemma 17.13**, with `t a b ∈ 𝒩`. -/
def Good (A B : Wire F) (t : B.Y → A.Y → H → ℂ) : Prop :=
  (∀ a b, InN F s n (t a b)) ∧ CommutesRight F s n A B t ∧ ∀ c, Slides F s n A B t c

/-! ### The algebra of numberings: sums and scalars -/

theorem prod_sum_l {ι : Type} [Fintype ι] (x : ι → H → ℂ) (z : H → ℂ) :
    prod F s n (∑ i, x i) z = ∑ i, prod F s n (x i) z := by
  funext k
  have e : ∀ a, (∑ i, x i) a = ∑ i, x i a := fun a => Finset.sum_apply a _ x
  rw [Finset.sum_apply k _ (fun i => prod F s n (x i) z)]
  simp only [prod, e, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem prod_sum_r {ι : Type} [Fintype ι] (x : H → ℂ) (z : ι → H → ℂ) :
    prod F s n x (∑ i, z i) = ∑ i, prod F s n x (z i) :=
  prod_sum_right F s n x Finset.univ z

theorem prod_smul_l (r : ℂ) (x z : H → ℂ) : prod F s n (r • x) z = r • prod F s n x z := by
  funext k
  simp only [prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem prod_smul_r (r : ℂ) (x z : H → ℂ) : prod F s n x (r • z) = r • prod F s n x z := by
  funext k
  simp only [prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem colPassK_sum_univ {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) (u' u : YK) {ι : Type}
    [Fintype ι] (x : ι → H → ℂ) :
    colPassK F s n K u' u (∑ i, x i) = ∑ i, colPassK F s n K u' u (x i) :=
  colPassK_sum F s n K u' u Finset.univ x

theorem colPass_sum_univ (c : σ) (u' u : F.X c) {ι : Type} [Fintype ι] (x : ι → H → ℂ) :
    col_pass F s n c u' u (∑ i, x i) = ∑ i, col_pass F s n c u' u (x i) :=
  colPass_sum F s n c u' u Finset.univ x

theorem inN_sum {ι : Type} [Fintype ι] (x : ι → H → ℂ) (h : ∀ i, InN F s n (x i)) :
    InN F s n (∑ i, x i) := by
  unfold InN at *
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem inN_smul (r : ℂ) {x : H → ℂ} (h : InN F s n x) : InN F s n (r • x) := by
  unfold InN at *
  rw [Matrix.mulVec_smul, h]

theorem sum_swap22 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-! ### Composition -/

/-- The elements of a composite: `(t' ∘ t)_{ab} = ∑_c t_{cb} t'_{ac}`. -/
def compT {A B C : Wire F} (t : B.Y → A.Y → H → ℂ) (t' : C.Y → B.Y → H → ℂ) : C.Y → A.Y → H → ℂ :=
  fun a b => ∑ c, prod F s n (t c b) (t' a c)

/-- **Composition slides through `K`.** -/
theorem slidesK_comp {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) {A B C : Wire F}
    {SA : Matrix (A.Y × YK) (YK × A.Y) ℂ} {SB : Matrix (B.Y × YK) (YK × B.Y) ℂ}
    {SC : Matrix (C.Y × YK) (YK × C.Y) ℂ} {t : B.Y → A.Y → H → ℂ} {t' : C.Y → B.Y → H → ℂ}
    (hS : SlidesK F s n K SA SB t) (hS' : SlidesK F s n K SB SC t') :
    SlidesK F s n K SA SC (compT F s n t t') := by
  unfold SlidesK at hS hS'
  intro u'' a' y u
  simp only [compT]
  calc ∑ y', passK SA u'' y' y u • ∑ d, prod F s n (t d y') (t' a' d)
      = ∑ d, prod F s n (∑ y', passK SA u'' y' y u • t d y') (t' a' d) := by
        simp only [Finset.smul_sum, prod_sum_l, prod_smul_l]
        rw [Finset.sum_comm]
    _ = ∑ d, prod F s n (∑ e, ∑ v, passK SB v d e u • colPassK F s n K u'' v (t e y)) (t' a' d) := by
        simp only [hS]
    _ = ∑ e, ∑ v, prod F s n (colPassK F s n K u'' v (t e y))
          (∑ d, passK SB v d e u • t' a' d) := by
        simp only [prod_sum_l, prod_sum_r, prod_smul_l, prod_smul_r]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ e, ∑ v, prod F s n (colPassK F s n K u'' v (t e y))
          (∑ f, ∑ x, passK SC x a' f u • colPassK F s n K v x (t' f e)) := by
        simp only [hS']
    _ = _ := by
        simp only [prod_sum_r, prod_smul_r, Finset.smul_sum, colPassK_sum_univ, colPassK_mul]
        rw [sum_swap22]

/-- **Composition keeps the two properties.** -/
theorem good_comp {A B C : Wire F} {t : B.Y → A.Y → H → ℂ} {t' : C.Y → B.Y → H → ℂ}
    (h : Good F s n A B t) (h' : Good F s n B C t') : Good F s n A C (compT F s n t t') := by
  obtain ⟨hN, hR, hS⟩ := h
  obtain ⟨hN', hR', hS'⟩ := h'
  refine ⟨fun a b => inN_sum F s n _ fun c => prod_inN F s n _ _, fun w hw a b => ?_, fun c u'' a' y u => ?_⟩
  · simp only [compT, prod_sum_r, prod_sum_l]
    calc ∑ c, ∑ d, prod F s n (A.pv s n c b w) (prod F s n (t d c) (t' a d))
        = ∑ d, prod F s n (∑ c, prod F s n (A.pv s n c b w) (t d c)) (t' a d) := by
          rw [Finset.sum_comm]
          simp only [prod_sum_l, prod_assoc]
      _ = ∑ d, prod F s n (∑ e, prod F s n (t e b) (B.pv s n d e w)) (t' a d) := by
          simp only [hR w hw]
      _ = ∑ e, prod F s n (t e b) (∑ d, prod F s n (B.pv s n d e w) (t' a d)) := by
          simp only [prod_sum_l, prod_sum_r, prod_assoc]
          rw [Finset.sum_comm]
      _ = ∑ e, prod F s n (t e b) (∑ f, prod F s n (t' f e) (C.pv s n a f w)) := by
          simp only [hR' w hw]
      _ = ∑ f, ∑ e, prod F s n (prod F s n (t e b) (t' f e)) (C.pv s n a f w) := by
          simp only [prod_sum_r, prod_assoc]
          rw [Finset.sum_comm]
  · exact slidesK_comp F s n (F.lineCarrier c) (hS c) (hS' c) u'' a' y u

end SymPlGH.Paper.Section17Steps
