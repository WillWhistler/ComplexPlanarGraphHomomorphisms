module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedLeftCarried
public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Paper.Section15StepsExchange
public import SymPlGH.Paper.Section13StepsDualYB

/-!
# Section 15.11, group D5: lists, places, bimodule wires and the strings returning to a place

The coarse label wires of rows and of columns are the two codes `false` and `true` of a code family
`F` (for the paper's instance the outer code family of the two coarse classes). A *list* has numbers
`Fin N` of the sorts `sort : Fin N → σ`; the *list algebra* `𝒩` is the frame of `F` on these slots:
the wire of the tuples `F.Tup sort` with the frame product `F.frameMul sort` and the unit
`F.frameUnit sort` (the product of the list wires of Section 13.4: the second factor passes the
first by the passages of the label wires, and the slots multiply by their copying products). For
`k_L` numbers of the left kind and `k_R` of the right kind the sorts are `listSort k_L k_R`.

* `listSort`: the sorts of a list of `k_L` left and `k_R` right numbers.
* `listGamma`: the map `γ_i`, `γ_i(e_a)` the label `a` at the number `i` and `𝟙` at the others.
* `place`, `placeOne`: the place projection `p_c = γ_𝔩(e_{rsup}) γ_𝔯(e_{csup})` of a pair of
  numbers, and the projection `γ_𝔯(e_{csup})` at one number.
* `listLeft`, `listRight`: the left and the right multiplication `L_η`, `R_η` of `𝒩`.
* `adjLeft`, `adjRight`: the two actions `l(η)`, `r(η)` of `𝒩` on a wire `Y` with lists adjoined,
  `𝒩 ⊗ Y`: from the left by the product, from the right through the inverse of the passage of the
  list wire through `Y`.
* `returnProj`: the projection `l(p) r(p)` whose range is the string `Y^p` returning to `p`.
* `BimoduleWire`: a wire with commuting unital left and right actions of `𝒩` that respect
  adjoints; `adjoinedBimodule`: `𝒩 ⊗ Y` is one.
* `balancedProj`: the projection on `𝒳 ⊗ 𝒳'` that balances the right action on `𝒳` with the left
  action on `𝒳'`, `∑ r(y_i) ⊗ l(y'_i)` with `m^*(1) = ∑ y_i ⊗ y'_i`; its range is `𝒳 ⊗_𝒩 𝒳'`.
* `PassesBimodule`: a passage of a label wire through a bimodule wire that commutes with both
  actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

/-! ### Lists and the list algebra -/

/-- **The sorts of a list** with `k_L` numbers of the left kind (`false`, the coarse classes of
rows) followed by `k_R` numbers of the right kind (`true`, the coarse classes of columns). -/
def listSort (kL kR : ℕ) : Fin (kL + kR) → Bool :=
  Fin.append (fun _ : Fin kL => false) (fun _ : Fin kR => true)

theorem listSort_left (kL kR : ℕ) (i : Fin kL) : listSort kL kR (Fin.castAdd kR i) = false := by
  simp [listSort]

theorem listSort_right (kL kR : ℕ) (i : Fin kR) : listSort kL kR (Fin.natAdd kL i) = true := by
  simp [listSort]

section ListAlgebra

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ)

/-- **The map `γ_i` of the list algebra**: `γ_i(e_a)` is the label `a` at the number `i` and the
vector `𝟙` at the other numbers. -/
abbrev listGamma (i : Fin N) (a : F.X (sort i)) : F.Tup sort → ℂ := slotPoint F sort i a

/-- **The projection at one number**, `γ_𝔯(e_c)`: "the entry at `𝔯` is `c`". -/
abbrev placeOne (r : Fin N) (c : F.X (sort r)) : F.Tup sort → ℂ := listGamma F sort r c

/-- **The place projection** of a pair of numbers `(𝔩, 𝔯)` at the labels `(a, b)`:
`p_c = γ_𝔩(e_a) γ_𝔯(e_b)`, the product in the list algebra. -/
def place (l r : Fin N) (a : F.X (sort l)) (b : F.X (sort r)) : F.Tup sort → ℂ :=
  F.frameProd sort (listGamma F sort l a) (listGamma F sort r b)

/-- At two numbers, the earlier first, the place is the indicator of the tuples with both labels. -/
theorem place_apply {l r : Fin N} (hlr : l < r) (a : F.X (sort l)) (b : F.X (sort r))
    (z : F.Tup sort) :
    place F sort l r a b z = (if z l = a then 1 else 0) * (if z r = b then 1 else 0) := by
  rw [place, FrameChain.frameProd_slotPoints F sort l r hlr a b]
  rfl

/-- **The left multiplication `L_η`** of the list algebra. -/
abbrev listLeft (η : F.Tup sort → ℂ) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  leftMulM (F.frameMul sort) η

/-- **The right multiplication `R_η`** of the list algebra. -/
abbrev listRight (η : F.Tup sort → ℂ) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  rightMulM (F.frameMul sort) η

theorem frameMul_assoc' (i a b c : F.Tup sort) :
    ∑ t, F.frameMul sort i (t, c) * F.frameMul sort t (a, b) =
      ∑ t, F.frameMul sort i (a, t) * F.frameMul sort t (b, c) :=
  F.frameMul_assoc sort i a b c

/-- **The left multiplications of the list algebra multiply.** -/
theorem listLeft_mul (η η' : F.Tup sort → ℂ) :
    listLeft F sort (F.frameProd sort η η') = listLeft F sort η * listLeft F sort η' :=
  leftMulM_frameProd F sort η η'

/-- **The right multiplications of the list algebra multiply in the opposite order.** -/
theorem listRight_mul (η η' : F.Tup sort → ℂ) :
    listRight F sort (F.frameProd sort η η') = listRight F sort η' * listRight F sort η := by
  rw [listRight, listRight, rightMulM_mul (F.frameMul sort) (fun i a b d => F.frameMul_assoc sort i a b d)]
  rfl

theorem listLeft_unit : listLeft F sort (F.frameUnit sort) = 1 := leftMulM_frameUnit F sort

theorem listRight_unit : listRight F sort (F.frameUnit sort) = 1 := by
  refine rightMulM_unit (F.frameMul sort) (F.frameUnit sort) fun i a => ?_
  simpa [CodeFamily.frameUnit] using F.frame_mul_unit sort i a

omit [Fintype σ] [DecidableEq σ] in
theorem sum_mul_sum_three {A S T : Type} [Fintype A] [Fintype S] [Fintype T] (f : A → T → ℂ)
    (g : T → S → ℂ) :
    ∑ t, (∑ a, f a t) * (∑ s, g t s) = ∑ a, ∑ s, ∑ t, f a t * g t s := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun (t : T) _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun (a : A) _ => Finset.sum_comm

omit [Fintype σ] [DecidableEq σ] in
theorem sum_mul_sum_three' {A S T : Type} [Fintype A] [Fintype S] [Fintype T] (f : T → S → ℂ)
    (g : A → T → ℂ) :
    ∑ t, (∑ s, f t s) * (∑ a, g a t) = ∑ a, ∑ s, ∑ t, f t s * g a t := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun (a : A) _ => Finset.sum_comm

/-- **The two multiplications of the list algebra commute.** -/
theorem listLeft_listRight_comm (η η' : F.Tup sort → ℂ) :
    listLeft F sort η * listRight F sort η' = listRight F sort η' * listLeft F sort η := by
  ext z w
  simp only [listLeft, listRight, leftMulM, rightMulM, Matrix.mul_apply, Matrix.of_apply]
  rw [sum_mul_sum_three, sum_mul_sum_three']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
  have e := F.frameMul_assoc sort z a w s
  calc ∑ t, F.frameMul sort z (a, t) * η a * (F.frameMul sort t (w, s) * η' s)
      = (∑ t, F.frameMul sort z (a, t) * F.frameMul sort t (w, s)) * (η a * η' s) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ t, F.frameMul sort z (t, s) * F.frameMul sort t (a, w)) * (η a * η' s) := by rw [e]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The product of the list algebra is a coisometry**, `m m^* = 1`. -/
theorem listMul_coisometry :
    F.frameMul sort * (F.frameMul sort)ᴴ = 1 := by
  ext z z'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
  exact F.frame_special sort z z'

/-- **The unit of the list algebra has `‖𝟙‖² = dim 𝒩`.** -/
theorem listUnit_normSq :
    ∑ z, star (F.frameUnit sort z) * F.frameUnit sort z = (Fintype.card (F.Tup sort) : ℂ) := by
  simp [CodeFamily.frameUnit]

/-- **The images `γ_i(e_a)` at one number add up to the unit.** -/
theorem sum_listGamma (i : Fin N) : ∑ a, listGamma F sort i a = F.frameUnit sort := by
  funext z
  simp [slotPoint, CodeFamily.frameUnit, Finset.sum_apply]

/-- **The images `γ_i(e_a)` at one number are idempotents with pairwise products zero**, `i` the
first number. -/
theorem listGamma_zero_mul {N : ℕ} (sort : Fin (N + 1) → σ) (a b : F.X (sort 0)) :
    F.frameProd sort (listGamma F sort 0 a) (listGamma F sort 0 b) =
      if a = b then listGamma F sort 0 a else 0 := by
  rw [frameProd_slotPoint_zero]
  funext z
  by_cases h : a = b
  · subst h; simp [slotPoint]
  · simp only [slotPoint, h, ite_false, Pi.zero_apply]
    split_ifs with h1 h2 <;> simp_all

/-- **The images `γ_i(e_a)` at one number are idempotents with pairwise products zero**, at every
number `i` (Lemma 13.18(b) for lists). -/
theorem listGamma_mul : ∀ {N : ℕ} (sort : Fin N → σ) (i : Fin N) (a b : F.X (sort i)),
    F.frameProd sort (listGamma F sort i a) (listGamma F sort i b) =
      if a = b then listGamma F sort i a else 0
  | 0, _, i, _, _ => i.elim0
  | N + 1, sort, i, a, b => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact listGamma_zero_mul F sort a b
    · have ih := listGamma_mul (fun j : Fin N => sort j.succ) i' a b
      have hc : ∀ c : F.X (sort i'.succ), listGamma F sort i'.succ c =
          F.headConst sort (listGamma F (fun j : Fin N => sort j.succ) i' c) := by
        intro c; funext z; rfl
      rw [hc, hc, F.frameProd_headConst, ih]
      by_cases h : a = b
      · simp [h, hc]
      · simp only [h, ite_false]
        funext z; simp [CodeFamily.headConst]

end ListAlgebra

/-! ### The two actions of the list algebra on a wire with lists adjoined -/

section Adjoined

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The left action `l(η)`** of the list algebra on `𝒩 ⊗ Y`, by the product. -/
abbrev adjLeft (η : F.Tup sort → ℂ) : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ :=
  listLeft F sort η ⊗ₖ (1 : Matrix Y Y ℂ)

/-- **The right action `r(η)`** of the list algebra on `𝒩 ⊗ Y`, through the inverse of the passage
of the list wire through `Y`: `(ξ ⊗ y) · η = ∑_j ξ η_j ⊗ y_j` where
`P_{𝒩Y}^{-1} (y ⊗ η) = ∑_j η_j ⊗ y_j`. -/
abbrev adjRight (P : F.Carrier Y) (η : F.Tup sort → ℂ) : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ :=
  rightActM (F.frameMul sort) (F.framePassage P sort)ᴴ η

/-- The right action is the right multiplication carried by the passage. -/
theorem adjRight_eq_conj {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y)
    (η : F.Tup sort → ℂ) :
    adjRight F sort P η =
      (F.framePassage P sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η) * F.framePassage P sort :=
  (FrameChain.framePassage_conj_rightMulM F sort P η).symm

/-- **The two actions commute.** -/
theorem adjLeft_adjRight_comm (P : F.Carrier Y) (η η' : F.Tup sort → ℂ) :
    adjLeft F sort η * adjRight F sort P η' = adjRight F sort P η' * adjLeft (Y := Y) F sort η :=
  (rightActM_leftMul_commute (F.frameMul sort) (fun i a b c => F.frameMul_assoc sort i a b c)
    (F.framePassage P sort)ᴴ η η').symm

/-- **The left action is multiplicative.** -/
theorem adjLeft_mul (η η' : F.Tup sort → ℂ) :
    adjLeft (Y := Y) F sort (F.frameProd sort η η') = adjLeft F sort η * adjLeft F sort η' := by
  rw [adjLeft, listLeft_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem adjLeft_unit : adjLeft (Y := Y) F sort (F.frameUnit sort) = 1 := by
  rw [adjLeft, listLeft_unit, Matrix.one_kronecker_one]

/-- **The right action is multiplicative in the opposite order.** -/
theorem adjRight_mul {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y)
    (η η' : F.Tup sort → ℂ) :
    adjRight F sort P (F.frameProd sort η η') = adjRight F sort P η' * adjRight F sort P η := by
  have hu := CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  rw [adjRight_eq_conj, adjRight_eq_conj, adjRight_eq_conj, listRight_mul]
  have e : (1 : Matrix Y Y ℂ) ⊗ₖ (listRight F sort η' * listRight F sort η) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η') * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e]
  calc (F.framePassage P sort)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η') *
        ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η)) * F.framePassage P sort
      = (F.framePassage P sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η') *
          (F.framePassage P sort * (F.framePassage P sort)ᴴ) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η) * F.framePassage P sort := by
        rw [hu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem adjRight_unit {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) :
    adjRight F sort P (F.frameUnit sort) = 1 := by
  have hu := CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  rw [adjRight_eq_conj, listRight_unit, Matrix.one_kronecker_one, Matrix.mul_one, hu.2]

/-- **The projection `l(p) r(p)` of the string returning to `p`**: its range is
`Y^p = l(p) r(p) (𝒩 ⊗ Y)`. -/
def returnProj (P : F.Carrier Y) (p : F.Tup sort → ℂ) : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ :=
  adjLeft F sort p * adjRight F sort P p

end Adjoined

/-! ### Bimodule wires -/

section Bimodule

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **A bimodule wire** over an algebra `(G, m, u)`: a wire `X` with a left action `l` and a right
action `r` of the algebra that are linear, unital and multiplicative (the right action in the
opposite order), commute, and respect adjoints: the adjoint of the action of an element is the
action of the element whose left multiplication is the adjoint. -/
structure BimoduleWire (m : Matrix G (G × G) ℂ) (u : G → ℂ) (X : Type) [Fintype X] [DecidableEq X] where
  l : (G → ℂ) → Matrix X X ℂ
  r : (G → ℂ) → Matrix X X ℂ
  l_add : ∀ η η', l (η + η') = l η + l η'
  r_add : ∀ η η', r (η + η') = r η + r η'
  l_smul : ∀ (c : ℂ) η, l (c • η) = c • l η
  r_smul : ∀ (c : ℂ) η, r (c • η) = c • r η
  l_mul : ∀ η η', l (prodVec m η η') = l η * l η'
  r_mul : ∀ η η', r (prodVec m η η') = r η' * r η
  l_unit : l u = 1
  r_unit : r u = 1
  comm : ∀ η η', l η * r η' = r η' * l η
  l_adj : ∀ η η', (leftMulM m η)ᴴ = leftMulM m η' → (l η)ᴴ = l η'
  r_adj : ∀ η η', (leftMulM m η)ᴴ = leftMulM m η' → (r η)ᴴ = r η'

/-- **The element `m^*(1)`**, `∑ y_i ⊗ y'_i`, the coproduct of the unit. -/
def coUnit (m : Matrix G (G × G) ℂ) (u : G → ℂ) : G × G → ℂ := fun p => ∑ c, star (m c p) * u c

/-- **The balancing projection** on `𝒳 ⊗ 𝒳'`, `∑ r(y_i) ⊗ l(y'_i)` with `m^*(1) = ∑ y_i ⊗ y'_i`:
it balances the right action on `𝒳` with the left action on `𝒳'`, and its range is the product
`𝒳 ⊗_𝒩 𝒳'`. -/
def balancedProj {m : Matrix G (G × G) ℂ} {u : G → ℂ} {X X' : Type} [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] (B : BimoduleWire m u X) (B' : BimoduleWire m u X') :
    Matrix (X × X') (X × X') ℂ :=
  ∑ p : G × G, coUnit m u p • (B.r (Pi.single p.1 1) ⊗ₖ B'.l (Pi.single p.2 1))

/-- **A passage of a label wire `D` through a bimodule wire that commutes with both actions**. -/
def PassesBimodule {m : Matrix G (G × G) ℂ} {u : G → ℂ} {X : Type} [Fintype X] [DecidableEq X]
    {D : Type} [Fintype D] [DecidableEq D] (B : BimoduleWire m u X) (c : Matrix (X × D) (D × X) ℂ) : Prop :=
  cᴴ * c = 1 ∧ c * cᴴ = 1 ∧
    ∀ η a b, passageBlock c a b * B.l η = B.l η * passageBlock c a b ∧
      passageBlock c a b * B.r η = B.r η * passageBlock c a b

end Bimodule

/-! ### Lemma 15.32 (7a): four remarks on passages -/

section Remarks

variable {D X X' X'' Z Z' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z']

/-- **A map `f : 𝒳 → 𝒳'` commutes with the passages** `c_𝒳`, `c_𝒳'` of a label wire `D`:
`c_𝒳' (1 ⊗ f) = (f ⊗ 1) c_𝒳`. -/
def CommutesPass (cX : Matrix (X × D) (D × X) ℂ) (cX' : Matrix (X' × D) (D × X') ℂ)
    (f : Matrix X' X ℂ) : Prop :=
  cX' * ((1 : Matrix D D ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix D D ℂ)) * cX

theorem commutesPass_iff_block (cX : Matrix (X × D) (D × X) ℂ) (cX' : Matrix (X' × D) (D × X') ℂ)
    (f : Matrix X' X ℂ) :
    CommutesPass cX cX' f ↔ ∀ a b, passageBlock cX' a b * f = f * passageBlock cX a b :=
  matrixCarrierNaturality_iff_block cX cX' f

/-- A vector `v` of `𝒳` is **transparent** for the passage `c`: `c (d ⊗ v) = v ⊗ d` for all `d`. -/
def Transparent (c : Matrix (X × D) (D × X) ℂ) (v : X → ℂ) : Prop :=
  ∀ a b, passageBlock c a b *ᵥ v = if a = b then v else 0

namespace CommutesPass

variable {cX : Matrix (X × D) (D × X) ℂ} {cX' : Matrix (X' × D) (D × X') ℂ}
  {cX'' : Matrix (X'' × D) (D × X'') ℂ}

theorem passComp {f : Matrix X' X ℂ} {g : Matrix X'' X' ℂ} (hf : CommutesPass cX cX' f)
    (hg : CommutesPass cX' cX'' g) : CommutesPass cX cX'' (g * f) := by
  rw [commutesPass_iff_block] at hf hg ⊢
  intro a b
  rw [← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, Matrix.mul_assoc]

theorem passOne : CommutesPass cX cX (1 : Matrix X X ℂ) := by
  rw [commutesPass_iff_block]; intro a b; rw [Matrix.mul_one, Matrix.one_mul]

theorem passAdd {f g : Matrix X' X ℂ} (hf : CommutesPass cX cX' f) (hg : CommutesPass cX cX' g) :
    CommutesPass cX cX' (f + g) := by
  rw [commutesPass_iff_block] at hf hg ⊢
  intro a b; rw [Matrix.mul_add, Matrix.add_mul, hf, hg]

theorem passSmul {f : Matrix X' X ℂ} (c : ℂ) (hf : CommutesPass cX cX' f) :
    CommutesPass cX cX' (c • f) := by
  rw [commutesPass_iff_block] at hf ⊢
  intro a b; rw [Matrix.mul_smul, Matrix.smul_mul, hf]

/-- **The tensor product of maps that commute with the passages commutes with the passages** through
the products, passed letter by letter. -/
theorem passKron {cZ : Matrix (Z × D) (D × Z) ℂ} {cZ' : Matrix (Z' × D) (D × Z') ℂ}
    {f : Matrix X' X ℂ} {g : Matrix Z' Z ℂ} (hf : CommutesPass cX cX' f) (hg : CommutesPass cZ cZ' g) :
    CommutesPass (successiveCarrierPassage cX cZ) (successiveCarrierPassage cX' cZ') (f ⊗ₖ g) := by
  rw [commutesPass_iff_block] at hf hg ⊢
  intro a b
  simp only [passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hf, hg]

/-- **The adjoint of a map that commutes with the passages commutes with them**, the entries of the
passages being Hermitian (Lemma 13.5). -/
theorem passAdjoint {f : Matrix X' X ℂ} (hX : CheckerboardBlockProjections cX)
    (hX' : CheckerboardBlockProjections cX') (hf : CommutesPass cX cX' f) :
    CommutesPass cX' cX fᴴ := by
  rw [commutesPass_iff_block] at hf ⊢
  intro a b
  have e := congrArg conjTranspose (hf a b)
  rw [conjTranspose_mul, conjTranspose_mul, (hX'.hermitian a b).eq, (hX.hermitian a b).eq] at e
  exact e.symm

/-- **The projections onto the ranges of `f` and of `f^*` commute with the passages** when `f`
commutes with them and `f^* f = λ E` for a projection `E` and a number `λ ≠ 0`: the range projection
of `f^*` is `E` (`f E = f`), and that of `f` is the projection `λ⁻¹ f f^*` (`λ⁻¹ f f^* f = f`). -/
theorem passRangeProj {f : Matrix X' X ℂ} (hX : CheckerboardBlockProjections cX)
    (hX' : CheckerboardBlockProjections cX') (hf : CommutesPass cX cX' f) {E : Matrix X X ℂ} {c : ℂ}
    (hc : c ≠ 0) (hEE : E * E = E) (hEh : Eᴴ = E) (hE : fᴴ * f = c • E) :
    CommutesPass cX cX E ∧ CommutesPass cX' cX' (c⁻¹ • (f * fᴴ)) ∧ f * E = f ∧
      (c⁻¹ • (f * fᴴ)) * (c⁻¹ • (f * fᴴ)) = c⁻¹ • (f * fᴴ) ∧ (c⁻¹ • (f * fᴴ)) * f = f ∧
      (c⁻¹ • (f * fᴴ))ᴴ = c⁻¹ • (f * fᴴ) := by
  have hE' : E = c⁻¹ • (fᴴ * f) := by rw [hE, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hadj := hf.passAdjoint hX hX'
  have fE : f * E = f := by
    have key : (f - f * E)ᴴ * (f - f * E) = 0 := by
      calc (f - f * E)ᴴ * (f - f * E) = fᴴ * f - fᴴ * f * E - E * (fᴴ * f) + E * (fᴴ * f) * E := by
            rw [conjTranspose_sub, conjTranspose_mul, hEh]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = 0 := by
            rw [hE]; simp only [Matrix.smul_mul, Matrix.mul_smul, hEE]; abel
    exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp key)).symm
  have ffE : (c⁻¹ • (f * fᴴ)) * f = f := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hE, Matrix.mul_smul, fE, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  refine ⟨?_, ?_, fE, ?_, ffE, ?_⟩
  · rw [hE']; exact (hf.passComp hadj).passSmul _
  · exact (hadj.passComp hf).passSmul _
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, ffE]
  · by_cases hf0 : f = 0
    · subst hf0; simp
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀]
    congr 1
    have hEne : E ≠ 0 := by
      intro h0; rw [h0, Matrix.mul_zero] at fE; exact hf0 fE.symm
    have h1 := congrArg conjTranspose hE
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, hEh, hE] at h1
    exact congrArg _ (smul_left_injective ℂ hEne h1).symm

end CommutesPass

end Remarks

/-! #### The second remark: mates and cups -/

section Mates

open SymPlGH.Paper.StepsDualYB (IsPassage mate mateCup blocks_of_isPassage mate_isPassage passageBlock_mate)

variable {D X X' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X']

/-- A map that commutes with the passages carries transparent vectors to transparent vectors. -/
theorem Transparent.map {cX : Matrix (X × D) (D × X) ℂ} {cX' : Matrix (X' × D) (D × X') ℂ}
    {f : Matrix X' X ℂ} {v : X → ℂ} (hv : Transparent cX v) (hf : CommutesPass cX cX' f) :
    Transparent cX' (f *ᵥ v) := by
  rw [commutesPass_iff_block] at hf
  intro a b
  rw [Matrix.mulVec_mulVec, hf, ← Matrix.mulVec_mulVec, hv]
  split_ifs <;> simp

/-- **The cup `r = ∑ₓ eₓ ⊗ eₓ` of `X̄ ⊗ X` is transparent** for the passage through `X̄` by the mate
followed by the passage through `X`. -/
theorem cup_transparent_mate_left {c : Matrix (X × D) (D × X) ℂ} (hc : CheckerboardBlockProjections c) :
    Transparent (successiveCarrierPassage (mate c) c) (fun p => mateCup p ()) := by
  intro a b
  funext ⟨x, y⟩
  simp only [passageBlock_successiveCarrierPassage, passageBlock_mate, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.map_apply, mateCup, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e : ∀ h, ∑ z, star (passageBlock c b h x z) * passageBlock c a h y z =
      (passageBlock c a h * passageBlock c b h) y x := by
    intro h
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := congrFun (congrFun (hc.hermitian b h).eq z) x
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, mul_comm]
  have e2 : ∀ h, ∑ z, star (passageBlock c b h x z) * passageBlock c a h y z =
      (if a = b then passageBlock c a h else 0) y x := by
    intro h; rw [e, hc.columnProduct]
  simp only [e2]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    have := congrFun (congrFun (hc.rowSum a) y) x
    rw [Matrix.sum_apply] at this
    rw [this, Matrix.one_apply]
    simp [mateCup, eq_comm]
  · simp [hab]

/-- **The cup `s = ∑ₓ eₓ ⊗ eₓ` of `X ⊗ X̄` is transparent** for the passage through `X` followed by
the passage through `X̄` by the mate. -/
theorem cup_transparent_mate_right {c : Matrix (X × D) (D × X) ℂ} (hc : CheckerboardBlockProjections c) :
    Transparent (successiveCarrierPassage c (mate c)) (fun p => mateCup p ()) := by
  intro a b
  funext ⟨x, y⟩
  simp only [passageBlock_successiveCarrierPassage, passageBlock_mate, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.map_apply, mateCup, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e : ∀ h, ∑ z, passageBlock c h b x z * star (passageBlock c h a y z) =
      (passageBlock c h b * passageBlock c h a) x y := by
    intro h
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := congrFun (congrFun (hc.hermitian h a).eq z) y
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]
  have e2 : ∀ h, ∑ z, passageBlock c h b x z * star (passageBlock c h a y z) =
      (if b = a then passageBlock c h b else 0) x y := by
    intro h; rw [e, hc.rowProduct]
  simp only [e2]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    have := congrFun (congrFun (hc.columnSum a) x) y
    rw [Matrix.sum_apply] at this
    rw [this, Matrix.one_apply]
  · simp [Ne.symm hab, hab]

/-- **A vector transparent for a passage has a conjugate transparent for the mate.** -/
theorem Transparent.star_mate {c : Matrix (X × D) (D × X) ℂ} {v : X → ℂ} (hv : Transparent c v) : Transparent (mate c) (star v) := by
  intro a b
  rw [passageBlock_mate]
  have e := congrArg star (hv b a)
  have h : (passageBlock c b a).map star *ᵥ star v = star (passageBlock c b a *ᵥ v) := by
    funext x; simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [h, e]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- **A map bent by a cup commutes with the passages**: for `f : 𝒳 → 𝒳'` that commutes with the
passages, the vector `t_f = ∑ᵢ f tᵢ ⊗ t̄ᵢ` of `𝒳' ⊗ 𝒳̄` is transparent. -/
theorem bent_transparent {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (X' × D) (D × X') ℂ}
    (hc : CheckerboardBlockProjections c) {f : Matrix X' X ℂ} (hf : CommutesPass c c' f) :
    Transparent (successiveCarrierPassage c' (mate c))
      ((f ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ fun p => mateCup p ()) :=
  (cup_transparent_mate_right hc).map (hf.passKron CommutesPass.passOne)

end Mates

/-! #### The third remark: the product over the list algebra -/

section Balanced

variable {G : Type} [Fintype G] [DecidableEq G] {m : Matrix G (G × G) ℂ} {u : G → ℂ}
  {D X X' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- **A label wire that passes two bimodule wires passes their product over `𝒩`**: the passage
through `𝒳 ⊗ 𝒳'` commutes with the balancing projection, so that its restriction to
`𝒳 ⊗_𝒩 𝒳'` is a passage. -/
theorem balancedProj_comm (B : BimoduleWire m u X) (B' : BimoduleWire m u X')
    {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (X' × D) (D × X') ℂ} (hc : PassesBimodule B c)
    (hc' : PassesBimodule B' c') (a b : D) :
    passageBlock (successiveCarrierPassage c c') a b * balancedProj B B' =
      balancedProj B B' * passageBlock (successiveCarrierPassage c c') a b := by
  rw [passageBlock_successiveCarrierPassage, balancedProj, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ((hc.2.2 _ h b).2), ((hc'.2.2 _ a h).1)]

end Balanced

/-! #### The fourth remark: the list algebra beside a passed wire -/

section ListPass

variable {σ : Type} [Fintype σ] [DecidableEq σ] {D X : Type} [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X]

omit [DecidableEq D] [DecidableEq X] in
theorem kronecker_sum_right {ι A B C E : Type} [Fintype ι] (M : Matrix A B ℂ) (N : ι → Matrix C E ℂ) :
    M ⊗ₖ (∑ i, N i) = ∑ i, M ⊗ₖ N i := by
  ext a b
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- **The passage of a label wire `D` through `𝒩 ⊗ 𝒳`**: the list wire `𝒩` is passed by the exchange,
then `𝒳` by `c`. -/
def listPass (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ) (c : Matrix (X × D) (D × X) ℂ) :
    Matrix ((F.Tup sort × X) × D) (D × (F.Tup sort × X)) ℂ :=
  successiveCarrierPassage (coordinateCodeExchange (D := D) (X := F.Tup sort)) c

theorem passageBlock_listPass (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ)
    (c : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock (listPass F sort c) a b = (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ passageBlock c a b := by
  rw [listPass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single b]
  · simp [coordinateCodeExchange_block]
  · intro h _ hb; simp [coordinateCodeExchange_block, hb]
  · simp

/-- The blocks of the passage of the list wire through `𝒳` commute with every matrix that commutes
with all the blocks of the passages of the label wires of the list. -/
theorem cableBlocks_commute (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ) (P : F.Carrier X)
    (M : Matrix X X ℂ)
    (hM : ∀ i (x y : F.X (sort i)), passageBlock (P.pass (sort i)) x y * M = M * passageBlock (P.pass (sort i)) x y)
    (v w : F.Tup sort) :
    SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => P.pass (sort i)) v w * M = M * SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => P.pass (sort i)) v w := by
  refine Commute.eq ?_
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hM _ _ _

/-- **Lemma 15.32(iv)**, the commutation: if the passage `c` of `D` through `𝒳` satisfies the
Yang–Baxter relation with the passages of the label wires of the list through `𝒳` and their exchange
with `D`, then the passage of `D` through `𝒩 ⊗ 𝒳` commutes with both actions of `𝒩`, and hence with
the projection `l(p) r(p)` of the string `𝒳^p` returning to `p`. -/
theorem listPass_comm_of_blocks {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier X)
    {c : Matrix (X × D) (D × X) ℂ} (hc : CheckerboardBlockProjections c)
    (comm : ∀ i (x y : F.X (sort i)) (a b : D), passageBlock (P.pass (sort i)) x y * passageBlock c a b =
      passageBlock c a b * passageBlock (P.pass (sort i)) x y) (a b : D)
    (η : F.Tup sort → ℂ) :
    passageBlock (listPass F sort c) a b * adjLeft F sort η = adjLeft F sort η * passageBlock (listPass F sort c) a b ∧
      passageBlock (listPass F sort c) a b * adjRight F sort P η =
        adjRight F sort P η * passageBlock (listPass F sort c) a b := by
  rw [passageBlock_listPass]
  set B := passageBlock c a b with hB
  refine ⟨?_, ?_⟩
  · rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  · have hM : ∀ i (x y : F.X (sort i)), passageBlock (P.pass (sort i)) x y * B =
        B * passageBlock (P.pass (sort i)) x y := fun i x y => comm i x y a b
    set C := F.framePassage P sort with hC
    have hCB : C * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ B) =
        (B ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * C :=
      (matrixCarrierNaturality_iff_block C C B).2 fun v w => cableBlocks_commute F sort P B hM v w
    have hBh : Bᴴ = B := (hc.hermitian a b).eq
    have hCB' : Cᴴ * (B ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) =
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ B) * Cᴴ := by
      have e := congrArg conjTranspose hCB
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, hBh] at e
      exact e.symm
    rw [adjRight_eq_conj]
    rw [show (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ B * (Cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ listRight F sort η) * C)
        = ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ B * Cᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ listRight F sort η) * C by
        simp only [Matrix.mul_assoc]]
    rw [← hCB', Matrix.mul_assoc Cᴴ, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show B ⊗ₖ listRight F sort η = ((1 : Matrix X X ℂ) ⊗ₖ listRight F sort η) * (B ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) by
        rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]]
    simp only [Matrix.mul_assoc]
    rw [← hCB]

theorem listPass_comm {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier X)
    {c : Matrix (X × D) (D × X) ℂ} (hc : CheckerboardBlockProjections c)
    (yb : ∀ s, ProbeHalfBraid (coordinateCodeExchange (D := F.X s) (X := D)) (P.pass s) c) (a b : D)
    (η : F.Tup sort → ℂ) :
    passageBlock (listPass F sort c) a b * adjLeft F sort η = adjLeft F sort η * passageBlock (listPass F sort c) a b ∧
      passageBlock (listPass F sort c) a b * adjRight F sort P η =
        adjRight F sort P η * passageBlock (listPass F sort c) a b :=
  listPass_comm_of_blocks sort P hc (fun i x y a b => blocks_commute_of_halfBraid_literal (yb (sort i)) x y a b)
    a b η

/-- **The passage of `D` through `𝒩 ⊗ 𝒳` commutes with the projection of the string returning to
`p`**, so that it restricts to a passage through `𝒳^p`. -/
theorem listPass_returnProj {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier X)
    {c : Matrix (X × D) (D × X) ℂ} (hc : CheckerboardBlockProjections c)
    (comm : ∀ i (x y : F.X (sort i)) (a b : D), passageBlock (P.pass (sort i)) x y * passageBlock c a b =
      passageBlock c a b * passageBlock (P.pass (sort i)) x y) (a b : D)
    (p : F.Tup sort → ℂ) :
    passageBlock (listPass F sort c) a b * returnProj F sort P p =
      returnProj F sort P p * passageBlock (listPass F sort c) a b := by
  obtain ⟨h1, -⟩ := listPass_comm_of_blocks sort P hc comm a b p
  obtain ⟨-, h2⟩ := listPass_comm_of_blocks sort P hc comm a b p
  rw [returnProj, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- The passage of `D` through `𝒩 ⊗ 𝒳` has magic entries when `c` has. -/
theorem listPass_magic (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ) {c : Matrix (X × D) (D × X) ℂ}
    (hc : CheckerboardBlockProjections c) : CheckerboardBlockProjections (listPass F sort c) where
  hermitian a x := by
    rw [passageBlock_listPass]
    unfold Matrix.IsHermitian
    rw [conjTranspose_kronecker, conjTranspose_one, (hc.hermitian a x).eq]
  rowProduct a x z := by
    simp only [passageBlock_listPass, ← mul_kronecker_mul, Matrix.one_mul, hc.rowProduct]
    split_ifs <;> simp
  columnProduct x a z := by
    simp only [passageBlock_listPass, ← mul_kronecker_mul, Matrix.one_mul, hc.columnProduct]
    split_ifs <;> simp
  rowSum a := by
    simp only [passageBlock_listPass, ← kronecker_sum_right, hc.rowSum, Matrix.one_kronecker_one]
  columnSum x := by
    simp only [passageBlock_listPass, ← kronecker_sum_right, hc.columnSum, Matrix.one_kronecker_one]

end ListPass

/-! ### A projection at a number is central and diagonal -/

section PlaceCentral

open SymPlGH.Evaluation.Odd.Opened (cableBlocks cableBlocks_succ)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The blocks of a cable whose entries fix or kill a vector `v` fix or kill it. -/
theorem cableBlocks_vecFlip (v : Y → ℂ) : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i a b, passageBlock (P i) a b *ᵥ v = if a = b then v else 0) →
    ∀ a c, cableBlocks P a c *ᵥ v = if a = c then v else 0
  | 0, D, _, _, P, _, a, c => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | k + 1, D, _, _, P, h, a, c => by
    have ih := cableBlocks_vecFlip v (fun i => P i.succ) (fun i => h i.succ)
      (fun i : Fin k => a i.succ) (fun i : Fin k => c i.succ)
    rw [cableBlocks_succ, ← Matrix.mulVec_mulVec, ih]
    have split : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    by_cases ht : (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ
    · simp only [ht, ite_true, h 0]
      by_cases h0 : a 0 = c 0
      · simp [h0, split, ht]
      · simp [h0, split]
    · simp [ht, split]

/-- Summed over the input labels with a given label at one slot, a cable whose entries have row sums
one leaves the entry of that slot. -/
theorem sum_cableBlocks_input : ∀ {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i a, ∑ c, passageBlock (P i) a c = 1) →
    ∀ (k : Fin N) (t : ∀ i, D i) (x : D k),
      ∑ b : (∀ i, D i), (if b k = x then (1 : ℂ) else 0) • cableBlocks P t b = passageBlock (P k) (t k) x
  | 0, _, _, _, _, _, k, _, _ => k.elim0
  | N + 1, D, _, _, P, h, k, t, x => by
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp only [Fin.cons_zero, Fin.cons_succ, ite_smul, one_smul, zero_smul, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Matrix.mul_sum, SymPlGH.Evaluation.Frames.cableBlocks_rowSum (fun i => P i.succ) (fun i => h i.succ),
        Matrix.mul_one]
    · have ih := sum_cableBlocks_input (fun i => P i.succ) (fun i => h i.succ) k' (fun i => t i.succ) x
      simp only [Fin.cons_succ, Fin.cons_zero]
      calc ∑ x₀ : D 0, ∑ y : (∀ i : Fin N, D i.succ), (if y k' = x then (1 : ℂ) else 0) •
            (passageBlock (P 0) (t 0) x₀ * cableBlocks (fun i => P i.succ) (fun i => t i.succ) y)
          = ∑ x₀ : D 0, passageBlock (P 0) (t 0) x₀ * ∑ y : (∀ i : Fin N, D i.succ),
              (if y k' = x then (1 : ℂ) else 0) • cableBlocks (fun i => P i.succ) (fun i => t i.succ) y := by
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Matrix.mul_smul]
        _ = passageBlock (P k'.succ) (t k'.succ) x := by
            rw [ih, ← Finset.sum_mul, h 0 (t 0), Matrix.one_mul]

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- At a point carried by the point flips, the column of the point of every entry of a passage
through its code is literal: `(B^{t s}_{a' a}) e_x = [a' = a] e_x`. -/
theorem cross_column_flips {s : σ} {x : F.X s} (flips : F.PointFlips s x) (t : σ) (y : F.X s)
    (a' a : F.X t) : F.cross t s (y, a') (a, x) = if y = x ∧ a' = a then 1 else 0 := by
  have u := congrFun (congrFun (F.unitary t s).2 (y, a')) (x, a)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flips t a, Matrix.one_apply] at u
  rw [Finset.sum_eq_single (a, x)] at u
  · simp only [if_true, star_one, mul_one] at u
    rw [u]
    by_cases h1 : y = x <;> by_cases h2 : a' = a <;> simp [h1, h2]
  · intro j _ hj; simp [hj]
  · simp

/-- At a point carried by the point flips, the entry of the passage of its code through any code,
taken at the point as input, is literal. -/
theorem cross_input_flips {s : σ} {x : F.X s} (flips : F.PointFlips s x) (t : σ) (c : F.X s)
    (z w : F.X t) : F.cross s t (z, c) (x, w) = if z = w ∧ c = x then 1 else 0 := by
  rw [F.opposite t s, Matrix.conjTranspose_apply, flips t w]
  by_cases h1 : z = w <;> by_cases h2 : c = x <;> simp [h1, h2, Prod.ext_iff]

/-- The column of a flips point of the cabled crossing of the tail codes through the head code is
literal. -/
theorem headCross_col_flips {N : ℕ} (sort : Fin (N + 1) → σ) {x : F.X (sort 0)}
    (flips : F.PointFlips (sort 0) x) (a c : F.Tup (fun i : Fin N => sort i.succ)) (y : F.X (sort 0)) :
    F.headCross sort a c y x = if a = c ∧ y = x then 1 else 0 := by
  have hv := cableBlocks_vecFlip (Pi.single x (1 : ℂ)) (fun i : Fin N => F.cross (sort i.succ) (sort 0))
    (fun i a' b' => by
      funext y'
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, passageBlock]
      rw [cross_column_flips F flips]
      by_cases h1 : a' = b' <;> by_cases h2 : y' = x <;> simp [h1, h2]) a c
  have e := congrFun hv y
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  rw [CodeFamily.headCross, e]
  by_cases h1 : a = c <;> by_cases h2 : y = x <;> simp [h1, h2]

/-- **The multiplications by a projection at a number are diagonal**: for a point `x` carried by the
point flips, the left and the right multiplication by `γ_𝔯(e_x)` are the projection onto the lists
whose entry at `𝔯` is `x`. -/
theorem slotPoint_mul_diag : ∀ {N : ℕ} (sort : Fin N → σ) (r : Fin N) (x : F.X (sort r)),
    F.PointFlips (sort r) x → ∀ z w : F.Tup sort,
      leftMulM (F.frameMul sort) (slotPoint F sort r x) z w = (if z = w ∧ z r = x then 1 else 0) ∧
      rightMulM (F.frameMul sort) (slotPoint F sort r x) z w = (if z = w ∧ z r = x then 1 else 0)
  | 0, _, r, _, _, _, _ => r.elim0
  | N + 1, sort, r, x, flips, z, w => by
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · refine ⟨leftMulM_slotPoint_zero F sort x z w, ?_⟩
      simp only [rightMulM, Matrix.of_apply]
      rw [F.sum_tup_succ sort]
      simp only [CodeFamily.frameMul_succ, slotPoint, Fin.cons_zero, Fin.tail_cons, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero]
      by_cases hw : w 0 = z 0
      · simp only [hw, ite_true]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, F.frame_mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rw [headCross_col_flips F sort flips]
        by_cases ht : Fin.tail z = Fin.tail w
        · have hzw : z = w := (F.tup_eq_iff sort z w).2 ⟨hw.symm, ht⟩
          simp [ht, hzw]
        · have hzw : ¬ z = w := fun h => ht (h ▸ rfl)
          simp [ht, hzw]
      · have hzw : ¬ (z = w ∧ z 0 = x) := fun h => hw (h.1 ▸ rfl)
        simp [hw, hzw]
    · obtain ⟨ihL, ihR⟩ := slotPoint_mul_diag (fun i : Fin N => sort i.succ) r' x flips (Fin.tail z)
        (Fin.tail w)
      have hsp : ∀ (a0 : F.X (sort 0)) (a' : F.Tup (fun i : Fin N => sort i.succ)),
          slotPoint F sort r'.succ x (Fin.cons a0 a' : F.Tup sort) = if a' r' = x then 1 else 0 := by
        intro a0 a'; simp [slotPoint]
      constructor
      · simp only [leftMulM, Matrix.of_apply]
        rw [F.sum_tup_succ sort]
        simp only [hsp, CodeFamily.frameMul_succ, Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have key : ∀ c : F.Tup (fun i : Fin N => sort i.succ),
            ∑ a' : F.Tup (fun i : Fin N => sort i.succ), F.headCross sort c a' (z 0) (w 0) *
              (if a' r' = x then 1 else 0) = if z 0 = w 0 ∧ c r' = x then 1 else 0 := by
          intro c
          have h := sum_cableBlocks_input (fun i : Fin N => F.cross (sort i.succ) (sort 0))
            (fun i a => (F.magic _ _).rowSum a) r' c x
          have e := congrFun (congrFun h (z 0)) (w 0)
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul] at e
          simp only [CodeFamily.headCross, mul_ite, mul_one, mul_zero]
          rw [show (∑ a' : F.Tup (fun i : Fin N => sort i.succ),
              if a' r' = x then cableBlocks (fun i : Fin N => F.cross (sort i.succ) (sort 0)) c a' (z 0) (w 0)
                else 0) = _ from e]
          simp only [passageBlock]
          rw [cross_input_flips F flips]
        have hL : leftMulM (F.frameMul (fun i : Fin N => sort i.succ)) (slotPoint F (fun i => sort i.succ) r' x)
            (Fin.tail z) (Fin.tail w) = ∑ c : F.Tup (fun i : Fin N => sort i.succ),
              F.frameMul (fun i => sort i.succ) (Fin.tail z) (c, Fin.tail w) * (if c r' = x then 1 else 0) := by
          simp only [leftMulM, Matrix.of_apply]; rfl
        calc ∑ a', (∑ c, F.headCross sort c a' (z 0) (w 0) *
              F.frameMul (fun i => sort i.succ) (Fin.tail z) (c, Fin.tail w)) * (if a' r' = x then 1 else 0)
            = ∑ c, F.frameMul (fun i => sort i.succ) (Fin.tail z) (c, Fin.tail w) *
                ∑ a', F.headCross sort c a' (z 0) (w 0) * (if a' r' = x then 1 else 0) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ => by ring
          _ = if z 0 = w 0 then ∑ c, F.frameMul (fun i => sort i.succ) (Fin.tail z) (c, Fin.tail w) *
                (if c r' = x then 1 else 0) else 0 := by
              simp only [key]
              by_cases h0 : z 0 = w 0 <;> simp [h0]
          _ = _ := by
              rw [← hL, ihL]
              by_cases h0 : z 0 = w 0
              · by_cases ht : Fin.tail z = Fin.tail w
                · have hzw : z = w := (F.tup_eq_iff sort z w).2 ⟨h0, ht⟩
                  subst hzw; simp [Fin.tail]
                · have hzw : ¬ z = w := fun h => ht (h ▸ rfl)
                  simp [h0, ht, hzw]
              · have hzw : ¬ z = w := fun h => h0 (h ▸ rfl)
                simp [h0, hzw]
      · simp only [rightMulM, Matrix.of_apply]
        rw [F.sum_tup_succ sort]
        simp only [hsp, CodeFamily.frameMul_succ, Fin.cons_zero, Fin.tail_cons]
        by_cases hw : w 0 = z 0
        · simp only [hw, ite_true]
          have hR : rightMulM (F.frameMul (fun i : Fin N => sort i.succ)) (slotPoint F (fun i => sort i.succ) r' x)
              (Fin.tail z) (Fin.tail w) = ∑ b' : F.Tup (fun i : Fin N => sort i.succ),
                F.frameMul (fun i => sort i.succ) (Fin.tail z) (Fin.tail w, b') * (if b' r' = x then 1 else 0) := by
            simp only [rightMulM, Matrix.of_apply]; rfl
          calc ∑ b0, ∑ b', (∑ c, F.headCross sort c (Fin.tail w) (z 0) b0 *
                F.frameMul (fun i => sort i.succ) (Fin.tail z) (c, b')) * (if b' r' = x then 1 else 0)
              = ∑ c, (∑ b0, F.headCross sort c (Fin.tail w) (z 0) b0) * ∑ b',
                  F.frameMul (fun i => sort i.succ) (Fin.tail z) (c, b') * (if b' r' = x then 1 else 0) := by
                simp only [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine (Finset.sum_congr rfl fun b' _ => Finset.sum_comm).trans ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                simp only [mul_assoc]
            _ = ∑ b', F.frameMul (fun i => sort i.succ) (Fin.tail z) (Fin.tail w, b') *
                  (if b' r' = x then 1 else 0) := by
                simp only [CodeFamily.headCross_rowSum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
                  Finset.mem_univ, ite_true]
            _ = _ := by
                rw [← hR, ihR]
                by_cases ht : Fin.tail z = Fin.tail w
                · have hzw : z = w := (F.tup_eq_iff sort z w).2 ⟨hw.symm, ht⟩
                  subst hzw; simp [Fin.tail]
                · have hzw : ¬ z = w := fun h => ht (h ▸ rfl)
                  simp [ht, hzw]
        · have hzw : ¬ z = w := fun h => hw (h ▸ rfl)
          simp [hw, hzw]

/-- **A projection at a number is central**, at a point carried by the point flips. -/
theorem placeOne_central {N : ℕ} (sort : Fin N → σ) (r : Fin N) (x : F.X (sort r))
    (flips : F.PointFlips (sort r) x) : listLeft F sort (placeOne F sort r x) = listRight F sort (placeOne F sort r x) := by
  ext z w
  exact (slotPoint_mul_diag F sort r x flips z w).1.trans (slotPoint_mul_diag F sort r x flips z w).2.symm

/-- **The multiplication by a projection at a number** is the projection onto the lists with that
entry at the number. -/
theorem placeOne_listLeft {N : ℕ} (sort : Fin N → σ) (r : Fin N) (x : F.X (sort r))
    (flips : F.PointFlips (sort r) x) :
    listLeft F sort (placeOne F sort r x) = Matrix.diagonal fun z => if z r = x then 1 else 0 := by
  ext z w
  refine (slotPoint_mul_diag F sort r x flips z w).1.trans ?_
  rw [Matrix.diagonal_apply]
  by_cases h : z = w
  · subst h; simp
  · simp [h]

/-- The image `γ_𝔯(e_a)` times the projection `γ_𝔯(e_x)` at the same number is `[a = x] γ_𝔯(e_x)`. -/
theorem frameProd_listGamma_placeOne {N : ℕ} (sort : Fin N → σ) (r : Fin N) (x a : F.X (sort r))
    (flips : F.PointFlips (sort r) x) :
    F.frameProd sort (listGamma F sort r a) (placeOne F sort r x) = if a = x then placeOne F sort r x else 0 := by
  funext z
  have e : F.frameProd sort (listGamma F sort r a) (placeOne F sort r x) z =
      (rightMulM (F.frameMul sort) (placeOne F sort r x) *ᵥ listGamma F sort r a) z := by
    simp only [CodeFamily.frameProd, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [Matrix.mulVec, dotProduct, (slotPoint_mul_diag F sort r x flips z _).2]
  rw [Finset.sum_eq_single z]
  · by_cases h1 : z r = x
    · by_cases h2 : a = x
      · subst h2; simp [slotPoint, h1]
      · simp only [slotPoint, h1, h2]; simp; exact fun h => h2 h.symm
    · by_cases h2 : a = x
      · subst h2; simp [slotPoint, h1]
      · simp [slotPoint, h1, h2]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end PlaceCentral

end SymPlGH.Paper.Section15Steps
