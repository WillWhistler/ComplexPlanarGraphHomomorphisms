module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLayerTest
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepProof

/-!
# The states of the record along the cap order and their reduced operators

See Section 15. A cap system is a chain of layers
`(1_l ⊗ X ⊗ 1_r) ; rest`. At consistent labels the value at the unit of a layer is zero or the grown
coupon `growOp l r (termX X)` (`termX_midExpr`, `atUnit_midOp`), so the state before the `j`-th cap is
the state of the tree after the first `j` layers (`spineNext`), with the label conditions of each node.

At the `j`-th layer the reduced operator `M` (`spineM`) is the reduced operator of the state passed
through the letters of `l` on `R × Y_X`, placed in the block of the key (the label condition of the
layer and the labels of `X`), and padded into `Fin N`. It is positive, it is nonzero exactly when the
state is, and the cap test is the trace test `Tr(M G) ≠ 0` against a fixed positive matrix `G` of the
layer (`spineG`): these are the fields `gram`, `supported`, `passConst`, `dimBound` of
`supportWitness_of_capOrder`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

/-! ### Padding a middle factor and placing a state in one block -/

section Pad

variable {A B B' C : Type} [Fintype B] {N : ℕ}

/-- The state `t` with its middle factor placed in `Fin N` along an injection. -/
def padState (e : B ↪ Fin N) (t : A × B × C → ℂ) : A × Fin N × C → ℂ :=
  fun p => ∑ b, if e b = p.2.1 then t (p.1, b, p.2.2) else 0

/-- The map `K` with its source placed in `Fin N` along an injection. -/
def padMap (e : B ↪ Fin N) (K : Matrix B' B ℂ) : Matrix B' (Fin N) ℂ :=
  Matrix.of fun b' i => ∑ b, if e b = i then K b' b else 0

/-- The padded state at an embedded middle index is the state. -/
theorem padState_apply (e : B ↪ Fin N) (t : A × B × C → ℂ) (a : A) (b : B) (c : C) :
    padState e t (a, e b, c) = t (a, b, c) := by
  classical
  simp only [padState, e.injective.eq_iff]
  rw [Finset.sum_ite_eq']
  simp

/-- A padded state vanishes iff the state does. -/
theorem padState_eq_zero_iff (e : B ↪ Fin N) (t : A × B × C → ℂ) :
    padState e t = 0 ↔ t = 0 := by
  constructor
  · intro h
    funext p
    rw [← padState_apply e t p.1 p.2.1 p.2.2, h]
    rfl
  · rintro rfl
    funext p
    simp [padState]

/-- Applying a padded map to the middle of a padded state is applying the map to the state. -/
theorem midApply_pad [Fintype A] [Fintype C] (e : B ↪ Fin N) (K : Matrix B' B ℂ) (t : A × B × C → ℂ) :
    midApply (padMap e K) (padState e t) = midApply K t := by
  classical
  funext p
  simp only [midApply, padMap, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [padState_apply]

/-- **The trace test of a padded state**: `(1 ⊗ K ⊗ 1)` kills `t` exactly when
`Tr(M (padMap K)ᴴ (padMap K)) = 0`, `M` the reduced operator of the padded state. -/
theorem midApply_eq_zero_iff_pad [Fintype A] [Fintype B'] [Fintype C] (e : B ↪ Fin N) (K : Matrix B' B ℂ) (t : A × B × C → ℂ) :
    midApply K t = 0 ↔
      (reducedOperator (padState e t) * ((padMap e K)ᴴ * padMap e K)).trace = 0 := by
  rw [← midApply_eq_zero_iff, midApply_pad]

/-- The state `t` placed in the block of the key `(key, lab₀)`. -/
def keyState {Κ Λ : Type} [DecidableEq Κ] [DecidableEq Λ] (key : Κ) (lab₀ : Λ) (t : A × B × C → ℂ) :
    A × (Κ × Λ × B) × C → ℂ :=
  fun p => if p.2.1.1 = key ∧ p.2.1.2.1 = lab₀ then t (p.1, p.2.1.2.2, p.2.2) else 0

/-- The family of maps `X_λ` acting on the blocks of the keys `(κ, λ)` with `cond κ`. -/
def keyMap {Κ Λ : Type} [DecidableEq Λ] (cond : Κ → Bool) (X : Λ → Matrix B' B ℂ) :
    Matrix (Λ × B') (Κ × Λ × B) ℂ :=
  Matrix.of fun q p => if cond p.1 = true ∧ p.2.1 = q.1 then X q.1 q.2 p.2.2 else 0

omit [Fintype B] in
/-- A keyed state vanishes iff the state does. -/
theorem keyState_eq_zero_iff {Κ Λ : Type} [DecidableEq Κ] [DecidableEq Λ] (key : Κ) (lab₀ : Λ)
    (t : A × B × C → ℂ) : keyState key lab₀ t = 0 ↔ t = 0 := by
  constructor
  · intro h
    funext p
    have := congrFun h (p.1, (key, lab₀, p.2.1), p.2.2)
    simpa [keyState] using this
  · rintro rfl
    funext p
    simp [keyState]

/-- Applying a keyed map to the middle of a keyed state vanishes iff, when `cond key` holds,
    applying `X lab₀` to the middle of the state vanishes. -/
theorem midApply_keyMap_eq_zero_iff [Fintype A] [Fintype C] {Κ Λ : Type} [Fintype Κ] [DecidableEq Κ]
    [Fintype Λ] [DecidableEq Λ] (cond : Κ → Bool) (X : Λ → Matrix B' B ℂ)
    (key : Κ) (lab₀ : Λ) (t : A × B × C → ℂ) :
    midApply (keyMap cond X) (keyState key lab₀ t) = 0 ↔
      (cond key = true → midApply (X lab₀) t = 0) := by
  have h : ∀ p : A × (Λ × B') × C, midApply (keyMap cond X) (keyState key lab₀ t) p =
      if cond key = true ∧ p.2.1.1 = lab₀ then midApply (X lab₀) t (p.1, p.2.1.2, p.2.2) else 0 := by
    intro p
    simp only [midApply, keyMap, keyState, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single key (fun κ _ hκ => Finset.sum_eq_zero fun lab _ =>
      Finset.sum_eq_zero fun y _ => by simp [hκ]) (by simp)]
    rw [Finset.sum_eq_single lab₀ (fun lab _ hl => Finset.sum_eq_zero fun y _ => by simp [hl])
      (by simp)]
    by_cases h1 : cond key = true <;> by_cases h2 : p.2.1.1 = lab₀
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1]
    · simp [h1]
  constructor
  · intro h0 hk
    funext p
    have := congrFun h0 (p.1, (lab₀, p.2.1), p.2.2)
    rw [h] at this
    simpa [hk] using this
  · intro h0
    funext p
    rw [h]
    split_ifs with hc
    · rw [h0 hc.1]; rfl
    · rfl

omit [Fintype B] in
/-- Entrywise formula for the reduced operator of a keyed state. -/
theorem reducedOperator_keyState_apply [Fintype A] [Fintype C] {Κ Λ : Type} [DecidableEq Κ]
    [DecidableEq Λ] (key : Κ) (lab₀ : Λ) (t : A × B × C → ℂ) (x y : Κ × Λ × B) :
    reducedOperator (keyState key lab₀ t) x y =
      if (x.1 = key ∧ x.2.1 = lab₀) ∧ (y.1 = key ∧ y.2.1 = lab₀) then
        reducedOperator t x.2.2 y.2.2 else 0 := by
  simp only [reducedOperator, keyState, Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> simp_all

/-- **The kernel of two states placed in blocks** is the kernel of the states when the keys agree,
zero otherwise. -/
theorem trace_reducedOperator_keyState [Fintype A] [Fintype C] {Κ Λ : Type} [Fintype Κ]
    [DecidableEq Κ] [Fintype Λ] [DecidableEq Λ] (key key' : Κ) (lab₀ lab₀' : Λ)
    (t t' : A × B × C → ℂ) :
    (reducedOperator (keyState key lab₀ t) * reducedOperator (keyState key' lab₀' t')).trace =
      if key = key' ∧ lab₀ = lab₀' then (reducedOperator t * reducedOperator t').trace else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedOperator_keyState_apply,
    Fintype.sum_prod_type]
  by_cases h : key = key' ∧ lab₀ = lab₀'
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true]
    rw [Finset.sum_eq_single key (fun κ _ hκ => by simp [hκ]) (by simp)]
    rw [Finset.sum_eq_single lab₀ (fun lab _ hl => by simp [hl]) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single key (fun κ _ hκ => by simp [hκ]) (by simp)]
    rw [Finset.sum_eq_single lab₀ (fun lab _ hl => by simp [hl]) (by simp)]
    simp
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun lab _ => Finset.sum_eq_zero
      fun b _ => Finset.sum_eq_zero fun κ' _ => Finset.sum_eq_zero fun lab' _ =>
        Finset.sum_eq_zero fun b' _ => ?_
    by_cases h1 : (κ = key ∧ lab = lab₀) ∧ (κ' = key ∧ lab' = lab₀)
    · by_cases h2 : (κ' = key' ∧ lab' = lab₀') ∧ (κ = key' ∧ lab = lab₀')
      · exact absurd ⟨h1.1.1.symm.trans h2.2.1, h1.1.2.symm.trans h2.2.2⟩ h
      · simp only [h2, ite_false, mul_zero]
    · simp only [h1, ite_false, zero_mul]

/-- The reduced operator of a padded state at embedded indices is the reduced operator of the
    state. -/
theorem reducedOperator_padState_apply [Fintype A] [Fintype C] (e : B ↪ Fin N)
    (t : A × B × C → ℂ) (b b' : B) :
    reducedOperator (padState e t) (e b) (e b') = reducedOperator t b b' := by
  simp only [reducedOperator, Matrix.of_apply, padState_apply]

/-- The reduced operator of a padded state vanishes off the embedded indices. -/
theorem reducedOperator_padState_eq_zero [Fintype A] [Fintype C] (e : B ↪ Fin N)
    (t : A × B × C → ℂ) (i i' : Fin N) (h : ∀ b, e b ≠ i) :
    reducedOperator (padState e t) i i' = 0 := by
  simp only [reducedOperator, Matrix.of_apply, padState]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  rw [Finset.sum_eq_zero (fun b _ => by simp [h b]), zero_mul]

/-- **Padding keeps the kernel.** -/
theorem trace_reducedOperator_padState [Fintype A] [Fintype C] (e : B ↪ Fin N)
    (t t' : A × B × C → ℂ) :
    (reducedOperator (padState e t) * reducedOperator (padState e t')).trace =
      (reducedOperator t * reducedOperator t').trace := by
  classical
  have hsum : ∀ g : Fin N → ℂ, (∀ i, (∀ b, e b ≠ i) → g i = 0) → ∑ i, g i = ∑ b, g (e b) := by
    intro g hg
    rw [← Finset.sum_map Finset.univ e g]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hg i ?_).symm
    intro b hb
    apply hi
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨b, hb⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hsum _ (fun i hi => Finset.sum_eq_zero fun j _ => by
    rw [reducedOperator_padState_eq_zero e t i j hi, zero_mul])]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsum _ (fun i hi => by rw [reducedOperator_padState_eq_zero e t' i _ hi, mul_zero])]
  simp only [reducedOperator_padState_apply]

end Pad

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The injection of a finite type into `Fin N` when its cardinality is at most `N`. -/
def embFin {T : Type} [Fintype T] {N : ℕ} (h : Fintype.card T ≤ N) : T ↪ Fin N :=
  (Fintype.equivFin T).toEmbedding.trans (Fin.castLEEmb h)

/-- The cap coupon `X` with its labels read in `ℂ`. -/
def capMaps {u v : List (Fin R.letters)} (X : Expr R.signature u v) :
    Expr.Labels R.Perms R.readerCount X →
      Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) ℂ :=
  fun lab => (R.termX laws X lab).map L.complexEmbedding

open Classical in
/-- **The reduced operator of a cap layer** `1_l ⊗ X ⊗ 1_r` on the state `x` with key `key`: the
reduced operator on `R × Y_u` of the state passed through `l`, in the block of `key` and the labels of
`X`, padded into `Fin N`. -/
def capLayerM (N : ℕ) (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Expr R.signature u v) (lab : Expr.Labels R.Perms R.readerCount X) {Κ : Type} [Fintype Κ]
    [DecidableEq Κ] (key : Κ) (x : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : Fintype.card (Κ × Expr.Labels R.Perms R.readerCount X × (R.Reg × WordIdx R.letterDim u)) ≤ N
  then reducedOperator (padState (embFin h) (keyState key lab (R.passedState laws l u r x)))
  else 0

open Classical in
/-- The positive matrix of the cap test of a cap layer, acting on the blocks of the keys with
`cond`. -/
def capLayerG (N : ℕ) {u v : List (Fin R.letters)} (X : Expr R.signature u v) (Κ : Type) [Fintype Κ]
    (cond : Κ → Bool) : Matrix (Fin N) (Fin N) ℂ :=
  if h : Fintype.card (Κ × Expr.Labels R.Perms R.readerCount X × (R.Reg × WordIdx R.letterDim u)) ≤ N
  then (padMap (embFin h) (keyMap cond (R.capMaps laws X)))ᴴ *
    padMap (embFin h) (keyMap cond (R.capMaps laws X))
  else 0

/-- The key of a layer: the codes of the labels of the node, of the layer and of the top of the rest,
and whether the layer passes. -/
abbrev LayerKey (d : ℕ) {u v : List (Fin R.letters)} (m : Expr R.signature u v) : Type :=
  (Fin (2 + Expr.arity m) → Fin d) × Bool

/-- The reduced operator of a layer: that of the cap layer on layers `1_l ⊗ X ⊗ 1_r`. -/
def layerM (N d : ℕ) : ∀ {u v : List (Fin R.letters)} (m : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount m → R.LayerKey d m → (R.Reg × WordIdx R.letterDim u → L.K) →
      Matrix (Fin N) (Fin N) ℂ
  | _, _, .tensor (.tensor (.id l) X) (.id r), lab, key, x => R.capLayerM laws N l r X lab.2.1.2.2 key x
  | _, _, _, _, _, _ => 0

/-- The positive matrix of the cap test of a layer. -/
def layerG (N d : ℕ) : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v →
    Matrix (Fin N) (Fin N) ℂ
  | _, _, .tensor (.tensor (.id l) X) (.id r) =>
      R.capLayerG laws N X (R.LayerKey d (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))) Prod.snd
  | _, _, _ => 0

/-- The label condition of the final identity of a cap system. -/
def restCond : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → Prop
  | _, _, .id _, g => (1 : R.Perms) = g
  | _, _, _, _ => True

/-- **The label condition of a node** `m ; rest` of the spine: the label of the node is the product
of the top labels, and the final identity carries the label `1`. -/
def LayerCond {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) : Prop :=
  R.topLabel rest ℓ.2.2 * R.topLabel m ℓ.2.1 = ℓ.1 ∧ R.restCond rest ℓ.2.2

open Classical in
/-- **The state after one layer** of the spine. -/
def spineNext {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) (x : R.Reg × WordIdx R.letterDim u → L.K) :
    R.Reg × WordIdx R.letterDim v → L.K :=
  if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 *ᵥ x else 0

open Classical in
/-- Whether the layer passes: its label condition holds and its value at the unit is nonzero. -/
def layerKey {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) : Bool :=
  decide (R.LayerCond m rest ℓ ∧ R.termX laws m ℓ.2.1 ≠ 0)

open Classical in
/-- The positive part of a matrix: itself when it is a Gram matrix, zero otherwise. -/
def gramPart {ι : Type} (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := if IsGram M then M else 0

/-- The Gram part of a matrix is a Gram matrix. -/
theorem isGram_gramPart {ι : Type} (M : Matrix ι ι ℂ) : IsGram (gramPart M) := by
  unfold gramPart
  split_ifs with h
  · exact h
  · exact ⟨0, 0, by simp⟩

/-- The Gram part of a Gram matrix is the matrix. -/
theorem gramPart_of_isGram {ι : Type} {M : Matrix ι ι ℂ} (h : IsGram M) : gramPart M = M := by
  unfold gramPart
  simp [h]

section Codes

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- The codes of the labels of a node `m ; rest` read from the start of its word of labels: the
label of the node, the labels of `m` and the top label of `rest`. -/
def layerCodes {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) : Fin (2 + Expr.arity m) → Fin d :=
  fun i => (Expr.encode code hr (Expr.comp m rest) ℓ).getD i (code 1)

open Classical in
/-- **The reduced operator before the `j`-th layer of the spine.** -/
def spineM (N : ℕ) : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) → ℕ →
      Matrix (Fin N) (Fin N) ℂ
  | _, _, .comp m rest, ℓ, x, 0 =>
      gramPart (R.layerM laws N d m ℓ.2.1 (R.layerCodes code hr m rest ℓ, R.layerKey laws m rest ℓ) x)
  | _, _, .comp m rest, ℓ, x, j + 1 => spineM N rest ℓ.2.2 (R.spineNext laws m rest ℓ x) j
  | _, _, _, _, _, _ => 0

end Codes

/-- The positive matrix of the `j`-th cap test of the spine. -/
def spineG (N d : ℕ) : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ →
    Matrix (Fin N) (Fin N) ℂ
  | _, _, .comp m _, 0 => R.layerG laws N d m
  | _, _, .comp _ rest, j + 1 => spineG N d rest j
  | _, _, _, _ => 0

/-- **The state before the `j`-th layer is nonzero.** -/
def spineNZ : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) → ℕ → Prop
  | _, _, _, _, x, 0 => x ≠ 0
  | _, _, .comp _ rest, ℓ, x, j + 1 => spineNZ rest ℓ.2.2 (R.spineNext laws _ rest ℓ x) j
  | _, _, _, _, _, _ + 1 => False

/-- **The `j`-th cap test passes**: the state after the `j`-th layer is nonzero. -/
def spinePass : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) → ℕ → Prop
  | _, _, .comp m rest, ℓ, x, 0 => R.spineNext laws m rest ℓ x ≠ 0
  | _, _, .comp _ rest, ℓ, x, j + 1 => spinePass rest ℓ.2.2 (R.spineNext laws _ rest ℓ x) j
  | _, _, _, _, _, _ => False

/-- The number of layers of the spine. -/
def capCount : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ
  | _, _, .comp _ rest => capCount rest + 1
  | _, _, _ => 0

/-- If the next spine state of `x` is nonzero, then `x` is nonzero. -/
theorem spineNext_ne_zero {u v w : List (Fin R.letters)} (m : Expr R.signature u v)
    (rest : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest))
    (x : R.Reg × WordIdx R.letterDim u → L.K) (h : R.spineNext laws m rest ℓ x ≠ 0) : x ≠ 0 := by
  rintro rfl
  apply h
  unfold spineNext
  split_ifs <;> simp

/-- **The supports along the spine**: the state before the next layer is nonzero exactly when the
state before this one is and the cap test passes. -/
theorem spineNZ_succ : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    R.spineNZ laws c ℓ x (j + 1) ↔ R.spineNZ laws c ℓ x j ∧ R.spinePass laws c ℓ x j
  | _, _, .comp m rest, ℓ, x, 0 => by
    simp only [spineNZ, spinePass]
    exact ⟨fun h => ⟨R.spineNext_ne_zero laws m rest ℓ x h, h⟩, fun h => h.2⟩
  | _, _, .comp m rest, ℓ, x, j + 1 => spineNZ_succ rest ℓ.2.2 (R.spineNext laws m rest ℓ x) j
  | _, _, .coupon _, _, _, 0 => by simp [spineNZ, spinePass]
  | _, _, .coupon _, _, _, _ + 1 => by simp [spineNZ, spinePass]
  | _, _, .id _, _, _, 0 => by simp [spineNZ, spinePass]
  | _, _, .id _, _, _, _ + 1 => by simp [spineNZ, spinePass]
  | _, _, .read _, _, _, 0 => by simp [spineNZ, spinePass]
  | _, _, .read _, _, _, _ + 1 => by simp [spineNZ, spinePass]
  | _, _, .tensor _ _, _, _, 0 => by simp [spineNZ, spinePass]
  | _, _, .tensor _ _, _, _, _ + 1 => by simp [spineNZ, spinePass]

/-! ### The cap layer -/

section CapLayer

variable {N : ℕ} (l r : List (Fin R.letters)) {u : List (Fin R.letters)}
  (X : Expr R.signature u []) (lab : Expr.Labels R.Perms R.readerCount X)
  {Κ : Type} [Fintype Κ] [DecidableEq Κ]

end CapLayer

section CapLayer2

variable {N : ℕ} (l r : List (Fin R.letters)) {u : List (Fin R.letters)}
  (X : Expr R.signature u [])

end CapLayer2

/-- The bound on the reduced operators of the caps: the size of the middle factor of a cap layer
with its key, over all coupons. -/
def capBound (d : ℕ) : ℕ :=
  Finset.univ.sup fun k : Fin R.signature.coupons =>
    Fintype.card ((Fin 7 → Fin d) × Bool) * Fintype.card R.Perms *
      Fintype.card (R.Reg × WordIdx R.letterDim (R.signature.input k))

/-- The labels of a cast coupon. -/
theorem labels_cast_coupon (k : Fin R.signature.coupons) :
    ∀ (v : List (Fin R.letters)) (h : R.signature.output k = v),
      Fintype.card (Expr.Labels R.Perms R.readerCount
        (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v)) = Fintype.card R.Perms ∧
      Expr.arity (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) = 1 := by
  intro v h
  subst h
  exact ⟨rfl, rfl⟩

section Spine

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) {N : ℕ}

end Spine

/-! ### The kernel of the reduced operators along the spine -/

/-- The kernel of two passed states at a cap layer. -/
def layerK0 : ∀ {u v : List (Fin R.letters)} (_m : Expr R.signature u v),
    (R.Reg × WordIdx R.letterDim u → L.K) → (R.Reg × WordIdx R.letterDim u → L.K) → ℂ
  | _, _, .tensor (.tensor (.id l) (u' := u₀) _) (.id r), x, x' =>
      (reducedOperator (R.passedState laws l u₀ r x) * reducedOperator (R.passedState laws l u₀ r x')).trace
  | _, _, _, _, _ => 0

open Classical in
/-- The nonnegative part of a complex number: itself when it is a nonnegative real, zero otherwise. -/
def nnPart (z : ℂ) : ℂ := if 0 ≤ z then z else 0


/-- The nonnegative part of a complex number is nonnegative. -/
theorem nnPart_nonneg (z : ℂ) : 0 ≤ nnPart z := by
  unfold nnPart
  split_ifs with h
  · exact h
  · exact le_rfl


/-- The nonnegative part of a nonnegative number is the number. -/
theorem nnPart_of_nonneg {z : ℂ} (h : 0 ≤ z) : nnPart z = z := by
  unfold nnPart
  simp [h]

/-- **The kernel `Tr(M M')` of the states before the `j`-th layer**, without the block keys. -/
def spineK0 : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) →
      Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) → ℕ → ℂ
  | _, _, .comp m _, _, x, _, x', 0 => nnPart (R.layerK0 laws m x x')
  | _, _, .comp m rest, ℓ, x, ℓ', x', j + 1 =>
      spineK0 rest ℓ.2.2 (R.spineNext laws m rest ℓ x) ℓ'.2.2 (R.spineNext laws m rest ℓ' x') j
  | _, _, _, _, _, _, _, _ => 0

/-- The offset of the labels of the `j`-th node in the word of labels of the spine. -/
def spineOffset : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ → ℕ
  | _, _, .comp _ _, 0 => 0
  | _, _, .comp m rest, j + 1 => 1 + Expr.arity m + spineOffset rest j
  | _, _, _, _ => 0

/-- The number of codes of the key of the `j`-th node. -/
def spineWidth : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ → ℕ
  | _, _, .comp m _, 0 => 2 + Expr.arity m
  | _, _, .comp _ rest, j + 1 => spineWidth rest j
  | _, _, _, _ => 0

section Keys

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- The keys of the `j`-th node agree at two labellings. -/
def spineCodesEq : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) →
      Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) → ℕ → Prop
  | _, _, .comp m rest, ℓ, _, ℓ', _, 0 => R.layerCodes code hr m rest ℓ = R.layerCodes code hr m rest ℓ'
  | _, _, .comp m rest, ℓ, x, ℓ', x', j + 1 =>
      spineCodesEq rest ℓ.2.2 (R.spineNext laws m rest ℓ x) ℓ'.2.2 (R.spineNext laws m rest ℓ' x') j
  | _, _, _, _, _, _, _, _ => True

/-- The first encoded label of an expression is the code of its top label. -/
theorem encode_getD_zero {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (dflt : Fin d) :
    (Expr.encode code hr e ℓ).getD 0 dflt = code (R.topLabel e ℓ) := by
  cases e <;> simp [Expr.encode, topLabel]

/-- The encoded labels of a composite after the first are the encoded labels of its parts in order. -/
theorem encode_comp_getD_succ {u v w : List (Fin R.letters)} (m : Expr R.signature u v)
    (rest : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest))
    (i : ℕ) (dflt : Fin d) :
    (Expr.encode code hr (Expr.comp m rest) ℓ).getD (i + 1) dflt =
      (Expr.encode code hr m ℓ.2.1 ++ Expr.encode code hr rest ℓ.2.2).getD i dflt := by
  simp [Expr.encode]

/-- The rest condition depends only on the top label. -/
theorem restCond_congr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e), R.topLabel e ℓ = R.topLabel e ℓ' →
      (R.restCond e ℓ ↔ R.restCond e ℓ')
  | _, _, .id _, g, g', h => by simp only [restCond]; simp only [topLabel] at h; rw [h]
  | _, _, .coupon _, _, _, _ => by simp [restCond]
  | _, _, .read _, _, _, _ => by simp [restCond]
  | _, _, .comp _ _, _, _, _ => by simp [restCond]
  | _, _, .tensor _ _, _, _, _ => by simp [restCond]

/-- **The codes of a node determine its labels**: the label of the node, the labels of the layer and
the top label of the rest. -/
theorem labels_of_layerCodes {u v w : List (Fin R.letters)} (m : Expr R.signature u v)
    (rest : Expr R.signature v w) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m rest))
    (h : R.layerCodes code hr m rest ℓ = R.layerCodes code hr m rest ℓ') :
    ℓ.1 = ℓ'.1 ∧ ℓ.2.1 = ℓ'.2.1 ∧ R.topLabel rest ℓ.2.2 = R.topLabel rest ℓ'.2.2 := by
  have hget : ∀ i < 2 + Expr.arity m,
      (Expr.encode code hr (Expr.comp m rest) ℓ).getD i (code 1) =
        (Expr.encode code hr (Expr.comp m rest) ℓ').getD i (code 1) :=
    fun i hi => congrFun h ⟨i, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hget 0 (by omega)
    rw [R.encode_getD_zero code hr, R.encode_getD_zero code hr] at h0
    exact code.injective h0
  · have hl : Expr.encode code hr m ℓ.2.1 = Expr.encode code hr m ℓ'.2.1 := by
      apply List.ext_getElem
      · rw [Expr.length_encode, Expr.length_encode]
      · intro i h1 h2
        have hi := hget (i + 1) (by rw [Expr.length_encode] at h1; omega)
        rw [R.encode_comp_getD_succ code hr, R.encode_comp_getD_succ code hr,
          List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h1,
          List.getD_eq_getElem _ _ h2] at hi
        exact hi
    have d1 := Expr.decode_encode code hr m ℓ.2.1 []
    have d2 := Expr.decode_encode code hr m ℓ'.2.1 []
    rw [hl, d2] at d1
    simp only [Option.some.injEq, Prod.mk.injEq] at d1
    exact d1.1.symm
  · have hi := hget (Expr.arity m + 1) (by omega)
    rw [R.encode_comp_getD_succ code hr, R.encode_comp_getD_succ code hr,
      List.getD_append_right _ _ _ _ (le_of_eq (Expr.length_encode code hr m ℓ.2.1)),
      List.getD_append_right _ _ _ _ (le_of_eq (Expr.length_encode code hr m ℓ'.2.1))] at hi
    simp only [Expr.length_encode, Nat.sub_self, R.encode_getD_zero code hr] at hi
    exact code.injective hi

/-- **The window of codes of the `j`-th node**: the keys of the `j`-th node agree exactly when the
codes of the labellings agree at the positions of the node. -/
theorem spineCodesEq_iff : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K)
    (ℓ' : Expr.Labels R.Perms R.readerCount c) (x' : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    R.spineCodesEq laws code hr c ℓ x ℓ' x' j ↔
      ∀ i < R.spineWidth c j, (Expr.encode code hr c ℓ).getD (R.spineOffset c j + i) (code 1) =
        (Expr.encode code hr c ℓ').getD (R.spineOffset c j + i) (code 1)
  | _, _, .comp m rest, ℓ, x, ℓ', x', 0 => by
    simp only [spineCodesEq, spineWidth, spineOffset, zero_add]
    constructor
    · intro h i hi; exact congrFun h ⟨i, hi⟩
    · intro h; funext i; exact h i i.isLt
  | _, _, .comp m rest, ℓ, x, ℓ', x', j + 1 => by
    simp only [spineCodesEq, spineWidth, spineOffset]
    rw [spineCodesEq_iff rest]
    have key : ∀ (ℓ₀ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) (i : ℕ),
        (Expr.encode code hr (Expr.comp m rest) ℓ₀).getD (1 + Expr.arity m + R.spineOffset rest j + i)
          (code 1) = (Expr.encode code hr rest ℓ₀.2.2).getD (R.spineOffset rest j + i) (code 1) := by
      intro ℓ₀ i
      rw [show 1 + Expr.arity m + R.spineOffset rest j + i =
        (Expr.arity m + (R.spineOffset rest j + i)) + 1 by omega, R.encode_comp_getD_succ code hr,
        List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
        Nat.add_sub_cancel_left]
    simp only [key]
  | _, _, .coupon _, _, _, _, _, 0 => by simp [spineCodesEq, spineWidth]
  | _, _, .coupon _, _, _, _, _, _ + 1 => by simp [spineCodesEq, spineWidth]
  | _, _, .id _, _, _, _, _, 0 => by simp [spineCodesEq, spineWidth]
  | _, _, .id _, _, _, _, _, _ + 1 => by simp [spineCodesEq, spineWidth]
  | _, _, .read _, _, _, _, _, 0 => by simp [spineCodesEq, spineWidth]
  | _, _, .read _, _, _, _, _, _ + 1 => by simp [spineCodesEq, spineWidth]
  | _, _, .tensor _ _, _, _, _, _, 0 => by simp [spineCodesEq, spineWidth]
  | _, _, .tensor _ _, _, _, _, _, _ + 1 => by simp [spineCodesEq, spineWidth]

variable {N : ℕ}

/-- The spine constants are nonnegative. -/
theorem spineK0_nonneg : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K)
    (ℓ' : Expr.Labels R.Perms R.readerCount c) (x' : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    0 ≤ R.spineK0 laws c ℓ x ℓ' x' j
  | _, _, .comp _ _, _, _, _, _, 0 => nnPart_nonneg _
  | _, _, .comp _ rest, ℓ, _, ℓ', _, j + 1 => spineK0_nonneg rest ℓ.2.2 _ ℓ'.2.2 _ j
  | _, _, .coupon _, _, _, _, _, _ => le_rfl
  | _, _, .id _, _, _, _, _, _ => le_rfl
  | _, _, .read _, _, _, _, _, _ => le_rfl
  | _, _, .tensor _ _, _, _, _, _, _ => le_rfl

end Keys

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
