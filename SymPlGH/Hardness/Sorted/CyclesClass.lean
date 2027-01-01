module

public import SymPlGH.Problem.Tied.TiedFrameDiagonalTest
public import SymPlGH.Problem.Ising.IsingFanFourier
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cycles: a plane-closed class of tensors on the bit cube

See Section 27. The variables carry `D = 𝔽₂^e`, the cube
`Cube e = Fin e → Bool`. A tensor of arity `n` is read on lists of `n`
colours in the cyclic order of its legs (`Tensor e`; values on lists of
other lengths are irrelevant, see `PlaneClass.congr`).

`PlaneClass group` is the set `R(F ∪ Y)` of Theorem 27.1 in the form
used by the proofs: a family `mem n` of arity-`n` tensors closed under
the plane operations of a drawing, containing the tied frame edges and
absorbing every binary with a live tied entry into the tied diagonal
form (Section 27).

* `congr`: only values on lists of length `n` matter;
* `coeff`, `conj_mem`, `val`: the coefficient field, closed under
  conjugation, containing every value of every member on lists of its
  arity (for the class of Theorem 28.6 the image of the exact field of the
  palette);
* `smul`: scalar multiples by coefficients (known scalars carried
  outside gadgets);
* `juxt`: two gadgets side by side, legs concatenated;
* `contract`: two cyclically adjacent legs joined at a summed variable;
* `rotate`: cyclic rotation of the legs;
* `mirror`: the conjugate mirror (reflected drawing, conjugated
  coefficients, Theorem 27.1);
* `equality`: a variable of degree three;
* `tied`: every edge with tied Walsh eigenvalues (`tiedEdge`) and
  coefficient weights, a point of the frame `Y`, is an available edge;
* `absorbLive`, `absorbTrace`: a binary of the class whose Walsh
  transform has a nonzero entry at a pair of equal constant labels, or
  whose trace is nonzero, has a tied product diagonal Walsh transform
  (absorption, Section 27 with Lemma 21.4).

Results here (Lemma 27.2, the existence of a nonzero diagonal entry):

* `PlaneClass.nested`: the full middle contraction of a word with its
  reverse, the basic plane gluing of a gadget with its mirror;
* `PlaneClass.gram_mem`: the Gram binary of the rows at the first leg;
* `PlaneClass.pin_mem`: the pinned neighbour (`χ_a χ_aᵀ` drawn between
  the first two legs, first summed);
* `PlaneClass.exists_const_walsh_ne_zero`: every nonzero member has a
  nonzero Walsh entry at constant labels (constant on tie groups).
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open scoped ComplexConjugate

variable {e : ℕ} {G : Type}

/-- A tensor on the bit cube, read on lists of colours. -/
abbrev Tensor (e : ℕ) := List (Cube e) → ℂ

/-- A default colour, used only off the relevant lengths. -/
def cube0 : Cube e := fun _ => false

/-- The table of a binary. -/
def binaryOf (f : Tensor e) : CubeMatrix e ℂ := Matrix.of fun x y => f [x, y]

/-- A table as a binary tensor. -/
def ofBinary (A : CubeMatrix e ℂ) : Tensor e := fun l => A (l.getD 0 cube0) (l.getD 1 cube0)

/-- A variable of degree three. -/
def eq3 : Tensor e := fun l =>
  if l.getD 0 cube0 = l.getD 1 cube0 ∧ l.getD 1 cube0 = l.getD 2 cube0 then 1 else 0

/-- The tied product weight `∏ᵢ w(g(i), cᵢ)`. -/
def tiedWeight (group : Fin e → G) (w : G → Bool → ℂ) (c : Cube e) : ℂ := ∏ i, w (group i) (c i)

/-- The frame edge with Walsh eigenvalues `2^e ∏ᵢ w(g(i), cᵢ)`. -/
def tiedEdge (group : Fin e → G) (w : G → Bool → ℂ) : CubeMatrix e ℂ :=
  Matrix.of fun x y => ∑ c, tiedWeight group w c * (booleanCharacter c x * booleanCharacter c y)

/-- **The plane-closed class** `R(F ∪ Y)` of Theorem 27.1. -/
structure PlaneClass (group : Fin e → G) where
  coeff : Subfield ℂ
  conj_mem : ∀ z ∈ coeff, conj z ∈ coeff
  mem : ℕ → Set (Tensor e)
  val : ∀ {n : ℕ} {f : Tensor e}, f ∈ mem n → ∀ l : List (Cube e), l.length = n → f l ∈ coeff
  congr : ∀ {n : ℕ} {f g : Tensor e}, f ∈ mem n →
    (∀ l : List (Cube e), l.length = n → f l = g l) → g ∈ mem n
  smul : ∀ {n : ℕ} {f : Tensor e} (c : ℂ), c ∈ coeff → f ∈ mem n → (fun l => c * f l) ∈ mem n
  juxt : ∀ {m n : ℕ} {f g : Tensor e}, f ∈ mem m → g ∈ mem n →
    (fun l => f (l.take m) * g (l.drop m)) ∈ mem (m + n)
  contract : ∀ {m k : ℕ} {f : Tensor e}, f ∈ mem (m + 2 + k) →
    (fun l => ∑ z : Cube e, f (l.take m ++ z :: z :: l.drop m)) ∈ mem (m + k)
  rotate : ∀ {n : ℕ} {f : Tensor e}, f ∈ mem n → (fun l => f (l.rotate 1)) ∈ mem n
  mirror : ∀ {n : ℕ} {f : Tensor e}, f ∈ mem n → (fun l => conj (f l.reverse)) ∈ mem n
  equality : eq3 ∈ mem 3
  tied : ∀ w : G → Bool → ℂ, (∀ g t, w g t ∈ coeff) → ofBinary (tiedEdge group w) ∈ mem 2
  absorbLive : ∀ {f : Tensor e}, f ∈ mem 2 → ∀ bits : G → Bool,
    binaryFourier (binaryOf f) (fun i => bits (group i)) (fun i => bits (group i)) ≠ 0 →
      IsTiedProductDiagonal group (binaryFourier (binaryOf f))
  absorbTrace : ∀ {f : Tensor e}, f ∈ mem 2 → (binaryOf f).trace ≠ 0 →
    IsTiedProductDiagonal group (binaryFourier (binaryOf f))

variable {group : Fin e → G} (C : PlaneClass group)

namespace PlaneClass

/-- A member of arity `n` is a member of any equal arity. -/
theorem mem_of_eq {n n' : ℕ} {f : Tensor e} (h : f ∈ C.mem n) (hn : n = n') : f ∈ C.mem n' :=
  hn ▸ h

/-- A sum over tuples of length `k + 1` splits over the last entry and the rest. -/
theorem sum_snoc {k : ℕ} {β : Type} [AddCommMonoid β] (F : (Fin (k + 1) → Cube e) → β) :
    ∑ z, F z = ∑ w : Cube e, ∑ z' : Fin k → Cube e, F (Fin.snoc z' w) := by
  rw [← (Fin.snocEquiv fun _ => Cube e).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The list of a tuple with an entry appended is the list followed by that entry. -/
theorem ofFn_snoc {α : Type} {k : ℕ} (z' : Fin k → α) (w : α) :
    List.ofFn (Fin.snoc z' w : Fin (k + 1) → α) = List.ofFn z' ++ [w] := by
  rw [List.ofFn_succ']
  simp

/-- **Middle contraction** of a word with its reverse: the plane gluing
of `k` adjacent pairs around the middle of a boundary. -/
theorem nested {a b : ℕ} : ∀ (k : ℕ) {T : Tensor e}, T ∈ C.mem (a + k + k + b) →
    (fun l => ∑ z : Fin k → Cube e,
      T (l.take a ++ List.ofFn z ++ (List.ofFn z).reverse ++ l.drop a)) ∈ C.mem (a + b)
  | 0, T, hT => by
    refine C.congr (C.mem_of_eq hT (n' := a + b) (by omega)) fun l _ => ?_
    simp
  | k + 1, T, hT => by
    have h1 := C.contract (m := a + k) (k := k + b) (C.mem_of_eq hT (n' := a + k + 2 + (k + b)) (by omega))
    have h2 := nested k (C.mem_of_eq h1 (n' := a + k + k + b) (by omega))
    refine C.congr h2 fun l hl => ?_
    rw [sum_snoc]
    simp only [ofFn_snoc, List.reverse_append, List.reverse_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z' _ => ?_
    have hta : (l.take a).length = a := by
      rw [List.length_take]
      omega
    have hz : (List.ofFn z').length = k := by simp
    have e1 : (l.take a ++ List.ofFn z' ++ (List.ofFn z').reverse ++ l.drop a).take (a + k) =
        l.take a ++ List.ofFn z' := by
      rw [List.append_assoc, List.take_left' (by simp [hta, hz])]
    have e2 : (l.take a ++ List.ofFn z' ++ (List.ofFn z').reverse ++ l.drop a).drop (a + k) =
        (List.ofFn z').reverse ++ l.drop a := by
      rw [List.append_assoc, List.drop_left' (by simp [hta, hz])]
    rw [e1, e2]
    congr 1
    simp

/-- The Gram binary of the rows of `f` at its first leg. -/
def gramMatrix (n : ℕ) (f : Tensor e) : CubeMatrix e ℂ :=
  Matrix.of fun x y => ∑ z : Fin n → Cube e, f (x :: List.ofFn z) * conj (f (y :: List.ofFn z))

/-- **(Lemma 27.2).** Joining every leg but the first to the corresponding
leg of the conjugate mirror gives the Gram binary, a member of the
class. -/
theorem gram_mem {n : ℕ} {f : Tensor e} (hf : f ∈ C.mem (n + 1)) :
    ∃ f' ∈ C.mem 2, binaryOf f' = gramMatrix n f := by
  have hJ := C.mem_of_eq (C.juxt hf (C.mirror hf)) (n' := 1 + n + n + 1) (by omega)
  refine ⟨_, C.nested (a := 1) (b := 1) n hJ, ?_⟩
  ext x y
  simp only [binaryOf, gramMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (List.ofFn z).length = n := by simp
  have e1 : ([x, y].take 1 ++ List.ofFn z ++ (List.ofFn z).reverse ++ [x, y].drop 1).take (n + 1) =
      x :: List.ofFn z := by
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [List.append_assoc]
    exact List.take_left' (l₁ := x :: List.ofFn z) (by simp [hz])
  have e2 : ([x, y].take 1 ++ List.ofFn z ++ (List.ofFn z).reverse ++ [x, y].drop 1).drop (n + 1) =
      (List.ofFn z).reverse ++ [y] := by
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [List.append_assoc]
    exact List.drop_left' (l₁ := x :: List.ofFn z) (by simp [hz])
  rw [e1, e2]
  simp

/-- Lists of length `n + 1` are `x :: ofFn z`. -/
theorem exists_cons_of_ne_zero {n : ℕ} {f : Tensor e}
    (h : ∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) :
    ∃ (x : Cube e) (z : Fin n → Cube e), f (x :: List.ofFn z) ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x 0, Fin.tail x, by rwa [List.ofFn_succ] at hx⟩

/-- The Gram binary of a nonzero tensor has nonzero trace. -/
theorem gramMatrix_trace_ne_zero {n : ℕ} {f : Tensor e}
    (h : ∃ (x : Cube e) (z : Fin n → Cube e), f (x :: List.ofFn z) ≠ 0) :
    (gramMatrix n f).trace ≠ 0 := by
  obtain ⟨x0, z0, h0⟩ := h
  have htr : (gramMatrix n f).trace =
      ((∑ x : Cube e, ∑ z : Fin n → Cube e, Complex.normSq (f (x :: List.ofFn z)) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, gramMatrix, Matrix.of_apply, Complex.ofReal_sum,
      Complex.mul_conj]
  rw [htr, Complex.ofReal_ne_zero]
  apply ne_of_gt
  apply Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun z _ => Complex.normSq_nonneg _)
  refine ⟨x0, Finset.mem_univ _, Finset.sum_pos' (fun z _ => Complex.normSq_nonneg _)
    ⟨z0, Finset.mem_univ _, Complex.normSq_pos.mpr h0⟩⟩

/-- A constant label: a bit vector constant on every tie group. -/
def constLabel (group : Fin e → G) (bits : G → Bool) : Cube e := fun i => bits (group i)

/-- A tied product diagonal of nonzero trace is nonzero at some
constant label. -/
theorem exists_constLabel_of_tied {A : CubeMatrix e ℂ}
    (hA : IsTiedProductDiagonal group A) (htr : A.trace ≠ 0) :
    ∃ bits : G → Bool, A (constLabel group bits) (constLabel group bits) ≠ 0 := by
  classical
  obtain ⟨s, w, rfl⟩ := hA
  obtain ⟨x, hx⟩ : ∃ x : Cube e, s * ∏ i, w (group i) (x i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply htr
    simp [Matrix.trace, hall]
  let bits : G → Bool := fun g => if w g true ≠ 0 then true else false
  refine ⟨bits, ?_⟩
  simp only [Matrix.diagonal_apply_eq, constLabel]
  have hs : s ≠ 0 := left_ne_zero_of_mul hx
  have hp := right_ne_zero_of_mul hx
  refine mul_ne_zero hs (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  have hi : w (group i) (x i) ≠ 0 := (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  by_cases ht : w (group i) true ≠ 0
  · simp [bits, ht]
  · have hxi : x i = false := by
      by_contra hne
      have : x i = true := by simpa using hne
      rw [this] at hi
      exact ht hi
    simp only [bits, ht, ↓reduceIte]
    rwa [hxi] at hi

/-- Boolean characters are real. -/
theorem booleanCharacter_conj (a x : Cube e) :
    conj (booleanCharacter (K := ℂ) a x) = booleanCharacter a x := by
  unfold booleanCharacter
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The Walsh entries of the Gram binary are the pairings of the
first-leg transforms. -/
theorem binaryFourier_gram (n : ℕ) (f : Tensor e) (a b : Cube e) :
    binaryFourier (gramMatrix n f) a b = ((2 : ℂ) ^ e)⁻¹ *
      ∑ z : Fin n → Cube e, (∑ x, booleanCharacter a x * f (x :: List.ofFn z)) *
        conj (∑ y, booleanCharacter b y * f (y :: List.ofFn z)) := by
  rw [binaryFourier_apply, Fintype.sum_prod_type]
  congr 1
  conv_lhs => simp only [gramMatrix, Matrix.of_apply, Finset.mul_sum]
  calc (∑ x : Cube e, ∑ y : Cube e, ∑ z : Fin n → Cube e,
        booleanCharacter a x * booleanCharacter b y *
          (f (x :: List.ofFn z) * conj (f (y :: List.ofFn z))))
      = ∑ x : Cube e, ∑ z : Fin n → Cube e, ∑ y : Cube e,
        booleanCharacter a x * booleanCharacter b y *
          (f (x :: List.ofFn z) * conj (f (y :: List.ofFn z))) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z : Fin n → Cube e, ∑ x : Cube e, ∑ y : Cube e,
        booleanCharacter a x * booleanCharacter b y *
          (f (x :: List.ofFn z) * conj (f (y :: List.ofFn z))) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, booleanCharacter_conj]
        ring

/-- **(for Lemma 27.2), first leg.** A nonzero member has a constant label `a`
at its first leg with a nonzero first-leg transform. -/
theorem exists_const_firstLeg {n : ℕ} {f : Tensor e} (hf : f ∈ C.mem (n + 1))
    (h : ∃ (x : Cube e) (z : Fin n → Cube e), f (x :: List.ofFn z) ≠ 0) :
    ∃ (bits : G → Bool) (z : Fin n → Cube e),
      ∑ x, booleanCharacter (constLabel group bits) x * f (x :: List.ofFn z) ≠ 0 := by
  have htr := gramMatrix_trace_ne_zero h
  obtain ⟨f', hf', hbin⟩ := C.gram_mem hf
  have tied := C.absorbTrace hf' (by rwa [hbin])
  rw [hbin] at tied
  obtain ⟨bits, hb⟩ := exists_constLabel_of_tied tied (by rwa [binaryFourier_trace])
  refine ⟨bits, ?_⟩
  by_contra hall
  push Not at hall
  apply hb
  rw [binaryFourier_gram]
  simp [hall]

/-- The pin edge `χ_a χ_aᵀ`. -/
def pinMatrix (a : Cube e) : CubeMatrix e ℂ :=
  Matrix.of fun x y => booleanCharacter a x * booleanCharacter a y

/-- Boolean characters are orthogonal. -/
theorem sum_char_char (b a : Cube e) :
    ∑ x : Cube e, booleanCharacter (K := ℂ) b x * booleanCharacter a x =
      if b = a then (2 : ℂ) ^ e else 0 := by
  rw [← sum_booleanCharacter_comp (K := ℂ) b a]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [booleanCharacter_symm a x]

/-- The pin edge at a constant label is a tied frame edge. -/
theorem pinMatrix_eq_tiedEdge (bits : G → Bool) :
    pinMatrix (constLabel group bits) =
      tiedEdge group (fun g t => if t = bits g then 1 else 0) := by
  classical
  have hprod : ∀ x : Cube e, tiedWeight group (fun g t => if t = bits g then 1 else 0) x =
      if x = constLabel group bits then 1 else 0 := by
    intro x
    unfold tiedWeight
    by_cases hx : x = constLabel group bits
    · subst hx
      simp [constLabel]
    · simp only [hx, ↓reduceIte]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [constLabel] at hi; simp [hi])
  ext x y
  simp only [pinMatrix, tiedEdge, Matrix.of_apply, hprod, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The pinned neighbour of Section 27: `χ_a χ_aᵀ` drawn between the
first two legs, the first summed. -/
def pinned (a : Cube e) (f : Tensor e) : Tensor e := fun l =>
  ∑ x : Cube e, pinMatrix a (l.getD 0 cube0) x * f (x :: l)

/-- Pinning the first two legs of a member to constant labels gives a member of one less arity. -/
theorem pin_mem {n : ℕ} {f : Tensor e} (hf : f ∈ C.mem (n + 2)) (bits : G → Bool) :
    pinned (constLabel group bits) f ∈ C.mem (n + 1) := by
  have hP : ofBinary (pinMatrix (constLabel group bits)) ∈ C.mem 2 := by
    rw [pinMatrix_eq_tiedEdge]
    exact C.tied _ fun g t => by split_ifs <;> simp
  have hT := C.juxt (C.juxt C.equality hP) hf
  have h1 := C.contract (m := 4) (k := n + 1) (C.mem_of_eq hT (n' := 4 + 2 + (n + 1)) (by omega))
  have h2 := C.contract (m := 2) (k := n + 1) (C.mem_of_eq h1 (n' := 2 + 2 + (n + 1)) (by omega))
  have h3 := C.contract (m := 1) (k := n) (C.mem_of_eq h2 (n' := 1 + 2 + n) (by omega))
  refine C.congr (C.mem_of_eq h3 (n' := n + 1) (by omega)) fun l hl => ?_
  obtain ⟨y, rest, rfl⟩ : ∃ y rest, l = y :: rest := by
    cases l with
    | nil => simp at hl
    | cons y rest => exact ⟨y, rest, rfl⟩
  classical
  simp only [pinned, List.getD_cons_zero, List.take, List.drop, List.cons_append, List.nil_append,
    eq3, ofBinary, List.getD_cons_succ]
  have inner : ∀ u v : Cube e, (∑ w : Cube e,
      (if y = u ∧ u = v then (1 : ℂ) else 0) * pinMatrix (constLabel group bits) v w *
        f (w :: u :: rest)) =
      if y = u ∧ u = v then ∑ w, pinMatrix (constLabel group bits) y w *
        f (w :: y :: rest) else 0 := by
    intro u v
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp
  simp only [inner]
  rw [Finset.sum_eq_single y (fun u _ hu => Finset.sum_eq_zero fun v _ => by
      simp only [show ¬ (y = u ∧ u = v) from fun h => hu h.1.symm, ↓reduceIte]) (by simp),
    Finset.sum_eq_single y (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
  simp

end PlaneClass

open PlaneClass

/-- The unnormalized Walsh transform of an arity-`n` tensor (Theorem 27.1). -/
def walsh (n : ℕ) (f : Tensor e) (a : Fin n → Cube e) : ℂ :=
  ∑ x : Fin n → Cube e, f (List.ofFn x) * ∏ j, booleanCharacter (a j) (x j)

/-- A sum over tuples of length `k + 1` splits over the first entry and the rest. -/
theorem sum_cons' {k : ℕ} {β : Type} [AddCommMonoid β] (F : (Fin (k + 1) → Cube e) → β) :
    ∑ z, F z = ∑ w : Cube e, ∑ t : Fin k → Cube e, F (Fin.cons w t) := by
  rw [← (Fin.consEquiv fun _ => Cube e).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The one-leg Walsh transform is the character sum. -/
theorem walsh_one (f : Tensor e) (a : Cube e) :
    walsh 1 f (fun _ => a) = ∑ x, booleanCharacter a x * f [x] := by
  rw [walsh, sum_cons']
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_unique]
  simp [List.ofFn_succ, mul_comm]

/-- Pinning the first leg translates the label of its neighbour. -/
theorem walsh_pinned (n : ℕ) (f : Tensor e) (a b : Cube e) (c : Fin n → Cube e) :
    walsh (n + 1) (pinned a f) (Fin.cons b c) =
      walsh (n + 2) f (Fin.cons a (Fin.cons (fun i => (a i).xor (b i)) c)) := by
  simp only [walsh]
  rw [sum_cons', sum_cons']
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, pinned,
    List.getD_cons_zero, pinMatrix, Matrix.of_apply]
  conv_rhs => enter [2, x]; rw [sum_cons']
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_mul]
  have hmul : ∀ y : Cube e, booleanCharacter (K := ℂ) a y * booleanCharacter b y =
      booleanCharacter (fun i => (a i).xor (b i)) y := fun y => by
    rw [booleanCharacter_symm b y, booleanCharacter_mul]
  calc (∑ y : Cube e, ∑ t : Fin n → Cube e, ∑ x : Cube e,
        booleanCharacter a y * booleanCharacter a x * f (x :: y :: List.ofFn fun i => t i) *
          (booleanCharacter b y * ∏ j, booleanCharacter (c j) (t j)))
      = ∑ y : Cube e, ∑ x : Cube e, ∑ t : Fin n → Cube e,
        booleanCharacter a y * booleanCharacter a x * f (x :: y :: List.ofFn fun i => t i) *
          (booleanCharacter b y * ∏ j, booleanCharacter (c j) (t j)) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x : Cube e, ∑ y : Cube e, ∑ t : Fin n → Cube e,
        booleanCharacter a y * booleanCharacter a x * f (x :: y :: List.ofFn fun i => t i) *
          (booleanCharacter b y * ∏ j, booleanCharacter (c j) (t j)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun t _ => ?_
        rw [← hmul]
        ring

/-- Boolean characters are nonzero. -/
theorem booleanCharacter_ne_zero (a x : Cube e) : booleanCharacter (K := ℂ) a x ≠ 0 := by
  unfold booleanCharacter
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> norm_num

namespace PlaneClass

/-- **(Lemma 27.2), existence of a nonzero diagonal entry.** Every nonzero
member of the class has a nonzero Walsh entry at a tuple of constant
labels. -/
theorem exists_const_walsh_core : ∀ (n : ℕ) {f : Tensor e}, f ∈ C.mem (n + 1) →
    (∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) →
    ∃ bits : Fin (n + 1) → G → Bool, walsh (n + 1) f (fun j => constLabel group (bits j)) ≠ 0
  | 0, f, hf, hnz => by
    obtain ⟨b, z, hb⟩ := C.exists_const_firstLeg hf (exists_cons_of_ne_zero hnz)
    refine ⟨fun _ => b, ?_⟩
    rw [walsh_one]
    have hz : List.ofFn z = [] := by simp
    simpa [hz] using hb
  | n + 1, f, hf, hnz => by
    obtain ⟨b, z, hb⟩ := C.exists_const_firstLeg hf (exists_cons_of_ne_zero hnz)
    have hg := C.pin_mem hf b
    have hgnz : ∃ x : Fin (n + 1) → Cube e,
        pinned (constLabel group b) f (List.ofFn x) ≠ 0 := by
      refine ⟨z, ?_⟩
      rw [List.ofFn_succ]
      simp only [pinned, List.getD_cons_zero, pinMatrix, Matrix.of_apply]
      rw [← List.ofFn_succ]
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_ne_zero (booleanCharacter_ne_zero _ _) hb
    obtain ⟨bits', hbits'⟩ := exists_const_walsh_core n hg hgnz
    refine ⟨Fin.cons b (Fin.cons (fun g => (b g).xor (bits' 0 g)) (Fin.tail bits')), ?_⟩
    have hlab : (fun j => constLabel group (bits' j)) =
        Fin.cons (constLabel group (bits' 0)) (fun j => constLabel group (Fin.tail bits' j)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.tail]
    rw [hlab, walsh_pinned] at hbits'
    convert hbits' using 2
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;> rfl

/-- **(Section 27), the unary case.** A nonzero unary of the class has its
Walsh transform supported on a single constant label. -/
theorem unary_walsh_support {u : Tensor e} (hu : u ∈ C.mem 1)
    (hnz : ∃ x : Fin 1 → Cube e, u (List.ofFn x) ≠ 0) :
    ∃ bits : G → Bool, ∀ a : Cube e, walsh 1 u (fun _ => a) ≠ 0 → a = constLabel group bits := by
  obtain ⟨bits, hb⟩ := C.exists_const_walsh_core 0 hu hnz
  refine ⟨bits 0, fun a ha => ?_⟩
  by_contra hne
  have htr := gramMatrix_trace_ne_zero (exists_cons_of_ne_zero hnz)
  obtain ⟨f', hf', hbin⟩ := C.gram_mem hu
  have htied := C.absorbTrace hf' (by rwa [hbin])
  rw [hbin] at htied
  obtain ⟨s, w, hdiag⟩ := htied
  have hoff := congrFun (congrFun hdiag a) (constLabel group (bits 0))
  rw [Matrix.diagonal_apply_ne _ hne, binaryFourier_gram] at hoff
  have hz : ∀ z : Fin 0 → Cube e, List.ofFn z = [] := fun z => by simp
  simp only [hz, Fintype.sum_unique] at hoff
  have hconst : (fun j : Fin (0 + 1) => constLabel group (bits j)) =
      fun _ => constLabel group (bits 0) := funext fun j => by rw [Fin.fin_one_eq_zero j]
  rw [hconst, walsh_one] at hb
  rw [walsh_one] at ha
  have hb' : (∑ y, booleanCharacter (constLabel group (bits 0)) y * u [y]) ≠ 0 := by
    simpa using hb
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero))
    (mul_ne_zero ha ((map_ne_zero _).mpr hb')) hoff

end PlaneClass

end SymPlGH.Hardness.Sorted.Cycles
