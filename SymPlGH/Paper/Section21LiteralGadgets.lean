module

public import SymPlGH.Paper.Section21ClosureSignatureSet

/-!
# The literal binary gadget values of a signature set (Section 21)

Section 21 defines a binary gadget value of a signature set `𝓕` on a finite set `Ω` as the value
of a `Pl-#CSP(𝓕)` instance in which two distinct variables on the outer face are marked as
the first and the second terminal and are not summed. Section 27 calls these values the
*literal* ones, and the gadget values of `SignatureGadget` (built with the equality on three
legs, where one variable may be read as several legs) contain them. This file defines the
literal values and their closure and proves the step "The two notions of gadget value" of the
proof of Lemma 31.7: the closure of the literal binaries lies in the closure of the gadget
values, and the two are equal as soon as the identity matrix is a limit of literal binaries.

* `LiteralGadget sig n f`: `f` is the value of a `Pl-#CSP(sig)` instance with `n` distinct
  marked variables on the outer face, read in anticlockwise order. The instances are built from
  one constraint with its variables (`atom`) and one variable (`vertex`) by placing two
  instances side by side (`juxt`), identifying the first two marked variables, which are
  adjacent on the outer face (`identify`), summing the first marked variable (`sum`) and
  rotating the marked variables (`rotate`).
* `literalClosure sig`: the closure `𝓑ᶜˡ` of the binary gadget values of Section 21, the complex
  matrices at which every polynomial vanishes that vanishes at all scalar multiples of literal
  binaries; `literalUnaryClosure sig` likewise with one terminal.
* `literalClosure_subset_binaryClosure`, `binaryClosure_subset_literalClosure`,
  `literalClosure_eq_binaryClosure`: the two notions of gadget value.
* `closure_of_literal_gadget_values`: **Lemma 21.1** (situation (b)) for the literal values.
* `component_through_ones_literal`: **Lemma 21.4** for the literal values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SignatureClosure

open SymPlGH SymPlGH.TwoSorted SymPlGH.Structure.Tools MvPolynomial
open scoped Matrix

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- **The literal gadget values** of a signature set `sig`: `LiteralGadget sig n f` says that
`f` is the value of a `Pl-#CSP(sig)` instance in which `n` distinct variables on the outer
face are marked, in anticlockwise order, and are not summed. An instance is one constraint of
`sig` on distinct variables (`atom`), or one variable (`vertex`), or two instances side by side
(`juxt`), or an instance in which the first two marked variables, adjacent on the outer face,
are identified (`identify`), or in which the first marked variable is summed (`sum`), or in
which the marking is rotated (`rotate`). -/
inductive LiteralGadget (sig : ℕ → Set (Tensor Ω)) : ℕ → Tensor Ω → Prop
  | atom {n : ℕ} {f : Tensor Ω} : f ∈ sig n → LiteralGadget sig n f
  | vertex : LiteralGadget sig 1 (fun _ => 1)
  | congr {n : ℕ} {f g : Tensor Ω} : LiteralGadget sig n f →
      (∀ l : List Ω, l.length = n → f l = g l) → LiteralGadget sig n g
  | juxt {m n : ℕ} {f g : Tensor Ω} : LiteralGadget sig m f → LiteralGadget sig n g →
      LiteralGadget sig (m + n) (fun l => f (l.take m) * g (l.drop m))
  | identify {n : ℕ} {f : Tensor Ω} : LiteralGadget sig (n + 2) f →
      LiteralGadget sig (n + 1) (fun l => f (l.take 1 ++ l))
  | sum {n : ℕ} {f : Tensor Ω} : LiteralGadget sig (n + 1) f →
      LiteralGadget sig n (fun l => ∑ z : Ω, f (z :: l))
  | rotate {n : ℕ} {f : Tensor Ω} : LiteralGadget sig n f →
      LiteralGadget sig n (fun l => f (l.rotate 1))

section Literal

variable {sig : ℕ → Set (Tensor Ω)}

theorem LiteralGadget.cast {n n' : ℕ} {f : Tensor Ω} (h : LiteralGadget sig n f) (hn : n = n') :
    LiteralGadget sig n' f :=
  hn ▸ h

/-- Rotation of the marking by any number of steps. -/
theorem LiteralGadget.rotateN {n : ℕ} {f : Tensor Ω} (h : LiteralGadget sig n f) (r : ℕ) :
    LiteralGadget sig n (fun l => f (l.rotate r)) := by
  induction r with
  | zero => exact h.congr fun l _ => by simp
  | succ r ih =>
    refine (LiteralGadget.rotate ih).congr fun l _ => ?_
    simp only [List.rotate_rotate, Nat.add_comm 1 r]

/-- Two adjacent marked variables identified and summed: the contraction of two adjacent legs. -/
theorem LiteralGadget.contract {m k : ℕ} {f : Tensor Ω} (h : LiteralGadget sig (m + 2 + k) f) :
    LiteralGadget sig (m + k) (fun l => ∑ z : Ω, f (l.take m ++ z :: z :: l.drop m)) := by
  have g := (h.rotateN (k + 2)).cast (show m + 2 + k = (k + m) + 2 by omega)
  have g' := (LiteralGadget.sum (LiteralGadget.identify g)).rotateN m
  refine (g'.cast (by omega : k + m = m + k)).congr fun l hl => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b : List Ω, l = a ++ b ∧ a.length = m ∧ b.length = k :=
    ⟨l.take m, l.drop m, (List.take_append_drop m l).symm, by simp; omega, by simp; omega⟩
  subst ha hb
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [List.take_succ_cons, List.take_zero, List.singleton_append]
  rw [List.rotate_append_length_eq, List.take_left, List.drop_left]
  have : z :: z :: (b ++ a) = (z :: z :: b) ++ a := rfl
  rw [this, show b.length + 2 = (z :: z :: b).length by simp, List.rotate_append_length_eq]

/-- The entrywise product of two literal binaries is a literal binary (parallel composition). -/
theorem literal_hadamard {f g : Tensor Ω} (hf : LiteralGadget sig 2 f) (hg : LiteralGadget sig 2 g) :
    ∃ h, LiteralGadget sig 2 h ∧ ∀ x y, h [x, y] = f [x, y] * g [x, y] := by
  have j := LiteralGadget.juxt (LiteralGadget.rotate hg) hf
  have i₁ := LiteralGadget.identify (n := 2) (j.rotateN 3)
  have i₂ := LiteralGadget.identify (n := 1) ((i₁.rotateN 2).cast (by norm_num))
  refine ⟨_, (LiteralGadget.rotate i₂).cast (by norm_num), fun x y => ?_⟩
  simp only [List.rotate_cons_succ, List.rotate_zero, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.singleton_append]
  ring

/-- The entrywise product of two literal unaries is a literal unary. -/
theorem literal_hadamard_unary {f g : Tensor Ω} (hf : LiteralGadget sig 1 f)
    (hg : LiteralGadget sig 1 g) :
    ∃ h, LiteralGadget sig 1 h ∧ ∀ x, h [x] = f [x] * g [x] :=
  ⟨_, LiteralGadget.identify (n := 0) ((LiteralGadget.juxt hf hg).cast (by norm_num)),
    fun x => by simp⟩

/-- The all-ones binary `J`, the value of two isolated terminals. -/
theorem literal_ones : LiteralGadget sig 2 (fun _ => 1) :=
  .congr (LiteralGadget.juxt (LiteralGadget.vertex (sig := sig)) LiteralGadget.vertex)
    fun _ _ => by simp

/-! ### Literal values are gadget values -/

/-- Identifying the first two legs of a gadget, through the equality. -/
theorem gadget_identify {n : ℕ} {f : Tensor Ω} (hf : SignatureGadget sig (n + 2) f) :
    SignatureGadget sig (n + 1) (fun l => f (l.take 1 ++ l)) := by
  have T := SignatureGadget.juxt (SignatureGadget.equality (sig := sig)) hf
  have c₁ := SignatureGadget.contract (m := 2) (k := n + 1) (T.cast (by omega))
  have c₂ := SignatureGadget.contract (m := 1) (k := n) (c₁.cast (by omega))
  refine (c₂.cast (by omega)).congr fun l hl => ?_
  match l, hl with
  | p :: rest, _ =>
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append, List.singleton_append, List.take, List.drop, eq3]
    rw [Finset.sum_eq_single p (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
      (by simp)]
    rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

/-- Summing the first leg of a gadget, through the constant unary. -/
theorem gadget_sum {n : ℕ} {f : Tensor Ω} (hf : SignatureGadget sig (n + 1) f) :
    SignatureGadget sig n (fun l => ∑ z : Ω, f (z :: l)) := by
  have T := SignatureGadget.juxt (gadget_one (sig := sig)) hf
  have c := SignatureGadget.contract (m := 0) (k := n) (T.cast (by omega))
  exact (c.cast (by omega)).congr fun l _ => by simp

/-- **Every literal gadget value is a gadget value.** -/
theorem LiteralGadget.signatureGadget {n : ℕ} {f : Tensor Ω} (h : LiteralGadget sig n f) :
    SignatureGadget sig n f := by
  induction h with
  | atom h => exact .atom h
  | vertex => exact gadget_one
  | congr _ h ih => exact .congr ih h
  | juxt _ _ ihf ihg => exact .juxt ihf ihg
  | identify _ ih => exact gadget_identify ih
  | sum _ ih => exact gadget_sum ih
  | rotate _ ih => exact .rotate ih

end Literal

/-! ### The closure of the literal values -/

section Closure

variable (sig : ℕ → Set (Tensor Ω))

/-- The coordinates of the scalar multiples of the literal gadget values with `n` terminals. -/
def literalValues (n : ℕ) : Set (List Ω → ℂ) :=
  {c | ∃ (s : ℂ) (g : Tensor Ω), LiteralGadget sig n g ∧ c = rep n (fun l => s * g l)}

/-- The limits of literal gadget values with `n` terminals. -/
def literalLimits (n : ℕ) : Set (Tensor Ω) :=
  {f | rep n f ∈ polynomialClosure (literalValues sig n)}

/-- The scalar multiples of the literal binary gadget values, as complex matrices. -/
def scaledLiteralBinaries : Set (Matrix Ω Ω ℂ) :=
  {Z | ∃ (s : ℂ) (g : Tensor Ω), LiteralGadget sig 2 g ∧ ∀ x y, Z x y = s * g [x, y]}

/-- **The closure `𝓑ᶜˡ` of the binary gadget values of Section 21**: the complex matrices at
which every polynomial in the entries vanishes that vanishes at all scalar multiples of the
values of the instances with two distinct marked variables on the outer face. -/
def literalClosure : Set (Matrix Ω Ω ℂ) :=
  {Z | matrixCoordinates Z ∈ polynomialClosure (matrixCoordinates '' scaledLiteralBinaries sig)}

/-- The scalar multiples of the literal gadget values with one terminal. -/
def scaledLiteralUnaries : Set (Ω → ℂ) :=
  {v | ∃ (s : ℂ) (g : Tensor Ω), LiteralGadget sig 1 g ∧ ∀ x, v x = s * g [x]}

/-- The closure of the literal gadget values with one terminal. -/
def literalUnaryClosure : Set (Ω → ℂ) := polynomialClosure (scaledLiteralUnaries sig)

variable {sig}

theorem literal_mem_literalLimits {n : ℕ} {f : Tensor Ω} (hf : LiteralGadget sig n f) :
    f ∈ literalLimits sig n :=
  subset_polynomialClosure _ ⟨1, f, hf, by simp⟩

theorem literalLimits_congr {n : ℕ} {f g : Tensor Ω} (h : ∀ l : List Ω, l.length = n → f l = g l)
    (hf : f ∈ literalLimits sig n) : g ∈ literalLimits sig n := by
  unfold literalLimits at hf ⊢
  rw [Set.mem_setOf_eq, ← rep_congr h]
  exact hf

theorem literalLimits_cast {n n' : ℕ} {f : Tensor Ω} (h : n = n') (hf : f ∈ literalLimits sig n) :
    f ∈ literalLimits sig n' :=
  h ▸ hf

theorem literalLimits_smul {n : ℕ} {f : Tensor Ω} (s : ℂ) (hf : f ∈ literalLimits sig n) :
    (fun l => s * f l) ∈ literalLimits sig n := by
  let P : List Ω → MvPolynomial (List Ω) ℂ := fun l => C s * X l
  have hrep (g : Tensor Ω) : polynomialTupleMap P (rep n g) = rep n (fun l => s * g l) := by
    funext l
    by_cases hl : l.length = n <;> simp [P, polynomialTupleMap, rep, hl]
  have himg : polynomialTupleMap P '' literalValues sig n ⊆ literalValues sig n := by
    rintro _ ⟨u, ⟨t, g, hg, rfl⟩, rfl⟩
    refine ⟨s * t, g, hg, ?_⟩
    rw [hrep]
    congr 1
    funext l
    ring
  have := polynomialTupleMap_closure_image P (literalValues sig n) ⟨_, hf, rfl⟩
  rw [hrep] at this
  exact polynomialClosure_mono himg this

theorem literalLimits_rotate {n : ℕ} {f : Tensor Ω} (hf : f ∈ literalLimits sig n) :
    (fun l => f (l.rotate 1)) ∈ literalLimits sig n := by
  let P : List Ω → MvPolynomial (List Ω) ℂ := fun l => X (l.rotate 1)
  have hrep (g : Tensor Ω) : polynomialTupleMap P (rep n g) = rep n (fun l => g (l.rotate 1)) := by
    funext l
    simp [P, polynomialTupleMap, rep]
  have himg : polynomialTupleMap P '' literalValues sig n ⊆ literalValues sig n := by
    rintro _ ⟨u, ⟨s, g, hg, rfl⟩, rfl⟩
    exact ⟨s, _, .rotate hg, hrep _⟩
  have := polynomialTupleMap_closure_image P (literalValues sig n) ⟨_, hf, rfl⟩
  rw [hrep] at this
  exact polynomialClosure_mono himg this

theorem literalLimits_identify {n : ℕ} {f : Tensor Ω} (hf : f ∈ literalLimits sig (n + 2)) :
    (fun l => f (l.take 1 ++ l)) ∈ literalLimits sig (n + 1) := by
  let P : List Ω → MvPolynomial (List Ω) ℂ := fun l =>
    if l.length = n + 1 then X (l.take 1 ++ l) else 0
  have len (l : List Ω) (hl : l.length = n + 1) : (l.take 1 ++ l).length = n + 2 := by
    simp [hl]
    omega
  have hrep (g : Tensor Ω) : polynomialTupleMap P (rep (n + 2) g) =
      rep (n + 1) (fun l => g (l.take 1 ++ l)) := by
    funext l
    by_cases hl : l.length = n + 1
    · simp only [P, polynomialTupleMap, rep, hl, ↓reduceIte, eval_X, len l hl]
    · simp [P, polynomialTupleMap, rep, hl]
  have himg : polynomialTupleMap P '' literalValues sig (n + 2) ⊆ literalValues sig (n + 1) := by
    rintro _ ⟨u, ⟨s, g, hg, rfl⟩, rfl⟩
    exact ⟨s, _, .identify hg, hrep _⟩
  have := polynomialTupleMap_closure_image P (literalValues sig (n + 2)) ⟨_, hf, rfl⟩
  rw [hrep] at this
  exact polynomialClosure_mono himg this

theorem literalLimits_sum {n : ℕ} {f : Tensor Ω} (hf : f ∈ literalLimits sig (n + 1)) :
    (fun l => ∑ z : Ω, f (z :: l)) ∈ literalLimits sig n := by
  let P : List Ω → MvPolynomial (List Ω) ℂ := fun l =>
    if l.length = n then ∑ z : Ω, X (z :: l) else 0
  have hrep (g : Tensor Ω) : polynomialTupleMap P (rep (n + 1) g) =
      rep n (fun l => ∑ z : Ω, g (z :: l)) := by
    funext l
    by_cases hl : l.length = n
    · simp [P, polynomialTupleMap, rep, hl]
    · simp [P, polynomialTupleMap, rep, hl]
  have himg : polynomialTupleMap P '' literalValues sig (n + 1) ⊆ literalValues sig n := by
    rintro _ ⟨u, ⟨s, g, hg, rfl⟩, rfl⟩
    refine ⟨s, _, .sum hg, ?_⟩
    rw [hrep]
    congr 1
    funext l
    rw [Finset.mul_sum]
  have := polynomialTupleMap_closure_image P (literalValues sig (n + 1)) ⟨_, hf, rfl⟩
  rw [hrep] at this
  exact polynomialClosure_mono himg this

theorem literalLimits_contract {m k : ℕ} {f : Tensor Ω} (hf : f ∈ literalLimits sig (m + 2 + k)) :
    (fun l => ∑ z : Ω, f (l.take m ++ z :: z :: l.drop m)) ∈ literalLimits sig (m + k) := by
  let P : List Ω → MvPolynomial (List Ω) ℂ := fun l =>
    if l.length = m + k then ∑ z : Ω, X (l.take m ++ z :: z :: l.drop m) else 0
  have len (l : List Ω) (hl : l.length = m + k) (z : Ω) :
      (l.take m ++ z :: z :: l.drop m).length = m + 2 + k := by
    simp [hl]
    omega
  have hrep (g : Tensor Ω) : polynomialTupleMap P (rep (m + 2 + k) g) =
      rep (m + k) (fun l => ∑ z : Ω, g (l.take m ++ z :: z :: l.drop m)) := by
    funext l
    by_cases hl : l.length = m + k
    · simp only [P, polynomialTupleMap, rep, hl, ↓reduceIte, map_sum, eval_X, len l hl]
    · simp [P, polynomialTupleMap, rep, hl]
  have himg : polynomialTupleMap P '' literalValues sig (m + 2 + k) ⊆
      literalValues sig (m + k) := by
    rintro _ ⟨u, ⟨s, g, hg, rfl⟩, rfl⟩
    refine ⟨s, _, hg.contract, ?_⟩
    rw [hrep]
    congr 1
    funext l
    rw [Finset.mul_sum]
  have := polynomialTupleMap_closure_image P (literalValues sig (m + 2 + k)) ⟨_, hf, rfl⟩
  rw [hrep] at this
  exact polynomialClosure_mono himg this

theorem literalLimits_juxt {m n : ℕ} {f g : Tensor Ω} (hf : f ∈ literalLimits sig m)
    (hg : g ∈ literalLimits sig n) :
    (fun l => f (l.take m) * g (l.drop m)) ∈ literalLimits sig (m + n) := by
  let op : (List Ω → ℂ) → (List Ω → ℂ) → List Ω → ℂ :=
    fun u v l => if l.length = m + n then u (l.take m) * v (l.drop m) else 0
  have hleft : ∀ v, ∃ P : List Ω → MvPolynomial (List Ω) ℂ, ∀ u,
      op u v = polynomialTupleMap P u := fun v => by
    refine ⟨fun l => if l.length = m + n then C (v (l.drop m)) * X (l.take m) else 0, fun u => ?_⟩
    funext l
    by_cases hl : l.length = m + n
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, eval_mul, eval_C, eval_X]
      ring
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hright : ∀ u, ∃ P : List Ω → MvPolynomial (List Ω) ℂ, ∀ v,
      op u v = polynomialTupleMap P v := fun u => by
    refine ⟨fun l => if l.length = m + n then C (u (l.take m)) * X (l.drop m) else 0, fun v => ?_⟩
    funext l
    by_cases hl : l.length = m + n
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, eval_mul, eval_C, eval_X]
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hop (a b : Tensor Ω) :
      op (rep m a) (rep n b) = rep (m + n) (fun l => a (l.take m) * b (l.drop m)) := by
    funext l
    by_cases hl : l.length = m + n
    · have h1 : (l.take m).length = m := by simp [hl]
      have h2 : (l.drop m).length = n := by simp [hl]
      simp [op, rep, hl, h1, h2]
    · simp [op, rep, hl]
  have hact : ∀ u ∈ literalValues sig m, ∀ v ∈ literalValues sig n,
      op u v ∈ literalValues sig (m + n) := by
    rintro u ⟨s, a, ha, rfl⟩ v ⟨t, b, hb, rfl⟩
    refine ⟨s * t, _, .juxt ha hb, ?_⟩
    rw [hop]
    congr 1
    funext l
    ring
  have := polynomialClosure_binop_mem op hleft hright hact hf hg
  rw [hop] at this
  exact this

/-- The literal limits lie in the limits of gadget values. -/
theorem literalLimits_subset_limits (n : ℕ) : literalLimits sig n ⊆ limits sig n := fun _ hf =>
  polynomialClosure_mono (by rintro _ ⟨s, g, hg, rfl⟩; exact ⟨s, g, hg.signatureGadget, rfl⟩) hf

/-- With the equality on three legs as a literal limit, every gadget value is a literal
limit. -/
theorem gadget_mem_literalLimits (eq : eq3 ∈ literalLimits sig 3) {n : ℕ} {f : Tensor Ω}
    (hf : SignatureGadget sig n f) : f ∈ literalLimits sig n := by
  induction hf with
  | atom h => exact literal_mem_literalLimits (.atom h)
  | equality => exact eq
  | congr _ h ih => exact literalLimits_congr h ih
  | juxt _ _ ihf ihg => exact literalLimits_juxt ihf ihg
  | contract _ ih => exact literalLimits_contract ih
  | rotate _ ih => exact literalLimits_rotate ih

private theorem rep_two_ofMatrix' (Z : Matrix Ω Ω ℂ) :
    rep 2 (ofMatrix Z) = fun l => match l with
      | [x, y] => matrixCoordinates Z (x, y)
      | _ => 0 := by
  funext l
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => simp [rep, ofMatrix]

/-- The closure of the literal binaries in their entries is the literal closure at two
terminals. -/
theorem mem_literalClosure_iff (Z : Matrix Ω Ω ℂ) :
    Z ∈ literalClosure sig ↔ ofMatrix Z ∈ literalLimits sig 2 := by
  let up : List Ω → MvPolynomial (Ω × Ω) ℂ := fun l => match l with
    | [x, y] => X (x, y)
    | _ => 0
  let down : Ω × Ω → MvPolynomial (List Ω) ℂ := fun p => X [p.1, p.2]
  have hup (v : Ω × Ω → ℂ) : polynomialTupleMap up v = fun l => match l with
      | [x, y] => v (x, y)
      | _ => 0 := by
    funext l
    match l with
    | [] => simp [polynomialTupleMap, up]
    | [_] => simp [polynomialTupleMap, up]
    | [_, _] => simp [polynomialTupleMap, up]
    | _ :: _ :: _ :: _ => simp [polynomialTupleMap, up]
  have hdown (u : List Ω → ℂ) : polynomialTupleMap down u = fun p => u [p.1, p.2] := by
    funext p
    simp [polynomialTupleMap, down]
  have upZ (Z : Matrix Ω Ω ℂ) : polynomialTupleMap up (matrixCoordinates Z) = rep 2 (ofMatrix Z) := by
    rw [hup, rep_two_ofMatrix']
  constructor
  · intro hZ
    have := polynomialTupleMap_closure_image up _ ⟨_, hZ, rfl⟩
    rw [upZ] at this
    refine polynomialClosure_mono ?_ this
    rintro _ ⟨_, ⟨W, ⟨s, g, hg, hW⟩, rfl⟩, rfl⟩
    refine ⟨s, g, hg, ?_⟩
    rw [upZ]
    funext l
    match l with
    | [] => rfl
    | [_] => simp [rep, ofMatrix]
    | [x, y] => simp [rep, ofMatrix, hW]
    | _ :: _ :: _ :: _ => simp [rep, ofMatrix]
  · intro hZ
    have := polynomialTupleMap_closure_image down _ ⟨_, hZ, rfl⟩
    have read : polynomialTupleMap down (rep 2 (ofMatrix Z)) = matrixCoordinates Z := by
      rw [hdown]
      funext p
      simp [rep, ofMatrix, matrixCoordinates]
    rw [read] at this
    refine polynomialClosure_mono ?_ this
    rintro _ ⟨_, ⟨s, g, hg, rfl⟩, rfl⟩
    refine ⟨Matrix.of fun x y => s * g [x, y], ⟨s, g, hg, fun _ _ => rfl⟩, ?_⟩
    rw [hdown]
    funext p
    simp [rep, matrixCoordinates]

/-- The closure of the literal unaries in their entries is the literal closure at one
terminal. -/
theorem mem_literalUnaryClosure_iff (v : Ω → ℂ) :
    v ∈ literalUnaryClosure sig ↔ ofVector v ∈ literalLimits sig 1 := by
  let up : List Ω → MvPolynomial Ω ℂ := fun l => match l with
    | [x] => X x
    | _ => 0
  let down : Ω → MvPolynomial (List Ω) ℂ := fun x => X [x]
  have hup (w : Ω → ℂ) : polynomialTupleMap up w = fun l => match l with
      | [x] => w x
      | _ => 0 := by
    funext l
    match l with
    | [] => simp [polynomialTupleMap, up]
    | [_] => simp [polynomialTupleMap, up]
    | _ :: _ :: _ => simp [polynomialTupleMap, up]
  have hdown (u : List Ω → ℂ) : polynomialTupleMap down u = fun x => u [x] := by
    funext x
    simp [polynomialTupleMap, down]
  have rep1 (w : Ω → ℂ) : rep 1 (ofVector w) = fun l => match l with
      | [x] => w x
      | _ => 0 := by
    funext l
    match l with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => simp [rep, ofVector]
  have upv (w : Ω → ℂ) : polynomialTupleMap up w = rep 1 (ofVector w) := by
    rw [hup, rep1]
  constructor
  · intro hv
    have := polynomialTupleMap_closure_image up _ ⟨_, hv, rfl⟩
    rw [upv] at this
    refine polynomialClosure_mono ?_ this
    rintro _ ⟨w, ⟨s, g, hg, hw⟩, rfl⟩
    refine ⟨s, g, hg, ?_⟩
    rw [upv]
    funext l
    match l with
    | [] => rfl
    | [x] => simp [rep, ofVector, hw]
    | _ :: _ :: _ => simp [rep, ofVector]
  · intro hv
    have := polynomialTupleMap_closure_image down _ ⟨_, hv, rfl⟩
    have read : polynomialTupleMap down (rep 1 (ofVector v)) = v := by
      rw [hdown]
      funext x
      simp [rep, ofVector]
    rw [read] at this
    refine polynomialClosure_mono ?_ this
    rintro _ ⟨_, ⟨s, g, hg, rfl⟩, rfl⟩
    refine ⟨s, g, hg, fun x => ?_⟩
    rw [hdown]
    simp [rep]

/-! ### The two notions of gadget value -/

/-- The literal binaries are gadget values, so their closure lies in the closure of the gadget
values. -/
theorem literalClosure_subset_binaryClosure : literalClosure sig ⊆ binaryClosure sig := by
  intro Z hZ
  refine polynomialClosure_mono ?_ hZ
  rintro _ ⟨W, ⟨s, g, hg, hW⟩, rfl⟩
  exact ⟨W, ⟨s, g, hg.signatureGadget, hW⟩, rfl⟩

/-- The equality on three legs is a literal limit when the identity matrix is: it is the
identity on the first two legs times the identity on the last two, the middle variables being
identified. -/
theorem eq3_mem_literalLimits (one : (1 : Matrix Ω Ω ℂ) ∈ literalClosure sig) :
    eq3 ∈ literalLimits sig 3 := by
  have I := (mem_literalClosure_iff _).mp one
  have i := literalLimits_identify (n := 2) (literalLimits_rotate (literalLimits_juxt I I))
  refine literalLimits_congr (fun l hl => ?_) i
  match l, hl with
  | [p, q, r], _ =>
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append, List.singleton_append, List.rotate_cons_succ,
      List.rotate_zero, ofMatrix, Matrix.one_apply, eq3]
    rcases eq_or_ne p q with rfl | h₁
    · rcases eq_or_ne p r with rfl | h₂
      · simp
      · simp [h₂, Ne.symm h₂]
    · simp [h₁]

/-- **The two notions of gadget value** (the step of the proof of Lemma 31.7): if the identity
matrix is a limit of literal binary gadget values, every gadget value is a limit of literal
gadget values, and the closure of the binary gadget values lies in the closure of the literal
ones. -/
theorem binaryClosure_subset_literalClosure (one : (1 : Matrix Ω Ω ℂ) ∈ literalClosure sig) :
    binaryClosure sig ⊆ literalClosure sig := by
  intro Z hZ
  rw [mem_binaryClosure_iff] at hZ
  rw [mem_literalClosure_iff]
  have eq := eq3_mem_literalLimits one
  have sub : scaledValues sig 2 ⊆ polynomialClosure (literalValues sig 2) := by
    rintro _ ⟨s, g, hg, rfl⟩
    exact literalLimits_smul s (gadget_mem_literalLimits eq hg)
  have := polynomialClosure_mono sub hZ
  rwa [polynomialClosure_idempotent] at this

/-- **The two notions of gadget value have the same closure** for two legs, when the identity
matrix is a limit of literal binary gadget values. -/
theorem literalClosure_eq_binaryClosure (one : (1 : Matrix Ω Ω ℂ) ∈ literalClosure sig) :
    literalClosure sig = binaryClosure sig :=
  Set.Subset.antisymm literalClosure_subset_binaryClosure (binaryClosure_subset_literalClosure one)

/-! ### Lemma 21.1 for the literal values -/

theorem ones_mem_literalClosure : (frameOnes : Matrix Ω Ω ℂ) ∈ literalClosure sig :=
  subset_polynomialClosure _ ⟨frameOnes, ⟨1, _, literal_ones, fun _ _ => by simp [frameOnes]⟩, rfl⟩

theorem literalClosure_isClosed :
    @IsClosed _ (matrixFrameTopology Ω ℂ) (literalClosure sig) := by
  have hclosed : @IsClosed _ (affinePolynomialTopology (Ω × Ω) ℂ)
      (polynomialClosure (matrixCoordinates '' scaledLiteralBinaries sig)) :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_idempotent _)
  exact (@isClosed_induced_iff _ _ (affinePolynomialTopology (Ω × Ω) ℂ) _ _).mpr ⟨_, hclosed, rfl⟩

/-- The literal closure is closed under the entrywise product. -/
theorem literalClosure_hadamard {A B : Matrix Ω Ω ℂ} (hA : A ∈ literalClosure sig)
    (hB : B ∈ literalClosure sig) : A ⊙ B ∈ literalClosure sig := by
  let op : (Ω × Ω → ℂ) → (Ω × Ω → ℂ) → Ω × Ω → ℂ := fun u v p => u p * v p
  have hleft : ∀ v, ∃ P : Ω × Ω → MvPolynomial (Ω × Ω) ℂ, ∀ u,
      op u v = polynomialTupleMap P u := fun v =>
    ⟨fun p => C (v p) * X p, fun u => by funext p; simp [op, polynomialTupleMap, mul_comm]⟩
  have hright : ∀ u, ∃ P : Ω × Ω → MvPolynomial (Ω × Ω) ℂ, ∀ v,
      op u v = polynomialTupleMap P v := fun u =>
    ⟨fun p => C (u p) * X p, fun v => by funext p; simp [op, polynomialTupleMap]⟩
  have hact : ∀ u ∈ matrixCoordinates '' scaledLiteralBinaries sig,
      ∀ v ∈ matrixCoordinates '' scaledLiteralBinaries sig,
      op u v ∈ matrixCoordinates '' scaledLiteralBinaries sig := by
    rintro _ ⟨Z, ⟨s, f, hf, hZ⟩, rfl⟩ _ ⟨W, ⟨t, g, hg, hW⟩, rfl⟩
    obtain ⟨h, hh, read⟩ := literal_hadamard hf hg
    refine ⟨Z ⊙ W, ⟨s * t, h, hh, fun x y => ?_⟩, rfl⟩
    simp only [Matrix.hadamard_apply, hZ, hW, read]
    ring
  exact polynomialClosure_binop_mem op hleft hright hact hA hB

/-- The literal unary closure is closed under the entrywise product. -/
theorem literalUnaryClosure_mul {v w : Ω → ℂ} (hv : v ∈ literalUnaryClosure sig)
    (hw : w ∈ literalUnaryClosure sig) : v * w ∈ literalUnaryClosure sig := by
  let op : (Ω → ℂ) → (Ω → ℂ) → Ω → ℂ := fun u u' x => u x * u' x
  have hleft : ∀ v, ∃ P : Ω → MvPolynomial Ω ℂ, ∀ u,
      op u v = polynomialTupleMap P u := fun v =>
    ⟨fun x => C (v x) * X x, fun u => by funext x; simp [op, polynomialTupleMap, mul_comm]⟩
  have hright : ∀ u, ∃ P : Ω → MvPolynomial Ω ℂ, ∀ v,
      op u v = polynomialTupleMap P v := fun u =>
    ⟨fun x => C (u x) * X x, fun v => by funext x; simp [op, polynomialTupleMap]⟩
  have hact : ∀ u ∈ scaledLiteralUnaries sig, ∀ u' ∈ scaledLiteralUnaries sig,
      op u u' ∈ scaledLiteralUnaries sig := by
    rintro u ⟨s, f, hf, hu⟩ u' ⟨t, g, hg, hu'⟩
    obtain ⟨h, hh, read⟩ := literal_hadamard_unary hf hg
    refine ⟨s * t, h, hh, fun x => ?_⟩
    simp only [op, hu, hu', read]
    ring
  exact polynomialClosure_binop_mem op hleft hright hact hv hw

/-- The second assertion of Lemma 21.1 for literal binaries. -/
theorem literalClosure_of_specialization {A A' : Matrix Ω Ω ℂ} (hA : A ∈ literalClosure sig)
    (special : IsZeroPreservingSpecialization (fun p : Ω × Ω => A p.1 p.2) (fun p => A' p.1 p.2)) :
    A' ∈ literalClosure sig := by
  have mem := mem_polynomialClosure_of_specialization _ _ special
  have powers : ∀ n : ℕ, Matrix.of (fun x y => A x y ^ (n + 1)) ∈ literalClosure sig := by
    intro n
    induction n with
    | zero =>
      convert hA using 1
      ext x y
      simp
    | succ n ih =>
      have := literalClosure_hadamard ih hA
      convert this using 1
      ext x y
      simp [pow_succ]
  have sub : positiveHadamardPowers (fun p : Ω × Ω => A p.1 p.2) ⊆
      polynomialClosure (matrixCoordinates '' scaledLiteralBinaries sig) := by
    rintro _ ⟨n, rfl⟩
    exact powers n
  have := polynomialClosure_mono sub mem
  rw [polynomialClosure_idempotent] at this
  exact this

/-- The second assertion of Lemma 21.1 for literal unaries. -/
theorem literalUnaryClosure_of_specialization {v v' : Ω → ℂ} (hv : v ∈ literalUnaryClosure sig)
    (special : IsZeroPreservingSpecialization v v') : v' ∈ literalUnaryClosure sig := by
  have mem := mem_polynomialClosure_of_specialization _ _ special
  have powers : ∀ n : ℕ, (fun x => v x ^ (n + 1)) ∈ literalUnaryClosure sig := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      have := literalUnaryClosure_mul ih hv
      convert this using 1
      funext x
      simp [pow_succ]
  have sub : positiveHadamardPowers v ⊆ literalUnaryClosure sig := by
    rintro _ ⟨n, rfl⟩
    exact powers n
  have := polynomialClosure_mono sub mem
  rw [literalUnaryClosure, polynomialClosure_idempotent] at this
  exact this

/-- **The first assertion of Lemma 21.1 for literal values, at every number of terminals.** Every
instance over the signature set enlarged by `extra`, every member of which (of arity `k`) is a
limit of literal gadget values with `k` terminals, has as value a limit of literal gadget
values. -/
theorem literal_mem_closure_of_extra (extra : ℕ → Set (Tensor Ω))
    (hlimits : ∀ k f, f ∈ extra k → f ∈ literalLimits sig k) {n : ℕ} {f : Tensor Ω}
    (hf : LiteralGadget (fun k => sig k ∪ extra k) n f) : f ∈ literalLimits sig n := by
  induction hf with
  | atom h =>
    rcases h with h | h
    · exact literal_mem_literalLimits (.atom h)
    · exact hlimits _ _ h
  | vertex => exact literal_mem_literalLimits .vertex
  | congr _ h ih => exact literalLimits_congr h ih
  | juxt _ _ ihf ihg => exact literalLimits_juxt ihf ihg
  | identify _ ih => exact literalLimits_identify ih
  | sum _ ih => exact literalLimits_sum ih
  | rotate _ ih => exact literalLimits_rotate ih

end Closure

variable {sig : ℕ → Set (Tensor Ω)}

/-- **Lemma 21.1** (situation (b), a signature set `sig` on `Ω`, with the binary gadget values of
Section 21: the values of the instances with two distinct marked variables on the outer face).
The value of an instance whose constraints are replaced by limits of the corresponding gadget
values is a limit of gadget values: every instance over `sig` enlarged by tensors `extra` that are
limits of literal gadget values of their arities has a value that is a limit of literal gadget
values; for two terminals this is the closure `𝓑ᶜˡ` of the binary gadget values, for one
terminal the closure of the unary gadget values. If `F` is a limit of gadget values, so is every
`F'` obtained from `F` multiplicatively, for binaries and unaries. -/
theorem closure_of_literal_gadget_values :
    (∀ extra : ℕ → Set (Tensor Ω), (∀ k f, f ∈ extra k → f ∈ literalLimits sig k) →
      ∀ n f, LiteralGadget (fun k => sig k ∪ extra k) n f → f ∈ literalLimits sig n) ∧
    (∀ extra : ℕ → Set (Tensor Ω), (∀ k f, f ∈ extra k → f ∈ literalLimits sig k) →
      ∀ Z : Matrix Ω Ω ℂ, LiteralGadget (fun k => sig k ∪ extra k) 2 (ofMatrix Z) →
        Z ∈ literalClosure sig) ∧
    (∀ extra : ℕ → Set (Tensor Ω), (∀ k f, f ∈ extra k → f ∈ literalLimits sig k) →
      ∀ v : Ω → ℂ, LiteralGadget (fun k => sig k ∪ extra k) 1 (ofVector v) →
        v ∈ literalUnaryClosure sig) ∧
    (∀ A A' : Matrix Ω Ω ℂ, A ∈ literalClosure sig →
      IsZeroPreservingSpecialization (fun p : Ω × Ω => A p.1 p.2) (fun p => A' p.1 p.2) →
      A' ∈ literalClosure sig) ∧
    (∀ v v' : Ω → ℂ, v ∈ literalUnaryClosure sig → IsZeroPreservingSpecialization v v' →
      v' ∈ literalUnaryClosure sig) :=
  ⟨fun extra hlimits _ _ hf => literal_mem_closure_of_extra extra hlimits hf,
    fun extra hlimits Z hZ =>
      (mem_literalClosure_iff Z).mpr (literal_mem_closure_of_extra extra hlimits hZ),
    fun extra hlimits v hv =>
      (mem_literalUnaryClosure_iff v).mpr (literal_mem_closure_of_extra extra hlimits hv),
    fun _ _ hA special => literalClosure_of_specialization hA special,
    fun _ _ hv special => literalUnaryClosure_of_specialization hv special⟩

/-- **Lemma 21.4** (the component through `J`) for the binary gadget values of Section 21. For a
signature set `sig` on `Ω`, the closure `𝓑ᶜˡ` of its literal binary gadget values has a unique
irreducible component `𝒴` containing `J` (`frameOnes`): `𝒴` is irreducible and closed, contains
`J`, lies in the closure and is maximal among the irreducible closed subsets of the closure, and
every irreducible component of the closure containing `J` is `𝒴`; and `𝒴` contains every
irreducible closed subset of the closure that contains `J`. -/
theorem component_through_ones_literal :
    let C := literalClosure sig
    let Y := matrixAllOnesComponent C ones_mem_literalClosure
    frameOnes ∈ Y ∧ Y ⊆ C ∧ @IsClosed _ (matrixFrameTopology Ω ℂ) Y ∧
      @IsIrreducible _ (matrixFrameTopology Ω ℂ) Y ∧
      (∀ Z ⊆ C, @IsClosed _ (matrixFrameTopology Ω ℂ) Z →
        @IsIrreducible _ (matrixFrameTopology Ω ℂ) Z → Y ⊆ Z → Z = Y) ∧
      (∀ Y' ⊆ C, @IsClosed _ (matrixFrameTopology Ω ℂ) Y' →
        @IsIrreducible _ (matrixFrameTopology Ω ℂ) Y' →
        (∀ Z ⊆ C, @IsClosed _ (matrixFrameTopology Ω ℂ) Z →
          @IsIrreducible _ (matrixFrameTopology Ω ℂ) Z → Y' ⊆ Z → Z = Y') →
        frameOnes ∈ Y' → Y' = Y) ∧
      (∀ Z ⊆ C, @IsClosed _ (matrixFrameTopology Ω ℂ) Z →
        @IsIrreducible _ (matrixFrameTopology Ω ℂ) Z → frameOnes ∈ Z → Z ⊆ Y) := by
  intro C Y
  have had : ∀ A ∈ C, ∀ B ∈ C, A ⊙ B ∈ C := fun _ hA _ hB => literalClosure_hadamard hA hB
  have contains : ∀ Z ⊆ C, @IsIrreducible _ (matrixFrameTopology Ω ℂ) Z → frameOnes ∈ Z → Z ⊆ Y :=
    fun Z sub irr ones => subset_matrixAllOnesComponent C ones_mem_literalClosure had Z sub irr ones
  have onesY : frameOnes ∈ Y := frameOnes_mem_matrixAllOnesComponent C _
  have irrY := matrixAllOnesComponent_isIrreducible C ones_mem_literalClosure
  have subY : Y ⊆ C := matrixAllOnesComponent_subset C _
  have closedY := matrixAllOnesComponent_isClosed C ones_mem_literalClosure literalClosure_isClosed
  refine ⟨onesY, subY, closedY, irrY, ?_, ?_, fun Z sub _ irr ones => contains Z sub irr ones⟩
  · intro Z sub _ irr le
    exact Set.Subset.antisymm (contains Z sub irr (le onesY)) le
  · intro Y' sub' _ irr' maximal ones'
    exact (maximal Y subY closedY irrY (contains Y' sub' irr' ones')).symm

end SymPlGH.Paper.SignatureClosure
