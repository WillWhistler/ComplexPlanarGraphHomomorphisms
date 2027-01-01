module

public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Problem.AllOnesFrameComponent
public import SymPlGH.Core.AffinePolynomialBimap

/-!
# Lemmas 21.1 and 21.4 for a signature set

Situation (b) of Section 21: a signature set `𝓕` on a finite set `Ω`, given as a family `sig n`
of functions of `n` arguments (tensors `List Ω → ℂ`, read on the lists of length `n`). Its
gadgets (`SignatureGadget`) are the members of `𝓕` and the equality of three variables, closed under
juxtaposition, the contraction of two adjacent legs and rotation; no reflection.

* `limits sig n`: the limits of gadget values with `n` terminals, the Zariski closure of the
  scalar multiples of the gadget values, in the coordinates of the lists of length `n`.
* `binaryClosure sig`, `unaryClosure sig`: the closure `𝓑ᶜˡ` of the binary gadget values as
  complex matrices, and of the gadget values with one terminal as complex vectors, in their own
  entries (`mem_binaryClosure_iff`, `mem_unaryClosure_iff`: the same as `limits sig 2`,
  `limits sig 1`).
* `closure_of_gadget_values`: **Lemma 21.1.**
* `component_through_ones`: **Lemma 21.4.**
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SignatureClosure

open SymPlGH SymPlGH.TwoSorted SymPlGH.Structure.Tools MvPolynomial
open scoped Matrix

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- A tensor on `Ω`: a function of the lists of colours, read on the lists of its arity. -/
abbrev Tensor (Ω : Type) := List Ω → ℂ

/-- The equality of three variables. -/
def eq3 : Tensor Ω
  | [a, b, c] => if a = b ∧ b = c then 1 else 0
  | _ => 0

/-- **The gadgets of a signature set** `sig` with their numbers of terminals: the members of the
set and the equality, closed under juxtaposition, the contraction of two adjacent legs and the
rotation of the legs. -/
inductive SignatureGadget (sig : ℕ → Set (Tensor Ω)) : ℕ → Tensor Ω → Prop
  | atom {n : ℕ} {f : Tensor Ω} : f ∈ sig n → SignatureGadget sig n f
  | equality : SignatureGadget sig 3 eq3
  | congr {n : ℕ} {f g : Tensor Ω} : SignatureGadget sig n f →
      (∀ l : List Ω, l.length = n → f l = g l) → SignatureGadget sig n g
  | juxt {m n : ℕ} {f g : Tensor Ω} : SignatureGadget sig m f → SignatureGadget sig n g →
      SignatureGadget sig (m + n) (fun l => f (l.take m) * g (l.drop m))
  | contract {m k : ℕ} {f : Tensor Ω} : SignatureGadget sig (m + 2 + k) f →
      SignatureGadget sig (m + k) (fun l => ∑ z : Ω, f (l.take m ++ z :: z :: l.drop m))
  | rotate {n : ℕ} {f : Tensor Ω} : SignatureGadget sig n f →
      SignatureGadget sig n (fun l => f (l.rotate 1))

section Gadgets

variable {sig : ℕ → Set (Tensor Ω)}

theorem SignatureGadget.cast {n n' : ℕ} {f : Tensor Ω} (h : SignatureGadget sig n f) (hn : n = n') :
    SignatureGadget sig n' f :=
  hn ▸ h

/-- The constant unary. -/
theorem gadget_one : SignatureGadget sig 1 (fun _ => 1) := by
  refine .congr (SignatureGadget.contract (m := 1) (k := 0) .equality) fun l hl => ?_
  match l, hl with
  | [x], _ =>
    simp only [List.take, List.drop, List.cons_append, List.nil_append, eq3]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp

/-- The constant binary `J`. -/
theorem gadget_ones : SignatureGadget sig 2 (fun _ => 1) :=
  .congr (SignatureGadget.juxt (gadget_one (sig := sig)) gadget_one) fun _ _ => by simp

/-- The transpose of a binary. -/
theorem gadget_transpose {f : Tensor Ω} (hf : SignatureGadget sig 2 f) :
    ∃ g, SignatureGadget sig 2 g ∧ ∀ x y, g [x, y] = f [y, x] :=
  ⟨_, .rotate hf, fun _ _ => rfl⟩

/-- Parallel composition (entrywise product) of two binaries. -/
theorem gadget_hadamard {f g : Tensor Ω} (hf : SignatureGadget sig 2 f) (hg : SignatureGadget sig 2 g) :
    ∃ h, SignatureGadget sig 2 h ∧ ∀ x y, h [x, y] = f [x, y] * g [x, y] := by
  have T0 := SignatureGadget.juxt (SignatureGadget.juxt (SignatureGadget.juxt (SignatureGadget.equality (sig := sig)) hg)
    SignatureGadget.equality) (SignatureGadget.rotate hf)
  have c1 := SignatureGadget.contract (m := 2) (k := 6) (T0.cast (by norm_num))
  have c2 := SignatureGadget.contract (m := 2) (k := 4) (c1.cast (by norm_num))
  have c3 := SignatureGadget.contract (m := 3) (k := 1) (c2.cast (by norm_num))
  have c4 := SignatureGadget.contract (m := 0) (k := 2) ((SignatureGadget.rotate c3).cast (by norm_num))
  refine ⟨_, c4, fun x y => ?_⟩
  simp only [List.take, List.drop, List.cons_append, List.nil_append, List.rotate_cons_succ,
    List.rotate_zero, eq3]
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
    fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
    fun _ _ => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [and_self, ↓reduceIte, one_mul, mul_one]
  ring

/-- The entrywise product of two unaries. -/
theorem gadget_hadamard_unary {f g : Tensor Ω} (hf : SignatureGadget sig 1 f) (hg : SignatureGadget sig 1 g) :
    ∃ h, SignatureGadget sig 1 h ∧ ∀ x, h [x] = f [x] * g [x] := by
  have a := SignatureGadget.contract (m := 2) (k := 0) ((SignatureGadget.juxt (SignatureGadget.equality (sig := sig)) hf).cast (by norm_num))
  have b := SignatureGadget.contract (m := 1) (k := 0) ((SignatureGadget.juxt a hg).cast (by norm_num))
  refine ⟨_, b, fun x => ?_⟩
  simp only [List.take, List.drop, List.cons_append, List.nil_append, eq3]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp

end Gadgets

/-! ### The closure in the coordinates of the lists -/

section Closure

variable (sig : ℕ → Set (Tensor Ω))

/-- The coordinates of a tensor of arity `n`: its values on the lists of length `n`, zero on the
other lists. -/
def rep (n : ℕ) (f : Tensor Ω) : List Ω → ℂ := fun l => if l.length = n then f l else 0

/-- The coordinates of the scalar multiples of the gadget values with `n` terminals. -/
def scaledValues (n : ℕ) : Set (List Ω → ℂ) :=
  {c | ∃ (s : ℂ) (g : Tensor Ω), SignatureGadget sig n g ∧ c = rep n (fun l => s * g l)}

/-- **The limits of gadget values with `n` terminals**: the tensors at which every polynomial in
the entries vanishes that vanishes at all scalar multiples of gadget values. -/
def limits (n : ℕ) : Set (Tensor Ω) := {f | rep n f ∈ polynomialClosure (scaledValues sig n)}

variable {sig}

theorem rep_congr {n : ℕ} {f g : Tensor Ω} (h : ∀ l : List Ω, l.length = n → f l = g l) :
    rep n f = rep n g := by
  funext l
  by_cases hl : l.length = n <;> simp [rep, hl, h]

theorem gadget_mem_limits {n : ℕ} {f : Tensor Ω} (hf : SignatureGadget sig n f) : f ∈ limits sig n :=
  subset_polynomialClosure _ ⟨1, f, hf, by simp⟩

theorem limits_rotate {n : ℕ} {f : Tensor Ω} (hf : f ∈ limits sig n) :
    (fun l => f (l.rotate 1)) ∈ limits sig n := by
  let P : List Ω → MvPolynomial (List Ω) ℂ := fun l => X (l.rotate 1)
  have hP : ∀ u, polynomialTupleMap P u = fun l => u (l.rotate 1) := fun u => by
    funext l
    simp [P, polynomialTupleMap]
  have himg : polynomialTupleMap P '' scaledValues sig n ⊆ scaledValues sig n := by
    rintro _ ⟨u, ⟨s, g, hg, rfl⟩, rfl⟩
    refine ⟨s, _, .rotate hg, ?_⟩
    rw [hP]
    funext l
    simp [rep]
  have := polynomialTupleMap_closure_image P (scaledValues sig n) ⟨_, hf, rfl⟩
  rw [hP] at this
  refine polynomialClosure_mono himg ?_
  convert this using 1
  funext l
  simp [rep]

theorem limits_contract {m k : ℕ} {f : Tensor Ω} (hf : f ∈ limits sig (m + 2 + k)) :
    (fun l => ∑ z : Ω, f (l.take m ++ z :: z :: l.drop m)) ∈ limits sig (m + k) := by
  let P : List Ω → MvPolynomial (List Ω) ℂ := fun l =>
    if l.length = m + k then ∑ z : Ω, X (l.take m ++ z :: z :: l.drop m) else 0
  have hP : ∀ u, polynomialTupleMap P u = fun l =>
      if l.length = m + k then ∑ z : Ω, u (l.take m ++ z :: z :: l.drop m) else 0 := fun u => by
    funext l
    simp only [P, polynomialTupleMap]
    split_ifs <;> simp
  have len (l : List Ω) (hl : l.length = m + k) (z : Ω) :
      (l.take m ++ z :: z :: l.drop m).length = m + 2 + k := by
    simp [hl]
    omega
  have hrep (g : Tensor Ω) : polynomialTupleMap P (rep (m + 2 + k) g) =
      rep (m + k) (fun l => ∑ z : Ω, g (l.take m ++ z :: z :: l.drop m)) := by
    rw [hP]
    funext l
    by_cases hl : l.length = m + k
    · simp only [rep, hl, ↓reduceIte, len l hl]
    · simp [rep, hl]
  have himg : polynomialTupleMap P '' scaledValues sig (m + 2 + k) ⊆ scaledValues sig (m + k) := by
    rintro _ ⟨u, ⟨s, g, hg, rfl⟩, rfl⟩
    refine ⟨s, _, .contract hg, ?_⟩
    rw [hrep]
    congr 1
    funext l
    rw [Finset.mul_sum]
  have := polynomialTupleMap_closure_image P (scaledValues sig (m + 2 + k)) ⟨_, hf, rfl⟩
  rw [hrep] at this
  exact polynomialClosure_mono himg this

theorem limits_juxt {m n : ℕ} {f g : Tensor Ω} (hf : f ∈ limits sig m) (hg : g ∈ limits sig n) :
    (fun l => f (l.take m) * g (l.drop m)) ∈ limits sig (m + n) := by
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
  have hop (a b : Tensor Ω) : op (rep m a) (rep n b) = rep (m + n) (fun l => a (l.take m) * b (l.drop m)) := by
    funext l
    by_cases hl : l.length = m + n
    · have h1 : (l.take m).length = m := by simp [hl]
      have h2 : (l.drop m).length = n := by simp [hl]
      simp [op, rep, hl, h1, h2]
    · simp [op, rep, hl]
  have hact : ∀ u ∈ scaledValues sig m, ∀ v ∈ scaledValues sig n, op u v ∈ scaledValues sig (m + n) := by
    rintro u ⟨s, a, ha, rfl⟩ v ⟨t, b, hb, rfl⟩
    refine ⟨s * t, _, .juxt ha hb, ?_⟩
    rw [hop]
    congr 1
    funext l
    ring
  have := polynomialClosure_binop_mem op hleft hright hact hf hg
  rw [hop] at this
  exact this

/-- **The first assertion of Lemma 21.1, at every number of terminals.** A gadget of the
signature set enlarged by `extra`, every member of which (of arity `k`) is a limit of gadget
values with `k` terminals, has as value a limit of gadget values. -/
theorem gadget_mem_closure_of_extra (extra : ℕ → Set (Tensor Ω))
    (hlimits : ∀ k f, f ∈ extra k → f ∈ limits sig k) {n : ℕ} {f : Tensor Ω}
    (hf : SignatureGadget (fun k => sig k ∪ extra k) n f) : f ∈ limits sig n := by
  induction hf with
  | atom h =>
    rcases h with h | h
    · exact gadget_mem_limits (.atom h)
    · exact hlimits _ _ h
  | equality => exact gadget_mem_limits .equality
  | congr _ h ih =>
    unfold limits at ih ⊢
    rw [Set.mem_setOf_eq, ← rep_congr h]
    exact ih
  | juxt _ _ ihf ihg => exact limits_juxt ihf ihg
  | contract _ ih => exact limits_contract ih
  | rotate _ ih => exact limits_rotate ih

end Closure

/-! ### Binaries and unaries in their own entries -/

section Entries

variable (sig : ℕ → Set (Tensor Ω))

/-- The scalar multiples of the binary gadget values, as complex matrices. -/
def scaledBinaries : Set (Matrix Ω Ω ℂ) :=
  {Z | ∃ (s : ℂ) (g : Tensor Ω), SignatureGadget sig 2 g ∧ ∀ x y, Z x y = s * g [x, y]}

/-- **The closure `𝓑ᶜˡ` of the binary gadget values**: the complex matrices at which every
polynomial in the entries vanishes that vanishes at all scalar multiples of binary gadget
values. -/
def binaryClosure : Set (Matrix Ω Ω ℂ) :=
  {Z | matrixCoordinates Z ∈ polynomialClosure (matrixCoordinates '' scaledBinaries sig)}

/-- The scalar multiples of the gadget values with one terminal. -/
def scaledUnaries : Set (Ω → ℂ) :=
  {v | ∃ (s : ℂ) (g : Tensor Ω), SignatureGadget sig 1 g ∧ ∀ x, v x = s * g [x]}

/-- The closure of the gadget values with one terminal. -/
def unaryClosure : Set (Ω → ℂ) := polynomialClosure (scaledUnaries sig)

/-- A matrix as a binary tensor. -/
def ofMatrix (Z : Matrix Ω Ω ℂ) : Tensor Ω
  | [x, y] => Z x y
  | _ => 0

/-- A vector as a unary tensor. -/
def ofVector (v : Ω → ℂ) : Tensor Ω
  | [x] => v x
  | _ => 0

variable {sig}

private theorem rep_two_ofMatrix (Z : Matrix Ω Ω ℂ) :
    rep 2 (ofMatrix Z) = fun l => match l with
      | [x, y] => matrixCoordinates Z (x, y)
      | _ => 0 := by
  funext l
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => simp [rep, ofMatrix]

private theorem rep_one_ofVector (v : Ω → ℂ) :
    rep 1 (ofVector v) = fun l => match l with
      | [x] => v x
      | _ => 0 := by
  funext l
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp [rep, ofVector]

/-- The closure of the binaries in their entries is the closure at two terminals. -/
theorem mem_binaryClosure_iff (Z : Matrix Ω Ω ℂ) :
    Z ∈ binaryClosure sig ↔ ofMatrix Z ∈ limits sig 2 := by
  -- the coordinates of the lists of length two, read from the entries, and back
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
    rw [hup, rep_two_ofMatrix]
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

/-- The closure of the unaries in their entries is the closure at one terminal. -/
theorem mem_unaryClosure_iff (v : Ω → ℂ) :
    v ∈ unaryClosure sig ↔ ofVector v ∈ limits sig 1 := by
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
  have upv (w : Ω → ℂ) : polynomialTupleMap up w = rep 1 (ofVector w) := by
    rw [hup, rep_one_ofVector]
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

theorem ones_mem_binaryClosure : (frameOnes : Matrix Ω Ω ℂ) ∈ binaryClosure sig :=
  subset_polynomialClosure _ ⟨frameOnes, ⟨1, _, gadget_ones, fun _ _ => by simp [frameOnes]⟩, rfl⟩

theorem binaryClosure_isClosed :
    @IsClosed _ (matrixFrameTopology Ω ℂ) (binaryClosure sig) := by
  have hclosed : @IsClosed _ (affinePolynomialTopology (Ω × Ω) ℂ)
      (polynomialClosure (matrixCoordinates '' scaledBinaries sig)) :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_idempotent _)
  exact (@isClosed_induced_iff _ _ (affinePolynomialTopology (Ω × Ω) ℂ) _ _).mpr ⟨_, hclosed, rfl⟩

/-- The closure is closed under the entrywise product. -/
theorem binaryClosure_hadamard {A B : Matrix Ω Ω ℂ} (hA : A ∈ binaryClosure sig)
    (hB : B ∈ binaryClosure sig) : A ⊙ B ∈ binaryClosure sig := by
  let op : (Ω × Ω → ℂ) → (Ω × Ω → ℂ) → Ω × Ω → ℂ := fun u v p => u p * v p
  have hleft : ∀ v, ∃ P : Ω × Ω → MvPolynomial (Ω × Ω) ℂ, ∀ u,
      op u v = polynomialTupleMap P u := fun v =>
    ⟨fun p => C (v p) * X p, fun u => by funext p; simp [op, polynomialTupleMap, mul_comm]⟩
  have hright : ∀ u, ∃ P : Ω × Ω → MvPolynomial (Ω × Ω) ℂ, ∀ v,
      op u v = polynomialTupleMap P v := fun u =>
    ⟨fun p => C (u p) * X p, fun v => by funext p; simp [op, polynomialTupleMap]⟩
  have hact : ∀ u ∈ matrixCoordinates '' scaledBinaries sig, ∀ v ∈ matrixCoordinates '' scaledBinaries sig,
      op u v ∈ matrixCoordinates '' scaledBinaries sig := by
    rintro _ ⟨Z, ⟨s, f, hf, hZ⟩, rfl⟩ _ ⟨W, ⟨t, g, hg, hW⟩, rfl⟩
    obtain ⟨h, hh, read⟩ := gadget_hadamard hf hg
    refine ⟨Z ⊙ W, ⟨s * t, h, hh, fun x y => ?_⟩, rfl⟩
    simp only [Matrix.hadamard_apply, hZ, hW, read]
    ring
  exact polynomialClosure_binop_mem op hleft hright hact hA hB

/-- The unary closure is closed under the entrywise product. -/
theorem unaryClosure_mul {v w : Ω → ℂ} (hv : v ∈ unaryClosure sig) (hw : w ∈ unaryClosure sig) :
    v * w ∈ unaryClosure sig := by
  let op : (Ω → ℂ) → (Ω → ℂ) → Ω → ℂ := fun u u' x => u x * u' x
  have hleft : ∀ v, ∃ P : Ω → MvPolynomial Ω ℂ, ∀ u,
      op u v = polynomialTupleMap P u := fun v =>
    ⟨fun x => C (v x) * X x, fun u => by funext x; simp [op, polynomialTupleMap, mul_comm]⟩
  have hright : ∀ u, ∃ P : Ω → MvPolynomial Ω ℂ, ∀ v,
      op u v = polynomialTupleMap P v := fun u =>
    ⟨fun x => C (u x) * X x, fun v => by funext x; simp [op, polynomialTupleMap]⟩
  have hact : ∀ u ∈ scaledUnaries sig, ∀ u' ∈ scaledUnaries sig, op u u' ∈ scaledUnaries sig := by
    rintro u ⟨s, f, hf, hu⟩ u' ⟨t, g, hg, hu'⟩
    obtain ⟨h, hh, read⟩ := gadget_hadamard_unary hf hg
    refine ⟨s * t, h, hh, fun x => ?_⟩
    simp only [op, hu, hu', read]
    ring
  exact polynomialClosure_binop_mem op hleft hright hact hv hw

private theorem coords_mem_of_polynomialClosure {S : Set (Ω × Ω → ℂ)}
    (hS : ∀ v ∈ S, Matrix.of (fun x y => v (x, y)) ∈ binaryClosure sig) {v : Ω × Ω → ℂ}
    (hv : v ∈ polynomialClosure S) : Matrix.of (fun x y => v (x, y)) ∈ binaryClosure sig := by
  have sub : S ⊆ polynomialClosure (matrixCoordinates '' scaledBinaries sig) := fun u hu => hS u hu
  have := polynomialClosure_mono sub hv
  rw [polynomialClosure_idempotent] at this
  exact this

/-- The second assertion of Lemma 21.1 for binaries. -/
theorem binaryClosure_of_specialization {A A' : Matrix Ω Ω ℂ} (hA : A ∈ binaryClosure sig)
    (special : IsZeroPreservingSpecialization (fun p : Ω × Ω => A p.1 p.2) (fun p => A' p.1 p.2)) :
    A' ∈ binaryClosure sig := by
  have mem := mem_polynomialClosure_of_specialization _ _ special
  have powers : ∀ n : ℕ, Matrix.of (fun x y => A x y ^ (n + 1)) ∈ binaryClosure sig := by
    intro n
    induction n with
    | zero =>
      convert hA using 1
      ext x y
      simp
    | succ n ih =>
      have := binaryClosure_hadamard ih hA
      convert this using 1
      ext x y
      simp [pow_succ]
  have := coords_mem_of_polynomialClosure (S := positiveHadamardPowers fun p : Ω × Ω => A p.1 p.2)
    (by rintro _ ⟨n, rfl⟩; exact powers n) mem
  exact this

/-- The second assertion of Lemma 21.1 for unaries. -/
theorem unaryClosure_of_specialization {v v' : Ω → ℂ} (hv : v ∈ unaryClosure sig)
    (special : IsZeroPreservingSpecialization v v') : v' ∈ unaryClosure sig := by
  have mem := mem_polynomialClosure_of_specialization _ _ special
  have powers : ∀ n : ℕ, (fun x => v x ^ (n + 1)) ∈ unaryClosure sig := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      have := unaryClosure_mul ih hv
      convert this using 1
      funext x
      simp [pow_succ]
  have sub : positiveHadamardPowers v ⊆ unaryClosure sig := by
    rintro _ ⟨n, rfl⟩
    exact powers n
  have := polynomialClosure_mono sub mem
  rw [unaryClosure, polynomialClosure_idempotent] at this
  exact this

end Entries

/-! ### Lemmas 21.1 and 21.4 -/

variable {sig : ℕ → Set (Tensor Ω)}

/-- **Lemma 21.1** (situation (b), a signature set `sig` on `Ω`). The value of a gadget whose
edges and vertex weights are replaced by limits of the corresponding gadget values is a limit of
gadget values: every gadget of `sig` enlarged by tensors `extra` that are limits of gadget values
of their arities has a value that is a limit of gadget values; for two terminals this is the
closure `𝓑ᶜˡ` of the binary gadget values, for one terminal the closure of the unary gadget
values. If `F` is a limit of gadget values, so is every `F'` obtained from `F` multiplicatively,
for binaries and unaries; the entries of `F'` are any complex numbers. -/
theorem closure_of_gadget_values :
    (∀ extra : ℕ → Set (Tensor Ω), (∀ k f, f ∈ extra k → f ∈ limits sig k) →
      ∀ n f, SignatureGadget (fun k => sig k ∪ extra k) n f → f ∈ limits sig n) ∧
    (∀ extra : ℕ → Set (Tensor Ω), (∀ k f, f ∈ extra k → f ∈ limits sig k) →
      ∀ Z : Matrix Ω Ω ℂ, SignatureGadget (fun k => sig k ∪ extra k) 2 (ofMatrix Z) → Z ∈ binaryClosure sig) ∧
    (∀ extra : ℕ → Set (Tensor Ω), (∀ k f, f ∈ extra k → f ∈ limits sig k) →
      ∀ v : Ω → ℂ, SignatureGadget (fun k => sig k ∪ extra k) 1 (ofVector v) → v ∈ unaryClosure sig) ∧
    (∀ A A' : Matrix Ω Ω ℂ, A ∈ binaryClosure sig →
      IsZeroPreservingSpecialization (fun p : Ω × Ω => A p.1 p.2) (fun p => A' p.1 p.2) →
      A' ∈ binaryClosure sig) ∧
    (∀ v v' : Ω → ℂ, v ∈ unaryClosure sig → IsZeroPreservingSpecialization v v' →
      v' ∈ unaryClosure sig) :=
  ⟨fun extra hlimits _ _ hf => gadget_mem_closure_of_extra extra hlimits hf,
    fun extra hlimits Z hZ => (mem_binaryClosure_iff Z).mpr (gadget_mem_closure_of_extra extra hlimits hZ),
    fun extra hlimits v hv => (mem_unaryClosure_iff v).mpr (gadget_mem_closure_of_extra extra hlimits hv),
    fun _ _ hA special => binaryClosure_of_specialization hA special,
    fun _ _ hv special => unaryClosure_of_specialization hv special⟩

/-- **Lemma 21.4** (the component through `J`). For a signature set `sig` on `Ω`, the closure
`𝓑ᶜˡ` of its binary gadget values has a unique irreducible component `𝒴` containing `J`
(`frameOnes`): `𝒴` is irreducible and closed, contains `J`, lies in the closure and is maximal
among the irreducible closed subsets of the closure, and every irreducible component of the
closure containing `J` is `𝒴`; and `𝒴` contains every irreducible closed subset of the closure
that contains `J`. -/
theorem component_through_ones :
    let C := binaryClosure sig
    let Y := matrixAllOnesComponent C ones_mem_binaryClosure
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
  have had : ∀ A ∈ C, ∀ B ∈ C, A ⊙ B ∈ C := fun _ hA _ hB => binaryClosure_hadamard hA hB
  have contains : ∀ Z ⊆ C, @IsIrreducible _ (matrixFrameTopology Ω ℂ) Z → frameOnes ∈ Z → Z ⊆ Y :=
    fun Z sub irr ones => subset_matrixAllOnesComponent C ones_mem_binaryClosure had Z sub irr ones
  have onesY : frameOnes ∈ Y := frameOnes_mem_matrixAllOnesComponent C _
  have irrY := matrixAllOnesComponent_isIrreducible C ones_mem_binaryClosure
  have subY : Y ⊆ C := matrixAllOnesComponent_subset C _
  have closedY := matrixAllOnesComponent_isClosed C ones_mem_binaryClosure binaryClosure_isClosed
  refine ⟨onesY, subY, closedY, irrY, ?_, ?_, fun Z sub _ irr ones => contains Z sub irr ones⟩
  · intro Z sub _ irr le
    exact Set.Subset.antisymm (contains Z sub irr (le onesY)) le
  · intro Y' sub' _ irr' maximal ones'
    exact (maximal Y subY closedY irrY (contains Y' sub' irr' ones')).symm

end SymPlGH.Paper.SignatureClosure
