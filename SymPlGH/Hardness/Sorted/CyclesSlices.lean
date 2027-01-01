module

public import SymPlGH.Hardness.Sorted.CyclesClass

/-!
# (Section 27): pins at arbitrary legs, slices and tied frame edges

Section 27, on the plane-closed class `PlaneClass` of
`CyclesClass`. Walsh transforms are read on lists of labels
(`walshL`), which makes pins, rotations and juxtapositions list
operations.

* `walshL`: the unnormalized Walsh transform at a list of labels;
  `walshL_ofFn` identifies it with `walsh`.
* `walshL_rotate`: a cyclic rotation of the legs rotates the labels.
* `walshL_pinned'`: the pin of Section 27 at the first leg translates
  the label of its neighbour.
* `PlaneClass.pinPrefix`: pinning an interval of legs at constant labels
  leaves a member of the class on the remaining legs, with the label
  after the interval translated by the sum of the pins.
* `PlaneClass.leg_unique` (Section 27): with all but one leg pinned at
  constant labels, at most one label of the remaining leg gives a
  nonzero value, and it is constant.
* `binaryFourier_tiedEdge`: the Walsh eigenvalues of a tied frame edge;
  `PlaneClass.schurAt`: such an edge drawn
  between two adjacent legs, and its Walsh effect.
* `PlaneClass.unary_char`: a nonzero diagonal entry gives the unary
  `χ_p`, `p` the sum of its labels (the fan of the normalization, Section 27);
  `PlaneClass.mul_first`: multiplying the first leg by a unary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open scoped ComplexConjugate
open PlaneClass

variable {e : ℕ} {G : Type}

/-! ### Labels -/

/-- The sum of two labels in `D = 𝔽₂^e`. -/
def cadd (a b : Cube e) : Cube e := fun i => xor (a i) (b i)

/-- Addition of cube labels is bitwise exclusive or. -/
@[simp] theorem cadd_apply (a b : Cube e) (i : Fin e) : cadd a b i = xor (a i) (b i) := rfl

/-- Addition of cube labels is commutative. -/
theorem cadd_comm (a b : Cube e) : cadd a b = cadd b a := by
  funext i; simp [Bool.xor_comm]

/-- Addition of cube labels is associative. -/
theorem cadd_assoc (a b c : Cube e) : cadd (cadd a b) c = cadd a (cadd b c) := by
  funext i; simp

/-- Every cube label is its own negative. -/
@[simp] theorem cadd_self (a : Cube e) : cadd a a = cube0 := by
  funext i; simp [cube0]

/-- Zero is a right identity for cube addition. -/
@[simp] theorem cadd_cube0 (a : Cube e) : cadd a cube0 = a := by
  funext i; simp [cube0]

/-- Zero is a left identity for cube addition. -/
@[simp] theorem cube0_cadd (a : Cube e) : cadd cube0 a = a := by
  funext i; simp [cube0]

/-- Adding a label twice cancels. -/
@[simp] theorem cadd_cancel_left (a b : Cube e) : cadd a (cadd a b) = b := by
  rw [← cadd_assoc]; simp

/-- The sum of a list of labels. -/
def listSum (l : List (Cube e)) : Cube e := l.foldr cadd cube0

/-- The sum of the empty list of labels is zero. -/
@[simp] theorem listSum_nil : listSum ([] : List (Cube e)) = cube0 := rfl

/-- The sum of `a :: l` is `a` plus the sum of `l`. -/
@[simp] theorem listSum_cons (a : Cube e) (l : List (Cube e)) :
    listSum (a :: l) = cadd a (listSum l) := rfl

/-- The sum of a concatenation is the sum of the sums. -/
theorem listSum_append (l l' : List (Cube e)) :
    listSum (l ++ l') = cadd (listSum l) (listSum l') := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, cadd_assoc]

/-- A **constant label**: constant on every tie group (Theorem 27.1). -/
def IsConst (group : Fin e → G) (c : Cube e) : Prop := ∀ i j, group i = group j → c i = c j

/-- The sum of two constant labels is constant. -/
theorem isConst_cadd {group : Fin e → G} {a b : Cube e} (ha : IsConst group a)
    (hb : IsConst group b) : IsConst group (cadd a b) := fun i j h => by
  simp [ha i j h, hb i j h]

/-- The zero label is constant. -/
theorem isConst_cube0 (group : Fin e → G) : IsConst group (cube0 : Cube e) := fun _ _ _ => rfl

/-- Every label built from group bits is constant. -/
theorem isConst_constLabel (group : Fin e → G) (bits : G → Bool) :
    IsConst group (constLabel group bits) := fun i j h => by simp [constLabel, h]

/-- Every constant label is built from group bits. -/
theorem exists_constLabel_of_isConst {group : Fin e → G} {c : Cube e} (hc : IsConst group c) :
    ∃ bits : G → Bool, c = constLabel group bits := by
  classical
  refine ⟨fun g => if h : ∃ i, group i = g then c h.choose else false, ?_⟩
  funext i
  have h : ∃ j, group j = group i := ⟨i, rfl⟩
  simp only [constLabel, h, ↓reduceDIte]
  exact (hc _ _ h.choose_spec).symm

/-- The sum of a list of constant labels is constant. -/
theorem isConst_listSum {group : Fin e → G} :
    ∀ {l : List (Cube e)}, (∀ c ∈ l, IsConst group c) → IsConst group (listSum l)
  | [], _ => isConst_cube0 group
  | a :: l, h => isConst_cadd (h a (by simp)) (isConst_listSum fun c hc => h c (by simp [hc]))

/-- The character `χ_a`. -/
abbrev chr (a x : Cube e) : ℂ := booleanCharacter a x

/-- The product of the characters of `a` and `b` is the character of `a + b`. -/
theorem chr_mul_chr (a b x : Cube e) : chr a x * chr b x = chr (cadd a b) x := by
  unfold chr
  rw [booleanCharacter_symm b x, booleanCharacter_mul]
  rfl

/-- The character of zero is one. -/
theorem chr_cube0 (x : Cube e) : chr cube0 x = 1 := by
  unfold chr booleanCharacter
  exact Finset.prod_eq_one fun i _ => by simp [cube0]

/-- Characters are orthogonal, with squared norm `2 ^ e`. -/
theorem sum_chr_mul_chr (a b : Cube e) :
    ∑ x : Cube e, chr a x * chr b x = if a = b then (2 : ℂ) ^ e else 0 := by
  have := PlaneClass.sum_char_char (e := e) a b
  simpa [chr] using this

/-- Characters satisfy the dual orthogonality relation, with squared norm `2 ^ e`. -/
theorem sum_chr_mul_chr' (x y : Cube e) :
    ∑ b : Cube e, chr b x * chr b y = if x = y then (2 : ℂ) ^ e else 0 := by
  rw [← sum_chr_mul_chr x y]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold chr
  rw [booleanCharacter_symm b x, booleanCharacter_symm b y]

/-- A triple sum may be taken with the last index outermost. -/
theorem sum_comm3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (T : α → β → γ → ℂ) :
    ∑ x, ∑ y, ∑ c, T x y c = ∑ c, ∑ x, ∑ y, T x y c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-! ### The Walsh transform on lists -/

/-- The unnormalized Walsh transform of `f` at a list of labels, one
label per leg in the order of the legs. -/
def walshL : List (Cube e) → Tensor e → ℂ
  | [], f => f []
  | a :: as, f => ∑ x, chr a x * walshL as (fun l => f (x :: l))

/-- The Walsh transform on the empty list is the value at the empty list. -/
@[simp] theorem walshL_nil (f : Tensor e) : walshL [] f = f [] := rfl

/-- The Walsh transform on `a :: as` sums the character of `a` against the transform of the
    remaining legs. -/
theorem walshL_cons (a : Cube e) (as : List (Cube e)) (f : Tensor e) :
    walshL (a :: as) f = ∑ x, chr a x * walshL as (fun l => f (x :: l)) := rfl

/-- Only the values on lists of the right length matter. -/
theorem walshL_congr : ∀ (as : List (Cube e)) {f g : Tensor e},
    (∀ l : List (Cube e), l.length = as.length → f l = g l) → walshL as f = walshL as g
  | [], _, _, h => h [] rfl
  | a :: as, f, g, h => by
    simp only [walshL_cons]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [walshL_congr as fun l hl => h (x :: l) (by simp [hl])]

/-- Every Boolean character value lies in every subfield of `ℂ`. -/
theorem chr_mem (S : Subfield ℂ) (a x : Cube e) : chr a x ∈ S := by
  unfold chr booleanCharacter
  refine S.prod_mem fun i _ => ?_
  split_ifs
  · exact S.neg_mem S.one_mem
  · exact S.one_mem
  · exact S.one_mem

/-- Walsh coefficients of a tensor with values in a subfield lie in it. -/
theorem walshL_mem (S : Subfield ℂ) : ∀ (as : List (Cube e)) {f : Tensor e},
    (∀ l : List (Cube e), l.length = as.length → f l ∈ S) → walshL as f ∈ S
  | [], _, h => h [] rfl
  | a :: as, f, h => by
    rw [walshL_cons]
    exact S.sum_mem fun x _ => S.mul_mem (chr_mem S a x)
      (walshL_mem S as fun l hl => h (x :: l) (by simp [hl]))

/-- The Walsh transform of the zero tensor is zero. -/
theorem walshL_zero : ∀ (as : List (Cube e)), walshL as (fun _ => 0) = 0
  | [] => rfl
  | a :: as => by simp [walshL_cons, walshL_zero as]

/-- A tensor vanishing on lists of the right length has zero Walsh transform. -/
theorem walshL_eq_zero (as : List (Cube e)) {f : Tensor e}
    (h : ∀ l : List (Cube e), l.length = as.length → f l = 0) : walshL as f = 0 := by
  rw [walshL_congr as h, walshL_zero]

/-- The Walsh transform is homogeneous. -/
theorem walshL_mul_left : ∀ (as : List (Cube e)) (c : ℂ) (f : Tensor e),
    walshL as (fun l => c * f l) = c * walshL as f
  | [], _, _ => rfl
  | a :: as, c, f => by
    simp only [walshL_cons, walshL_mul_left as, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-- The Walsh transform is additive over finite sums. -/
theorem walshL_sum {ι : Type} (s : Finset ι) : ∀ (as : List (Cube e)) (F : ι → Tensor e),
    walshL as (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, walshL as (F i)
  | [], _ => rfl
  | a :: as, F => by
    simp only [walshL_cons, walshL_sum s as, Finset.mul_sum]
    exact Finset.sum_comm

/-- The Walsh transform on a concatenation is the iterated transform. -/
theorem walshL_append : ∀ (as bs : List (Cube e)) (f : Tensor e),
    walshL (as ++ bs) f = walshL as (fun l => walshL bs (fun l' => f (l ++ l')))
  | [], _, _ => rfl
  | a :: as, bs, f => by
    simp only [List.cons_append, walshL_cons, walshL_append as bs]

/-- Fubini for two blocks of legs. -/
theorem walshL_comm : ∀ (as bs : List (Cube e)) (F : List (Cube e) → List (Cube e) → ℂ),
    walshL as (fun l => walshL bs (fun l' => F l l')) =
      walshL bs (fun l' => walshL as (fun l => F l l'))
  | [], _, _ => rfl
  | a :: as, bs, F => by
    simp only [walshL_cons]
    rw [walshL_sum Finset.univ bs]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [walshL_comm as bs, walshL_mul_left]

/-- **Rotation of the legs** rotates the labels. -/
theorem walshL_rotate (as bs : List (Cube e)) (f : Tensor e) :
    walshL (as ++ bs) f = walshL (bs ++ as) (fun l => f (l.rotate bs.length)) := by
  rw [walshL_append, walshL_append, walshL_comm]
  refine walshL_congr bs fun l' hl' => ?_
  refine walshL_congr as fun l _ => ?_
  rw [← hl', List.rotate_append_length_eq]

/-- The list transform at `List.ofFn a` is `walsh`. -/
theorem walshL_ofFn : ∀ (n : ℕ) (f : Tensor e) (a : Fin n → Cube e),
    walshL (List.ofFn a) f = walsh n f a
  | 0, f, a => by simp [walsh]
  | n + 1, f, a => by
    rw [List.ofFn_succ, walshL_cons, walsh, sum_cons']
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [walshL_ofFn n, walsh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, chr]
    ring

/-- The one-leg Walsh transform is the character sum. -/
theorem walshL_single (a : Cube e) (f : Tensor e) :
    walshL [a] f = ∑ x, chr a x * f [x] := rfl

/-- The one-leg list Walsh transform agrees with the function Walsh transform. -/
theorem walshL_one (a : Cube e) (f : Tensor e) : walshL [a] f = walsh 1 f (fun _ => a) := by
  have := walshL_ofFn 1 f (fun _ => a)
  simpa using this

/-- Walsh inversion for a unary. -/
theorem unary_inversion (u : Tensor e) (y : Cube e) :
    ∑ b, walshL [b] u * chr b y = (2 : ℂ) ^ e * u [y] := by
  simp only [walshL_single, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ x : Cube e, ∑ b : Cube e, chr b x * u [x] * chr b y =
      u [x] * if x = y then (2 : ℂ) ^ e else 0 := fun x => by
    rw [← sum_chr_mul_chr', Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-! ### Pins and rotations in the class -/

variable {group : Fin e → G} (C : PlaneClass group)

namespace PlaneClass

/-- Every rotation of a member of the class is a member. -/
theorem rotateN {n : ℕ} {f : Tensor e} (hf : f ∈ C.mem n) :
    ∀ k : ℕ, (fun l => f (l.rotate k)) ∈ C.mem n
  | 0 => C.congr hf fun l _ => by simp
  | k + 1 => C.congr (C.rotate (rotateN hf k)) fun l _ => by
    simp only [List.rotate_rotate]
    rw [Nat.add_comm]

/-- Pinning the first two legs of a member to a constant label gives a member. -/
theorem pinned_mem_of_isConst {n : ℕ} {f : Tensor e} (hf : f ∈ C.mem (n + 2)) {c : Cube e}
    (hc : IsConst group c) : pinned c f ∈ C.mem (n + 1) := by
  obtain ⟨bits, rfl⟩ := exists_constLabel_of_isConst hc
  exact C.pin_mem hf bits

end PlaneClass

/-- The pin at the first leg, as a list identity: the second label is
translated by the pin. -/
theorem walshL_pinned' (c b : Cube e) (bs : List (Cube e)) (f : Tensor e) :
    walshL (c :: b :: bs) f = walshL (cadd c b :: bs) (pinned c f) := by
  have hp : ∀ (y : Cube e) (l : List (Cube e)),
      pinned c f (y :: l) = ∑ x, (chr c y * chr c x) * f (x :: y :: l) := fun y l => by
    simp [pinned, pinMatrix, chr]
  rw [walshL_cons (cadd c b)]
  simp only [hp, walshL_sum, walshL_mul_left, walshL_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hx : chr (cadd c b) x * chr c x = chr b x := by
    rw [chr_mul_chr, cadd_comm c b, cadd_assoc, cadd_self, cadd_cube0]
  linear_combination (-(chr c y) * (walshL bs fun l => f (y :: x :: l))) * hx

namespace PlaneClass

/-- **Pinning an interval of legs** at constant labels (Section 27): what
remains is a member of the class, and the label of the next leg is
translated by the sum of the pins. -/
theorem pinPrefix : ∀ (cs : List (Cube e)) {k : ℕ} {f : Tensor e},
    f ∈ C.mem (cs.length + 1 + k) → (∀ c ∈ cs, IsConst group c) →
    ∃ g ∈ C.mem (1 + k), ∀ (b : Cube e) (bs : List (Cube e)),
      walshL (cs ++ b :: bs) f = walshL (cadd (listSum cs) b :: bs) g
  | [], k, f, hf, _ => ⟨f, C.mem_of_eq hf (by simp), fun b bs => by simp⟩
  | [c], k, f, hf, hc => by
    refine ⟨pinned c f, C.mem_of_eq (C.pinned_mem_of_isConst (n := k)
      (C.mem_of_eq hf (n' := k + 2) (by simp; omega)) (hc c (by simp))) (by omega), fun b bs => ?_⟩
    simpa using walshL_pinned' c b bs f
  | c :: c' :: cs, k, f, hf, hc => by
    have hp := C.pinned_mem_of_isConst (n := cs.length + 1 + k)
      (C.mem_of_eq hf (n' := cs.length + 1 + k + 2) (by simp; omega)) (hc c (by simp))
    obtain ⟨g, hg, hfg⟩ := pinPrefix (cadd c c' :: cs) (k := k)
      (C.mem_of_eq hp (n' := (cadd c c' :: cs).length + 1 + k) (by simp; omega))
      (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact isConst_cadd (hc c (by simp)) (hc c' (by simp))
        · exact hc d (by simp [hd]))
    refine ⟨g, hg, fun b bs => ?_⟩
    have := walshL_pinned' c c' (cs ++ b :: bs) f
    simp only [List.cons_append] at this ⊢
    rw [this, ← List.cons_append, hfg]
    simp [cadd_assoc]
termination_by cs => cs.length

/-- **(Section 27), one free leg at the end.** -/
theorem lastLeg_unique (cs : List (Cube e)) {f : Tensor e} (hf : f ∈ C.mem (cs.length + 1))
    (hc : ∀ c ∈ cs, IsConst group c) :
    ∃ a0, IsConst group a0 ∧ ∀ a, walshL (cs ++ [a]) f ≠ 0 → a = a0 := by
  obtain ⟨g, hg, hfg⟩ := C.pinPrefix cs (k := 0) (C.mem_of_eq hf rfl) hc
  have hg1 : g ∈ C.mem 1 := C.mem_of_eq hg rfl
  by_cases hz : ∃ x : Fin 1 → Cube e, g (List.ofFn x) ≠ 0
  · obtain ⟨bits, hb⟩ := C.unary_walsh_support hg1 hz
    refine ⟨cadd (listSum cs) (constLabel group bits),
      isConst_cadd (isConst_listSum hc) (isConst_constLabel group bits), fun a ha => ?_⟩
    rw [hfg a [], walshL_one] at ha
    have := hb _ ha
    rw [← this]
    simp
  · push Not at hz
    refine ⟨cube0, isConst_cube0 group, fun a ha => absurd ?_ ha⟩
    rw [hfg a []]
    refine walshL_eq_zero _ fun l hl => ?_
    obtain ⟨x, rfl⟩ : ∃ x, l = [x] := by
      match l, hl with
      | [x], _ => exact ⟨x, rfl⟩
    simpa using hz (fun _ => x)

/-- **(Lemma 27.3), pinned-slice uniqueness.** With every leg but one pinned
at constant labels, at most one label of the remaining leg gives a
nonzero value, and that label is constant. -/
theorem leg_unique_core (pre post : List (Cube e)) {f : Tensor e}
    (hf : f ∈ C.mem (pre.length + 1 + post.length))
    (hc : ∀ c ∈ pre ++ post, IsConst group c) :
    ∃ a0, IsConst group a0 ∧ ∀ a, walshL (pre ++ a :: post) f ≠ 0 → a = a0 := by
  have hrot := C.rotateN hf post.length
  obtain ⟨a0, ha0, h⟩ := C.lastLeg_unique (post ++ pre)
    (C.mem_of_eq hrot (by simp; omega)) (fun c hc' => hc c (by
      rcases List.mem_append.mp hc' with h | h <;> simp [h]))
  refine ⟨a0, ha0, fun a ha => h a ?_⟩
  have e1 : pre ++ a :: post = (pre ++ [a]) ++ post := by simp
  rw [e1, walshL_rotate] at ha
  simpa using ha

end PlaneClass

/-! ### Tied frame edges -/

/-- The Fourier transform of a tied edge is diagonal with entries `2 ^ e` times its tied weights. -/
theorem binaryFourier_tiedEdge (w : G → Bool → ℂ) :
    binaryFourier (tiedEdge group w) =
      Matrix.diagonal fun a => (2 : ℂ) ^ e * tiedWeight group w a := by
  ext a b
  rw [binaryFourier_apply, Fintype.sum_prod_type]
  change ((2 : ℂ) ^ e)⁻¹ * _ = _
  have hsum : (∑ x : Cube e, ∑ y : Cube e, booleanCharacter a x * booleanCharacter b y *
      tiedEdge group w x y) = ∑ c, tiedWeight group w c *
        ((∑ x, chr a x * chr c x) * ∑ y, chr b y * chr c y) := by
    have hc : ∀ c : Cube e, tiedWeight group w c * ((∑ x, chr a x * chr c x) *
        ∑ y, chr b y * chr c y) = ∑ x, ∑ y, tiedWeight group w c *
          ((chr a x * chr c x) * (chr b y * chr c y)) := fun c => by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun c _ => hc c]
    simp only [tiedEdge, Matrix.of_apply, Finset.mul_sum]
    rw [sum_comm3]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    simp only [chr]
    ring
  rw [hsum]
  simp only [sum_chr_mul_chr]
  have h2 : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc])
      (by simp)]
    simp only [↓reduceIte]
    field_simp
  · rw [Matrix.diagonal_apply_ne _ hab]
    rw [Finset.sum_eq_zero fun c _ => ?_, mul_zero]
    by_cases hac : a = c
    · subst hac; simp [Ne.symm hab]
    · simp [hac]

namespace PlaneClass

/-- The plane four-leg gadget `[q = r][s = p] E(q, s)`: two through
wires joined by the edge `E`. -/
theorem wires_mem (E : CubeMatrix e ℂ) (hE : ofBinary E ∈ C.mem 2) :
    (fun l => (if l.getD 1 cube0 = l.getD 2 cube0 ∧ l.getD 3 cube0 = l.getD 0 cube0 then
      E (l.getD 1 cube0) (l.getD 3 cube0) else 0)) ∈ C.mem 4 := by
  classical
  have hT := C.juxt C.equality (C.juxt hE C.equality)
  have h1 := C.contract (m := 2) (k := 4) (C.mem_of_eq hT (n' := 2 + 2 + 4) (by omega))
  have h2 := C.contract (m := 2) (k := 2) (C.mem_of_eq h1 (n' := 2 + 2 + 2) (by omega))
  have h3 := C.rotate (C.mem_of_eq h2 (n' := 4) (by omega))
  refine C.congr h3 fun l hl => ?_
  match l, hl with
  | [p, q, r, s], _ =>
    simp only [List.rotate_cons_succ, List.rotate_zero, List.take, List.drop, List.cons_append,
      List.nil_append, List.getD_cons_zero, List.getD_cons_succ, eq3, ofBinary]
    by_cases h : q = r ∧ s = p
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single s, Finset.sum_eq_single q]
      · simp
      · intro z1 _ hz1
        simp [Ne.symm hz1]
      · simp
      · intro z _ hz
        refine Finset.sum_eq_zero fun z1 _ => ?_
        simp [hz]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z1 _ => ?_
      by_cases hz : q = r ∧ r = z1
      · by_cases hw : z = s ∧ s = p
        · exact absurd ⟨hz.1, hw.2⟩ h
        · simp [hw]
      · simp [hz]

/-- Taking as many entries as the length of a prefix returns the prefix. -/
theorem take_len {α : Type} {l : List α} {n : ℕ} (hl : l.length = n) (X : List α) :
    (l ++ X).take n = l := List.take_left' hl

/-- Dropping as many entries as the length of a prefix returns the rest. -/
theorem drop_len {α : Type} {l : List α} {n : ℕ} (hl : l.length = n) (X : List α) :
    (l ++ X).drop n = X := List.drop_left' hl

/-- Taking one more entry than the length of a prefix gives the prefix with the next entry. -/
theorem take_len1 {α : Type} {l : List α} {n : ℕ} (hl : l.length = n) (a : α) (X : List α) :
    (l ++ a :: X).take (n + 1) = l ++ [a] := by
  rw [show l ++ a :: X = (l ++ [a]) ++ X by simp]
  exact List.take_left' (by simp [hl])

/-- Dropping one more entry than the length of a prefix gives the rest after the next entry. -/
theorem drop_len1 {α : Type} {l : List α} {n : ℕ} (hl : l.length = n) (a : α) (X : List α) :
    (l ++ a :: X).drop (n + 1) = X := by
  rw [show l ++ a :: X = (l ++ [a]) ++ X by simp]
  exact List.drop_left' (by simp [hl])

/-- Taking two more entries than the length of a prefix gives the prefix with the next two entries. -/
theorem take_len2 {α : Type} {l : List α} {n : ℕ} (hl : l.length = n) (a b : α) (X : List α) :
    (l ++ a :: b :: X).take (n + 2) = l ++ [a, b] := by
  rw [show l ++ a :: b :: X = (l ++ [a, b]) ++ X by simp]
  exact List.take_left' (by simp [hl])

/-- Dropping two more entries than the length of a prefix gives the rest after the next two
    entries. -/
theorem drop_len2 {α : Type} {l : List α} {n : ℕ} (hl : l.length = n) (a b : α) (X : List α) :
    (l ++ a :: b :: X).drop (n + 2) = X := by
  rw [show l ++ a :: b :: X = (l ++ [a, b]) ++ X by simp]
  exact List.drop_left' (by simp [hl])

/-- **A frame edge drawn between the last two legs.** -/
theorem schur_last (E : CubeMatrix e ℂ) (hE : ofBinary E ∈ C.mem 2) {n : ℕ} {f : Tensor e}
    (hf : f ∈ C.mem (n + 2)) :
    ∃ g ∈ C.mem (n + 2), ∀ (l : List (Cube e)) (c d : Cube e), l.length = n →
      g (l ++ [c, d]) = f (l ++ [c, d]) * E c d := by
  classical
  have hW := C.wires_mem E hE
  have hT := C.juxt hf hW
  have h1 := C.contract (m := n + 1) (k := 3) (C.mem_of_eq hT (n' := n + 1 + 2 + 3) (by omega))
  have h2 := C.contract (m := n) (k := 2) (C.mem_of_eq h1 (n' := n + 2 + 2) (by omega))
  refine ⟨_, C.mem_of_eq h2 (by omega), fun l c d hl => ?_⟩
  simp only [take_len hl, drop_len hl, take_len1 hl, drop_len1 hl]
  have e3 : ∀ w z : Cube e, l ++ [w] ++ z :: z :: [w, c, d] = l ++ w :: z :: [z, w, c, d] :=
    fun w z => by simp
  simp only [e3, take_len2 hl, drop_len2 hl, List.getD_cons_zero, List.getD_cons_succ]
  rw [Finset.sum_eq_single c, Finset.sum_eq_single d]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp
  · intro w _ hw
    exact Finset.sum_eq_zero fun z _ => by simp [hw]
  · simp

/-- The Walsh transform of a binary at `[a, b]` is the double character sum. -/
theorem walshL_pair (a b : Cube e) (F : Tensor e) :
    walshL [a, b] F = ∑ x, ∑ y, chr a x * chr b y * F [x, y] := by
  simp only [walshL_cons, walshL_nil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The two-leg Walsh effect of a tied edge. -/
theorem walshL_pair_tiedEdge (w : G → Bool → ℂ) (a b : Cube e) (F : Tensor e) :
    (∑ x, ∑ y, chr a x * chr b y * (F [x, y] * tiedEdge group w x y)) =
      ∑ c, tiedWeight group w c * walshL [cadd a c, cadd b c] F := by
  simp only [walshL_pair, tiedEdge, Matrix.of_apply, Finset.mul_sum]
  rw [sum_comm3]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  rw [← chr_mul_chr a c x, ← chr_mul_chr b c y]
  ring

/-- **(for Lemma 27.4): a tied frame edge between two adjacent legs**, and its
Walsh effect: the two labels are translated together, weighted by the
tied eigenvalues. -/
theorem schurAt (w : G → Bool → ℂ) (hw : ∀ g t, w g t ∈ C.coeff) (j k : ℕ) {f : Tensor e}
    (hf : f ∈ C.mem (j + 2 + k)) :
    ∃ g ∈ C.mem (j + 2 + k), ∀ (pre post : List (Cube e)) (a b : Cube e),
      pre.length = j → post.length = k →
      walshL (pre ++ a :: b :: post) g =
        ∑ c, tiedWeight group w c * walshL (pre ++ cadd a c :: cadd b c :: post) f := by
  have h1 := C.rotateN hf k
  obtain ⟨g1, hg1, hval⟩ := C.schur_last (tiedEdge group w)
    (C.tied w hw) (n := k + j) (C.mem_of_eq h1 (by omega))
  have h2 := C.rotateN hg1 (j + 2)
  refine ⟨_, C.mem_of_eq h2 (by omega), fun pre post a b hpre hpost => ?_⟩
  subst hpre hpost
  have e1 : ∀ a' b' : Cube e, pre ++ a' :: b' :: post = (pre ++ [a', b']) ++ post := fun _ _ => by
    simp
  have e2 : ∀ a' b' : Cube e, post ++ (pre ++ [a', b']) = (post ++ pre) ++ [a', b'] :=
    fun _ _ => by simp
  rw [e1, walshL_rotate]
  have step : walshL (post ++ (pre ++ [a, b]))
      (fun l => (fun l => g1 (l.rotate (pre.length + 2))) (l.rotate post.length)) =
      walshL (post ++ (pre ++ [a, b])) g1 := by
    refine walshL_congr _ fun l hl => ?_
    simp only [List.rotate_rotate]
    rw [show post.length + (pre.length + 2) = l.length by simp [hl], List.rotate_length]
  first | rw [step, e2, walshL_append] | (rw [step]; dsimp only; rw [e2, walshL_append])
  have hR : ∀ c : Cube e, walshL (pre ++ cadd a c :: cadd b c :: post) f =
      walshL (post ++ pre) (fun l => walshL [cadd a c, cadd b c]
        (fun l' => f ((l ++ l').rotate post.length))) := fun c => by
    rw [e1, walshL_rotate, e2, walshL_append]
  simp only [hR]
  have hRHS : (∑ c, tiedWeight group w c * walshL (post ++ pre) (fun l =>
      walshL [cadd a c, cadd b c] (fun l' => f ((l ++ l').rotate post.length)))) =
      walshL (post ++ pre) (fun l => ∑ c, tiedWeight group w c *
        walshL [cadd a c, cadd b c] (fun l' => f ((l ++ l').rotate post.length))) := by
    rw [walshL_sum]
    simp only [walshL_mul_left]
  rw [hRHS]
  refine walshL_congr _ fun l hl => ?_
  rw [walshL_pair, ← walshL_pair_tiedEdge]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hval l x y (by simp at hl; omega)]

end PlaneClass

end SymPlGH.Hardness.Sorted.Cycles
