module

public import SymPlGH.Hardness.Sorted.CyclesSlices
public import Mathlib.Algebra.Polynomial.Roots

/-!
# (Section 27): normalization and two-leg slices

Section 27 and Lemma 27.5 (the normalization and the two-leg slices), on the
plane-closed class `PlaneClass`.

* `PlaneClass.mul_first`, `PlaneClass.unary_char`,
  `PlaneClass.translate_first`: the fan gives the unary `χ_p` for the sum
  `p` of the labels of a nonzero diagonal entry, and multiplying the
  first leg by it translates the first label by `p`.
* `pairAdd j c`: the label `c` added at the adjacent legs `j, j+1`;
  `PlaneClass.pairOp`: the edge `1 + t(-1)^{x+y}` on the bits of one
  group between those legs acts as `I + t X_j X_{j+1}` on each bit of
  the group (`opW`).
* `exists_generic_t`: off a finite set of `t` the new support contains
  the old support and its translate by the pair flip.
* `PlaneClass.normalize`: every nonzero member `f` of arity `N ≥ 1`
  gives a member `Q`, related to `f` by a translation of the first label
  and finitely many invertible pair operations, whose diagonal is nonzero
  exactly on the even tuples of constant labels, with value one at the
  zero tuple.
* `PlaneClass.twoLeg`: the two-leg slices of such a `Q`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open scoped ComplexConjugate
open PlaneClass

variable {e : ℕ} {G : Type}
variable {group : Fin e → G} (C : PlaneClass group)

namespace PlaneClass

/-- **Multiplying the first leg by a unary.** -/
theorem mul_first {n : ℕ} {u f : Tensor e} (hu : u ∈ C.mem 1) (hf : f ∈ C.mem (n + 1)) :
    (fun l => u [l.getD 0 cube0] * f l) ∈ C.mem (n + 1) := by
  classical
  have hT := C.juxt (C.juxt hu C.equality) hf
  have h1 := C.contract (m := 0) (k := 2 + (n + 1))
    (C.mem_of_eq hT (n' := 0 + 2 + (2 + (n + 1))) (by omega))
  have h2 := C.contract (m := 1) (k := n) (C.mem_of_eq h1 (n' := 1 + 2 + n) (by omega))
  refine C.congr (C.mem_of_eq h2 (by omega)) fun L hL => ?_
  match L, hL with
  | y :: rest, _ =>
    simp only [List.take_succ_cons, List.drop_succ_cons,
      List.nil_append, List.cons_append, List.getD_cons_zero, eq3, List.getD_cons_succ,
      show (1 + 3 : ℕ) = 4 from rfl, List.take, List.drop]
    rw [Finset.sum_eq_single y, Finset.sum_eq_single y]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
    · intro w _ hw
      exact Finset.sum_eq_zero fun z _ => by simp [Ne.symm hw]
    · simp

end PlaneClass

namespace PlaneClass

/-- **The unary `χ_p`** (Section 27, the normalization): a nonzero entry at
constant labels `cs ++ [a]` gives the character of the sum of its
labels. -/
theorem unary_char (cs : List (Cube e)) (a : Cube e) {f : Tensor e}
    (hf : f ∈ C.mem (cs.length + 1)) (hc : ∀ c ∈ cs, IsConst group c)
    (hnz : walshL (cs ++ [a]) f ≠ 0) :
    (fun l => chr (listSum (cs ++ [a])) (l.getD 0 cube0)) ∈ C.mem 1 := by
  obtain ⟨g, hg, hfg⟩ := C.pinPrefix cs (k := 0) (C.mem_of_eq hf rfl) hc
  have hg1 : g ∈ C.mem (0 + 1) := C.mem_of_eq hg rfl
  obtain ⟨a0, -, huniq⟩ := C.lastLeg_unique [] hg1 (by simp)
  set p := cadd (listSum cs) a with hp
  have hpnz : walshL [p] g ≠ 0 := by rw [← hfg a []]; exact hnz
  have hzero : ∀ b, b ≠ p → walshL [b] g = 0 := fun b hb => by
    by_contra h
    exact hb ((huniq b h).trans (huniq p hpnz).symm)
  have hinv : ∀ y, walshL [p] g * chr p y = (2 : ℂ) ^ e * g [y] := fun y => by
    rw [← unary_inversion, Finset.sum_eq_single p (fun b _ hb => by simp [hzero b hb]) (by simp)]
  have hsum : listSum (cs ++ [a]) = p := by simp [listSum_append, hp]
  have hcoef : (2 : ℂ) ^ e / walshL [p] g ∈ C.coeff :=
    C.coeff.div_mem (C.coeff.pow_mem (by exact_mod_cast natCast_mem C.coeff 2) e)
      (walshL_mem C.coeff [p] (C.val hg1))
  refine C.congr (C.smul ((2 : ℂ) ^ e / walshL [p] g) hcoef hg1) fun l hl => ?_
  match l, hl with
  | [y], _ =>
    simp only [List.getD_cons_zero, hsum]
    rw [div_mul_eq_mul_div, ← hinv y]
    field_simp

/-- **Translating the first label** by a constant label `p` whose
character is available. -/
theorem translate_first {n : ℕ} (p : Cube e)
    (hp : (fun l => chr p (l.getD 0 cube0)) ∈ C.mem 1) {f : Tensor e} (hf : f ∈ C.mem (n + 1)) :
    ∃ g ∈ C.mem (n + 1), ∀ (b : Cube e) (bs : List (Cube e)),
      walshL (b :: bs) g = walshL (cadd b p :: bs) f := by
  refine ⟨_, C.mul_first hp hf, fun b bs => ?_⟩
  rw [walshL_cons, walshL_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [List.getD_cons_zero]
  rw [walshL_mul_left, ← chr_mul_chr]
  ring

end PlaneClass

/-! ### Pair operations -/

/-- The label `c` added at the two adjacent legs `j, j + 1`. -/
def pairAdd (j : ℕ) (c : Cube e) (as : List (Cube e)) : List (Cube e) :=
  as.take j ++ match as.drop j with
    | a :: b :: post => cadd a c :: cadd b c :: post
    | other => other

/-- Adding `c` to the pair at position `j` changes exactly those two entries. -/
theorem pairAdd_split (c : Cube e) {pre : List (Cube e)} {j : ℕ} (hpre : pre.length = j)
    (a b : Cube e) (post : List (Cube e)) :
    pairAdd j c (pre ++ a :: b :: post) = pre ++ cadd a c :: cadd b c :: post := by
  simp [pairAdd, take_len hpre, drop_len hpre]

/-- A list of length `j + 2 + k` splits as `pre ++ a :: b :: post` with `pre` of length `j` and
    `post` of length `k`. -/
theorem exists_split {as : List (Cube e)} {j k : ℕ} (h : as.length = j + 2 + k) :
    ∃ (pre : List (Cube e)) (a b : Cube e) (post : List (Cube e)),
      as = pre ++ a :: b :: post ∧ pre.length = j ∧ post.length = k := by
  have hd : (as.drop j).length = k + 2 := by simp [h]; omega
  obtain ⟨a, b, post, hab⟩ : ∃ a b post, as.drop j = a :: b :: post := by
    match hm : as.drop j, hd with
    | a :: b :: post, _ => exact ⟨a, b, post, rfl⟩
  refine ⟨as.take j, a, b, post, ?_, by simp [h]; omega, ?_⟩
  · rw [← hab, List.take_append_drop]
  · have := congrArg List.length hab
    simp [h] at this
    omega

/-- Adding to a pair preserves the length of the list. -/
theorem length_pairAdd (j : ℕ) (c : Cube e) (as : List (Cube e)) (h : j + 2 ≤ as.length) :
    (pairAdd j c as).length = as.length := by
  obtain ⟨pre, a, b, post, rfl, hpre, -⟩ := exists_split (j := j) (k := as.length - (j + 2))
    (as := as) (by omega)
  rw [pairAdd_split c hpre]
  simp

/-- Adding the same label to a pair preserves the sum of the list. -/
theorem listSum_pairAdd (j : ℕ) (c : Cube e) (as : List (Cube e)) (h : j + 2 ≤ as.length) :
    listSum (pairAdd j c as) = listSum as := by
  obtain ⟨pre, a, b, post, rfl, hpre, -⟩ := exists_split (j := j) (k := as.length - (j + 2))
    (as := as) (by omega)
  rw [pairAdd_split c hpre]
  simp only [listSum_append, listSum_cons]
  congr 1
  funext i
  simp only [cadd_apply]
  cases a i <;> cases b i <;> cases c i <;> simp

/-- Two pair additions at the same position combine into one. -/
theorem pairAdd_pairAdd (j : ℕ) (c c' : Cube e) (as : List (Cube e)) (h : j + 2 ≤ as.length) :
    pairAdd j c (pairAdd j c' as) = pairAdd j (cadd c' c) as := by
  obtain ⟨pre, a, b, post, rfl, hpre, -⟩ := exists_split (j := j) (k := as.length - (j + 2))
    (as := as) (by omega)
  rw [pairAdd_split c' hpre, pairAdd_split c hpre, pairAdd_split _ hpre, cadd_assoc, cadd_assoc]

/-- Adding zero to a pair leaves the list unchanged. -/
theorem pairAdd_cube0 (j : ℕ) (as : List (Cube e)) (h : j + 2 ≤ as.length) :
    pairAdd j cube0 as = as := by
  obtain ⟨pre, a, b, post, rfl, hpre, -⟩ := exists_split (j := j) (k := as.length - (j + 2))
    (as := as) (by omega)
  rw [pairAdd_split _ hpre]
  simp

/-- A pair addition at position `j + 1` acts on the tail. -/
theorem pairAdd_succ_cons (j : ℕ) (c x : Cube e) (xs : List (Cube e)) :
    pairAdd (j + 1) c (x :: xs) = x :: pairAdd j c xs := by
  simp [pairAdd]

/-- A pair addition at position zero adds to the first two entries. -/
theorem pairAdd_zero (c x y : Cube e) (rest : List (Cube e)) :
    pairAdd 0 c (x :: y :: rest) = cadd x c :: cadd y c :: rest := by
  simp [pairAdd]

open Classical in
/-- The one-bit Walsh eigenvalue weights `(1, t)` on the bits of the
group `g₀` and `(1, 0)` elsewhere: the edge `1 + t(-1)^{x+y}` on the bits
of `g₀` and constant one on the others. -/
def flipWeight (g₀ : G) (t : ℂ) : G → Bool → ℂ := fun h β => if β then (if h = g₀ then t else 0) else 1

/-- The Walsh-side pair operation `I + t X_j X_{j+1}` on every bit of
the group `g₀`. -/
def opW (group : Fin e → G) (g₀ : G) (j : ℕ) (t : ℂ) (F : List (Cube e) → ℂ) :
    List (Cube e) → ℂ :=
  fun as => ∑ c, tiedWeight group (flipWeight g₀ t) c * F (pairAdd j c as)

namespace PlaneClass

/-- **The pair operation in the class** (Section 27, the normalization). -/
theorem pairOp (g₀ : G) (t : ℂ) (ht : t ∈ C.coeff) (j k : ℕ) {f : Tensor e}
    (hf : f ∈ C.mem (j + 2 + k)) :
    ∃ g ∈ C.mem (j + 2 + k), ∀ as : List (Cube e), as.length = j + 2 + k →
      walshL as g = opW group g₀ j t (fun bs => walshL bs f) as := by
  have hw : ∀ h β, flipWeight g₀ t h β ∈ C.coeff := fun h β => by
    unfold flipWeight
    split_ifs
    · exact ht
    · exact C.coeff.zero_mem
    · exact C.coeff.one_mem
  obtain ⟨g, hg, hval⟩ := C.schurAt (flipWeight g₀ t) hw j k hf
  refine ⟨g, hg, fun as has => ?_⟩
  obtain ⟨pre, a, b, post, rfl, hpre, hpost⟩ := exists_split has
  rw [hval pre post a b hpre hpost, opW]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pairAdd_split c hpre]

end PlaneClass

/-! ### Generic choice of the parameter -/

open Classical Polynomial in
/-- The polynomial in `t` of one pair operation at one tuple. -/
def opPoly (group : Fin e → G) (g₀ : G) (j : ℕ) (F : List (Cube e) → ℂ) (as : List (Cube e)) :
    ℂ[X] :=
  ∑ c, Polynomial.C (F (pairAdd j c as)) * ∏ i, (if c i then (if group i = g₀ then X else 0) else 1)

open Classical in
/-- The indicator label of a group. -/
def groupInd (group : Fin e → G) (g₀ : G) : Cube e := fun i => decide (group i = g₀)

/-- The group indicator is a constant label. -/
theorem isConst_groupInd (group : Fin e → G) (g₀ : G) : IsConst group (groupInd group g₀) :=
  fun i j h => by simp [groupInd, h]

open Classical Polynomial in
/-- The product of `X` over the bits of a label in group `g₀` is `X ^ k` when all its bits lie in
    `g₀`, and zero otherwise. -/
theorem prod_flip_poly (g₀ : G) (c : Cube e) :
    (∏ i, (if c i then (if group i = g₀ then (X : ℂ[X]) else 0) else 1)) =
      if (∀ i, c i = true → group i = g₀) then X ^ (Finset.univ.filter fun i => c i = true).card
      else 0 := by
  classical
  split_ifs with hsub
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [Finset.prod_congr rfl (g := fun _ => (X : ℂ[X])) fun i hi => by
      simp [hsub i (Finset.mem_filter.mp hi).2]]
    rw [Finset.prod_const]
  · push Not at hsub
    obtain ⟨i, hi, hg⟩ := hsub
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hg])

open Classical Polynomial in
/-- The operation polynomial evaluated at `t` is the Walsh operation with parameter `t`. -/
theorem eval_opPoly (g₀ : G) (j : ℕ) (F : List (Cube e) → ℂ) (as : List (Cube e)) (t : ℂ) :
    (opPoly group g₀ j F as).eval t = opW group g₀ j t F as := by
  classical
  simp only [opPoly, opW, eval_finsetSum, eval_mul, eval_C, eval_prod, tiedWeight, flipWeight]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

open Classical Polynomial in
/-- The coefficient of `X ^ k` in the operation polynomial sums the pair additions of labels of
    weight `k`. -/
theorem coeff_opPoly (g₀ : G) (j : ℕ) (F : List (Cube e) → ℂ) (as : List (Cube e)) (k : ℕ) :
    (opPoly group g₀ j F as).coeff k = ∑ c ∈ Finset.univ.filter (fun c : Cube e =>
      (∀ i, c i = true → group i = g₀) ∧ (Finset.univ.filter fun i => c i = true).card = k),
        F (pairAdd j c as) := by
  classical
  simp only [opPoly, prod_flip_poly, finsetSum_coeff]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h1 h2 h2
  · rw [coeff_C_mul_X_pow]
    simp [h2.2]
  · rw [coeff_C_mul_X_pow]
    have : ¬ k = (Finset.univ.filter fun i => c i = true).card := fun h => h2 ⟨h1, h.symm⟩
    simp [this]
  · exact absurd h2.1 h1
  · simp

open Classical in
/-- A label has no set bits exactly when it is zero. -/
theorem filter_card_zero_iff (c : Cube e) :
    (Finset.univ.filter fun i => c i = true).card = 0 ↔ c = cube0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; simpa [cube0] using h (Finset.mem_univ i)
  · rintro rfl i _; simp [cube0]

open Classical Polynomial in
/-- The constant coefficient of the operation polynomial is the original value. -/
theorem coeff_zero_opPoly (g₀ : G) (j : ℕ) (F : List (Cube e) → ℂ) (as : List (Cube e))
    (h : j + 2 ≤ as.length) : (opPoly group g₀ j F as).coeff 0 = F as := by
  rw [coeff_opPoly, Finset.sum_eq_single cube0]
  · rw [pairAdd_cube0 j as h]
  · intro c hc hne
    exact absurd ((filter_card_zero_iff c).mp (Finset.mem_filter.mp hc).2.2) hne
  · intro h0
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [cube0] at hi,
      (filter_card_zero_iff _).mpr rfl⟩) h0

open Classical Polynomial in
/-- The top coefficient of the operation polynomial is the value at the pair addition of the group
    indicator. -/
theorem coeff_top_opPoly (g₀ : G) (j : ℕ) (F : List (Cube e) → ℂ) (as : List (Cube e)) :
    (opPoly group g₀ j F as).coeff (Finset.univ.filter fun i => group i = g₀).card =
      F (pairAdd j (groupInd group g₀) as) := by
  rw [coeff_opPoly, Finset.sum_eq_single (groupInd group g₀)]
  · intro c hc hne
    exfalso
    obtain ⟨hsub, hcard⟩ := (Finset.mem_filter.mp hc).2
    apply hne
    have hle : (Finset.univ.filter fun i => c i = true) ⊆ Finset.univ.filter fun i => group i = g₀ :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub i (Finset.mem_filter.mp hi).2⟩
    have heq := Finset.eq_of_subset_of_card_le hle (by rw [hcard])
    funext i
    have := congrArg (i ∈ ·) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    simp only [groupInd]
    by_cases hi : c i = true
    · simp [hi, this.mp hi]
    · have : ¬ group i = g₀ := fun h => hi (this.mpr h)
      simp only [Bool.not_eq_true] at hi
      simp [hi, this]
  · intro h0
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
      simpa [groupInd] using hi, by
        congr 1⟩) h0

/-- Every list of length `N` is the list of some tuple. -/
theorem mem_ofFn_image {N : ℕ} {as : List (Cube e)} (h : as.length = N) :
    as ∈ (Finset.univ : Finset (Fin N → Cube e)).image List.ofFn := by
  subst h
  exact Finset.mem_image.mpr ⟨as.get, Finset.mem_univ _, List.ofFn_get as⟩

open Classical Polynomial in
/-- **Generic parameter** (for Lemma 27.4): off a finite set, the operation
keeps the old support and adds its translate by the pair flip. -/
theorem exists_generic_t (g₀ : G) (N j : ℕ) (hj : j + 2 ≤ N) (F : List (Cube e) → ℂ)
    (bad : Finset ℂ) :
    ∃ m : ℕ, (m : ℂ) ∉ bad ∧ ∀ as : List (Cube e), as.length = N →
      (F as ≠ 0 ∨ F (pairAdd j (groupInd group g₀) as) ≠ 0) → opW group g₀ j m F as ≠ 0 := by
  classical
  let lists := (Finset.univ : Finset (Fin N → Cube e)).image List.ofFn
  let roots := lists.biUnion fun as => (opPoly group g₀ j F as).roots.toFinset
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset
    ((bad ∪ roots).preimage (Nat.cast : ℕ → ℂ) Nat.cast_injective.injOn)
  have ht : (m : ℂ) ∉ bad ∪ roots := fun h => hm (Finset.mem_preimage.mpr h)
  refine ⟨m, fun h => ht (Finset.mem_union_left _ h), fun as has hnz => ?_⟩
  have hP : opPoly group g₀ j F as ≠ 0 := by
    intro h0
    rcases hnz with h | h
    · apply h
      rw [← coeff_zero_opPoly g₀ j F as (by omega), h0, coeff_zero]
    · apply h
      rw [← coeff_top_opPoly g₀ j F as, h0, coeff_zero]
  rw [← eval_opPoly]
  intro h0
  apply ht
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨as, mem_ofFn_image has, ?_⟩)
  exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h0)

end SymPlGH.Hardness.Sorted.Cycles
