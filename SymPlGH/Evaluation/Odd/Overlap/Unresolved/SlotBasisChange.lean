module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PathSum
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AssemblySteps
public import SymPlGH.Util.SharedFacts

/-!
# A change of basis at every site, on lists of basis indices

See Section 15.

For a site alphabet and, at every site type, a matrix `bb t` read with natural-number indices, the
coordinates of a function of the lists of basis indices of a word in the new bases are
`lbc w f ys = ∑_{zs} ∏_i conj (bb (w_i) (zs_i) (ys_i)) f zs` (`lbc_eq_sum`), computed site by site.

* `lbc_append`: the change of basis of a concatenation is the iterated change of basis;
* `lbc_inner`: for unitary site matrices the change of basis keeps the Hermitian form;
* `lbc_ne_zero`: a nonzero new coordinate comes from a nonzero old coordinate through nonzero
  matrix entries;
* `kern_cover`: the kernel on a word is the product of the kernels on the blocks of a cover.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace SlotChange

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S : SiteAlphabet} (bb : Fin S.types → ℕ → ℕ → ℂ)

/-- The coordinates in the new bases: at a site `t` the new basis vector `b` is
`∑_a bb t a b e_a`. -/
def lbc : List (Fin S.types) → (List ℕ → ℂ) → List ℕ → ℂ
  | [], f, [] => f []
  | t :: w, f, b :: bs =>
      ∑ a : Fin (S.spin t), star (bb t a.val b) * lbc w (fun zs => f (a.val :: zs)) bs
  | [], _, _ :: _ => 0
  | _ :: _, _, [] => 0

/-- The kernel of the change of basis. -/
def kern : List (Fin S.types) → List ℕ → List ℕ → ℂ
  | [], [], [] => 1
  | t :: w, a :: as, b :: bs => star (bb t a b) * kern w as bs
  | _, _, _ => 0

/-- The basis change on the empty word at the empty list is evaluation. -/
@[simp] theorem lbc_nil_nil (f : List ℕ → ℂ) : lbc bb [] f [] = f [] := rfl

/-- The basis change on the empty word vanishes at a nonempty list. -/
@[simp] theorem lbc_nil_cons (f : List ℕ → ℂ) (b : ℕ) (bs : List ℕ) :
    lbc bb [] f (b :: bs) = 0 := rfl

/-- The basis change on a nonempty word vanishes at the empty list. -/
@[simp] theorem lbc_cons_nil (t : Fin S.types) (w : List (Fin S.types)) (f : List ℕ → ℂ) :
    lbc bb (t :: w) f [] = 0 := rfl

/-- Recursion for the basis change: a sum over the first index weighted by the conjugate basis
    coefficient. -/
theorem lbc_cons_cons (t : Fin S.types) (w : List (Fin S.types)) (f : List ℕ → ℂ) (b : ℕ)
    (bs : List ℕ) :
    lbc bb (t :: w) f (b :: bs) =
      ∑ a : Fin (S.spin t), star (bb t a.val b) * lbc bb w (fun zs => f (a.val :: zs)) bs := rfl

/-- The kernel of the basis change on `t :: w` at `a :: as` and `b :: bs` is `star (bb t a b)`
    times the kernel on `w` at `as` and `bs`. -/
theorem kern_cons_cons (t : Fin S.types) (w : List (Fin S.types)) (a b : ℕ) (as bs : List ℕ) :
    kern bb (t :: w) (a :: as) (b :: bs) = star (bb t a b) * kern bb w as bs := rfl

/-- The kernel on a nonempty word vanishes at the empty list. -/
theorem kern_cons_nil (t : Fin S.types) (w : List (Fin S.types)) (zs : List ℕ) :
    kern bb (t :: w) zs [] = 0 := by
  cases zs <;> rfl

/-- A sum over the assignments of the empty word is the value at the empty list. -/
theorem sum_validLists_nil {M : Type} [AddCommMonoid M] (F : List ℕ → M) :
    ∑ y ∈ Factor.validLists (S := S) [], F y = F [] := by
  simp [Factor.validLists, blockMarginal.validLists]

/-- **The change of basis as a sum.** -/
theorem lbc_eq_sum : ∀ (w : List (Fin S.types)) (f : List ℕ → ℂ) (ys : List ℕ),
    lbc bb w f ys = ∑ zs ∈ Factor.validLists w, kern bb w zs ys * f zs
  | [], f, [] => by rw [sum_validLists_nil]; simp [kern]
  | [], f, b :: bs => by rw [sum_validLists_nil]; simp [kern]
  | t :: w, f, [] => by simp [kern_cons_nil]
  | t :: w, f, b :: bs => by
    rw [lbc_cons_cons, sum_validLists_cons]
    rw [← Fin.sum_univ_eq_sum_range (fun c => ∑ y ∈ Factor.validLists w,
      kern bb (t :: w) (c :: y) (b :: bs) * f (c :: y))]
    apply Finset.sum_congr rfl
    intro a _
    rw [lbc_eq_sum w, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [kern_cons_cons]; ring

/-- The list basis change depends only on the values at valid assignments. -/
theorem lbc_congr (w : List (Fin S.types)) {f g : List ℕ → ℂ}
    (h : ∀ zs ∈ Factor.validLists w, f zs = g zs) (ys : List ℕ) : lbc bb w f ys = lbc bb w g ys := by
  rw [lbc_eq_sum, lbc_eq_sum]
  exact Finset.sum_congr rfl fun zs hz => by rw [h zs hz]

/-- The list basis change is linear: scalars on the left. -/
theorem lbc_mul_left (w : List (Fin S.types)) (c : ℂ) (f : List ℕ → ℂ) (ys : List ℕ) :
    lbc bb w (fun zs => c * f zs) ys = c * lbc bb w f ys := by
  rw [lbc_eq_sum, lbc_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The list basis change is linear: scalars on the right. -/
theorem lbc_mul_right (w : List (Fin S.types)) (c : ℂ) (f : List ℕ → ℂ) (ys : List ℕ) :
    lbc bb w (fun zs => f zs * c) ys = lbc bb w f ys * c := by
  rw [lbc_eq_sum, lbc_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The list basis change of zero is zero. -/
theorem lbc_zero (w : List (Fin S.types)) (ys : List ℕ) : lbc bb w (fun _ => 0) ys = 0 := by
  rw [lbc_eq_sum]; simp

/-- The list basis change is additive over finite sums. -/
theorem lbc_finsetSum {ι : Type} (s : Finset ι) (w : List (Fin S.types)) (F : ι → List ℕ → ℂ)
    (ys : List ℕ) : lbc bb w (fun zs => ∑ i ∈ s, F i zs) ys = ∑ i ∈ s, lbc bb w (F i) ys := by
  simp only [lbc_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The change of basis of a concatenation.** -/
theorem lbc_append : ∀ (w₁ w₂ : List (Fin S.types)) (f : List ℕ → ℂ) (ys : List ℕ),
    lbc bb (w₁ ++ w₂) f ys =
      lbc bb w₁ (fun z₁ => lbc bb w₂ (fun z₂ => f (z₁ ++ z₂)) (ys.drop w₁.length))
        (ys.take w₁.length)
  | [], w₂, f, ys => by simp
  | t :: w₁, w₂, f, [] => by simp
  | t :: w₁, w₂, f, b :: bs => by
    rw [List.cons_append, lbc_cons_cons, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, lbc_cons_cons]
    apply Finset.sum_congr rfl
    intro a _
    rw [lbc_append w₁ w₂]
    rfl

/-! ## Unitarity -/

/-- Expanding a sum of products of two linear combinations by the Gram of the coefficients. -/
theorem sum_star_mul_sum {α β γ : Type} [Fintype α] [Fintype β] (s : Finset γ) (c : α → β → ℂ)
    (F G : α → γ → ℂ) :
    ∑ b : β, ∑ y ∈ s, star (∑ a, c a b * F a y) * (∑ a', c a' b * G a' y) =
      ∑ a, ∑ a', (∑ b, star (c a b) * c a' b) * ∑ y ∈ s, star (F a y) * G a' y := by
  have h1 : ∀ b y, star (∑ a, c a b * F a y) * (∑ a', c a' b * G a' y) =
      ∑ a, ∑ a', star (c a b) * c a' b * (star (F a y) * G a' y) := by
    intro b y
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [star_mul']; ring
  simp only [h1, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ b : β, ∑ a, ∑ y ∈ s, ∑ a', star (c a b) * c a' b * (star (F a y) * G a' y) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : β, ∑ a, ∑ a', ∑ y ∈ s, star (c a b) * c a' b * (star (F a y) * G a' y) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b : β, ∑ a', ∑ y ∈ s, star (c a b) * c a' b * (star (F a y) * G a' y) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun a' _ => Finset.sum_comm)

/-- The site matrices have orthonormal rows. -/
def RowUnitary : Prop :=
  ∀ t (a a' : Fin (S.spin t)),
    ∑ b : Fin (S.spin t), bb t a.val b.val * star (bb t a'.val b.val) = if a = a' then 1 else 0

/-- **The change of basis keeps the Hermitian form.** -/
theorem lbc_inner (hu : RowUnitary bb) : ∀ (w : List (Fin S.types)) (f g : List ℕ → ℂ),
    ∑ ys ∈ Factor.validLists w, star (lbc bb w f ys) * lbc bb w g ys =
      ∑ zs ∈ Factor.validLists w, star (f zs) * g zs
  | [], f, g => by rw [sum_validLists_nil, sum_validLists_nil]; rfl
  | t :: w, f, g => by
    rw [sum_validLists_cons, sum_validLists_cons]
    rw [← Fin.sum_univ_eq_sum_range (fun c => ∑ y ∈ Factor.validLists w,
      star (lbc bb (t :: w) f (c :: y)) * lbc bb (t :: w) g (c :: y))]
    rw [← Fin.sum_univ_eq_sum_range (fun c => ∑ y ∈ Factor.validLists w,
      star (f (c :: y)) * g (c :: y))]
    simp only [lbc_cons_cons]
    refine (sum_star_mul_sum (Factor.validLists w)
      (fun (a b : Fin (S.spin t)) => star (bb t a.val b.val))
      (fun a y => lbc bb w (fun zs => f (a.val :: zs)) y)
      (fun a y => lbc bb w (fun zs => g (a.val :: zs)) y)).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    simp only [star_star, hu t a, lbc_inner hu w, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-! ## Nonzero coordinates -/

/-- A nonzero kernel entry has a valid second index list. -/
theorem kern_ne_zero_valid (hb : ∀ t a b, bb t a b ≠ 0 → b < S.spin t) :
    ∀ (w : List (Fin S.types)) (zs ys : List ℕ), kern bb w zs ys ≠ 0 → ys ∈ Factor.validLists w
  | [], [], [], _ => by simp [Factor.validLists, blockMarginal.validLists]
  | t :: w, a :: as, b :: bs, h => by
    rw [kern_cons_cons] at h
    have h1 : bb t a b ≠ 0 := fun h0 => h (by simp [h0])
    have h2 : kern bb w as bs ≠ 0 := fun h0 => h (by simp [h0])
    have hv : Factor.validLists (t :: w) =
        (Finset.range (S.spin t) ×ˢ Factor.validLists w).image fun p => p.1 :: p.2 := rfl
    rw [hv]
    exact Finset.mem_image.mpr ⟨(b, bs), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hb t a b h1), kern_ne_zero_valid hb w as bs h2⟩, rfl⟩
  | [], [], _ :: _, h => absurd rfl h
  | [], _ :: _, _, h => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | _ :: _, _ :: _, [], h => absurd rfl h

/-- A nonzero basis-change kernel matches the parity patterns of its arguments. -/
theorem kern_ne_zero_zip (P Q : Fin S.types → ℕ → ZMod 2)
    (hpq : ∀ t a b, bb t a b ≠ 0 → P t a = Q t b) :
    ∀ (w : List (Fin S.types)) (zs ys : List ℕ), kern bb w zs ys ≠ 0 →
      List.zipWith P w zs = List.zipWith Q w ys
  | [], [], [], _ => rfl
  | t :: w, a :: as, b :: bs, h => by
    rw [kern_cons_cons] at h
    have h1 : bb t a b ≠ 0 := fun h0 => h (by simp [h0])
    have h2 : kern bb w as bs ≠ 0 := fun h0 => h (by simp [h0])
    simp only [List.zipWith_cons_cons, hpq t a b h1, kern_ne_zero_zip P Q hpq w as bs h2]
  | [], [], _ :: _, h => absurd rfl h
  | [], _ :: _, _, h => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | _ :: _, _ :: _, [], h => absurd rfl h

/-- **A nonzero new coordinate** comes from a nonzero old coordinate. -/
theorem lbc_ne_zero {w : List (Fin S.types)} {f : List ℕ → ℂ} {ys : List ℕ}
    (h : lbc bb w f ys ≠ 0) :
    ∃ zs ∈ Factor.validLists w, kern bb w zs ys ≠ 0 ∧ f zs ≠ 0 := by
  rw [lbc_eq_sum] at h
  obtain ⟨zs, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨zs, hz, fun h0 => hne (by simp [h0]), fun h0 => hne (by simp [h0])⟩

/-- The list basis change vanishes off the valid assignments. -/
theorem lbc_eq_zero_of_not_mem (hb : ∀ t a b, bb t a b ≠ 0 → b < S.spin t)
    {w : List (Fin S.types)} (f : List ℕ → ℂ) {ys : List ℕ} (hy : ys ∉ Factor.validLists w) :
    lbc bb w f ys = 0 := by
  by_contra h
  obtain ⟨zs, -, hk, -⟩ := lbc_ne_zero bb h
  exact hy (kern_ne_zero_valid bb hb w zs ys hk)

/-! ## Algebraic numbers -/

/-- The conjugate of an algebraic number is algebraic. -/
alias alg_star := SymPlGH.Shared.isAlgebraic_star

/-- Finite sums of algebraic numbers are algebraic. -/
theorem alg_finsetSum {ι : Type} (s : Finset ι) (F : ι → ℂ) (h : ∀ i ∈ s, IsAlgebraic ℚ (F i)) :
    IsAlgebraic ℚ (∑ i ∈ s, F i) := by
  rw [← mem_algebraicClosure_iff]
  exact Subalgebra.sum_mem _ fun i hi => mem_algebraicClosure_iff.mpr (h i hi)

/-- The kernel entries are algebraic when the basis coefficients are. -/
theorem kern_alg (ha : ∀ t a b, IsAlgebraic ℚ (bb t a b)) :
    ∀ (w : List (Fin S.types)) (zs ys : List ℕ), IsAlgebraic ℚ (kern bb w zs ys)
  | [], [], [] => isAlgebraic_one
  | t :: w, a :: as, b :: bs => (alg_star (ha t a b)).mul (kern_alg ha w as bs)
  | [], [], _ :: _ => isAlgebraic_zero
  | [], _ :: _, _ => isAlgebraic_zero
  | _ :: _, [], _ => isAlgebraic_zero
  | _ :: _, _ :: _, [] => isAlgebraic_zero

/-- With algebraic kernels and values, the list basis change is algebraic. -/
theorem lbc_alg (ha : ∀ t a b, IsAlgebraic ℚ (bb t a b)) (w : List (Fin S.types))
    {f : List ℕ → ℂ} (hf : ∀ zs ∈ Factor.validLists w, IsAlgebraic ℚ (f zs)) (ys : List ℕ) :
    IsAlgebraic ℚ (lbc bb w f ys) := by
  rw [lbc_eq_sum]
  exact alg_finsetSum _ _ fun zs hz => (kern_alg bb ha w zs ys).mul (hf zs hz)

/-! ## The kernel over the blocks of a cover -/

/-- The kernel factor at a position of a word, between two assignments. -/
def kernAt {w : List (Fin S.types)} (y x : Assignment w) (p : ℕ) : ℂ :=
  if h : p < w.length then star (bb w[p] (y ⟨p, h⟩).val (x ⟨p, h⟩).val) else 1

/-- The kernel on fitting positions is the product of the site kernels. -/
theorem kern_fits {w : List (Fin S.types)} (y x : Assignment w) :
    ∀ (ps : List ℕ) (s : List (Fin S.types)), ps.map (fun p => w[p]?) = s.map some →
      kern bb s (ps.map (letterAt y)) (ps.map (letterAt x)) = (ps.map (kernAt bb y x)).prod
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, t :: s, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hrest⟩ := h
    have hpl : p < w.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hp
      exact absurd hp (by simp)
    have ht : w[p] = t := by
      rw [List.getElem?_eq_getElem hpl] at hp
      exact Option.some.inj hp
    rw [List.map_cons, List.map_cons, kern_cons_cons, List.map_cons, List.prod_cons,
      kern_fits y x ps s hrest]
    congr 1
    subst ht
    simp [kernAt, letterAt, hpl]

/-- A product over the positions of the blocks is the product over the blocks. -/
theorem prod_positions {m : ℕ} (F : ℕ → ℂ) :
    ∀ bl : List (Block m), ((positions bl).map F).prod = (bl.map fun β => (β.2.map F).prod).prod
  | [] => rfl
  | β :: bl => by
    simp only [positions, List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons] at *
    exact congrArg _ (prod_positions F bl)

/-- Reading a word along its range gives the word. -/
theorem range_map_getElem? (w : List (Fin S.types)) :
    (List.range w.length).map (fun p => w[p]?) = w.map some := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    exact List.getElem?_eq_getElem h1

/-- Reading an assignment along its range gives its letters. -/
theorem range_map_letterAt {w : List (Fin S.types)} (x : Assignment w) :
    (List.range w.length).map (letterAt x) = lettersOf x := by
  apply List.ext_getElem
  · simp [lettersOf]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [lettersOf, letterAt, List.getElem_map, List.getElem_ofFn, List.getElem_range, h1,
      ↓reduceDIte]
    exact congrArg (fun j : Fin w.length => (x j).val) (Fin.ext (List.getElem_range _))

/-- **The kernel over a cover**: the kernel of the whole word is the product of the kernels of
the blocks. -/
theorem kern_cover {S' : SiteAlphabet} (bb : Fin S'.types → ℕ → ℕ → ℂ)
    {w : List (Fin S'.types)} (sp : Structure.CSpinors S') (bl : List (Block sp.size))
    (cover : Structure.CBlocksCover sp w bl) (y x : Assignment w) :
    kern bb w (lettersOf y) (lettersOf x) =
      (bl.map fun β => kern bb (sp.sites β.1) (β.2.map (letterAt y)) (β.2.map (letterAt x))).prod := by
  rw [← range_map_letterAt y, ← range_map_letterAt x,
    kern_fits bb y x _ _ (range_map_getElem? w)]
  have hperm : (positions bl).Perm (List.range w.length) := by
    rw [List.perm_ext_iff_of_nodup cover.1 List.nodup_range]
    intro p; rw [cover.2.2 p, List.mem_range]
  rw [← hperm.map (kernAt bb y x) |>.prod_eq, prod_positions]
  congr 1
  apply List.map_congr_left
  intro β hβ
  rw [kern_fits bb y x _ _ (cover.2.1 β hβ)]

end SlotChange

end SymPlGH.Evaluation.Odd.Overlap
