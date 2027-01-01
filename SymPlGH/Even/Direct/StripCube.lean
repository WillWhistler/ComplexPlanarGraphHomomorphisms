module

public import SymPlGH.Even.Direct.LegCrossing
public import SymPlGH.Even.Direct.IslandSwap

/-!
# The opposite strand passes a strip

Theorem 14.1 (the source cube of a word), Lemma 14.22 (the pure closed root tree is transparent for the
opposite strand). A strip of the shore `s` on the word `Y` is the own
block `h^Y_(v x)` between its leg in `x` and its leg out `v`. The opposite strand entering at `c` on the side of `Y`
and leaving at `y` on the side of `Y^v`, having passed the leg out with the coefficient of a decoder leg, equals the
strip with its leg in moved by the coefficient of the leg. For the shore L (`stripPass_false`, `j` the passage of
`A_R`, `h` that of `A_L`):

  `Σ_(k₁, k₂, v) s_1(v, k₁; k₂, x') (j_(k₁ c) h_(v f) j_(k₂ y)) = Σ_x s_1(f, c; y, x) h_(x' x)`,

and the mirror for the shore R (`stripPass_true`). The pair `j h` moves past itself by the source cube read
backwards (the crossing is unitary, `wmul_cube_RL`, `wmul_cube_LR`), the crossings at the two ends cancel
(`legKappa_strip_false`, `legKappa_strip_true`), and the remaining opposite blocks close by the orthogonality of one row
and the resolution of one column of the passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {q : ℕ} {H : Matrix (Fin q) (Fin q) K} {dim : ℕ → ℕ}
  {letters : List ℕ} {hL hR : Blocks K} {Y : Word}

/-- The blocks of one row of a passage multiply as orthogonal projections. -/
theorem wmul_wordBlock_row {h : Blocks K} (M : MagicBlocks dim letters q h) (old : MagicBlocks.OnWord letters Y)
    (k c₀ y : ℕ) (hc₀ : c₀ < q) (hy : y < q) (a b : List ℕ) (va : Valid dim Y a) (vb : Valid dim Y b) :
    wmul dim Y (wordBlock q h Y k c₀) (wordBlock q h Y k y) a b = if c₀ = y then wordBlock q h Y k c₀ a b else 0 :=
  M.wordBlock_rowOrthogonal Y old k c₀ y hc₀ hy a b va vb

/-- The blocks of one column of a passage resolve the identity. -/
theorem sum_wmul_wordBlock_column {h : Blocks K} (M : MagicBlocks dim letters q h) (old : MagicBlocks.OnWord letters Y)
    (A : List ℕ → List ℕ → K) (y : ℕ) (hy : y < q) (t w : List ℕ) (vw : Valid dim Y w) :
    ∑ k : Fin q, wmul dim Y A (wordBlock q h Y k.val y) t w = A t w := by
  unfold wmul
  rw [← sumOver_finset_sum]
  simp only [← Finset.mul_sum]
  rw [sumOver_congr dim Y (g := fun m => (if w = m then 1 else 0) * A t w) (fun m vm => by
    rw [M.wordBlock_column Y old y hy m w vm vw]
    by_cases e : w = m
    · subst e; simp
    · simp [e,Ne.symm e])]
  rw [MagicBlocks.sumOver_delta dim Y w vw (fun _ => A t w)]

/-- **The source cube read backwards, the opposite block first** (Theorem 14.1): `j_(j i) h_(x z)`
is a combination of the
products `h j` in the other order. -/
theorem wmul_cube_RL (hH : H.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : WordCube dim q hL hR Y (crossingEntry H) (crossingEntry H)) (j i x z : Fin q) (t m : List ℕ)
    (vt : Valid dim Y t) (vm : Valid dim Y m) :
    wmul dim Y (wordBlock q hR Y j.val i.val) (wordBlock q hL Y x.val z.val) t m =
      ∑ z₀ : Fin q, ∑ w₀ : Fin q, star (crossingEntry H z₀.val w₀.val j.val x.val) *
        ∑ f : Fin q, ∑ c : Fin q, crossingEntry H f.val c.val i.val z.val *
          wmul dim Y (wordBlock q hL Y z₀.val f.val) (wordBlock q hR Y w₀.val c.val) t m := by
  have e : ∀ z₀ w₀ : Fin q, (∑ f : Fin q, ∑ c : Fin q, crossingEntry H f.val c.val i.val z.val *
      wmul dim Y (wordBlock q hL Y z₀.val f.val) (wordBlock q hR Y w₀.val c.val) t m) =
      ∑ v : Fin q, ∑ k : Fin q, crossingEntry H z₀.val w₀.val v.val k.val *
        wmul dim Y (wordBlock q hR Y v.val i.val) (wordBlock q hL Y k.val z.val) t m :=
    fun z₀ w₀ => cube i z z₀ w₀ t m vt vm
  simp only [e,Finset.mul_sum]
  calc
    _ = ∑ v : Fin q, ∑ k : Fin q, (if j = v ∧ x = k then 1 else 0) *
          wmul dim Y (wordBlock q hR Y v.val i.val) (wordBlock q hL Y k.val z.val) t m := by
      rw [Finset.sum_eq_single j,Finset.sum_eq_single x]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
      · intro v _ hv
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hv]
      · simp
    _ = _ := by
      simp only [← crossingEntry_unit_out hH hq j x,Finset.sum_mul]
      rw [sum_comm_22_island]
      exact Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun w₀ _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The source cube read backwards, the own block of the shore L first** (Theorem 14.1): `h_(j i) j_(x z)` is a
combination of the products `j h` in the other order. -/
theorem wmul_cube_LR (hH : H.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : WordCube dim q hL hR Y (crossingEntry H) (crossingEntry H)) (j i x z : Fin q) (t m : List ℕ)
    (vt : Valid dim Y t) (vm : Valid dim Y m) :
    wmul dim Y (wordBlock q hL Y j.val i.val) (wordBlock q hR Y x.val z.val) t m =
      ∑ y₀ : Fin q, ∑ x₀ : Fin q, star (crossingEntry H i.val z.val y₀.val x₀.val) *
        ∑ v : Fin q, ∑ k : Fin q, crossingEntry H j.val x.val v.val k.val *
          wmul dim Y (wordBlock q hR Y v.val y₀.val) (wordBlock q hL Y k.val x₀.val) t m := by
  have e : ∀ y₀ x₀ : Fin q, (∑ v : Fin q, ∑ k : Fin q, crossingEntry H j.val x.val v.val k.val *
      wmul dim Y (wordBlock q hR Y v.val y₀.val) (wordBlock q hL Y k.val x₀.val) t m) =
      ∑ f : Fin q, ∑ c : Fin q, crossingEntry H f.val c.val y₀.val x₀.val *
        wmul dim Y (wordBlock q hL Y j.val f.val) (wordBlock q hR Y x.val c.val) t m :=
    fun y₀ x₀ => (cube y₀ x₀ j x t m vt vm).symm
  simp only [e,Finset.mul_sum]
  calc
    _ = ∑ f : Fin q, ∑ c : Fin q, (if i = f ∧ z = c then 1 else 0) *
          wmul dim Y (wordBlock q hL Y j.val f.val) (wordBlock q hR Y x.val c.val) t m := by
      rw [Finset.sum_eq_single i,Finset.sum_eq_single z]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
      · intro v _ hv
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hv]
      · simp
    _ = _ := by
      simp only [← crossingEntry_unit_in hH hq i z,Finset.sum_mul]
      rw [sum_comm_22_island]
      exact Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x₀ _ =>
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => by ring

omit [StarRing K] in
/-- Linear combinations come out of the left factor of a product. -/
theorem wmul_sum2_left (A : Fin q → Fin q → List ℕ → List ℕ → K) (α : Fin q → Fin q → K) (B : List ℕ → List ℕ → K)
    (t w : List ℕ) :
    wmul dim Y (fun a b => ∑ i : Fin q, ∑ j : Fin q, α i j * A i j a b) B t w =
      ∑ i : Fin q, ∑ j : Fin q, α i j * wmul dim Y (A i j) B t w := by
  unfold wmul
  simp only [Finset.sum_mul]
  rw [sumOver_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumOver_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sumOver_mul_left]
  exact sumOver_congr dim Y fun m _ => by ring

omit [StarRing K] in
/-- Pairs of coefficients collected over two pairs of indices. -/
theorem sum22_collect (α : Fin q → Fin q → K) (β : Fin q → Fin q → Fin q → Fin q → K) (X : Fin q → Fin q → K) :
    ∑ a : Fin q, ∑ b : Fin q, α a b * ∑ c : Fin q, ∑ d : Fin q, β a b c d * X c d =
      ∑ c : Fin q, ∑ d : Fin q, (∑ a : Fin q, ∑ b : Fin q, α a b * β a b c d) * X c d := by
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm_22_island]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The opposite strand passes a strip of the shore L** (Lemma 14.22). -/
theorem stripPass_false (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (MR : MagicBlocks dim letters q hR)
    (old : MagicBlocks.OnWord letters Y)
    (cube : WordCube dim q hL hR Y (crossingEntry H) (crossingEntry H)) (f c y x' : Fin q) (t w : List ℕ)
    (vt : Valid dim Y t) (vw : Valid dim Y w) :
    ∑ k₁ : Fin q, ∑ k₂ : Fin q, ∑ v : Fin q, crossingEntry H v.val k₁.val k₂.val x'.val *
        wmul dim Y (wmul dim Y (wordBlock q hR Y k₁.val c.val) (wordBlock q hL Y v.val f.val))
          (wordBlock q hR Y k₂.val y.val) t w =
      ∑ x : Fin q, crossingEntry H f.val c.val y.val x.val * wordBlock q hL Y x'.val x.val t w := by
  -- the pair `j h` read backwards, a combination of `h j` independent of `k₁` and `v`
  set Mx : Fin q → Fin q → List ℕ → List ℕ → K := fun z₀ w₀ a b =>
    ∑ f₀ : Fin q, ∑ c₀ : Fin q, crossingEntry H f₀.val c₀.val c.val f.val *
      wmul dim Y (wordBlock q hL Y z₀.val f₀.val) (wordBlock q hR Y w₀.val c₀.val) a b with hMx
  have collapse : ∀ k₂ : Fin q, ∀ m, Valid dim Y m →
      ∑ k₁ : Fin q, ∑ v : Fin q, crossingEntry H v.val k₁.val k₂.val x'.val *
        wmul dim Y (wordBlock q hR Y k₁.val c.val) (wordBlock q hL Y v.val f.val) t m = Mx x' k₂ t m := by
    intro k₂ m vm
    simp only [fun k₁ v => wmul_cube_RL hH hq cube k₁ c v f t m vt vm]
    rw [sum22_collect]
    simp only [legKappa_strip_false hH hq k₂ x']
    rw [Finset.sum_eq_single x',Finset.sum_eq_single k₂]
    · simp [hMx]
    · intro d _ hd; simp [hd]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [hb]
    · simp
  -- the sums over `k₁` and `v` enter the left factor
  have outer : ∀ k₂ : Fin q,
      ∑ k₁ : Fin q, ∑ v : Fin q, crossingEntry H v.val k₁.val k₂.val x'.val *
        wmul dim Y (wmul dim Y (wordBlock q hR Y k₁.val c.val) (wordBlock q hL Y v.val f.val))
          (wordBlock q hR Y k₂.val y.val) t w =
      wmul dim Y (Mx x' k₂) (wordBlock q hR Y k₂.val y.val) t w := by
    intro k₂
    rw [← wmul_sum2_left (fun k₁ v => wmul dim Y (wordBlock q hR Y k₁.val c.val) (wordBlock q hL Y v.val f.val))
      (fun k₁ v => crossingEntry H v.val k₁.val k₂.val x'.val)]
    exact wmul_congr (fun m vm => collapse k₂ m vm) (fun _ _ => rfl)
  -- the remaining opposite blocks: one row, then one column
  have row : ∀ k₂ : Fin q, wmul dim Y (Mx x' k₂) (wordBlock q hR Y k₂.val y.val) t w =
      ∑ f₀ : Fin q, crossingEntry H f₀.val y.val c.val f.val *
        wmul dim Y (wordBlock q hL Y x'.val f₀.val) (wordBlock q hR Y k₂.val y.val) t w := by
    intro k₂
    rw [hMx]
    have lin := wmul_sum2_left (q := q) (Y := Y) (dim := dim)
      (fun f₀ c₀ : Fin q => wmul dim Y (wordBlock q hL Y x'.val f₀.val) (wordBlock q hR Y k₂.val c₀.val))
      (fun f₀ c₀ : Fin q => crossingEntry H f₀.val c₀.val c.val f.val) (wordBlock q hR Y k₂.val y.val) t w
    rw [lin]
    refine Finset.sum_congr rfl fun f₀ _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [wmul_assoc,wmul_congr (B' := wordBlock q hR Y k₂.val y.val) (fun _ _ => rfl) (fun m vm => by
        rw [wmul_wordBlock_row MR old k₂.val y.val y.val y.isLt y.isLt m w vm vw,ite_eq_left rfl])]
    · intro c₀ _ hc₀
      rw [wmul_assoc]
      have : wmul dim Y (wordBlock q hL Y x'.val f₀.val)
          (wmul dim Y (wordBlock q hR Y k₂.val c₀.val) (wordBlock q hR Y k₂.val y.val)) t w = 0 := by
        rw [wmul_congr (B' := fun _ _ => 0) (fun _ _ => rfl) (fun m vm => by
          rw [wmul_wordBlock_row MR old k₂.val c₀.val y.val c₀.isLt y.isLt m w vm vw,
            ite_eq_right (fun e => hc₀ (Fin.ext e))])]
        unfold wmul
        simpa using sumOver_mul_left dim Y (0 : K) (fun _ => (0 : K))
      rw [this,mul_zero]
    · simp
  calc
    _ = ∑ k₂ : Fin q, ∑ k₁ : Fin q, ∑ v : Fin q, crossingEntry H v.val k₁.val k₂.val x'.val *
          wmul dim Y (wmul dim Y (wordBlock q hR Y k₁.val c.val) (wordBlock q hL Y v.val f.val))
            (wordBlock q hR Y k₂.val y.val) t w := Finset.sum_comm
    _ = ∑ k₂ : Fin q, ∑ f₀ : Fin q, crossingEntry H f₀.val y.val c.val f.val *
          wmul dim Y (wordBlock q hL Y x'.val f₀.val) (wordBlock q hR Y k₂.val y.val) t w := by
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [outer,row]
    _ = ∑ f₀ : Fin q, crossingEntry H f₀.val y.val c.val f.val *
          ∑ k₂ : Fin q, wmul dim Y (wordBlock q hL Y x'.val f₀.val) (wordBlock q hR Y k₂.val y.val) t w := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => by rw [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun f₀ _ => ?_
      rw [sum_wmul_wordBlock_column MR old _ y.val y.isLt t w vw,crossingEntry_swap]

/-- **The opposite strand passes a strip of the shore R** (Lemma 14.22), the mirror of `stripPass_false`:
`Σ_(k₁, k₂, v) conj s_1(k₂, x'; v, k₁) (h_(k₁ c) j_(v f) h_(k₂ y)) = Σ_x conj s_1(y, x; f, c) j_(x' x)`. -/
theorem stripPass_true (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (old : MagicBlocks.OnWord letters Y)
    (cube : WordCube dim q hL hR Y (crossingEntry H) (crossingEntry H)) (f c y x' : Fin q) (t w : List ℕ)
    (vt : Valid dim Y t) (vw : Valid dim Y w) :
    ∑ k₁ : Fin q, ∑ k₂ : Fin q, ∑ v : Fin q, star (crossingEntry H k₂.val x'.val v.val k₁.val) *
        wmul dim Y (wmul dim Y (wordBlock q hL Y k₁.val c.val) (wordBlock q hR Y v.val f.val))
          (wordBlock q hL Y k₂.val y.val) t w =
      ∑ x : Fin q, star (crossingEntry H y.val x.val f.val c.val) * wordBlock q hR Y x'.val x.val t w := by
  set Mx : Fin q → Fin q → List ℕ → List ℕ → K := fun v₀ k₀ a b =>
    ∑ y₀ : Fin q, ∑ x₀ : Fin q, star (crossingEntry H c.val f.val y₀.val x₀.val) *
      wmul dim Y (wordBlock q hR Y v₀.val y₀.val) (wordBlock q hL Y k₀.val x₀.val) a b with hMx
  have expand : ∀ k₁ v : Fin q, ∀ m, Valid dim Y m →
      wmul dim Y (wordBlock q hL Y k₁.val c.val) (wordBlock q hR Y v.val f.val) t m =
        ∑ v₀ : Fin q, ∑ k₀ : Fin q, crossingEntry H k₁.val v.val v₀.val k₀.val * Mx v₀ k₀ t m := by
    intro k₁ v m vm
    rw [wmul_cube_LR hH hq cube k₁ c v f t m vt vm,hMx]
    simp only [Finset.mul_sum]
    rw [sum_comm_22_island]
    exact Finset.sum_congr rfl fun v₀ _ => Finset.sum_congr rfl fun k₀ _ =>
      Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x₀ _ => by ring
  have collapse : ∀ k₂ : Fin q, ∀ m, Valid dim Y m →
      ∑ k₁ : Fin q, ∑ v : Fin q, star (crossingEntry H k₂.val x'.val v.val k₁.val) *
        wmul dim Y (wordBlock q hL Y k₁.val c.val) (wordBlock q hR Y v.val f.val) t m = Mx x' k₂ t m := by
    intro k₂ m vm
    simp only [fun k₁ v => expand k₁ v m vm]
    rw [sum22_collect]
    simp only [legKappa_strip_true hH hq k₂ x']
    rw [Finset.sum_eq_single x',Finset.sum_eq_single k₂]
    · simp
    · intro d _ hd; simp [hd]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [hb]
    · simp
  have outer : ∀ k₂ : Fin q,
      ∑ k₁ : Fin q, ∑ v : Fin q, star (crossingEntry H k₂.val x'.val v.val k₁.val) *
        wmul dim Y (wmul dim Y (wordBlock q hL Y k₁.val c.val) (wordBlock q hR Y v.val f.val))
          (wordBlock q hL Y k₂.val y.val) t w =
      wmul dim Y (Mx x' k₂) (wordBlock q hL Y k₂.val y.val) t w := by
    intro k₂
    rw [← wmul_sum2_left (fun k₁ v => wmul dim Y (wordBlock q hL Y k₁.val c.val) (wordBlock q hR Y v.val f.val))
      (fun k₁ v => star (crossingEntry H k₂.val x'.val v.val k₁.val))]
    exact wmul_congr (fun m vm => collapse k₂ m vm) (fun _ _ => rfl)
  have row : ∀ k₂ : Fin q, wmul dim Y (Mx x' k₂) (wordBlock q hL Y k₂.val y.val) t w =
      ∑ y₀ : Fin q, star (crossingEntry H c.val f.val y₀.val y.val) *
        wmul dim Y (wordBlock q hR Y x'.val y₀.val) (wordBlock q hL Y k₂.val y.val) t w := by
    intro k₂
    rw [hMx]
    have lin := wmul_sum2_left (q := q) (Y := Y) (dim := dim)
      (fun y₀ x₀ : Fin q => wmul dim Y (wordBlock q hR Y x'.val y₀.val) (wordBlock q hL Y k₂.val x₀.val))
      (fun y₀ x₀ : Fin q => star (crossingEntry H c.val f.val y₀.val x₀.val)) (wordBlock q hL Y k₂.val y.val) t w
    rw [lin]
    refine Finset.sum_congr rfl fun y₀ _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [wmul_assoc,wmul_congr (B' := wordBlock q hL Y k₂.val y.val) (fun _ _ => rfl) (fun m vm => by
        rw [wmul_wordBlock_row ML old k₂.val y.val y.val y.isLt y.isLt m w vm vw,ite_eq_left rfl])]
    · intro x₀ _ hx₀
      rw [wmul_assoc]
      have : wmul dim Y (wordBlock q hR Y x'.val y₀.val)
          (wmul dim Y (wordBlock q hL Y k₂.val x₀.val) (wordBlock q hL Y k₂.val y.val)) t w = 0 := by
        rw [wmul_congr (B' := fun _ _ => 0) (fun _ _ => rfl) (fun m vm => by
          rw [wmul_wordBlock_row ML old k₂.val x₀.val y.val x₀.isLt y.isLt m w vm vw,
            ite_eq_right (fun e => hx₀ (Fin.ext e))])]
        unfold wmul
        simpa using sumOver_mul_left dim Y (0 : K) (fun _ => (0 : K))
      rw [this,mul_zero]
    · simp
  calc
    _ = ∑ k₂ : Fin q, ∑ k₁ : Fin q, ∑ v : Fin q, star (crossingEntry H k₂.val x'.val v.val k₁.val) *
          wmul dim Y (wmul dim Y (wordBlock q hL Y k₁.val c.val) (wordBlock q hR Y v.val f.val))
            (wordBlock q hL Y k₂.val y.val) t w := Finset.sum_comm
    _ = ∑ k₂ : Fin q, ∑ y₀ : Fin q, star (crossingEntry H c.val f.val y₀.val y.val) *
          wmul dim Y (wordBlock q hR Y x'.val y₀.val) (wordBlock q hL Y k₂.val y.val) t w := by
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [outer,row]
    _ = ∑ y₀ : Fin q, star (crossingEntry H c.val f.val y₀.val y.val) *
          ∑ k₂ : Fin q, wmul dim Y (wordBlock q hR Y x'.val y₀.val) (wordBlock q hL Y k₂.val y.val) t w := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y₀ _ => by rw [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      rw [sum_wmul_wordBlock_column ML old _ y.val y.isLt t w vw,crossingEntry_swap]

end SymPlGH.Record.Direct
