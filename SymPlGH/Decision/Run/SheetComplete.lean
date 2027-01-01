module

public import SymPlGH.Decision.Run.SheetGrid

/-!
# Shapes of presentations

Lemma 25.1, the converse of `gridOf`: a reduced presentation whose
phases and core entries have `N`-th power one solves the equations of its own
shape (`shapeOf`, `valsOf`, `sem_valsOf`). The shape has at most as many
core labels and axes as rows (`shapeOf_bounds`), so it lies in a finite list
of shapes; in ordinary mode it is an ordinary shape (`disc_shapeOf_ordinary`,
`sem_valsOf_ordinary`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Structure
open scoped ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)

/-- The enumerations of core labels and axes. -/
noncomputable abbrev σ : G.Core ≃ Fin (Fintype.card G.Core) := Fintype.equivFin G.Core
/-- A numbering of the axes. -/
noncomputable abbrev τ : G.Axis ≃ Fin (Fintype.card G.Axis) := Fintype.equivFin G.Axis

/-- The number of a word. -/
noncomputable def maskF (s : G.Axis → Bool) : Fin (2 ^ Fintype.card G.Axis) :=
  finFunctionFinEquiv (fun j : Fin (Fintype.card G.Axis) => if s ((τ G).symm j) then (1 : Fin 2) else 0)

/-- The word of the mask of a sign assignment reads the assignment through the axis numbering. -/
theorem wordOf_maskF (s : G.Axis → Bool) :
    wordOf (Fintype.card G.Axis) (maskF G s) = fun j => s ((τ G).symm j) := by
  funext j
  simp only [wordOf, bit, maskF, dig_finFunction]
  cases s ((τ G).symm j) <;> simp

/-- The mask of a sign assignment is `w` exactly when the assignment is the word of `w`. -/
theorem maskF_eq_iff (s : G.Axis → Bool) {w : ℕ} (hw : w < 2 ^ Fintype.card G.Axis) :
    (maskF G s : ℕ) = w ↔ s = fun k => wordOf (Fintype.card G.Axis) w ((τ G) k) := by
  constructor
  · rintro rfl
    funext k
    rw [wordOf_maskF]
    simp
  · intro h
    apply wordOf_inj (Fin.is_lt _) hw
    rw [wordOf_maskF, h]
    funext j
    simp

/-- The bits of the mask are the signs of the assignment. -/
theorem bit_maskF (s : G.Axis → Bool) (j : Fin (Fintype.card G.Axis)) :
    bit (maskF G s) j = s ((τ G).symm j) := congrFun (wordOf_maskF G s) j

/-- **The shape of a presentation.** -/
noncomputable def shapeOf : Shape :=
  (Fintype.card G.Core, Fintype.card G.Axis,
    (finFunctionFinEquiv (fun x : Fin l => σ G (G.leftCore x)) : ℕ),
    (finFunctionFinEquiv (fun x : Fin l => maskF G (G.leftWord x)) : ℕ),
    (finFunctionFinEquiv (fun y : Fin r => σ G (G.rightCore y)) : ℕ),
    (finFunctionFinEquiv (fun y : Fin r => maskF G (G.rightWord y)) : ℕ))

/-- The left core of the shape of a presentation is the numbered left core. -/
theorem shapeOf_lc (x : Fin l) : (shapeOf G).lc x = σ G (G.leftCore x) :=
  dig_finFunction _ x
/-- The left word of the shape of a presentation is the mask of the left word. -/
theorem shapeOf_lw (x : Fin l) : (shapeOf G).lw x = maskF G (G.leftWord x) :=
  dig_finFunction _ x
/-- The right core of the shape of a presentation is the numbered right core. -/
theorem shapeOf_rc (y : Fin r) : (shapeOf G).rc y = σ G (G.rightCore y) :=
  dig_finFunction _ y
/-- The right word of the shape of a presentation is the mask of the right word. -/
theorem shapeOf_rw (y : Fin r) : (shapeOf G).rw y = maskF G (G.rightWord y) :=
  dig_finFunction _ y

/-- The values of a presentation on the layout of its shape. -/
noncomputable def valsOf : Vals where
  s := G.scale
  κ j := if h : j < Fintype.card G.Axis then G.axis ((τ G).symm ⟨j, h⟩) else 0
  θ x := if h : x < l then G.leftPhase ⟨x, h⟩ else 0
  θ' y := if h : y < r then G.rightPhase ⟨y, h⟩ else 0
  H a b := if h : a < Fintype.card G.Core ∧ b < Fintype.card G.Core then
    G.core ((σ G).symm ⟨a, h.1⟩) ((σ G).symm ⟨b, h.2⟩) else 0
  t d j := if h : j < Fintype.card G.Axis then
    (if Classical.choose (G.leftMoment d) ((τ G).symm ⟨j, h⟩) then 1 else 0) else 0
  t' d j := if h : j < Fintype.card G.Axis then
    (if Classical.choose (G.rightMoment d) ((τ G).symm ⟨j, h⟩) then 1 else 0) else 0

/-- The shape of a grid satisfies the discriminant conditions. -/
theorem shapeOf_disc (hl : 0 < l) (ord : Bool)
    (hord : ord = true → (shapeOf G).n3 = (shapeOf G).n1 ∧ (shapeOf G).n4 = (shapeOf G).n2 ∧ r = l) :
    Disc l r ord (shapeOf G) := by
  refine ⟨Fintype.card_pos_iff.2 ⟨G.leftCore ⟨0, hl⟩⟩, fun a ha w hw => ?_, fun b hb w hw => ?_, hord⟩
  · obtain ⟨x, h1, h2⟩ := G.left_onto ((σ G).symm ⟨a, ha⟩)
      (fun k => wordOf (Fintype.card G.Axis) w ((τ G) k))
    refine ⟨x, x.2, ?_, ?_⟩
    · rw [shapeOf_lc, h1]; simp
    · rw [shapeOf_lw]; exact (maskF_eq_iff G _ hw).2 h2
  · obtain ⟨y, h1, h2⟩ := G.right_onto ((σ G).symm ⟨b, hb⟩)
      (fun k => wordOf (Fintype.card G.Axis) w ((τ G) k))
    refine ⟨y, y.2, ?_, ?_⟩
    · rw [shapeOf_rc, h1]; simp
    · rw [shapeOf_rw]; exact (maskF_eq_iff G _ hw).2 h2

/-- The shape has at most as many core labels and axes as rows. -/
theorem shapeOf_bounds (hl : 0 < l) :
    (shapeOf G).m ≤ l ∧ (shapeOf G).e ≤ l ∧ (shapeOf G).n1 < (shapeOf G).m ^ l ∧
      (shapeOf G).n2 < (2 ^ (shapeOf G).e) ^ l ∧ (shapeOf G).n3 < (shapeOf G).m ^ r ∧
      (shapeOf G).n4 < (2 ^ (shapeOf G).e) ^ r := by
  classical
  refine ⟨?_, ?_, Fin.is_lt _, Fin.is_lt _, Fin.is_lt _, Fin.is_lt _⟩
  · change Fintype.card G.Core ≤ l
    have hinj : Function.Injective fun a : G.Core => Classical.choose (G.left_onto a fun _ => false) :=
      fun a b h => by
        have ha := (Classical.choose_spec (G.left_onto a fun _ => false)).1
        have hb := (Classical.choose_spec (G.left_onto b fun _ => false)).1
        simp only at h
        rw [← ha, ← hb, h]
    simpa using Fintype.card_le_of_injective _ hinj
  · change Fintype.card G.Axis ≤ l
    let a0 := G.leftCore ⟨0, hl⟩
    have hinj : Function.Injective fun s : G.Axis → Bool => Classical.choose (G.left_onto a0 s) :=
      fun s s' h => by
        have hs := (Classical.choose_spec (G.left_onto a0 s)).2
        have hs' := (Classical.choose_spec (G.left_onto a0 s')).2
        simp only at h
        rw [← hs, ← hs', h]
    have h1 := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact (Nat.lt_two_pow_self).le.trans h1

variable {G}

/-- The moment laws of a presentation, read on its shape. -/
theorem mom_of_law {N n : ℕ} (u : ℕ → ℂ) (core : Fin n → G.Core) (word : Fin n → G.Axis → Bool)
    (θ : Fin n → ℂ) (cl wl : ℕ → ℕ) (iθ : ℕ → ℕ) (iβ : ℕ → ℕ → ℕ) (b : ℕ → G.Axis → Bool)
    (law : ∀ d a s, labelMoment core word θ a s d =
      labelMoment core word θ a (fun _ => false) d * wordSign (b d) s)
    (hcl : ∀ x : Fin n, cl x = σ G (core x)) (hwl : ∀ x : Fin n, wl x = maskF G (word x))
    (huθ : ∀ x (h : x < n), u (iθ x) = θ ⟨x, h⟩)
    (hβ : ∀ d < N, ∀ j (h : j < Fintype.card G.Axis),
      u (iβ d j) = if b d ((τ G).symm ⟨j, h⟩) then 1 else 0) :
    ∀ d < N, ∀ a < Fintype.card G.Core, ∀ w < 2 ^ Fintype.card G.Axis,
      momC n cl wl (fun x => u (iθ x)) a w d =
        momC n cl wl (fun x => u (iθ x)) a 0 d *
          sgnC (Fintype.card G.Axis) (fun j => u (iβ d j)) w := by
  intro d hd a ha w hw
  have key : ∀ w' < 2 ^ Fintype.card G.Axis, momC n cl wl (fun x => u (iθ x)) a w' d =
      labelMoment core word θ ((σ G).symm ⟨a, ha⟩)
        (fun k => wordOf (Fintype.card G.Axis) w' ((τ G) k)) d := by
    intro w' hw'
    unfold labelMoment momC
    rw [← Fin.sum_univ_eq_sum_range (fun i => if cl i = a ∧ wl i = w' then u (iθ i) ^ d else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : cl x = a ↔ core x = (σ G).symm ⟨a, ha⟩ := by
      rw [hcl, Equiv.eq_symm_apply, Fin.ext_iff]
    have h2 : wl x = w' ↔ word x = fun k => wordOf (Fintype.card G.Axis) w' ((τ G) k) := by
      rw [hwl]; exact maskF_eq_iff G _ hw'
    split_ifs with hq hp hp
    · rw [huθ x x.2]
    · exact absurd ⟨h1.1 hq.1, h2.1 hq.2⟩ hp
    · exact absurd ⟨h1.2 hp.1, h2.2 hp.2⟩ hq
    · rfl
  have z : (fun k => wordOf (Fintype.card G.Axis) 0 ((τ G) k)) = fun _ => false := by
    funext k; simp [wordOf_zero]
  rw [key w hw, key 0 (Nat.two_pow_pos _), z, law d]
  congr 1
  unfold wordSign sgnC
  rw [← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp (τ G).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  beta_reduce
  rw [hβ d hd j j.2]
  simp only [Fin.eta, Equiv.apply_symm_apply, wordOf]
  cases b d ((τ G).symm j) <;> cases bit w j <;> norm_num

/-- **A presentation solves the equations of its shape.** -/
theorem sem_valsOf {N : ℕ} {A' : ℕ → ℕ → ℂ} (hA : ∀ (x : Fin l) (y : Fin r), A x y = A' x y)
    (red : G.Reduced) (hp : ∀ x, G.leftPhase x ^ N = 1) (hp' : ∀ y, G.rightPhase y ^ N = 1)
    (hc : ∀ a b, G.core a b ^ N = 1) (ord : Bool)
    (hord : ord = true → r = l ∧ (∀ y < r, (valsOf G).θ' y = (valsOf G).θ y) ∧
      ∀ a < Fintype.card G.Core, ∀ b < Fintype.card G.Core, (valsOf G).H a b = (valsOf G).H b a)
    (u : ℕ → ℂ) (hu : Agree l r N (shapeOf G) (valsOf G) u) :
    Sem A' l r N ord (shapeOf G) u := by
  have uK : ∀ j (h : j < Fintype.card G.Axis), u (iK j) = G.axis ((τ G).symm ⟨j, h⟩) := fun j h => by
    rw [hu.κ j h]; simp [valsOf, h]
  have uT : ∀ x (h : x < l), u (iT x) = G.leftPhase ⟨x, h⟩ := fun x h => by
    rw [hu.θ x h]; simp [valsOf, h]
  have uT' : ∀ y (h : y < r), u (iT' y) = G.rightPhase ⟨y, h⟩ := fun y h => by
    rw [hu.θ' y h]; simp [valsOf, h]
  have uH : ∀ a b (ha : a < Fintype.card G.Core) (hb : b < Fintype.card G.Core),
      u (iH a b) = G.core ((σ G).symm ⟨a, ha⟩) ((σ G).symm ⟨b, hb⟩) := fun a b ha hb => by
    rw [hu.H a ha b hb]; simp [valsOf, ha, hb]
  have uB : ∀ d < N, ∀ j (h : j < Fintype.card G.Axis), u (iB d j) =
      if Classical.choose (G.leftMoment d) ((τ G).symm ⟨j, h⟩) then 1 else 0 := fun d hd j h => by
    rw [hu.t d hd j h]; simp [valsOf, h]
  have uB' : ∀ d < N, ∀ j (h : j < Fintype.card G.Axis), u (iB' d j) =
      if Classical.choose (G.rightMoment d) ((τ G).symm ⟨j, h⟩) then 1 else 0 := fun d hd j h => by
    rw [hu.t' d hd j h]; simp [valsOf, h]
  have hm : ∀ x : Fin l, (shapeOf G).lc x < Fintype.card G.Core := fun x => by
    rw [shapeOf_lc]; exact Fin.is_lt _
  have hm' : ∀ y : Fin r, (shapeOf G).rc y < Fintype.card G.Core := fun y => by
    rw [shapeOf_rc]; exact Fin.is_lt _
  refine ⟨?_, fun j hj => ?_, fun x hx => ?_, fun y hy => ?_, fun a ha b hb => ?_,
    fun d hd j hj => ?_, fun d hd j hj => ?_, fun a ha a' ha' => ?_, fun x hx y hy => ?_,
    ?_, ?_, ?_⟩
  · rw [hu.s]; exact G.scale_ne_zero
  · rw [uK j hj]
    exact ⟨G.axis_ne_zero _, G.axis_ne_one _, G.axis_ne_neg_one _, (red _).1, (red _).2⟩
  · rw [uT x hx]; exact hp _
  · rw [uT' y hy]; exact hp' _
  · rw [uH a b ha hb]; exact hc _ _
  · rw [uB d hd j hj]; split_ifs <;> simp
  · rw [uB' d hd j hj]; split_ifs <;> simp
  · change ∑ b ∈ Finset.range (Fintype.card G.Core), u (iH a b) * conj (u (iH a' b)) =
      if a = a' then (Fintype.card G.Core : ℂ) else 0
    rw [← Fin.sum_univ_eq_sum_range (fun b => u (iH a b) * conj (u (iH a' b)))]
    rw [Finset.sum_congr rfl fun (b : Fin (Fintype.card G.Core)) _ => by
      rw [uH a b ha b.2, uH a' b ha' b.2, Fin.eta]]
    rw [Equiv.sum_comp (σ G).symm (fun c => G.core ((σ G).symm ⟨a, ha⟩) c *
      conj (G.core ((σ G).symm ⟨a', ha'⟩) c))]
    have h := congrFun (congrFun G.hadamard ((σ G).symm ⟨a, ha⟩)) ((σ G).symm ⟨a', ha'⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.star_def] at h
    rw [h]
    by_cases e : a = a'
    · subst e; simp
    · have e' : (σ G).symm ⟨a, ha⟩ ≠ (σ G).symm ⟨a', ha'⟩ := fun h =>
        e (congrArg Fin.val ((σ G).symm.injective h))
      simp [e, e']
  · have e1 : (σ G).symm ⟨(shapeOf G).lc x, hm ⟨x, hx⟩⟩ = G.leftCore ⟨x, hx⟩ := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (shapeOf_lc G ⟨x, hx⟩)
    have e2 : (σ G).symm ⟨(shapeOf G).rc y, hm' ⟨y, hy⟩⟩ = G.rightCore ⟨y, hy⟩ := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (shapeOf_rc G ⟨y, hy⟩)
    have hA' : A' x y = A ⟨x, hx⟩ ⟨y, hy⟩ := (hA ⟨x, hx⟩ ⟨y, hy⟩).symm
    rw [hA', G.entry, hu.s, uT x hx, uT' y hy, uH _ _ (hm ⟨x, hx⟩) (hm' ⟨y, hy⟩), e1, e2]
    congr 1
    have hlw : (shapeOf G).lw x = maskF G (G.leftWord ⟨x, hx⟩) := shapeOf_lw G ⟨x, hx⟩
    have hrw : (shapeOf G).rw y = maskF G (G.rightWord ⟨y, hy⟩) := shapeOf_rw G ⟨y, hy⟩
    change _ = ∏ j ∈ Finset.range (Fintype.card G.Axis), _
    unfold wordFactor
    rw [← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp (τ G).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    beta_reduce
    rw [hlw, hrw, bit_maskF, bit_maskF, uK j j.2, Fin.eta]
  · exact mom_of_law u _ _ _ _ _ iT iB (fun d => Classical.choose (G.leftMoment d))
      (fun d => Classical.choose_spec (G.leftMoment d)) (shapeOf_lc G) (shapeOf_lw G) uT uB
  · exact mom_of_law u _ _ _ _ _ iT' iB' (fun d => Classical.choose (G.rightMoment d))
      (fun d => Classical.choose_spec (G.rightMoment d)) (shapeOf_rc G) (shapeOf_rw G) uT' uB'
  · intro ho
    obtain ⟨hrl, h1, h2⟩ := hord ho
    refine ⟨fun y hy => ?_, fun a ha b hb => ?_⟩
    · rw [hu.θ' y hy, hu.θ y (hrl ▸ hy), h1 y hy]
    · rw [hu.H a ha b hb, hu.H b hb a ha, h2 a ha b hb]

/-- In ordinary mode the shape of an ordinary presentation is ordinary. -/
theorem ordinary_shapeOf {q : ℕ} {B : Fin q → Fin q → ℂ} {G : GridPresentation B}
    (h : G.IsOrdinary) :
    ((shapeOf G).n3 = (shapeOf G).n1 ∧ (shapeOf G).n4 = (shapeOf G).n2 ∧ q = q) ∧
      (q = q ∧ (∀ y < q, (valsOf G).θ' y = (valsOf G).θ y) ∧
        ∀ a < Fintype.card G.Core, ∀ b < Fintype.card G.Core,
          (valsOf G).H a b = (valsOf G).H b a) := by
  obtain ⟨hc, hw, hp, hs⟩ := h
  refine ⟨⟨?_, ?_, rfl⟩, rfl, fun y hy => ?_, fun a ha b hb => ?_⟩
  · simp only [shapeOf, Shape.n3, Shape.n1, hc]
  · simp only [shapeOf, Shape.n4, Shape.n2, hw]
  · simp [valsOf, hy, hp]
  · have := congrFun (congrFun hs ((σ G).symm ⟨b, hb⟩)) ((σ G).symm ⟨a, ha⟩)
    simp only [Matrix.transpose_apply] at this
    simp [valsOf, ha, hb, this]

end SymPlGH.Decision.Run.Sheet
