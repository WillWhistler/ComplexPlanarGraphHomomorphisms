module

public import SymPlGH.Paper.Section13StepsWedderburnExchange

/-!
# With exchanges as passages the algebra of numberings is the algebra of functions on the numberings
# (Lemma 13.28(a), last clause)

Let `L_1, …, L_m` be label wires with passages as in Lemma 13.17, with as many numbers as labels in
each wire, and let every passage `P_{st}` be the exchange of the basis vectors. A *numbering* of the
family is a filling of the slots by labels of the right sorts, injective (`Numberings`). Then the
algebra of numberings `N` is the algebra of the functions on the numberings
(`famAlg_functions`): there is a linear isomorphism `Φ` from the functions on the numberings onto
`N` that carries the pointwise product to the product of `N`, the constant `1` to the unit, and the
indicator of the numberings that give the label `e_a` the number `j` of the wire `L_s` to
`γ^{(s)}_j(e_a)`.

The proof stays inside `N`, which is commutative (Lemma 13.17 for the family, `famAlg_comm_iff`).
For a filling `x` of the slots let `e_x` be the product of the images `γ_i(e_{x(i)})` over the slots
(`slotProd`). Then `γ_i(e_c) e_x = [c = x(i)] e_x` (`z_mul_numProd`), so the `e_x` are orthogonal
idempotents, `e_x` vanishes unless `x` is a numbering, and some `e_x` is nonzero because the images
at each slot sum to `1`. The renumberings are automorphisms of `N` and act transitively on the
numberings, so every `e_x` with `x` a numbering is nonzero; there are as many numberings as the
dimension of `N` (the trace of the regular projection), so the `e_x` form a basis of `N`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.StepsWedderburnFunctions

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsWedderburnExchange
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

variable (F sort) in
/-- **The numberings of the family**: the injective fillings of the slots by labels of the right
sorts. -/
abbrev Numberings : Type := {x : Fin (n + 2) → F.Pt // Function.Injective x ∧ ∀ i, (x i).1 = sort i}

noncomputable instance : Fintype (Numberings F sort) := Fintype.ofFinite _

/-! ### The images of the labels at the slots -/

/-- The image `γ_i(e_c)` of the label `c` at the slot `i`. -/
def z (c : F.Pt) (i : Fin (n + 2)) : Fin k → ℂ := fun t => F.compSlotImage sort R c i t ()

theorem mul_z (c c' : F.Pt) (i j : Fin (n + 2)) :
    (famAlg R).mul (z R c i) (z R c' j) = fun t => (F.compMulOf sort R.ι *
      columnTensor (F.compSlotImage sort R c i) (F.compSlotImage sort R c' j)) t () := by
  funext t
  simp only [NumAlg.mul, famAlg, z, Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem z_mul_slot (c c' : F.Pt) (i : Fin (n + 2)) :
    (famAlg R).mul (z R c i) (z R c' i) = if c = c' then z R c i else 0 := by
  rw [mul_z, R.compSlotImage_mul_slot]
  split_ifs <;> rfl

theorem z_mul_point (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (c : F.Pt)
    (i j : Fin (n + 2)) :
    (famAlg R).mul (z R c i) (z R c j) = if i = j then z R c i else 0 := by
  rw [mul_z, R.compSlotImage_mul_point (F.card_pt_of_full sort full)]
  split_ifs <;> rfl

theorem z_eq_zero {c : F.Pt} {i : Fin (n + 2)} (h : c.1 ≠ sort i) : z R c i = 0 := by
  funext t
  simp [z, R.compSlotImage_eq_zero h]

theorem sum_slotImage (i : Fin (n + 2)) : ∑ c, z R c i = (famAlg R).u := by
  have h := R.sum_compSlotImage_sort (s := sort i) (i := i) rfl
  rw [Fintype.sum_sigma, Finset.sum_eq_single (sort i)]
  · funext t
    have e := congrFun (congrFun h t) ()
    simp only [Matrix.sum_apply, Matrix.of_apply] at e
    simpa only [z, famAlg, Finset.sum_apply] using e
  · intro s _ hs
    exact Finset.sum_eq_zero fun x _ => z_eq_zero R (c := ⟨s, x⟩) hs
  · simp

theorem famγ_eq_z (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ)
    (j : Fin (F.slotCount sort s)) (a : F.X s) :
    (famWires R full).γ s j a = z R ⟨s, a⟩ (F.slotAt sort s j) := rfl

/-! ### Products in a commutative algebra of numberings -/

theorem inNum (x : Fin k → ℂ) : (famAlg R).InNum x :=
  show (1 : Matrix (Fin k) (Fin k) ℂ) *ᵥ x = x from Matrix.one_mulVec x

theorem mul_zero_left (x : Fin k → ℂ) : (famAlg R).mul 0 x = 0 := by
  funext t; simp [NumAlg.mul]

theorem numMul_smul_right (x y : Fin k → ℂ) (c : ℂ) :
    (famAlg R).mul x (c • y) = c • (famAlg R).mul x y := by
  rw [← lmulVec, ← lmulVec, Matrix.mulVec_smul]

theorem mul_sum_left' {ι : Type} [Fintype ι] (f : ι → Fin k → ℂ) (y : Fin k → ℂ) :
    (famAlg R).mul (∑ i, f i) y = ∑ i, (famAlg R).mul (f i) y := by
  have h := mul_sum_smul_left (famAlg R) (fun _ => (1 : ℂ)) f y
  simpa only [one_smul] using h

/-- The product of the images of the labels `x(i)` at the slots `i` of a list. -/
def slotProd (x : Fin (n + 2) → F.Pt) : List (Fin (n + 2)) → Fin k → ℂ
  | [] => (famAlg R).u
  | i :: l => (famAlg R).mul (z R (x i) i) (slotProd x l)

theorem numProd_congr {x y : Fin (n + 2) → F.Pt} :
    ∀ (l : List (Fin (n + 2))), (∀ j ∈ l, x j = y j) → slotProd R x l = slotProd R y l
  | [], _ => rfl
  | i :: l, h => by
    simp only [slotProd]
    rw [h i (by simp), numProd_congr l fun j hj => h j (by simp [hj])]

variable (comm : ∀ x y : Fin k → ℂ, (famAlg R).mul x y = (famAlg R).mul y x)

include comm in
theorem unit_mul (x : Fin k → ℂ) : (famAlg R).mul (famAlg R).u x = x := by
  rw [comm]; exact mul_unit_right (famAlg R) (inNum R x)

include comm in
/-- `γ_i(e_c) e_x = [c = x(i)] e_x` for a slot `i` of the list. -/
theorem z_mul_numProd (x : Fin (n + 2) → F.Pt) (c : F.Pt) (i : Fin (n + 2)) :
    ∀ (l : List (Fin (n + 2))), i ∈ l →
      (famAlg R).mul (z R c i) (slotProd R x l) = if c = x i then slotProd R x l else 0
  | [], h => absurd h List.not_mem_nil
  | i₀ :: l, h => by
    simp only [slotProd]
    by_cases hi : i = i₀
    · subst hi
      rw [← mul_assoc', z_mul_slot]
      by_cases hc : c = x i
      · rw [if_pos hc, if_pos hc, hc]
      · rw [if_neg hc, if_neg hc, mul_zero_left]
    · have hl : i ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h' hi
        · exact h'
      rw [← mul_assoc', comm (z R c i) (z R (x i₀) i₀), mul_assoc', z_mul_numProd x c i l hl]
      by_cases hc : c = x i
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, mul_zero_right]

/-- The list of all slots. -/
abbrev allSlots : List (Fin (n + 2)) := List.finRange (n + 2)

include comm in
theorem numProd_mul (x y : Fin (n + 2) → F.Pt) :
    ∀ (l : List (Fin (n + 2))), (famAlg R).mul (slotProd R x l) (slotProd R y allSlots) =
      if ∀ i ∈ l, x i = y i then slotProd R y allSlots else 0
  | [] => by simp [slotProd, unit_mul R comm]
  | i₀ :: l => by
    simp only [slotProd]
    rw [mul_assoc', numProd_mul x y l]
    by_cases hl : ∀ i ∈ l, x i = y i
    · rw [if_pos hl, z_mul_numProd R comm y (x i₀) i₀ allSlots (List.mem_finRange i₀)]
      by_cases h0 : x i₀ = y i₀
      · rw [if_pos h0, if_pos]
        intro i hi
        rcases List.mem_cons.mp hi with h' | h'
        · rw [h']; exact h0
        · exact hl i h'
      · rw [if_neg h0, if_neg]
        exact fun h' => h0 (h' i₀ (by simp))
    · rw [if_neg hl, mul_zero_right, if_neg]
      exact fun h' => hl fun i hi => h' i (by simp [hi])

include comm in
/-- **The products `e_x` are orthogonal idempotents.** -/
theorem numProd_mul_all (x y : Fin (n + 2) → F.Pt) :
    (famAlg R).mul (slotProd R x allSlots) (slotProd R y allSlots) =
      if x = y then slotProd R y allSlots else 0 := by
  rw [numProd_mul R comm x y allSlots]
  congr 1
  exact propext ⟨fun h => funext fun i => h i (List.mem_finRange i), fun h i _ => by rw [h]⟩

include comm in
theorem numProd_eq_mul_z (x : Fin (n + 2) → F.Pt) (i : Fin (n + 2)) :
    slotProd R x allSlots = (famAlg R).mul (z R (x i) i) (slotProd R x allSlots) := by
  rw [z_mul_numProd R comm x (x i) i allSlots (List.mem_finRange i), if_pos rfl]

include comm in
theorem numProd_zero_of_sort (x : Fin (n + 2) → F.Pt) {i : Fin (n + 2)} (h : (x i).1 ≠ sort i) :
    slotProd R x allSlots = 0 := by
  rw [numProd_eq_mul_z R comm x i, z_eq_zero R h, mul_zero_left]

include comm in
theorem numProd_zero_of_not_injective (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (x : Fin (n + 2) → F.Pt) (h : ¬ Function.Injective x) : slotProd R x allSlots = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
    by_contra hc
    push_neg at hc
    exact h fun i j e => hc i j e
  rw [numProd_eq_mul_z R comm x i, numProd_eq_mul_z R comm x j, ← mul_assoc', ← hij,
    z_mul_point R full, if_neg hne, mul_zero_left]

include comm in
/-- Some product `e_x` is nonzero: the images at each slot sum to the unit. -/
theorem exists_numProd_ne_zero (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∀ (l : List (Fin (n + 2))), l.Nodup → ∃ x, slotProd R x l ≠ 0
  | [], _ => by
    obtain ⟨x₀, -, -⟩ := exists_injective_sorted (F := F) full
    exact ⟨x₀, famAlg_unit_ne_zero R full⟩
  | i :: l, nd => by
    obtain ⟨x, hx⟩ := exists_numProd_ne_zero full l (List.nodup_cons.mp nd).2
    have hsum : ∑ c, (famAlg R).mul (z R c i) (slotProd R x l) = slotProd R x l := by
      rw [← mul_sum_left', sum_slotImage, unit_mul R comm]
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne hx)
    refine ⟨Function.update x i c, ?_⟩
    simp only [slotProd, Function.update_self]
    have hne : ∀ j ∈ l, Function.update x i c j = x j := by
      intro j hj
      have hji : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (by rw [← e]; exact hj)
      simp [Function.update_of_ne hji]
    rw [numProd_congr R l hne]
    exact hc

/-! ### The renumberings move the products -/

theorem α_injective (g : ∀ t, Equiv.Perm (Fin (F.slotCount sort t))) (x : Fin k → ℂ)
    (h : R.α g *ᵥ x = 0) : x = 0 := by
  have hu : (R.α g)ᴴ * R.α g = 1 := mul_eq_one_comm.mp (R.α_unitary g)
  rw [← Matrix.one_mulVec x, ← hu, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem α_z (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (g : ∀ t, Equiv.Perm (Fin (F.slotCount sort t))) (c : F.Pt) (i : Fin (n + 2)) :
    R.α g *ᵥ z R c i = z R c (slotPerm sort g i) := by
  have h := R.compSlotImage_moves g c i
  funext t
  have e := congrFun (congrFun h t) ()
  simp only [Matrix.mul_apply] at e
  simpa [z, Matrix.mulVec, dotProduct] using e

include comm in
theorem numProd_mul_fixed (y : Fin (n + 2) → F.Pt) (w : Fin k → ℂ)
    (hw : ∀ i, (famAlg R).mul (z R (y i) i) w = w) :
    ∀ (l : List (Fin (n + 2))), (famAlg R).mul (slotProd R y l) w = w
  | [] => unit_mul R comm w
  | i :: l => by
    simp only [slotProd]
    rw [mul_assoc', numProd_mul_fixed y w hw l, hw i]

include comm in
/-- **Every numbering has a nonzero product**: the renumberings act transitively on the numberings. -/
theorem numProd_ne_zero (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (y : Numberings F sort) : slotProd R y.1 allSlots ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_numProd_ne_zero R comm full allSlots (List.nodup_finRange _)
  have inj₀ : Function.Injective x₀ := by
    by_contra h; exact hx₀ (numProd_zero_of_not_injective R comm full x₀ h)
  have srt₀ : ∀ i, (x₀ i).1 = sort i := by
    by_contra h; push_neg at h
    obtain ⟨i, hi⟩ := h
    exact hx₀ (numProd_zero_of_sort R comm x₀ hi)
  have card : Fintype.card (Fin (n + 2)) = Fintype.card F.Pt := by
    rw [Fintype.card_fin, F.card_pt_of_full sort full]
  have bij₀ : Function.Bijective x₀ := (Fintype.bijective_iff_injective_and_card x₀).mpr ⟨inj₀, card⟩
  have bijy : Function.Bijective y.1 :=
    (Fintype.bijective_iff_injective_and_card y.1).mpr ⟨y.2.1, card⟩
  let π : Equiv.Perm (Fin (n + 2)) := (Equiv.ofBijective x₀ bij₀).trans (Equiv.ofBijective y.1 bijy).symm
  have yπ : ∀ i, y.1 (π i) = x₀ i := fun i => by
    simp only [π, Equiv.trans_apply]
    exact Equiv.ofBijective_apply_symm_apply y.1 bijy (x₀ i)
  have hπ : ∀ i, sort (π i) = sort i := fun i => by rw [← y.2.2, yπ, srt₀]
  obtain ⟨g, hg⟩ := slotPerm_surjective sort π hπ
  set w := R.α g *ᵥ slotProd R x₀ allSlots with hwdef
  have hmul := (famAlg_renumber R full g).1
  have hw : ∀ i, (famAlg R).mul (z R (y.1 i) i) w = w := by
    intro i
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [yπ, show π j = slotPerm sort g j by rw [hg], ← α_z R full, hwdef, ← hmul,
      ← numProd_eq_mul_z R comm x₀ j]
  intro h0
  have := numProd_mul_fixed R comm y.1 w hw allSlots
  rw [h0, mul_zero_left] at this
  exact hx₀ (α_injective R g _ this.symm)

/-! ### The isomorphism -/

/-- The linear map from the functions on the numberings to `N`: `f ↦ ∑_x f(x) e_x`. -/
def toNum : (Numberings F sort → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun f := ∑ x, f x • slotProd R x.1 allSlots
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

include comm in
theorem toNum_mul_numProd (f : Numberings F sort → ℂ) (y : Numberings F sort) :
    (famAlg R).mul (toNum R f) (slotProd R y.1 allSlots) = f y • slotProd R y.1 allSlots := by
  change (famAlg R).mul (∑ x, f x • slotProd R x.1 allSlots) _ = _
  rw [mul_sum_smul_left, Finset.sum_eq_single y]
  · rw [numProd_mul_all R comm, if_pos rfl]
  · intro x _ hx
    rw [numProd_mul_all R comm, if_neg (fun e => hx (Subtype.ext e)), smul_zero]
  · simp

include R in
theorem card_numberings (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    Fintype.card (Numberings F sort) = k := by
  classical
  have tr : ((k : ℕ) : ℂ) = (F.regularProjectionOn sort).trace := by
    rw [← R.range, Matrix.trace_mul_comm, R.iso, Matrix.trace_one, Fintype.card_fin]
  rw [F.regularProjectionOn_trace sort] at tr
  simp only [← ite_and] at tr
  rw [Finset.sum_boole] at tr
  have e : Fintype.card (Numberings F sort) =
      (Finset.univ.filter fun x : Fin (n + 2) → F.Pt => Function.Injective x ∧ ∀ i, (x i).1 = sort i).card := by
    rw [← Fintype.card_subtype]
  rw [e]
  exact_mod_cast tr.symm

include comm in
theorem toNum_bijective (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    Function.Bijective (toNum R) := by
  have inj : Function.Injective (toNum R) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    funext y
    have h := toNum_mul_numProd R comm f y
    rw [hf, mul_zero_left] at h
    exact (smul_eq_zero.mp h.symm).resolve_right (numProd_ne_zero R comm full y)
  refine ⟨inj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    card_numberings R full]

include comm in
/-- The value of an element of `N` read off its products with the `e_y`. -/
theorem eq_toNum_of (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (v : Fin k → ℂ)
    (f : Numberings F sort → ℂ)
    (hv : ∀ y : Numberings F sort, (famAlg R).mul v (slotProd R y.1 allSlots) = f y • slotProd R y.1 allSlots) :
    toNum R f = v := by
  obtain ⟨h, rfl⟩ := (toNum_bijective R comm full).2 v
  congr 1
  funext y
  have e := (toNum_mul_numProd R comm h y).symm.trans (hv y)
  have : (h y - f y) • slotProd R y.1 allSlots = 0 := by rw [sub_smul, e, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (numProd_ne_zero R comm full y))).symm

/-- **Lemma 13.28(a), the last clause**: if every passage of the family is the exchange of the basis
vectors, the algebra of numberings is the algebra of the functions on the numberings: a linear
isomorphism from the functions on the numberings onto `N` carries the pointwise product to the
product of `N`, the constant `1` to the unit, and the indicator of the numberings that give the
label `e_a` the number `j` of the wire `L_s` to `γ^{(s)}_j(e_a)`. -/
theorem famAlg_functions (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (hX : ∀ s t, IsExchange (F.cross s t)) :
    ∃ Φ : (Numberings F sort → ℂ) ≃ₗ[ℂ] (Fin k → ℂ),
      (∀ f g, Φ (f * g) = (famAlg R).mul (Φ f) (Φ g)) ∧ Φ 1 = (famAlg R).u ∧
        ∀ s j a, Φ (fun x => if x.1 (F.slotAt sort s j) = ⟨s, a⟩ then 1 else 0) =
          (famWires R full).γ s j a := by
  have comm := (famAlg_comm_iff R full).mpr hX
  refine ⟨LinearEquiv.ofBijective (toNum R) (toNum_bijective R comm full), fun f g => ?_, ?_, ?_⟩
  · simp only [LinearEquiv.ofBijective_apply]
    refine eq_toNum_of R comm full _ _ fun y => ?_
    rw [mul_assoc', toNum_mul_numProd R comm, numMul_smul_right, toNum_mul_numProd R comm, smul_smul,
      Pi.mul_apply, mul_comm]
  · simp only [LinearEquiv.ofBijective_apply]
    refine eq_toNum_of R comm full _ _ fun y => ?_
    rw [unit_mul R comm, Pi.one_apply, one_smul]
  · intro s j a
    simp only [LinearEquiv.ofBijective_apply]
    refine eq_toNum_of R comm full _ _ fun y => ?_
    rw [famγ_eq_z, z_mul_numProd R comm y.1 _ _ allSlots (List.mem_finRange _)]
    by_cases h : y.1 (F.slotAt sort s j) = ⟨s, a⟩
    · rw [if_pos h.symm, if_pos h, one_smul]
    · rw [if_neg (fun e => h e.symm), if_neg h, zero_smul]

end SymPlGH.Paper.StepsWedderburnFunctions
