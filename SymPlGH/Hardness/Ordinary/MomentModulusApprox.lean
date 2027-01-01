module

public import SymPlGH.Hardness.Ordinary.MomentModulusGadget
public import SymPlGH.Hardness.Ordinary.MomentBandAssembly
public import SymPlGH.Hardness.Ordinary.MomentReader
public import SymPlGH.Hardness.Ordinary.MomentModulus

@[expose] public section

attribute [local simp] Function.swap

/-!
# The modulus binary is approximable

See Lemmas 37.2 and 37.4. The class
tensor of the physical modulus gadget at marks `(y, l, y', l')`
(`modClass_approxEven`) is linked to two new marks `u`, `w` by code
projections: `F(u, y)`, `O(u, l)`, `G(u, y')` and `O(w, l')`, where `O` is the
outer code (`O = h⁻¹ F G`, a matrix product through one capped vertex). The
three links of `u` are consecutive in the plane order, so the copies of `u`
are identified (`modLinked_approxEven`). Summed over the outer classes of
`l` and `l'`, the four-cycle is the shift of Lemma 35.11 (`readerCycle_eq`): it
vanishes off equal bases of `y`, `y'`, and with `l` in the class of the
outer label of `u` (the column of ones) and `l'` in the class of the outer
label `k` of `w` it is `h⁻¹ conj U(a, k) U(a', k)`. The chord reads
`γ_y γ_{y'}` on equal bases, so the fields are `γ^n W(n)` at `y` and its
conjugate at `y'`, and the linked tensor is a nonzero constant times
`|d_k(b(u))|²`, the modulus binary (`modLinked_eq`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-! ### Linking a mark through a binary -/

/-- The first of four marks is linked by a binary to a new last mark. -/
theorem ApproxEven.link4 {T : (Fin 4 → Fin L.order) → ℂ} {B : (Fin 2 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 4) (hB : B ∈ ApproxEven P L 2) :
    (fun x : Fin 4 → Fin L.order => ∑ c, B ![x 3, c] * T ![c, x 0, x 1, x 2]) ∈ ApproxEven P L 4 := by
  have J := ApproxEven.juxt hB hT
  have R := ApproxEven.rotateBlocks (a := 1) (b := 5) J
  have Cp := ApproxEven.cap (k := 4) R
  refine ApproxEven.congr Cp fun x => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The first of three marks is linked by a binary to a new last mark. -/
theorem ApproxEven.link3 {T : (Fin 3 → Fin L.order) → ℂ} {B : (Fin 2 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 3) (hB : B ∈ ApproxEven P L 2) :
    (fun x : Fin 3 → Fin L.order => ∑ c, B ![x 2, c] * T ![c, x 0, x 1]) ∈ ApproxEven P L 3 := by
  have J := ApproxEven.juxt hB hT
  have R := ApproxEven.rotateBlocks (a := 1) (b := 4) J
  have Cp := ApproxEven.cap (k := 3) R
  refine ApproxEven.congr Cp fun x => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The first of two marks is linked by a binary to a new last mark. -/
theorem ApproxEven.link2 {T : (Fin 2 → Fin L.order) → ℂ} {B : (Fin 2 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 2) (hB : B ∈ ApproxEven P L 2) :
    (fun x : Fin 2 → Fin L.order => ∑ c, B ![x 1, c] * T ![c, x 0]) ∈ ApproxEven P L 2 := by
  have J := ApproxEven.juxt hB hT
  have R := ApproxEven.rotateBlocks (a := 1) (b := 3) J
  have Cp := ApproxEven.cap (k := 2) R
  refine ApproxEven.congr Cp fun x => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The last two of four marks identified. -/
theorem ApproxEven.merge43 {T : (Fin 4 → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L 4) :
    (fun x : Fin 3 → Fin L.order => T ![x 0, x 1, x 2, x 2]) ∈ ApproxEven P L 3 := by
  refine ApproxEven.congr (ApproxEven.merge (a := 2) (b := 1) hT) fun x => ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- The last two of three marks identified. -/
theorem ApproxEven.merge32 {T : (Fin 3 → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L 3) :
    (fun x : Fin 2 → Fin L.order => T ![x 0, x 1, x 1]) ∈ ApproxEven P L 2 := by
  refine ApproxEven.congr (ApproxEven.merge (a := 1) (b := 1) hT) fun x => ?_
  congr 1; funext i; fin_cases i <;> rfl

variable {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-! ### The code projections -/

/-- For a non-hard presentation and an extremal pump, the F-code binary is even approximable. -/
theorem codeF_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    codeF C ∈ ApproxEven P L 2 := by
  refine ApproxEven.congr (approxEven_fIndicator nh hX C) fun x => ?_
  unfold fIndicator codeF
  split_ifs with h1 h2 h2 <;> simp_all [fClass, sameF, Prod.ext_iff]

/-- For a non-hard presentation and an extremal pump, the G-code binary is even approximable. -/
theorem codeG_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    codeG C ∈ ApproxEven P L 2 := by
  refine ApproxEven.congr (approxEven_gInd nh hX C) fun x => ?_
  unfold NoPump.gInd codeG
  split_ifs with h1 h2 h2 <;> simp_all [NoPump.gKey, sameG, Prod.ext_iff]

/-- The outer code projection: equal outer labels. -/
def codeO (x : Fin 2 → Fin L.order) : ℂ := by
  classical
  exact if (C.label (x 0)).1 = (C.label (x 1)).1 then 1 else 0

/-- `F G = h · O`: the product of the code projections through one vertex. -/
theorem sum_codeF_codeG (u v : Fin L.order) :
    ∑ c, codeF C ![u, c] * codeG C ![c, v] = (C.h : ℂ) * codeO C ![v, u] := by
  rw [sum_label C]
  obtain ⟨⟨iu, pu, xu, au⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨iv, pv, xv, av⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  simp only [codeF, codeG, codeO, sameF, sameG, label_colour, Matrix.cons_val_zero,
    Matrix.cons_val_one, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single iu]
  · rw [Finset.sum_eq_single pu]
    · rw [Finset.sum_eq_single xv]
      · by_cases h : iv = iu
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro x _ hx; refine Finset.sum_eq_zero fun a _ => ?_; simp [hx]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
      simp [Ne.symm hp]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
    simp [Ne.symm hi]
  · simp

/-- For a non-hard presentation and an extremal pump, the O-code binary is even approximable. -/
theorem codeO_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    codeO C ∈ ApproxEven P L 2 := by
  have h := ApproxEven.smul (ApproxEven.link2 (codeG_approxEven C nh hX) (codeF_approxEven C nh hX))
    ((C.h : ℂ)⁻¹)
  refine ApproxEven.congr h fun x => ?_
  rw [sum_codeF_codeG, ← mul_assoc, inv_mul_cancel₀ (h_ne_zero C), one_mul]
  congr 1; funext i; fin_cases i <;> rfl

/-! ### The linked tensor -/

/-- The modulus gadget linked to the marks `u` and `w`. -/
def modLinked (n : ℕ) (u w : Fin L.order) : ℂ :=
  ∑ c₃, codeO C ![w, c₃] * ∑ c₂, codeG C ![u, c₂] * ∑ c₁, codeO C ![u, c₁] *
    ∑ c₀, codeF C ![u, c₀] * modClass P L n ![c₀, c₁, c₂, c₃]

/-- For a non-hard presentation, an extremal pump and unit diagonal, the linked modulus binary is
    even approximable. -/
theorem modLinked_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun x : Fin 2 → Fin L.order => modLinked C n (x 0) (x 1)) ∈ ApproxEven P L 2 := by
  have hF := codeF_approxEven C nh hX
  have hG := codeG_approxEven C nh hX
  have hO := codeO_approxEven C nh hX
  have A1 := ApproxEven.link4 (modClass_approxEven P L hdiag n) hF
  have A2 := ApproxEven.link4 A1 hO
  have A3 := ApproxEven.merge43 A2
  have A4 := ApproxEven.link3 A3 hG
  have A5 := ApproxEven.merge32 A4
  have A6 := ApproxEven.link2 A5 hO
  refine ApproxEven.congr A6 fun x => ?_
  simp only [modLinked, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-! ### The linked tensor in chart labels -/

/-- The core of the lift is symmetric. -/
theorem core_symm' (a b : Fin L.order) : L.core b a = L.core a b :=
  SymPlGH.Hardness.Ordinary.core_symm' ..

/-- Every gauge sign squares to one. -/
theorem gauge_mul_self (u : Fin L.order) : C.gauge u * C.gauge u = 1 := by
  rcases C.gauge_sign u with h | h <;> rw [h] <;> norm_num

/-- The four-cycle of the gadget. -/
def modCycle (c₀ c₁ c₂ c₃ : Fin L.order) : ℂ :=
  L.core c₀ c₁ * star (L.core c₁ c₂) * L.core c₂ c₃ * star (L.core c₃ c₀)

/-- The chord and the two fields of the gadget. -/
def modFields (n : ℕ) (c₀ c₂ : Fin L.order) : ℂ :=
  L.core c₂ c₀ ^ (n % 2) * classMoment L n c₀ * star (classMoment L n c₂)

/-- The class value of the modulus gadget splits into the modulus cycle times the fields. -/
theorem modClass_split (n : ℕ) (c₀ c₁ c₂ c₃ : Fin L.order) :
    modClass P L n ![c₀, c₁, c₂, c₃] = modCycle c₀ c₁ c₂ c₃ * modFields n c₀ c₂ := by
  simp only [modClass, modCycle, modFields, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The passage with its two outer legs led to outer classes** (Lemma 35.11). -/
theorem sum_modCycle (c₀ c₂ u w : Fin L.order) :
    ∑ c₁, ∑ c₃, codeO C ![u, c₁] * codeO C ![w, c₃] * modCycle c₀ c₁ c₂ c₃ =
      ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) *
        readerCycle C c₀ c₂ (C.label u).1 (C.label w).1 := by
  have hN : ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) ≠ 0 := by
    have := h_ne_zero C
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    exact mul_ne_zero this (mul_ne_zero (mul_ne_zero (h_ne_zero C) hs) (pow_ne_zero _ two_ne_zero))
  unfold readerCycle
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hterm : ∀ c₁ c₃, modCycle c₀ c₁ c₂ c₃ =
      gcore C c₀ c₁ * gcore C c₂ c₃ * conj (gcore C c₀ c₃) * conj (gcore C c₂ c₁) := by
    intro c₁ c₃
    unfold modCycle gcore
    rw [core_symm' c₂ c₁, core_symm' c₀ c₃]
    simp only [Complex.star_def, map_mul, NoPump.gauge_conj C]
    have key : ∀ A B : ℂ, B = A * ((C.gauge c₀ * C.gauge c₀) * (C.gauge c₁ * C.gauge c₁) *
        (C.gauge c₂ * C.gauge c₂) * (C.gauge c₃ * C.gauge c₃)) → A = B := by
      intro A B h
      rw [h, gauge_mul_self, gauge_mul_self, gauge_mul_self, gauge_mul_self]
      ring
    apply key
    ring
  simp only [hterm]
  have hO : ∀ (v : Fin L.order) (g : Fin L.order → ℂ),
      ∑ c, codeO C ![v, c] * g c =
        ∑ r : Fin C.s, ∑ y : Cube C.e, ∑ b : Fin C.h, g (colour C (C.label v).1 r y b) := by
    intro v g
    rw [sum_label C]
    simp only [codeO, label_colour, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.sum_eq_single (C.label v).1]
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm hi]
    · simp
  have e1 : ∀ c₁, ∑ c₃, codeO C ![u, c₁] * codeO C ![w, c₃] *
      (gcore C c₀ c₁ * gcore C c₂ c₃ * conj (gcore C c₀ c₃) * conj (gcore C c₂ c₁)) =
      codeO C ![u, c₁] * ∑ c₃, codeO C ![w, c₃] *
        (gcore C c₀ c₁ * gcore C c₂ c₃ * conj (gcore C c₀ c₃) * conj (gcore C c₂ c₁)) := by
    intro c₁
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1]
  rw [hO u]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hO w]

/-- The linked modulus binary splits into the F- and G-codes, the fields and the reader cycle. -/
theorem modLinked_split (n : ℕ) (u w : Fin L.order) :
    modLinked C n u w = ∑ c₀, ∑ c₂, codeF C ![u, c₀] * codeG C ![u, c₂] * modFields n c₀ c₂ *
      (((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) * readerCycle C c₀ c₂ (C.label u).1 (C.label w).1) := by
  set T : Fin L.order → Fin L.order → Fin L.order → Fin L.order → ℂ := fun c₀ c₁ c₂ c₃ =>
    codeF C ![u, c₀] * codeG C ![u, c₂] * modFields n c₀ c₂ *
      (codeO C ![u, c₁] * codeO C ![w, c₃] * modCycle c₀ c₁ c₂ c₃) with hT
  have flat : modLinked C n u w = ∑ c₃, ∑ c₂, ∑ c₁, ∑ c₀, T c₀ c₁ c₂ c₃ := by
    unfold modLinked
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₃ _ => Finset.sum_congr rfl fun c₂ _ =>
      Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₀ _ => ?_
    rw [hT, modClass_split]
    ring
  have comm : ∑ c₃, ∑ c₂, ∑ c₁, ∑ c₀, T c₀ c₁ c₂ c₃ = ∑ c₀, ∑ c₂, ∑ c₁, ∑ c₃, T c₀ c₁ c₂ c₃ := by
    calc _ = ∑ c₃, ∑ c₂, ∑ c₀, ∑ c₁, T c₀ c₁ c₂ c₃ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c₃, ∑ c₀, ∑ c₂, ∑ c₁, T c₀ c₁ c₂ c₃ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c₀, ∑ c₃, ∑ c₂, ∑ c₁, T c₀ c₁ c₂ c₃ := Finset.sum_comm
      _ = ∑ c₀, ∑ c₂, ∑ c₃, ∑ c₁, T c₀ c₁ c₂ c₃ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [flat, comm]
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  rw [← sum_modCycle C c₀ c₂ u w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.mul_sum]

/-- Powers of a gauge sign depend only on the exponent modulo two. -/
theorem gauge_pow_mod (u : Fin L.order) (n : ℕ) : C.gauge u ^ (n % 2) = C.gauge u ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, sq, gauge_mul_self, one_pow, mul_one]

/-- One term of the linked tensor in chart labels. -/
theorem modLinked_term (n : ℕ) (iu : Fin C.h) (pu : Fin C.s) (xu : Cube C.e) (au : Fin C.h)
    (k : Fin C.h) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (a' : Fin C.h) :
    codeF C ![colour C iu pu xu au, colour C i p x a] * codeG C ![colour C iu pu xu au, colour C i' p' x' a'] *
        modFields n (colour C i p x a) (colour C i' p' x' a') *
        readerCycle C (colour C i p x a) (colour C i' p' x' a') iu k =
      if i = iu ∧ p = pu ∧ x = xu ∧ i' = iu ∧ p' = pu ∧ x' = xu then
        (C.h : ℂ)⁻¹ * ((conj (C.U iu a k) * field C n iu pu xu a) *
          conj (conj (C.U iu a' k) * field C n iu pu xu a'))
      else 0 := by
  simp only [codeF, codeG, sameF, sameG, label_colour, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [readerCycle_eq]
  by_cases hc : i = iu ∧ p = pu ∧ x = xu ∧ i' = iu ∧ p' = pu ∧ x' = xu
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
    simp only [and_self, ite_true, one_mul, C.U_one, map_one, mul_one]
    unfold modFields field
    rw [core_eq_gauge C, gcore_same, matchPhase_self, mul_one, mul_pow, gauge_pow_mod, gauge_pow_mod]
    simp only [Complex.star_def, map_mul, map_pow, NoPump.gauge_conj C, Complex.conj_conj]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    by_cases hF : iu = i ∧ pu = p
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hF)]
      by_cases hG : iu = i' ∧ xu = x'
      · have hR : ¬ (i = i' ∧ p = p' ∧ x = x') := by
          rintro ⟨h1, h2, h3⟩
          exact hc ⟨hF.1.symm, hF.2.symm, h3.trans hG.2.symm, hG.1.symm, h2.symm.trans hF.2.symm,
            hG.2.symm⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hG), ite_eq_right_of_eq_false _ _ (eq_false hR)]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hG)]
        ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hF)]
      ring

/-- **The linked tensor is a constant times the modulus binary** (Lemma 37.4). -/
theorem modLinked_eq (n : ℕ) (u w : Fin L.order) :
    modLinked C n u w = ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e) * C.h) * modulusBinary C n ![u, w] := by
  rw [modLinked_split]
  obtain ⟨⟨iu, pu, xu, au⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨iw, pw, xw, aw⟩, rfl⟩ : ∃ l, C.label.symm l = w := ⟨C.label w, by simp⟩
  have hu : C.label.symm (iu, pu, xu, au) = colour C iu pu xu au := rfl
  simp only [Equiv.apply_symm_apply, hu, label_colour]
  simp only [sum_label C]
  have e : ∀ i p x a i' p' x' a', codeF C ![colour C iu pu xu au, colour C i p x a] *
      codeG C ![colour C iu pu xu au, colour C i' p' x' a'] *
        modFields n (colour C i p x a) (colour C i' p' x' a') *
      ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e) *
        readerCycle C (colour C i p x a) (colour C i' p' x' a') iu iw) =
      ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) *
        if i = iu ∧ p = pu ∧ x = xu ∧ i' = iu ∧ p' = pu ∧ x' = xu then
          (C.h : ℂ)⁻¹ * ((conj (C.U iu a iw) * field C n iu pu xu a) *
            conj (conj (C.U iu a' iw) * field C n iu pu xu a'))
        else 0 := by
    intro i p x a i' p' x' a'
    rw [← modLinked_term C n iu pu xu au iw]
    ring
  simp only [e, ← Finset.mul_sum]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  have hsum : ∑ a, ∑ a', (C.h : ℂ)⁻¹ * ((conj (C.U iu a iw) * field C n iu pu xu a) *
      conj (conj (C.U iu a' iw) * field C n iu pu xu a')) =
      (C.h : ℂ) * (Complex.normSq (modulusReader C n iu pu iw xu) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
    unfold modulusReader
    simp only [map_mul, map_inv₀, map_natCast]
    have := h_ne_zero C
    have e2 : ∀ a, C.gauge (C.label.symm (iu, pu, xu, a)) ^ n *
        classMoment L n (C.label.symm (iu, pu, xu, a)) = field C n iu pu xu a := fun a => rfl
    simp only [e2]
    field_simp
  rw [hsum]
  simp only [modulusBinary, Matrix.cons_val_zero, Matrix.cons_val_one,
    Equiv.apply_symm_apply, label_colour]
  have := h_ne_zero C
  field_simp

/-! ### The moduli lines -/

/-- **The modulus binary is an approximable even binary** (Lemma 37.2). -/
theorem modulusBinary_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) : modulusBinary C n ∈ ApproxEven P L 2 := by
  have hκ : ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e) * C.h) ≠ 0 := by
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    exact mul_ne_zero (mul_ne_zero this (mul_ne_zero (mul_ne_zero (h_ne_zero C) hs)
      (pow_ne_zero _ two_ne_zero))) (h_ne_zero C)
  refine ApproxEven.congr (ApproxEven.smul (modLinked_approxEven C nh hX hdiag n)
    ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e) * C.h)⁻¹) fun x => ?_
  rw [modLinked_eq, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  funext i; fin_cases i <;> rfl

/-- The values of the modulus binary lie in a conjugation-closed field
containing the hidden characters and the gauged moments. -/
theorem modulusBinary_mem_range {K : Type} [Field K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z)) (n : ℕ)
    (hU : ∀ i a k, C.U i a k ∈ Set.range ι)
    (hfield : ∀ i p x a, field C n i p x a ∈ Set.range ι) (u : Fin 2 → Fin L.order) :
    modulusBinary C n u ∈ Set.range ι := by
  have hconj : ∀ z, z ∈ ι.fieldRange → conj z ∈ ι.fieldRange := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := conjι z
    exact ⟨z', hz'⟩
  have hr : ∀ i p k x, modulusReader C n i p k x ∈ ι.fieldRange := by
    intro i p k x
    unfold modulusReader
    refine ι.fieldRange.mul_mem (ι.fieldRange.inv_mem (natCast_mem ι.fieldRange _))
      (ι.fieldRange.sum_mem fun a _ => ι.fieldRange.mul_mem (hconj _ ?_) ?_)
    · obtain ⟨z, hz⟩ := hU i a k
      exact ⟨z, hz⟩
    · obtain ⟨z, hz⟩ := hfield i p x a
      exact ⟨z, hz⟩
  have h := ι.fieldRange.mul_mem (hconj _ (hr (C.label (u 0)).1 (C.label (u 0)).2.1 (C.label (u 1)).1
    (C.label (u 0)).2.2.1)) (hr (C.label (u 0)).1 (C.label (u 0)).2.1 (C.label (u 1)).1
    (C.label (u 0)).2.2.1)
  rw [← Complex.normSq_eq_conj_mul_self] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz⟩

/-- **The moduli lines** (Lemma 37.4) at a number field containing the
hidden characters and the gauged moments, from the no-pump and torsion
conditions of the residual calculus. -/
theorem moduliLines_of (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z))
    (noPump : ResidualNoPump C ι) (torsion : ResidualTorsion C ι) (n : ℕ)
    (hU : ∀ i a k, C.U i a k ∈ Set.range ι)
    (hfield : ∀ i p x a, field C n i p x a ∈ Set.range ι) : ModuliLines C n :=
  modulusValue_schurRays C ι conjι noPump torsion n (modulusBinary_approxEven C nh hX hdiag n)
    (modulusBinary_mem_range C ι conjι n hU hfield)

end SymPlGH.Hardness.Ordinary.Moments
