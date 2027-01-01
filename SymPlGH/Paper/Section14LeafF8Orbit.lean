module

public import SymPlGH.Paper.Section14LeafF8Variants
public import SymPlGH.Paper.Section14LeafF8
public import SymPlGH.Even.Direct.CarryVariantTransport

/-!
# The orbit `{c₁, c₃}` of the wire of the square classes, for `F₈` (Section 14)

Section 14, the paragraph on `F₈` in the subsection on the label wires: in the basis `χ_m = ∑_J i^{mJ} e_J` of the
square classes the passages are monomial,

  `c_u(χ_m ⊗ e_x) = e_{x - 2mu} ⊗ χ_m`,   `τ^{(a)}(e_K ⊗ e_J) = e_J ⊗ e_{2J - K}`,

and the left colour passes `W^{(a)}` from `x` to `x + 2t` on the line of `χ_{(a-2)t-x}`; comparing the two sides of
the relation `F_{AD}(c_u ⊗ 1) = (1 ⊗ c_{u'}) F_{DA}` gives `u' ≡ -u`: the range of the squares `W^{(a)}` carries
`c_u` to `c_{-u}` for every odd `u`, so `𝒪 = {c₁, c₃}` and every range of the squares exchanges its two elements.

This file proves it for the formal carriers of half-degree one at every choice of the route data:

* `carrierLeft_apply`: the passage of the left colour through the carrier, on the square classes;
* `carrierLeft_mulVec`, `carrierPass_mulVec`, `leftClassPass_mulVec`: the three passages are monomial in the bases
  `χ` of the square classes;
* `carrier_slide_F8`: the relation `F_{AD}(c_{a+2} ⊗ 1) = (1 ⊗ c_a) F_{DA}` at the carrier `a → a - 2`;
* `carryVariantMap_shifted`: the carrier sends `c_{a+2}` to `c_a`;
* `orbit_F8`: every carrier of half-degree one exchanges the two variants `c₁ ≠ c₃`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Record.Direct
open scoped Matrix Kronecker

section Left

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

/-- The passage of the left colour through the carrier of `tag`, on the square classes of the carrier. -/
def carrierLeft (tag : RightCarryLabel period phasePeriod) : Matrix (Fine × Fin 8) (Fin 8 × Fine) ℂ :=
  (C.packetAt DL.control tag).val.left.operator

theorem one_mul_odd : ((1 : ZMod 8)).val % 2 = 1 := by decide

include fourier in
/-- **The left colour passes the carrier on the square classes**: from the colour `i` to the colour `o`, between the
lines `c'` and `c` of the carrier, with the coefficient `¼ [M even] ζ^{(c - c') M}`, `M = b o - a i` for the carrier
`a → b`. -/
theorem carrierLeft_apply (tag : RightCarryLabel period phasePeriod) (c c' : Fine) (o i : Fin 8) :
    carrierLeft D DL DR C tag (c, o) (i, c') =
      if ((tag.finish.val.val : ZMod 8) * o.val - (tag.start.val.val : ZMod 8) * i.val).val % 2 = 0 then
        (1 / 4 : ℂ) * e (1 * (((classNum conj c).val : ZMod 8) - (classNum conj c').val) *
          ((tag.finish.val.val : ZMod 8) * o.val - (tag.start.val.val : ZMod 8) * i.val))
      else 0 := by
  have compatible := DR.control.compatible
  have hw := chart_width_eq_two read conj compatible fourier C.fine
  have hJ : (FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard
      C.fine (C.coarse tag.power)).carryChart = phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) := by
    show phasedClassChart (fieldReaderClass rows) C.fine.width
      (read ∘ fun x => fieldReaderPhase conj rows 8 x ^ tag.power.val) = _
    rw [hw]
    congr 1
    funext x
    simp [fieldReaderPhase_eq_one read conj compatible fourier]
  unfold carrierLeft
  rw [C.packetAt_leftRead DL.control tag, hJ, restrictProbePassage_apply']
  simp only [neutralWeight, Matrix.smul_apply, leftChargedCycleMatrix, Matrix.of_apply,
    leftChargedCycleVector, map_pow, fourier, e_pow, star_e, star_mul', neg_neg, smul_eq_mul]
  set M : ZMod 8 := (tag.finish.val.val : ZMod 8) * o.val - (tag.start.val.val : ZMod 8) * i.val with hM
  have hR : ∀ a b : Fin 8, e (-(((tag.start.val.val : ℕ) : ZMod 8) * (i.val * a.val))) *
      e (((tag.finish.val.val : ℕ) : ZMod 8) * (o.val * a.val)) *
      (e (((tag.start.val.val : ℕ) : ZMod 8) * (i.val * b.val)) *
        e (-(((tag.finish.val.val : ℕ) : ZMod 8) * (o.val * b.val)))) =
      e (1 * ((a.val : ZMod 8) - b.val) * M) := by
    intro a b
    simp only [← e_add]
    congr 1
    rw [hM]; ring
  simp only [hR, show ((8 : ℕ) : ℂ)⁻¹ = 1 / 8 by norm_num]
  simp only [fieldReaderClass_eq_iff_classNum read conj compatible fourier]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_class₂]
  simp only [Fin.val_mk]
  set k := (classNum conj c) with hk
  set k' := (classNum conj c') with hk'
  set e₀ := e (1 * ((k.val : ZMod 8) - k'.val) * M) with he₀
  have e2 : e (1 * (((k.val + 4 : ℕ) : ZMod 8) - ((k'.val : ℕ) : ZMod 8)) * M) = e₀ * e (4 * (1 * M)) := by
    rw [he₀, ← e_add]; congr 1; push_cast; ring
  have e3 : e (1 * (((k.val : ℕ) : ZMod 8) - ((k'.val + 4 : ℕ) : ZMod 8)) * M) = e₀ * e (4 * -(1 * M)) := by
    rw [he₀, ← e_add]; congr 1; push_cast; ring
  have e4 : e (1 * (((k.val + 4 : ℕ) : ZMod 8) - ((k'.val + 4 : ℕ) : ZMod 8)) * M) = e₀ := by
    rw [he₀]; congr 1; push_cast; ring
  rw [e2, e3, e4, four_terms, pair_sum 1 M one_mul_odd]
  split_ifs <;> ring

end Left

/-! ## Products of vectors and monomial passages -/

section Generic

variable {X Y U S : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype S]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq S]

/-- **Two passages in succession on a product vector.** -/
theorem successiveCablePassage_mulVec (left : Matrix (Y × U) (U × Y) ℂ) (right : Matrix (Y × S) (S × Y) ℂ)
    (W₁ : U → ℂ) (W₂ : S → ℂ) (W₃ : Y → ℂ) (R₁ : Y → ℂ) (R₂ : S → ℂ) (L₁ : Y → ℂ) (L₂ : U → ℂ)
    (hR : right *ᵥ (fun q : S × Y => W₂ q.1 * W₃ q.2) = fun r : Y × S => R₁ r.1 * R₂ r.2)
    (hL : left *ᵥ (fun q : U × Y => W₁ q.1 * R₁ q.2) = fun r : Y × U => L₁ r.1 * L₂ r.2) :
    successiveCablePassage left right *ᵥ (fun q : (U × S) × Y => W₁ q.1.1 * W₂ q.1.2 * W₃ q.2) =
      fun r : Y × (U × S) => L₁ r.1 * L₂ r.2.1 * R₂ r.2.2 := by
  funext ⟨x, d, a⟩
  have hR' : ∀ y, ∑ q : S × Y, right (y, a) q * (W₂ q.1 * W₃ q.2) = R₁ y * R₂ a := fun y =>
    congrFun hR (y, a)
  have hL' : ∑ q : U × Y, left (x, d) q * (W₁ q.1 * R₁ q.2) = L₁ x * L₂ d := congrFun hL (x, d)
  simp only [Matrix.mulVec, dotProduct, successiveCablePassage, Matrix.mul_apply, passageBlock] at hR' hL' ⊢
  rw [Fintype.sum_prod_type] at hL'
  simp only [Fintype.sum_prod_type] at hR'
  calc ∑ q : (U × S) × Y, (∑ y, left (x, d) (q.1.1, y) * right (y, a) (q.1.2, q.2)) *
          (W₁ q.1.1 * W₂ q.1.2 * W₃ q.2)
      = ∑ d' : U, ∑ y : Y, left (x, d) (d', y) * W₁ d' *
          ∑ a' : S, ∑ y' : Y, right (y, a) (a', y') * (W₂ a' * W₃ y') := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d' _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        trans ∑ a' : S, ∑ y : Y, ∑ y' : Y, left (x, d) (d', y) * W₁ d' * (right (y, a) (a', y') * (W₂ a' * W₃ y'))
        · refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          ring
        · exact Finset.sum_comm
    _ = R₂ a * ∑ d' : U, ∑ y : Y, left (x, d) (d', y) * (W₁ d' * R₁ y) := by
        simp only [hR', Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = _ := by rw [hL']; ring

/-- A passage on the first factor of a product vector. -/
theorem kronecker_one_mulVec {V : Type} [Fintype V] [DecidableEq V] (v : Matrix V U ℂ) (W : U → ℂ) (w : Y → ℂ) :
    (v ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (fun q : U × Y => W q.1 * w q.2) = fun r : V × Y => (v *ᵥ W) r.1 * w r.2 := by
  funext ⟨p, y⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- A passage on the second factor of a product vector. -/
theorem one_kronecker_mulVec {V : Type} [Fintype V] [DecidableEq V] (t : Matrix V U ℂ) (w : Y → ℂ) (W : U → ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ t) *ᵥ (fun q : Y × U => w q.1 * W q.2) = fun r : Y × V => w r.1 * (t *ᵥ W) r.2 := by
  funext ⟨y, p⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

end Generic

/-! ## Finite facts -/

/-- Half of an even element of `ℤ/8`. -/
def hv (M : ZMod 8) : ZMod 8 := ((M.val / 2 : ℕ) : ZMod 8)

theorem two_hv (M : ZMod 8) (h : M.val % 2 = 0) : M = 2 * hv M := by
  revert M; decide

theorem red_hv_iff (M : ZMod 8) (n : ZMod 4) (h : M.val % 2 = 0) :
    red (hv M) = n ↔ M = 2 * (n.val : ZMod 8) := by
  revert M n; decide

/-- The colour reached by the left colour `x` past the carrier `a → b` on the line `χ_n`: `b (a x + 2n)`. -/
def po (a b : ZMod 8) (x : Fin 8) (n : ZMod 4) : Fin 8 :=
  ⟨(b * (a * x.val + 2 * n.val)).val, ZMod.val_lt _⟩

theorem po_iff (a b : ZMod 8) (hb : b.val % 2 = 1) (x o : Fin 8) (n : ZMod 4) :
    o = po a b x n ↔ b * o.val - a * x.val = 2 * (n.val : ZMod 8) := by
  revert a b x o n; decide

theorem even_of_eq_two_mul (M : ZMod 8) (n : ZMod 4) (h : M = 2 * (n.val : ZMod 8)) : M.val % 2 = 0 := by
  subst h; revert n; decide

theorem odd_four_mul_iff (u m d : ZMod 4) (hu : u.val % 2 = 1) : m - u * d = 0 ↔ d = u * m := by
  revert u m d; decide

theorem odd_sq (u : ZMod 4) (hu : u.val % 2 = 1) : u * u = 1 := by
  revert u; decide

theorem slide_positions (s : ZMod 8) (hs : s.val % 2 = 1) (x : Fin 8) (m n : ZMod 4) :
    po s (s - 2) (sh x (-((red s + 2) * m))) (2 * m + n) = sh (po s (s - 2) x n) (-(red s * -m)) := by
  revert s x m n; decide

theorem red_natCast_val (k : ZMod 4) : red ((k.val : ℕ) : ZMod 8) = k := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-! ## The monomial passages in the bases `χ` -/

section Monomial

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

/-- **The basis `χ_m = ½ ∑_J i^{mJ} e_J`** of the square classes. -/
def chi (m : ZMod 4) (c : Fine) : ℂ := ii (m * classNum conj c) / 2

include fourier in
theorem sum_fine (g : ZMod 4 → ℂ) : ∑ c : Fine, g (classNum conj c) = ∑ m : ZMod 4, g m :=
  (classNum_bijective (P := D.presentation) read conj DR.control.compatible fourier).sum_comp g

include fourier in
/-- **`τ` in the bases `χ`**: `τ(χ_m ⊗ χ_n) = χ_{2m+n} ⊗ χ_{-m}` (label `χ_m`, line `χ_n` of the carrier). -/
theorem carrierPass_mulVec (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1) (m N : ZMod 4) :
    SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag *ᵥ (fun q : Fine × Fine => chi D DR m q.1 * chi D DR N q.2) =
      fun r : Fine × Fine => chi D DR (2 * m + N) r.1 * chi D DR (-m) r.2 := by
  funext ⟨k, o⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, SymPlGH.Paper.LeafF8.carrierPass,
    carrierClassPassage_F8 D DR.control fourier DL.control C tag hk, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  simp only [chi]
  let g : ZMod 4 → ℂ := fun j => if classNum conj o + j = 2 * classNum conj k then
    ii (m * j) / 2 * (ii (N * classNum conj k) / 2) else 0
  have h2 : ∀ c : Fine, (if classNum conj o + classNum conj c = 2 * classNum conj k then
      ii (m * classNum conj c) / 2 * (ii (N * classNum conj k) / 2) else 0) = g (classNum conj c) := fun c => rfl
  rw [Finset.sum_congr rfl (fun c _ => h2 c), sum_fine D DR fourier g]
  simp only [g]
  rw [Finset.sum_eq_single (2 * classNum conj k - classNum conj o)]
  · simp only [add_sub_cancel, ite_true]
    rw [div_mul_div_comm, div_mul_div_comm, ← ii_add, ← ii_add]
    congr 2
    ring
  · intro j _ hj
    have : ¬ classNum conj o + j = 2 * classNum conj k := fun h => hj (by rw [← h]; ring)
    simp [this]
  · simp

include fourier in
/-- **The left colour passes the carrier monomially in the bases `χ`**: for the carrier `a → b`, the colour `x` on
the line `χ_n` goes to the colour `b (a x + 2n)` on the same line (`b² = 1` in `ℤ/8`). -/
theorem carrierLeft_mulVec (tag : RightCarryLabel period phasePeriod) (x : Fin 8) (n : ZMod 4) :
    carrierLeft D DL DR C tag *ᵥ (fun q : Fin 8 × Fine => (if q.1 = x then 1 else 0) * chi D DR n q.2) =
      fun r : Fine × Fin 8 => chi D DR n r.1 *
        (if r.2 = po ((tag.start.val.val : ℕ) : ZMod 8) ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0) := by
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hb : (((tag.finish.val.val : ℕ) : ZMod 8)).val % 2 = 1 :=
    natCast_val_mod_two (odd_of_coprime h8' tag.finish.property)
  funext ⟨c, o⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x (fun i _ hi => by simp [hi]) (by simp)]
  simp only [ite_true, carrierLeft_apply D DL DR C fourier]
  set M : ZMod 8 := ((tag.finish.val.val : ℕ) : ZMod 8) * o.val - ((tag.start.val.val : ℕ) : ZMod 8) * x.val
    with hM
  have hpo : o = po ((tag.start.val.val : ℕ) : ZMod 8) ((tag.finish.val.val : ℕ) : ZMod 8) x n ↔
      M = 2 * (n.val : ZMod 8) := po_iff _ _ hb x o n
  by_cases hev : M.val % 2 = 0
  · simp only [hev, ite_true]
    set h := red (hv M) with hh
    have hexp : ∀ c' : Fine, e (1 * (((classNum conj c).val : ZMod 8) - (classNum conj c').val) * M) =
        ii ((classNum conj c - classNum conj c') * h) := by
      intro c'
      rw [two_hv M hev, show ∀ a : ZMod 8, 1 * a * (2 * hv M) = 2 * (a * hv M) from fun a => by ring,
        e_two_mul_eq_ii, map_mul, map_sub, red_natCast_val, red_natCast_val]
    simp only [hexp, chi]
    let g : ZMod 4 → ℂ := fun j => 1 / 4 * ii ((classNum conj c - j) * h) * (ii (n * j) / 2)
    rw [Finset.sum_congr rfl (fun c' _ => (rfl : _ = g (classNum conj c'))), sum_fine D DR fourier g]
    have hg : ∀ j, g j = (1 / 8 * ii (classNum conj c * h)) * ii ((n - h) * j) := by
      intro j
      simp only [g]
      rw [show (1 / 4 : ℂ) * ii ((classNum conj c - j) * h) * (ii (n * j) / 2) =
        1 / 8 * (ii ((classNum conj c - j) * h) * ii (n * j)) by ring, ← ii_add, mul_assoc, ← ii_add]
      congr 2; ring
    simp only [hg, ← Finset.mul_sum, sum_ii, sub_eq_zero]
    by_cases hn : n = h
    · have : M = 2 * (n.val : ZMod 8) := (red_hv_iff M n hev).mp hn.symm
      rw [if_pos hn, if_pos (hpo.mpr this), ← hn]
      ring
    · have : ¬ o = po ((tag.start.val.val : ℕ) : ZMod 8) ((tag.finish.val.val : ℕ) : ZMod 8) x n := fun e' =>
        hn ((red_hv_iff M n hev).mpr (hpo.mp e')).symm
      rw [if_neg hn, if_neg this]
      ring
  · simp only [hev, ite_false, zero_mul, Finset.sum_const_zero]
    have : ¬ o = po ((tag.start.val.val : ℕ) : ZMod 8) ((tag.finish.val.val : ℕ) : ZMod 8) x n := fun e' =>
      hev (even_of_eq_two_mul M n (hpo.mp e'))
    simp [this]

include fourier in
/-- **`c_u` in the bases `χ`**: `c_u(χ_m ⊗ e_x) = e_{x - 2um} ⊗ χ_m`. -/
theorem leftClassPass_mulVec (t : NativeSourceUnit period phasePeriod) (m : ZMod 4) (x : Fin 8) :
    leftClassPass D DL DR C t *ᵥ (fun q : Fine × Fin 8 => chi D DR m q.1 * (if q.2 = x then 1 else 0)) =
      fun r : Fin 8 × Fine => (if r.1 = sh x (-(((t.val.val : ℕ) : ZMod 4) * m)) then 1 else 0) *
        chi D DR m r.2 := by
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hodd : t.val.val % 2 = 1 := odd_of_coprime h8' t.property
  have hc : ∀ (f x : Fin 8) (J' J : Fine), leftClassPass D DL DR C t (f, J') (J, x) =
      (1 / 4 : ℂ) * ∑ d : ZMod 4, (if x = sh f d then ii (((t.val.val : ℕ) : ZMod 4) * (classNum conj J' - classNum conj J) * d) else 0) := by
    intro f x J' J
    rw [leftClassPass, codeStrandL_classCode_shifts D DL DR C fourier]
    simp only [shift_iff_sh]
  set u : ZMod 4 := ((t.val.val : ℕ) : ZMod 4) with hu
  have huv : u.val % 2 = 1 := by rw [hu, ZMod.val_natCast]; omega
  funext ⟨f, J'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  have hx : ∀ J : Fine, (∑ x' : Fin 8, if x' = x then leftClassPass D DL DR C t (f, J') (J, x') * chi D DR m J
      else 0) = leftClassPass D DL DR C t (f, J') (J, x) * chi D DR m J := fun J => by
    rw [Finset.sum_ite_eq']; simp
  simp only [hx]
  simp only [hc, chi]
  let g : ZMod 4 → ℂ := fun j => 1 / 4 * (∑ d : ZMod 4, if x = sh f d then
    ii (u * (classNum conj J' - j) * d) else 0) * (ii (m * j) / 2)
  rw [Finset.sum_congr rfl (fun J _ => (rfl : _ = g (classNum conj J))), sum_fine D DR fourier g]
  have hg : ∀ j, g j = ∑ d : ZMod 4, (if x = sh f d then 1 / 8 * ii (u * classNum conj J' * d) else 0) *
      ii ((m - u * d) * j) := by
    intro j
    simp only [g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rw [show (1 / 4 : ℂ) * ii (u * (classNum conj J' - j) * d) * (ii (m * j) / 2) =
        1 / 8 * (ii (u * (classNum conj J' - j) * d) * ii (m * j)) by ring, ← ii_add,
        show (1 / 8 : ℂ) * ii (u * classNum conj J' * d) * ii ((m - u * d) * j) =
          1 / 8 * (ii (u * classNum conj J' * d) * ii ((m - u * d) * j)) by ring, ← ii_add]
      congr 2; ring
    · simp
  simp only [hg]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_ii, odd_four_mul_iff u m _ huv, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hsh : (x = sh f (u * m)) ↔ (f = sh x (-(u * m))) := sh_iff_sh_neg x f (u * m)
  by_cases h1 : f = sh x (-(u * m))
  · rw [if_pos (hsh.mpr h1), if_pos h1, show u * classNum conj J' * (u * m) = (u * u) * (m * classNum conj J') by
      ring, odd_sq u huv, one_mul]
    ring
  · rw [if_neg (fun e' => h1 (hsh.mp e')), if_neg h1]
    ring

/-- The product vectors `χ_m ⊗ e_x ⊗ χ_n`. -/
def inVec (m : ZMod 4) (x : Fin 8) (n : ZMod 4) : (Fine × Fin 8) × Fine → ℂ :=
  fun q => chi D DR m q.1.1 * (if q.1.2 = x then 1 else 0) * chi D DR n q.2

include fourier in
theorem sum_chi_dual (a b : Fine) :
    ∑ m : ZMod 4, ii (-(m * classNum conj a)) / 2 * (ii (m * classNum conj b) / 2) = if a = b then 1 else 0 := by
  have h : ∀ m : ZMod 4, ii (-(m * classNum conj a)) / 2 * (ii (m * classNum conj b) / 2) =
      1 / 4 * ii ((classNum conj b - classNum conj a) * m) := by
    intro m
    rw [div_mul_div_comm, ← ii_add]
    rw [show -(m * classNum conj a) + m * classNum conj b = (classNum conj b - classNum conj a) * m by ring]
    ring
  simp only [h, ← Finset.mul_sum, sum_ii, sub_eq_zero]
  by_cases hab : a = b
  · subst hab; simp
  · have : ¬ classNum conj b = classNum conj a := fun e' =>
      hab (classNum_injective read conj DR.control.compatible fourier e').symm
    simp [hab, this]

include fourier in
/-- **The vectors `χ_m ⊗ e_x ⊗ χ_n` span**: two matrices that agree on all of them are equal. -/
theorem eq_of_mulVec_inVec {R : Type} (M M' : Matrix R ((Fine × Fin 8) × Fine) ℂ)
    (h : ∀ m x n, M *ᵥ inVec D DR m x n = M' *ᵥ inVec D DR m x n) : M = M' := by
  have hs : ∀ q : (Fine × Fin 8) × Fine, (Pi.single q 1 : (Fine × Fin 8) × Fine → ℂ) =
      ∑ m : ZMod 4, ∑ n : ZMod 4, (ii (-(m * classNum conj q.1.1)) / 2 * (ii (-(n * classNum conj q.2)) / 2)) •
        inVec D DR m q.1.2 n := by
    intro q
    funext q'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inVec, chi]
    have e1 : ∀ m n : ZMod 4, ii (-(m * classNum conj q.1.1)) / 2 * (ii (-(n * classNum conj q.2)) / 2) *
        (ii (m * classNum conj q'.1.1) / 2 * (if q'.1.2 = q.1.2 then 1 else 0) * (ii (n * classNum conj q'.2) / 2)) =
        (ii (-(m * classNum conj q.1.1)) / 2 * (ii (m * classNum conj q'.1.1) / 2)) *
        ((ii (-(n * classNum conj q.2)) / 2 * (ii (n * classNum conj q'.2) / 2)) *
          (if q'.1.2 = q.1.2 then 1 else 0)) := fun m n => by ring
    simp only [e1, ← Finset.mul_sum, ← Finset.sum_mul, sum_chi_dual D DR fourier]
    obtain ⟨⟨a, x⟩, b⟩ := q
    obtain ⟨⟨a', x'⟩, b'⟩ := q'
    simp only [Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : x' = x <;> by_cases h3 : b = b' <;>
      simp [h1, h2, h3, eq_comm]
  have hM : ∀ (N : Matrix R ((Fine × Fin 8) × Fine) ℂ) (r : R) (q : (Fine × Fin 8) × Fine),
      N r q = (N *ᵥ Pi.single q 1) r := by
    intro N r q
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  ext r q
  rw [hM M, hM M', hs q]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, h]

end Monomial

section Slide

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

include fourier in
/-- **The relation `F_{AD}(c_{a+2} ⊗ 1) = (1 ⊗ c_a) F_{DA}`** at a carrier `a → a - 2` of half-degree one, for every
source `u ≡ a + 2` modulo `4`. -/
theorem carrier_slide_F8 (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (u : NativeSourceUnit period phasePeriod) (hu : u.val.val % 4 = (tag.start.val.val + 2) % 4) :
    TypedReferenceNatural
      (successiveCablePassage (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag) (carrierLeft D DL DR C tag))
      (successiveCablePassage (carrierLeft D DL DR C tag) (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag))
      (leftClassPass D DL DR C u) (leftClassPass D DL DR C tag.start) := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  set sv : ZMod 8 := ((tag.start.val.val : ℕ) : ZMod 8) with hsv
  have hs : sv.val % 2 = 1 := natCast_val_mod_two (odd_of_coprime h8' tag.start.property)
  have hb : ((tag.finish.val.val : ℕ) : ZMod 8) = sv - 2 := by
    have law : tag.start.val.val % 8 = (2 * tag.power.val + tag.finish.val.val) % 8 :=
      (tag.property).of_dvd h8
    rw [hk] at law
    have := (ZMod.natCast_eq_natCast_iff' _ _ 8).mpr law
    rw [hsv, this]; push_cast; ring
  have hu4 : ((u.val.val : ℕ) : ZMod 4) = red sv + 2 := by
    rw [hsv, map_natCast]
    have := (ZMod.natCast_eq_natCast_iff' u.val.val (tag.start.val.val + 2) 4).mpr hu
    rw [this]; push_cast; ring
  have hs4 : ((tag.start.val.val : ℕ) : ZMod 4) = red sv := by rw [hsv, map_natCast]
  unfold TypedReferenceNatural
  apply eq_of_mulVec_inVec D DR fourier
  intro m x n
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  -- the left side: `c_u` first, then the carrier
  have l1 : (leftClassPass D DL DR C u ⊗ₖ (1 : Matrix Fine Fine ℂ)) *ᵥ inVec D DR m x n =
      fun r : (Fin 8 × Fine) × Fine => (if r.1.1 = sh x (-((red sv + 2) * m)) then 1 else 0) * chi D DR m r.1.2 *
        chi D DR n r.2 := by
    have := kronecker_one_mulVec (Y := Fine) (leftClassPass D DL DR C u)
      (fun q : Fine × Fin 8 => chi D DR m q.1 * (if q.2 = x then 1 else 0)) (chi D DR n)
    rw [leftClassPass_mulVec D DL DR C fourier u m x, hu4] at this
    exact this
  have lhs := successiveCablePassage_mulVec (carrierLeft D DL DR C tag)
    (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag)
    (fun a => if a = sh x (-((red sv + 2) * m)) then 1 else 0) (chi D DR m) (chi D DR n)
    (chi D DR (2 * m + n)) (chi D DR (-m)) (chi D DR (2 * m + n))
    (fun a => if a = po sv ((tag.finish.val.val : ℕ) : ZMod 8) (sh x (-((red sv + 2) * m))) (2 * m + n) then 1 else 0)
    (carrierPass_mulVec D DL DR C fourier tag hk m n)
    (carrierLeft_mulVec D DL DR C fourier tag (sh x (-((red sv + 2) * m))) (2 * m + n))
  try simp only at lhs
  rw [l1, lhs]
  have rhs1 := successiveCablePassage_mulVec (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag)
    (carrierLeft D DL DR C tag)
    (chi D DR m) (fun a => if a = x then 1 else 0) (chi D DR n)
    (chi D DR n) (fun a => if a = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)
    (chi D DR (2 * m + n)) (chi D DR (-m))
    (carrierLeft_mulVec D DL DR C fourier tag x n)
    (carrierPass_mulVec D DL DR C fourier tag hk m n)
  try simp only at rhs1
  have hin : inVec D DR m x n = fun q : (Fine × Fin 8) × Fine =>
      chi D DR m q.1.1 * (if q.1.2 = x then 1 else 0) * chi D DR n q.2 := rfl
  rw [hin, rhs1]
  have regroup : (fun r : Fine × (Fine × Fin 8) => chi D DR (2 * m + n) r.1 * chi D DR (-m) r.2.1 *
      (if r.2.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)) =
      fun r : Fine × (Fine × Fin 8) => chi D DR (2 * m + n) r.1 *
        (fun p : Fine × Fin 8 => chi D DR (-m) p.1 *
          (if p.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0)) r.2 := by
    funext r; simp only; ring
  rw [regroup]
  have hk1 := one_kronecker_mulVec (Y := Fine) (leftClassPass D DL DR C tag.start) (chi D DR (2 * m + n))
    (fun p : Fine × Fin 8 => chi D DR (-m) p.1 *
      (if p.2 = po sv ((tag.finish.val.val : ℕ) : ZMod 8) x n then 1 else 0))
  rw [hk1]
  rw [leftClassPass_mulVec D DL DR C fourier tag.start (-m), hs4, hb]
  funext ⟨y, a, d⟩
  simp only
  rw [slide_positions sv hs x m n]
  ring

end Slide

section Orbit

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ 8, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

include fixed finite fourier in
/-- **The carrier `a → a - 2` carries `c_{a+2}` to `c_a`**: the transport of the variant of a source `u ≡ a + 2`
(modulo `4`) through a carrier of half-degree one from the source `a` is the variant of `a`. -/
theorem carryVariantMap_shifted (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (u : NativeSourceUnit period phasePeriod) (hu : u.val.val % 4 = (tag.start.val.val + 2) % 4) :
    carryVariantMap D DL DR C tag (codeStrandL D DL DR C u .classCode) =
      codeStrandL D DL DR C tag.start .classCode := by
  have : Nonempty (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :=
    entranceCodeType_nonempty D DL DR .classCode
  have slide := (carryVariantMap_slide_mem D DL DR C fixed finite tag
    (codeStrandL_classCode_mem D DL DR C u)).1
  have unitF := (carryClassPass_blocks D DL DR C tag).unitary
  have unitG := (carryLeftPass_blocks D DL DR C tag).unitary
  have onto := (successiveCablePassage_unitary (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag)
    unitF.1 unitF.2 unitG.1 unitG.2).2
  exact (slide.target_unique (carrier_slide_F8 D DL DR C fourier tag hk u hu) onto)

include fourier in
/-- **Every range of the squares exchanges `c₁` and `c₃`** (Section 14, `F₈`): the letter of a carrier of half-degree
one from the source `a` to `b` exchanges the variants of `a` and `b`, which are the two variants `c₁ ≠ c₃` (one
of `a`, `b` is `≡ 1` and the other `≡ 3` modulo `4`); every source has one of these two variants; and the dual letter
exchanges them too. -/
theorem orbit_F8 (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1) :
    tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false)
        (sourceVariant D DL DR C tag.start) = sourceVariant D DL DR C tag.finish ∧
      tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false)
        (sourceVariant D DL DR C tag.finish) = sourceVariant D DL DR C tag.start ∧
      tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), true)
        (sourceVariant D DL DR C tag.start) = sourceVariant D DL DR C tag.finish ∧
      tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), true)
        (sourceVariant D DL DR C tag.finish) = sourceVariant D DL DR C tag.start ∧
      sourceVariant D DL DR C tag.start ≠ sourceVariant D DL DR C tag.finish ∧
      ∀ u : NativeSourceUnit period phasePeriod,
        sourceVariant D DL DR C u = sourceVariant D DL DR C tag.start ∨
          sourceVariant D DL DR C u = sourceVariant D DL DR C tag.finish := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hsodd := odd_of_coprime h8' tag.start.property
  have hab : tag.start.val.val % 4 = (tag.finish.val.val + 2) % 4 := by
    have law : tag.start.val.val % 4 = (2 * tag.power.val + tag.finish.val.val) % 4 :=
      (tag.property).of_dvd ((by norm_num : 4 ∣ 8).trans h8)
    rw [hk] at law
    omega
  have hperm : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), false) =
      carryVariantPerm D DL DR C fixed finite tag := by
    unfold tablePerm
    rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR)]
    rfl
  have hperm' : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR (.inl (.inl tag)), true) =
      (carryVariantPerm D DL DR C fixed finite tag)⁻¹ := by
    unfold tablePerm
    rw [keyAt_index _ _ (tableLetterIndex_injective D DL DR)]
    rfl
  have e1 : carryVariantPerm D DL DR C fixed finite tag (sourceVariant D DL DR C tag.start) =
      sourceVariant D DL DR C tag.finish := carryVariantPerm_sourceVariant D DL DR C fixed finite tag
  have e2 : carryVariantPerm D DL DR C fixed finite tag (sourceVariant D DL DR C tag.finish) =
      sourceVariant D DL DR C tag.start :=
    Subtype.ext (carryVariantMap_shifted D DL DR C fixed finite fourier tag hk tag.finish (by omega))
  have hne : sourceVariant D DL DR C tag.start ≠ sourceVariant D DL DR C tag.finish := by
    rcases Nat.lt_or_ge (tag.start.val.val % 4) 2 with h | h
    · exact sourceVariant_ne D DL DR C fourier _ _ (by omega) (by omega)
    · exact fun e' => sourceVariant_ne D DL DR C fourier _ _ (by omega) (by omega) e'.symm
  refine ⟨hperm ▸ e1, hperm ▸ e2, ?_, ?_, hne, ?_⟩
  · rw [hperm', Equiv.Perm.inv_eq_iff_eq, e2]
  · rw [hperm', Equiv.Perm.inv_eq_iff_eq, e1]
  · intro u
    have huodd := odd_of_coprime h8' u.property
    rcases Nat.lt_or_ge ((u.val.val + 4 - tag.start.val.val % 4) % 4) 1 with h | h
    · left; exact sourceVariant_eq_of_mod D DL DR C fourier _ _ (by omega)
    · right; exact sourceVariant_eq_of_mod D DL DR C fourier _ _ (by omega)

end Orbit

end SymPlGH.Paper.LeafF8
