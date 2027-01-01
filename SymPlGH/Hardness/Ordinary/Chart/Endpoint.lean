module

public import SymPlGH.Hardness.Ordinary.Chart.ActualMoments
public import SymPlGH.Hardness.Ordinary.ChartData
public import SymPlGH.Problem.NonnegativeTensorTwinQuotient
public import SymPlGH.Problem.InvertibleTwinPullback
public import SymPlGH.Problem.ReturnMomentCounts
public import SymPlGH.Problem.Native.NativeNeutralUniformWidths

/-!
# The nonnegative endpoint

Section 34, proved in
Lemmas 31.2 and 31.3.

At a nonhard lift with normalized diagonal, an actual even full-row
nonnegative positive semidefinite class binary `X` has:

* a constant diagonal `c > 0`;
* uniform twin classes of size `t` and support components of size
  `t · 2^e`, with every entry positive on a support component and zero off it;
* slopes `ρ ∈ (0, 1)^e`, constant on support components, and a cube chart
  `φ` onto `F₂^e` on each component, with twins exactly the pairs in one
  component with one chart value;
* the entry formula `X a b = c ∏_k (1 if φ a k = φ b k else ρ a k)` on the
  support;
* a positive definite twin quotient, rank `q / t` and ratio `2^e`.

The structural input is the planar nonnegative theorem for actual class
binaries (`ActualNonnegativeClassTheorem`, Theorem 33.4 with Lemma 31.2). The
uniformity of the two widths comes from actual row moments: the row sums of
the Hadamard powers are even actual unaries, constant by the unary test
(`classActual_rowMoments_eq`), and the moments fix the number of entries of
each value in a row (`rowValueCard_eq_of_evenMoments`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open scoped BigOperators Matrix

/-- The Ising entry `∏_k (1 if x k = y k else ρ k)` on `F₂^e`, as in
`SeparatedChart.pump_form`. -/
def isingEntry {e : ℕ} (ρ : Fin e → ℝ) (x y : Cube e) : ℝ :=
  ∏ k, if x k = y k then 1 else ρ k

/-- **The nonnegative endpoint** (Lemma 31.2) of a real matrix: constant
diagonal, uniform twin and support widths, a strict Ising cube on every
support component, invertible twin quotient, rank and ratio. -/
structure NonnegEndpoint {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) where
  c : ℝ
  c_pos : 0 < c
  diag : ∀ a, X a a = c
  t : ℕ
  e : ℕ
  t_pos : 0 < t
  supp : Setoid n
  supp_iff : ∀ a b, X a b ≠ 0 ↔ supp.r a b
  ρ : n → Fin e → ℝ
  ρ_pos : ∀ a k, 0 < ρ a k
  ρ_lt_one : ∀ a k, ρ a k < 1
  ρ_const : ∀ a b, supp.r a b → ρ a = ρ b
  φ : n → Cube e
  φ_onto : ∀ a x, ∃ b, supp.r a b ∧ φ b = x
  twin_iff : ∀ a b, X a = X b ↔ supp.r a b ∧ φ a = φ b
  form : ∀ a b, supp.r a b → X a b = c * isingEntry (ρ a) (φ a) (φ b)
  twin_width : ∀ a, Nat.card {b // X a = X b} = t
  supp_width : ∀ a, Nat.card {b // X a b ≠ 0} = t * 2 ^ e
  quotient : ∃ (B : Type) (_ : Fintype B) (Q : Matrix B B ℝ) (part : n → B),
    Function.Surjective part ∧ Q.PosDef ∧ X = Q.submatrix part part
  rank_mul : X.rank * t = Fintype.card n
  ratio : pumpRatio X = 2 ^ e

/-- **The planar nonnegative theorem for actual class binaries** (Theorem 33.4 and Lemma 31.2): at a nonhard lift
with normalized diagonal, every nonnegative positive semidefinite class actual binary is in
the nonnegative class of Liu–Meng, Theorem 1.1. -/
def ActualNonnegativeClassTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → ¬ IsTuringHard P →
    ∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L X → (∀ i j, 0 ≤ X i j) →
      X.PosSemidef → PlanarHom.Structures.NonnegativeClass X

section Generic

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The `F₂` value of a bit. -/
def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The map from bits to `ZMod 2` is injective. -/
theorem bitZ_injective : Function.Injective bitZ := by
  intro a b h; cases a <;> cases b <;> simp_all [bitZ]

/-- The bit of an `F₂` value. -/
def zBit (z : ZMod 2) : Bool := decide (z = 1)

/-- Converting an element of `ZMod 2` to a bit and back gives the element. -/
theorem bitZ_zBit (z : ZMod 2) : bitZ (zBit z) = z := by
  fin_cases z <;> rfl

/-- The Boolean Ising tensor agrees with the Ising entry in `ZMod 2` coordinates. -/
theorem tensor_eq_isingEntry {d e : ℕ} (h : d = e) (r : Fin d → ℝ) (x y : PlanarHom.Boolean.Cube d) :
    PlanarHom.Boolean.tensor r x y =
      isingEntry (fun k => r (Fin.cast h.symm k)) (fun k => bitZ (x (Fin.cast h.symm k)))
        (fun k => bitZ (y (Fin.cast h.symm k))) := by
  subst h
  unfold PlanarHom.Boolean.tensor isingEntry PlanarHom.Boolean.W
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.cast_eq_self, bitZ_injective.eq_iff]

/-- The number of distinct rows of a pullback of an invertible matrix along
a surjection is the size of the quotient. -/
theorem twinCount_pullback {B : Type} [Fintype B] (X : Matrix n n ℝ)
    (part : n → B) (onto : Function.Surjective part)
    (hsame : ∀ a b, X a = X b ↔ part a = part b) : twinCount X = Fintype.card B := by
  classical
  unfold twinCount
  let h : B → n → ℝ := fun b => X (Function.surjInv onto b)
  have hinj : Function.Injective h := by
    intro b b' hb
    have := (hsame _ _).mp hb
    rwa [Function.surjInv_eq onto, Function.surjInv_eq onto] at this
  have himg : (Finset.univ.image fun i => X i) = (Finset.univ.image part).image h := by
    rw [Finset.image_image]
    congr 1
    funext a
    exact (hsame _ _).mpr (Function.surjInv_eq onto (part a)).symm
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.image_univ_of_surjective onto,
    Finset.card_univ]

omit [Fintype n] in
/-- The support components of a matrix whose nonzero pattern is the kernel
of a surjection are its fibres. -/
theorem supportCount_of_ker {m : ℕ} (X : Matrix n n ℝ) (g : n → Fin m)
    (onto : Function.Surjective g) (hX : ∀ a b, X a b ≠ 0 ↔ g a = g b) :
    supportCount X = m := by
  classical
  let G := SimpleGraph.fromRel fun i j => X i j ≠ 0
  have reach : ∀ a b, G.Reachable a b ↔ g a = g b := by
    intro a b
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj _ ih =>
        rw [← ih]
        rcases hadj.2 with h | h
        · exact (hX _ _).mp h
        · exact ((hX _ _).mp h).symm
    · intro h
      by_cases hab : a = b
      · subst hab; rfl
      · exact SimpleGraph.Adj.reachable ⟨hab, Or.inl ((hX a b).mpr h)⟩
  unfold supportCount
  let f : G.ConnectedComponent → Fin m :=
    SimpleGraph.ConnectedComponent.lift g fun a b p _ => (reach a b).mp ⟨p⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using SimpleGraph.ConnectedComponent.ind with
      | h a =>
        induction y using SimpleGraph.ConnectedComponent.ind with
        | h b =>
          exact SimpleGraph.ConnectedComponent.sound ((reach a b).mpr hxy)
    · intro i
      obtain ⟨a, rfl⟩ := onto i
      exact ⟨G.connectedComponentMk a, rfl⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The matrix part**: a nonnegative positive semidefinite matrix
with constant positive diagonal in the nonnegative class whose rows have
equal even moments is a nonnegative endpoint. -/
theorem nonnegEndpoint_of_moments [hne : Nonempty n] (X : Matrix n n ℝ) (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef)
    {c : ℝ} (c_pos : 0 < c) (diag : ∀ a, X a a = c) (hclass : PlanarHom.Structures.NonnegativeClass X)
    (moments : ∀ a b (k : ℕ), 0 < k → ∑ j, (X a j ^ 2) ^ k = ∑ j, (X b j ^ 2) ^ k) :
    Nonempty (NonnegEndpoint X) := by
  classical
  have form := (nonnegativeClass_uniformPositiveTensor_of_constantDiagonal X c c_pos diag hclass
    ).bounded_of_posSemidef X c c_pos diag psd
  obtain ⟨I, _, nb, Q, cl, part, cl_onto, part_onto, unit, pullback, nonzero, blocks⟩ :=
    form.exists_strictComponentTwinPullback X c c_pos
  choose d coord r r_bd read using blocks
  -- the widths
  have hsame : ∀ a b, X a = X b ↔ cl a = cl b := by
    intro a b; rw [pullback]; exact twinPullback_sameRow_iff Q unit cl cl_onto a b
  have hX : ∀ a b, X a b = Q (cl a) (cl b) := fun a b => by rw [pullback]; rfl
  have supp_iff : ∀ a b, X a b ≠ 0 ↔ part (cl a) = part (cl b) := fun a b => by
    rw [hX]; exact nonzero _ _
  have twinWidth_eq : ∀ a b, Nat.card {j // X a = X j} = Nat.card {j // X b = X j} := by
    intro a b
    have lv : ∀ a, {j // X a = X j} ≃ {j // X a j = c} := fun a =>
      Equiv.subtypeEquiv (Equiv.refl _)
        (fun j => (posSemidef_entry_eq_diagonal_iff_row X psd c diag a j).symm)
    rw [Nat.card_congr (lv a), Nat.card_congr (lv b)]
    exact rowValueCard_eq_of_evenMoments _ _ (nn a) (nn b) (moments a b) c c_pos.le
  have suppWidth_eq : ∀ a b, Nat.card {j // X a j ≠ 0} = Nat.card {j // X b j ≠ 0} := fun a b =>
    rowSupportCard_eq_of_evenMoments _ _ (nn a) (nn b) (moments a b)
  obtain ⟨a0⟩ := hne
  set t := Nat.card {j // X a0 = X j} with ht
  have twin_width : ∀ a, Nat.card {j // X a = X j} = t := fun a => twinWidth_eq a a0
  have t_pos : 0 < t := by
    rw [ht]; have : Nonempty {j // X a0 = X j} := ⟨⟨a0, rfl⟩⟩; exact Nat.card_pos
  have fibre : ∀ i, Nat.card {a // cl a = i} = t :=
    twinPullback_fibreWidth X Q unit cl cl_onto pullback t twin_width
  -- support width through the parts
  have suppCard : ∀ a, Nat.card {j // X a j ≠ 0} = t * 2 ^ d (part (cl a)) := by
    intro a
    set B := part (cl a)
    have e1 : {j // X a j ≠ 0} ≃ Σ i : {i // part i = B}, {j // cl j = i.1} :=
      { toFun := fun j => ⟨⟨cl j.1, ((supp_iff a j.1).mp j.2).symm⟩, ⟨j.1, rfl⟩⟩
        invFun := fun p => ⟨p.2.1, by rw [supp_iff, p.2.2, p.1.2]⟩
        left_inv := fun j => rfl
        right_inv := by
          rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          simp only at hj
          subst hj
          rfl }
    rw [Nat.card_congr e1, Nat.card_sigma]
    simp_rw [fibre]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    congr 1
    rw [Fintype.card_congr (coord B)]
    simp
  set e := d (part (cl a0)) with he
  have hd : ∀ B, d B = e := by
    intro B
    obtain ⟨i, rfl⟩ := part_onto B
    obtain ⟨a, rfl⟩ := cl_onto i
    have h1 := suppCard a
    have h2 := suppCard a0
    rw [suppWidth_eq a a0, h2] at h1
    exact (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left t_pos h1)).symm
  -- charts on the quotient
  let ρI : Fin nb → Fin e → ℝ := fun B k => r B (Fin.cast (hd B).symm k)
  let φI : (B : Fin nb) → {i // part i = B} → Cube e :=
    fun B i k => bitZ (coord B i (Fin.cast (hd B).symm k))
  let Φ : I → Cube e := fun i => φI (part i) ⟨i, rfl⟩
  have Φ_eq : ∀ B i (h : part i = B), Φ i = φI B ⟨i, h⟩ := by
    intro B i h; subst h; rfl
  have φI_inj : ∀ B i j, φI B i = φI B j → i = j := by
    intro B i j h
    apply (coord B).injective
    funext k
    have := congrFun h (Fin.cast (hd B) k)
    simp only [φI, Fin.cast_cast, Fin.cast_eq_self] at this
    exact bitZ_injective this
  refine ⟨
    { c := c, c_pos := c_pos, diag := diag, t := t, e := e, t_pos := t_pos,
        supp := Setoid.ker (part ∘ cl), supp_iff := supp_iff,
        ρ := fun a => ρI (part (cl a)),
        ρ_pos := fun a k => (r_bd _ _).1, ρ_lt_one := fun a k => (r_bd _ _).2,
        ρ_const := fun a b h => by
          change part (cl a) = part (cl b) at h
          simp only [h],
        φ := fun a => Φ (cl a),
        φ_onto := ?_, twin_iff := ?_, form := ?_, twin_width := twin_width,
        supp_width := fun a => by rw [suppCard, hd],
        quotient := ⟨I, inferInstance, Q, cl, cl_onto,
          posDef_of_twinPullback_posSemidef Q unit cl cl_onto (pullback ▸ psd), pullback⟩,
        rank_mul := rank_mul_twinWidth_of_invertiblePullback X Q unit cl cl_onto pullback t twin_width,
        ratio := ?_ }⟩
  · intro a x
    set B := part (cl a)
    let y : PlanarHom.Boolean.Cube (d B) := fun k => zBit (x (Fin.cast (hd B) k))
    let i := (coord B).symm y
    obtain ⟨b, hb⟩ := cl_onto i.1
    refine ⟨b, ?_, ?_⟩
    · change part (cl a) = part (cl b)
      rw [hb]; exact i.2.symm
    · rw [Φ_eq B (cl b) (by rw [hb]; exact i.2)]
      funext k
      have : (⟨cl b, by rw [hb]; exact i.2⟩ : {i // part i = B}) = i := Subtype.ext hb
      simp only [φI, this, i, Equiv.apply_symm_apply, y, Fin.cast_cast, Fin.cast_eq_self, bitZ_zBit]
  · intro a b
    rw [hsame]
    constructor
    · intro h
      exact ⟨congrArg part h, congrArg Φ h⟩
    · rintro ⟨h1, h2⟩
      change part (cl a) = part (cl b) at h1
      change Φ (cl a) = Φ (cl b) at h2
      rw [Φ_eq _ (cl a) rfl, Φ_eq _ (cl b) h1.symm] at h2
      exact congrArg Subtype.val (φI_inj _ _ _ h2)
  · intro a b h
    change part (cl a) = part (cl b) at h
    rw [hX]
    have := read (part (cl a)) ⟨cl a, rfl⟩ ⟨cl b, h.symm⟩
    rw [this, tensor_eq_isingEntry (hd _)]
    congr 2
    change φI _ ⟨cl b, h.symm⟩ = Φ (cl b)
    rw [Φ_eq _ (cl b) h.symm]
  · have hcardI : Fintype.card I = nb * 2 ^ e := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv part), Fintype.card_sigma]
      simp_rw [Fintype.card_congr (coord _), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        hd]
      simp
    rw [pumpRatio, twinCount_pullback X cl cl_onto hsame,
      supportCount_of_ker X (part ∘ cl) (part_onto.comp cl_onto) supp_iff, hcardI]
    have hnb : (nb : ℚ) ≠ 0 := by
      have : 0 < nb := (Fin.pos_iff_nonempty).mpr ⟨part (cl a0)⟩
      exact_mod_cast this.ne'
    push_cast
    field_simp

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **For Lemma 31.2**: at a nonhard lift with normalized
diagonal, an actual even full-row nonnegative positive semidefinite class
binary is a nonnegative endpoint. -/
theorem nonnegEndpoint_of_classActual (I1 : ActualNonnegativeClassTheorem)
    (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X) (nn : ∀ a b, 0 ≤ X a b)
    (psd : X.PosSemidef) (full : FullRow X) : Nonempty (NonnegEndpoint X) := by
  have hpos : ∀ a, 0 < X a a := by
    intro a
    refine lt_of_le_of_ne (nn a a) (Ne.symm fun h0 => ?_)
    obtain ⟨b, hb⟩ := full a
    exact hb (psd_eq_zero_of_diag psd h0 b)
  let a0 : Fin L.order := ⟨0, L.order_pos⟩
  have : Nonempty (Fin L.order) := ⟨a0⟩
  have diag : ∀ a, X a a = X a0 a0 := fun a =>
    classActual_diag_eq nh hX nn (hpos a).ne' (hpos a0).ne'
  refine nonnegEndpoint_of_moments X nn psd (hpos a0) diag (I1 P L hdiag nh X hX nn psd) ?_
  intro a b k hk
  simp_rw [← pow_mul]
  exact classActual_rowMoments_eq nh hX nn hpos (2 * k) (by omega) a b

end SymPlGH.Hardness.Ordinary
