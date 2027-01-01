module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.SiteBasis
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.RootExp

/-!
# Coordinates of one spin space in `ZMod M`

See Section 15.

The shifts `B` of a basis of shifts and clocks are embedded in `(ZMod M)^{rank}`, one coordinate
for every character `χ` of `B`: `coord(b)_χ = log_ζ χ(b)`. This is an injective homomorphism
(characters separate points), and every character of `B` is a coordinate projection followed
by `ζ^·`. With `|D|` dividing `M/2`:

* every basis element acts in the new basis as a scalar times `ζ^{⟨ℓ_g, coord⟩}` times the shift
  by `coord(b_g)` (`SiteCoords.monomial`);
* the parity of the new basis vectors is a sign character:
  `(M/2) · par' = c + ⟨e, coord⟩` (`SiteCoords.sign`);
* `g` is determined by its shift and its character on the coordinate group
  (`SiteCoords.determined`), and its degree by its shift (`SiteCoords.deg_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}
  {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  {u : D → Matrix r r ℂ} {deg : D → ZMod 2}

/-- **Coordinates of one spin space** (Step 5; Lemma 10.8). -/
structure SiteCoords (u : D → Matrix r r ℂ) (par : r → ZMod 2) (deg : D → ZMod 2) (M : ℕ) where
  rank : ℕ
  coord : r → Fin rank → ZMod M
  inj : Function.Injective coord
  H : AddSubgroup (Fin rank → ZMod M)
  mem_h : ∀ v, v ∈ H ↔ ∃ k, coord k = v
  half : ∀ v ∈ H, (M / 2) • v = 0
  mat : Matrix r r ℂ
  unitary : matᴴ * mat = 1
  algebraic : AlgMat mat
  par' : r → ZMod 2
  homogeneous : ∀ i k, mat i k ≠ 0 → par i = par' k
  signE : Fin rank → ZMod M
  signC : ZMod M
  sign : ∀ k, ((M / 2 : ℕ) : ZMod M) * ((par' k).val : ZMod M) = signC + ∑ i, signE i * coord k i
  shift : D → Fin rank → ZMod M
  shift_mem : ∀ g, shift g ∈ H
  κ : D → ℂ
  κ_ne : ∀ g, κ g ≠ 0
  form : D → Fin rank → ZMod M
  monomial : ∀ g k k', (matᴴ * u g * mat) k k' =
    if coord k = coord k' + shift g then κ g * ex M (∑ i, form g i * coord k' i) else 0
  determined : ∀ g h, shift g = shift h →
    (∀ v ∈ H, ex M (∑ i, form g i * v i) = ex M (∑ i, form h i * v i)) → g = h
  deg_eq : ∀ g h, shift g = shift h → deg g = deg h

/-- The dot product of a standard basis vector with `x` picks out the coordinate `x j`. -/
theorem sum_single_mul {n M : ℕ} (j : Fin n) (x : Fin n → ZMod M) :
    ∑ i, (Pi.single j 1 : Fin n → ZMod M) i * x i = x j := by
  simp [Pi.single_apply]

variable (hb : Structure.IsProjectiveBasis par u deg)
include hb

open Classical in
/-- **Existence of coordinates** for a projective group basis of `M_n` with `|D| = n²`, for
any even `M` with `|D|` dividing `M/2`. -/
theorem exists_siteCoords [Nonempty r] (card : Fintype.card D = Fintype.card r ^ 2) {M : ℕ}
    [NeZero M] (hM : 2 ∣ M) (hD : Fintype.card D ∣ M / 2) :
    Nonempty (SiteCoords u par deg M) := by
  obtain ⟨S⟩ := exists_shiftClockBasis hb card
  have hω := alternating hb
  set B := S.B
  have cardB : Fintype.card B = Fintype.card r := by
    rw [← Fintype.card_congr S.σ]
  have hB : Fintype.card B ∣ M / 2 := by
    rw [cardB]; exact (Dvd.intro_left _ (by rw [card, sq])).trans hD
  have hB' : Fintype.card B ∣ M := hB.trans (Nat.div_dvd_of_dvd hM)
  -- character values are roots of unity
  have rootM : ∀ (χ : AddChar B ℂ) (b : B), χ b ^ M = 1 := by
    intro χ b
    obtain ⟨m, hm⟩ := hB'
    rw [hm, pow_mul, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one,
      one_pow]
  have rootH : ∀ (χ : AddChar B ℂ) (b : B), χ b ^ (M / 2) = 1 := by
    intro χ b
    obtain ⟨m, hm⟩ := hB
    rw [hm, pow_mul, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one,
      one_pow]
  set rank := Fintype.card (AddChar B ℂ)
  let idx : Fin rank ≃ AddChar B ℂ := (Fintype.equivFin _).symm
  let cB : B →+ (Fin rank → ZMod M) :=
    { toFun := fun b i => logM ((idx i) b)
      map_zero' := by funext i; simp [logM_one]
      map_add' := fun b b' => by
        funext i
        simp only [Pi.add_apply]
        rw [AddChar.map_add_eq_mul, logM_mul (rootM _ _) (rootM _ _)] }
  have cB_apply : ∀ b i, cB b i = logM ((idx i) b) := fun _ _ => rfl
  have ex_cB : ∀ b i, ex M (cB b i) = (idx i) b := fun b i => by rw [cB_apply, ex_logM (rootM _ _)]
  have cB_inj : Function.Injective cB := by
    intro b b' e
    have : b - b' = 0 := by
      apply AddChar.forall_apply_eq_zero.mp
      intro ψ
      have h1 := congrArg (fun v => ex M (v (idx.symm ψ))) e
      simp only [ex_cB, Equiv.apply_symm_apply] at h1
      have nz : ψ b' ≠ 0 := fun h0 => by
        have h2 := AddChar.map_add_eq_mul ψ b' (-b')
        rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at h2
        exact one_ne_zero h2
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, h1,
        mul_inv_cancel₀ nz]
    exact sub_eq_zero.mp this
  -- decompositions into clock and shift
  have dec : ∀ g : D, ∃ a ∈ S.A, ∃ b ∈ B, g = a + b := fun g => by
    have : g ∈ S.A ⊔ B := by rw [S.sup]; exact AddSubgroup.mem_top g
    obtain ⟨a, ha, b, hb', rfl⟩ := AddSubgroup.mem_sup.mp this
    exact ⟨a, ha, b, hb', rfl⟩
  choose aP haP bP hbP hdec using dec
  let χA : D → AddChar B ℂ := fun a => (commChar hb a).compAddMonoidHom B.subtype
  have χA_apply : ∀ a (b : B), χA a b = comm hb a b := fun _ _ => rfl
  have mono := fun g => S.monomial (aP g) (haP g) (bP g) (hbP g)
  choose κ κ0 hκ using mono
  -- the parity character
  let ψ : AddChar B ℂ := (parityChar hb).compAddMonoidHom B.subtype
  have ψ_apply : ∀ b : B, ψ b = Algebra.Super.sgn (deg b) := fun _ => rfl
  refine ⟨{
    rank := rank
    coord := fun k => cB (S.σ k)
    inj := fun k k' e => S.σ.injective (cB_inj e)
    H := cB.range
    mem_h := fun v => ⟨fun ⟨b, hb'⟩ => ⟨S.σ.symm b, by simp [hb']⟩,
      fun ⟨k, hk⟩ => ⟨S.σ k, hk⟩⟩
    half := ?_
    mat := S.mat
    unitary := S.unitary
    algebraic := S.algebraic
    par' := fun k => S.par₀ + deg (S.σ k)
    homogeneous := S.homogeneous
    signE := Pi.single (idx.symm ψ) 1
    signC := ((M / 2 : ℕ) : ZMod M) * ((S.par₀.val : ℕ) : ZMod M)
    sign := ?_
    shift := fun g => cB ⟨bP g, hbP g⟩
    shift_mem := fun g => ⟨_, rfl⟩
    κ := κ
    κ_ne := κ0
    form := fun g => Pi.single (idx.symm (χA (aP g))) 1
    monomial := ?_
    determined := ?_
    deg_eq := ?_ }⟩
  · rintro v ⟨b, rfl⟩
    funext i
    apply ex_injective (M := M)
    rw [Pi.smul_apply, ex_nsmul, ex_cB, rootH, Pi.zero_apply, ex_zero]
  · intro k
    rw [sum_single_mul]
    apply ex_injective (M := M)
    rw [ex_add, ex_cB, Equiv.apply_symm_apply, ψ_apply, ZMod.val_add, half_mul_mod_two hM,
      Nat.cast_add, mul_add, ex_add]
    congr 1
    rw [ex_half_mul hM]
    rcases Algebra.Super.zmod2_cases (deg (S.σ k)) with e | e <;> rw [e]
    · simp [Algebra.Super.sgn_zero]
    · rw [Algebra.Super.sgn_one, ZMod.val_one]; simp
  · intro g k k'
    rw [show u g = u (aP g + bP g) from congrArg u (hdec g), hκ g k k']
    have cond : ((S.σ k : D) = bP g + S.σ k') ↔ cB (S.σ k) = cB (S.σ k') + cB ⟨bP g, hbP g⟩ := by
      rw [← map_add, cB_inj.eq_iff, ← Subtype.coe_inj, AddSubgroup.coe_add, add_comm]
    split_ifs with h1 h2 h2
    · rw [sum_single_mul, ex_cB, Equiv.apply_symm_apply, χA_apply]
    · exact absurd (cond.mp h1) h2
    · exact absurd (cond.mpr h2) h1
    · rfl
  · intro g h hs hf
    have hb' : bP g = bP h := by
      have := cB_inj hs
      exact congrArg Subtype.val this
    have ha : aP g = aP h := by
      have key : ∀ b ∈ B, comm hb (aP g - aP h) b = 1 := by
        intro b hbB
        have e := hf (cB ⟨b, hbB⟩) ⟨_, rfl⟩
        simp only [sum_single_mul, ex_cB, Equiv.apply_symm_apply, χA_apply] at e
        rw [sub_eq_add_neg, hω.left_add, hω.neg_left, e, mul_inv_cancel₀ (hω.ne_zero _ _)]
      exact sub_eq_zero.mp (S.sep _ (S.A.sub_mem (haP g) (haP h)) key)
    rw [hdec g, hdec h, ha, hb']
  · intro g h hs
    have hb' : bP g = bP h := congrArg Subtype.val (cB_inj hs)
    rw [hdec g, hdec h, deg_add hb, deg_add hb, S.degA _ (haP g), S.degA _ (haP h), hb']

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
