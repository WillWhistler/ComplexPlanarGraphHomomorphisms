module

public import SymPlGH.Evaluation.Odd.Selection.SuperLoopsExist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison code J of the graded blocks (Lemma 15.17)

See Lemma 15.17.

The loops of the graded blocks (`gloop`) form a system of loops (`SuperCutAlgebra.superLoops`), so
the comparison code `J = superLoops.comparison`, its points and its COPY code are those of
`LoopComparison.lean`. The loops of a block are nonzero exactly on its stabiliser
(`gloop_ne_bot_iff`), so the live set is the stabiliser (`mem_live_superLoops`,
`card_live_superLoops`). The loops of one grade all have one parity, on every block
(`gloop_parity`), so `J` is even (`comparison_even`): every element of `J`, in particular every
point, is fixed by the parity `Γᵀ ⊗ Γ` of `S^v ⊗ S`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators Kronecker ComplexOrder

namespace SuperCutAlgebra

variable {A : SuperCutAlgebra}

/-- `L_{ag} = 0` unless `σ_g a = a`. -/
theorem gloop_eq_zero {a : Fin A.superBlocks.r} {g : A.G} (hg : A.superBlocks.move g a ≠ a)
    {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.gloop a g) : x = 0 := by
  have e1 : x * A.z a = A.z (A.superBlocks.move g a) * x := by
    rw [(A.split g).mul_eq_theta_mul (A.superBlocks.central a) hx.1, A.superBlocks.theta_eq]
  rw [gloop_right hx] at e1
  rw [e1, ← gloop_left hx, ← Matrix.mul_assoc, A.superBlocks.orth hg, Matrix.zero_mul]

variable (A)

/-- The unitary loop `u_{ag}` (zero off the stabiliser). -/
def gunit (a : Fin A.superBlocks.r) (g : A.G) : Matrix A.ι A.ι ℂ :=
  if h : A.superBlocks.move g a = a then
    let x := Classical.choose (exists_gloop_ne_zero h)
    let t := Classical.choose (gloop_gram_pos (Classical.choose_spec (exists_gloop_ne_zero h)).1
      (Classical.choose_spec (exists_gloop_ne_zero h)).2)
    (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • x
  else 0

variable {A}

/-- At a grade fixing the block, the graded loop unit is a loop and a partial isometry with initial
    and final projection the block unit. -/
theorem gunit_spec {a : Fin A.superBlocks.r} {g : A.G} (h : A.superBlocks.move g a = a) :
    A.gunit a g ∈ A.gloop a g ∧ (A.gunit a g)ᴴ * A.gunit a g = A.z a ∧
      A.gunit a g * (A.gunit a g)ᴴ = A.z a := by
  have hx := Classical.choose_spec (exists_gloop_ne_zero h)
  have ht := Classical.choose_spec (gloop_gram_pos hx.1 hx.2)
  set x := Classical.choose (exists_gloop_ne_zero h)
  set t := Classical.choose (gloop_gram_pos hx.1 hx.2)
  have e : A.gunit a g = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • x := by
    simp only [gunit, h, ↓reduceDIte]; rfl
  have st : (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
    have : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt ht.1.le, inv_mul_cancel₀ ht.1.ne']
    exact_mod_cast this
  have star_c : star ((((Real.sqrt t)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  refine ⟨e ▸ (A.gloop a g).smul_mem _ hx.1, ?_, ?_⟩
  · rw [e, conjTranspose_smul, star_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.2.1,
      smul_smul, st, one_smul]
  · rw [e, conjTranspose_smul, star_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.2.2,
      smul_smul, st, one_smul]

/-- The graded loop unit is a graded loop. -/
theorem gunit_mem (a : Fin A.superBlocks.r) (g : A.G) : A.gunit a g ∈ A.gloop a g := by
  by_cases h : A.superBlocks.move g a = a
  · exact (gunit_spec h).1
  · simp only [gunit, h, ↓reduceDIte]; exact (A.gloop a g).zero_mem

/-- At a grade fixing the block, the graded loop unit is nonzero. -/
theorem gunit_ne_zero {a : Fin A.superBlocks.r} {g : A.G} (h : A.superBlocks.move g a = a) :
    A.gunit a g ≠ 0 := by
  intro h0
  have := (gunit_spec h).2.1
  rw [h0, conjTranspose_zero, Matrix.zero_mul] at this
  exact A.superBlocks.ne_zero a this.symm

/-- Every graded loop is a scalar multiple of the graded loop unit. -/
theorem gloop_eq_smul_gunit {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) : ∃ s : ℂ, x = s • A.gunit a g := by
  by_cases h : A.superBlocks.move g a = a
  · exact gloop_eq_smul (gunit_mem a g) (gunit_ne_zero h) hx
  · exact ⟨0, by rw [zero_smul, gloop_eq_zero h hx]⟩

/-- The loops of a graded block are nonzero exactly on its stabiliser. -/
theorem gloop_ne_bot_iff {a : Fin A.superBlocks.r} {g : A.G} :
    A.gloop a g ≠ ⊥ ↔ A.superBlocks.move g a = a := by
  constructor
  · intro h
    by_contra hg
    exact h ((Submodule.eq_bot_iff _).mpr fun x hx => gloop_eq_zero hg hx)
  · intro h hb
    apply gunit_ne_zero h
    have := gunit_mem a g
    rw [hb] at this
    exact (Submodule.mem_bot ℂ).mp this

variable (A)

/-- **The loops of the graded blocks as a system of loops** (Lemma 15.17). -/
def superLoops : LoopSystem A.superBlocks where
  loop := A.gloop
  left hx := gloop_left hx
  right hx := gloop_right hx
  part hx := hx.1
  mul_mem hx hy := gloop_mul_mem hx hy
  star_mem hx := gloop_star_mem hx
  unit_mem a := gloop_unit_mem a
  unit := A.gunit
  unit_in := gunit_mem
  unit_spec h := (gunit_spec (gloop_ne_bot_iff.mp h)).2
  eq_smul hx := gloop_eq_smul_gunit hx
  live_iff a b g :=
    gloop_ne_bot_iff.trans ((A.superBlocks.stab_iff A.factor g a b).trans gloop_ne_bot_iff.symm)
  commutation hx hy hx' hy' h1 h2 h3 h4 := gloops_commutation hx hy hx' hy' h1 h2 h3 h4

/-- **The comparison code of the graded blocks** (Lemma 15.17). -/
abbrev superComparison : StarSubalgebra ℂ (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  A.superLoops.comparison

variable {A}

/-- The live set of the graded loops is the stabiliser of the blocks. -/
theorem mem_live_superLoops {a : Fin A.superBlocks.r} {g : A.G} :
    g ∈ A.superLoops.live a ↔ A.superBlocks.move g a = a :=
  LoopSystem.mem_live.trans gloop_ne_bot_iff

/-- The number of live grades at a block is the size of its stabilizer. -/
theorem card_live_superLoops (a : Fin A.superBlocks.r) :
    (A.superLoops.live a).card = Fintype.card {g : A.G // A.superBlocks.move g a = a} := by
  rw [Fintype.card_subtype]
  congr 1
  ext g
  rw [mem_live_superLoops, Finset.mem_filter]
  simp

/-- A line of the graded commutant stable under the parity is homogeneous. -/
theorem gloop_hom {a : Fin A.superBlocks.r} {g : A.G} {w : Matrix A.ι A.ι ℂ} (hw : w ∈ A.gloop a g)
    (hw0 : w ≠ 0) : ∃ d : ZMod 2, ∀ x ∈ A.gloop a g, IsHom A.par d x := by
  have he : evenPart A.par w ∈ A.gloop a g := by
    refine ⟨(A.part g).smul_mem _ ((A.part g).add_mem hw.1 (A.part_γ hw.1)), ?_, gC_evenPart hw.2.2⟩
    have hz := (A.superBlocks.p_mem a).2
    have hwc : A.superBlocks.p a * w * A.superBlocks.p a = w := hw.2.1
    have hγ : A.superBlocks.p a * (A.γ * w * A.γ) * A.superBlocks.p a = A.γ * w * A.γ := by
      calc A.superBlocks.p a * (A.γ * w * A.γ) * A.superBlocks.p a
          = (A.γ * A.superBlocks.p a * A.γ) * (A.γ * w * A.γ) * (A.γ * A.superBlocks.p a * A.γ) := by
            rw [hz]
        _ = A.γ * (A.superBlocks.p a * w * A.superBlocks.p a) * A.γ := by
            rw [γ_conj_mul, γ_conj_mul]
        _ = A.γ * w * A.γ := by rw [hwc]
    change A.superBlocks.p a * ((1 / 2 : ℂ) • (w + A.γ * w * A.γ)) * A.superBlocks.p a =
      (1 / 2 : ℂ) • (w + A.γ * w * A.γ)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hwc, hγ]
  obtain ⟨c, hc⟩ := gloop_eq_smul hw hw0 he
  have hparts := evenPart_add_oddPart (par := A.par) w
  -- `w` is even or odd
  have key : IsHom A.par 0 w ∨ IsHom A.par 1 w := by
    by_cases hc0 : c = 0
    · right
      rw [hc0, zero_smul] at hc
      rw [hc, zero_add] at hparts
      rw [← hparts]; exact isHom_oddPart w
    · left
      -- `oddPart w = (1 - c) w`, and the even part of the odd part vanishes
      have ho : oddPart A.par w = (1 - c) • w := by
        rw [sub_smul, one_smul, ← hc]; exact (eq_sub_of_add_eq' hparts)
      have h0 : evenPart A.par (oddPart A.par w) = 0 := by
        rw [(isHom_oddPart (par := A.par) w).evenPart_eq]
        simp [show (1 : ZMod 2) ≠ 0 by decide]
      rw [ho] at h0
      have lin : evenPart A.par ((1 - c) • w) = (1 - c) • evenPart A.par w := by
        simp only [evenPart, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, mul_comm]
      rw [lin, hc, smul_smul] at h0
      have h1 : (1 - c) * c = 0 := (smul_eq_zero.mp h0).resolve_right hw0
      have c1 : c = 1 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact (sub_eq_zero.mp h).symm
        · exact absurd h hc0
      rw [c1, one_smul] at hc
      rw [← hc]; exact isHom_evenPart w
  rcases key with h | h
  · refine ⟨0, fun x hx => ?_⟩
    obtain ⟨s, rfl⟩ := gloop_eq_smul hw hw0 hx
    exact h.smul s
  · refine ⟨1, fun x hx => ?_⟩
    obtain ⟨s, rfl⟩ := gloop_eq_smul hw hw0 hx
    exact h.smul s

/-- **The loops of one grade have one parity on every block.** -/
theorem gloop_parity (g : A.G) : ∃ d : ZMod 2, ∀ (a : Fin A.superBlocks.r) (x : Matrix A.ι A.ι ℂ),
    x ∈ A.gloop a g → IsHom A.par d x := by
  by_cases hne : Nonempty (Fin A.superBlocks.r)
  · obtain ⟨a₀⟩ := hne
    by_cases hfix : A.superBlocks.move g a₀ = a₀
    · obtain ⟨d, hd⟩ := gloop_hom (gunit_mem a₀ g) (gunit_ne_zero hfix)
      refine ⟨d, fun b x hx => ?_⟩
      obtain ⟨k, hk⟩ := A.superBlocks.move_surjective A.factor a₀ b
      have hb : A.superBlocks.move g b = b := (A.superBlocks.stab_iff A.factor g a₀ b).mp hfix
      set s := A.hsplit k
      have tu := s.theta_gloop (gunit_mem a₀ g)
      rw [hk] at tu
      have tu0 := s.theta_gloop_ne_zero (gunit_mem a₀ g) (gunit_ne_zero hfix)
      have htu : IsHom A.par d (s.theta (A.gunit a₀ g)) := s.isHom_theta (hd _ (gunit_mem a₀ g))
      obtain ⟨t, rfl⟩ := gloop_eq_smul tu tu0 hx
      exact htu.smul t
    · refine ⟨0, fun b x hx => ?_⟩
      have hb : A.superBlocks.move g b ≠ b := fun h => hfix ((A.superBlocks.stab_iff A.factor g b a₀).mp h)
      rw [gloop_eq_zero hb hx]
      exact isHom_zero 0
  · exact ⟨0, fun a => absurd ⟨a⟩ hne⟩


/-! ### Evenness -/

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
