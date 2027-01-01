module

public import SymPlGH.Evaluation.Odd.Record.ReadingAtom
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDiagSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# Every atom of the scalars is a slot translate of the atom of the base point

The slot permutations act on the reference by algebra automorphisms with `∑_g π_g^* π_g = 1`, where
`π_g = m (1 ⊗ α_g)`. An element fixed by every slot automorphism is a multiple of the unit
(`RecordDatum.eq_smul_unit_of_slotFixed`): `π_g` sends both `z ⊗ 1` and `1 ⊗ z` to `z`, so their difference is
killed by every `π_g`, hence is zero.

For whole lifts whose slot group is the group of all slot permutations, the sum of the translates `α_g e₀` of the
atom `e₀` of the base point is fixed by every slot automorphism and read as a positive integer, so it is a nonzero
multiple of the unit; every atom meets one translate and so equals it (`WholeLifts.exists_slotAtom_eq_of_reads`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- `π_g (z ⊗ 1) = z`. -/
theorem pi_mulVec_tensor_unit (laws : R.Laws) (g : R.Perms) (z : R.Reg → L.K) :
    R.pi g *ᵥ (fun ab : R.Reg × R.Reg => z ab.1 * R.unit ab.2) = z := by
  funext i
  have hu := laws.slotAction_unit g
  simp only [mulVec, dotProduct, pi, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ a, ∑ b, (∑ t, R.mul i (a, t) * R.slotAction g t b) * (z a * R.unit b)
      = ∑ a, z a * ∑ t, R.mul i (a, t) * (∑ b, R.slotAction g t b * R.unit b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, z a * ∑ t, R.unit t * R.mul i (a, t) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have := congrFun hu t
        simp only [mulVec, dotProduct] at this
        rw [this, mul_comm]
    _ = z i := by
        simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `π_g (1 ⊗ z) = α_g z`. -/
theorem pi_mulVec_unit_tensor (laws : R.Laws) (g : R.Perms) (z : R.Reg → L.K) :
    R.pi g *ᵥ (fun ab : R.Reg × R.Reg => R.unit ab.1 * z ab.2) = R.slotAction g *ᵥ z := by
  funext i
  simp only [mulVec, dotProduct, pi, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ a, ∑ b, (∑ t, R.mul i (a, t) * R.slotAction g t b) * (R.unit a * z b)
      = ∑ a, ∑ t, R.unit a * R.mul i (a, t) * ∑ b, R.slotAction g t b * z b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ t, (∑ a, R.unit a * R.mul i (a, t)) * ∑ b, R.slotAction g t b * z b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
    _ = ∑ b, R.slotAction g i b * z b := by
        simp only [laws.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **An element fixed by every slot automorphism is a multiple of the unit.** -/
theorem eq_smul_unit_of_slotFixed (laws : R.Laws) {z : R.Reg → L.K}
    (hz : ∀ g : R.Perms, R.slotAction g *ᵥ z = z) : ∃ c : L.K, z = c • R.unit := by
  classical
  set v : R.Reg × R.Reg → L.K := fun ab => z ab.1 * R.unit ab.2 - R.unit ab.1 * z ab.2 with hv
  have hpi : ∀ g, R.pi g *ᵥ v = 0 := by
    intro g
    have e : v = (fun ab : R.Reg × R.Reg => z ab.1 * R.unit ab.2) -
        (fun ab : R.Reg × R.Reg => R.unit ab.1 * z ab.2) := rfl
    rw [e, Matrix.mulVec_sub, pi_mulVec_tensor_unit laws, pi_mulVec_unit_tensor laws, hz g, sub_self]
  have hv0 : v = 0 := by
    have h1 : v = (∑ g, R.adj (R.pi g) * R.pi g) *ᵥ v := by rw [laws.pi_complete, Matrix.one_mulVec]
    rw [h1, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← Matrix.mulVec_mulVec, hpi g, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ : ∃ b, R.unit b ≠ 0 := by
    by_contra h
    push Not at h
    exact unit_ne_zero_of_laws laws (funext h)
  refine ⟨z b / R.unit b, funext fun a => ?_⟩
  have h := congrFun hv0 (a, b)
  simp only [hv, Pi.zero_apply, sub_eq_zero] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [h, mul_comm]

/-- The reading of a finite sum. -/
theorem reading_sum {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    ∑ i, R.reading i * (∑ g ∈ s, f g) i = ∑ g ∈ s, ∑ i, R.reading i * f g i := by
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

namespace WholeLifts

variable {laws : R.Laws} {W : R.WholeLifts laws}

/-- **Every atom of the scalars is a slot translate of the atom of the base point**, for whole lifts whose slot group
is the group of all slot permutations. -/
theorem exists_slotAtom_eq_of_reads (hW : W.Laws) (hslot : W.slotGroup = ⊤) {e₀ : W.Atom}
    (he₀ : ∑ i, R.reading i * e₀.1 i = 1) (e : W.Atom) :
    ∃ (g : R.Perms) (hg : g ∈ W.slotGroup), W.slotAtom hW g hg e₀ = e := by
  classical
  have hmem : ∀ g : R.Perms, g ∈ W.slotGroup := fun g => hslot ▸ Subgroup.mem_top g
  set z : R.Reg → L.K := ∑ g : R.Perms, R.slotAction g *ᵥ e₀.1 with hz
  have hfix : ∀ k : R.Perms, R.slotAction k *ᵥ z = z := by
    intro k
    rw [hz, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_mulVec, ← laws.slotAction_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => rfl
  obtain ⟨c, hc⟩ := eq_smul_unit_of_slotFixed laws hfix
  -- the reading of `z` is a positive integer
  have hat : ∀ g : R.Perms, W.IsAtom (R.slotAction g *ᵥ e₀.1) := fun g => (W.slotAtom hW g (hmem g) e₀).2
  have hread : ∑ i, R.reading i * z i =
      ((Finset.univ.filter fun g : R.Perms => ∑ i, R.reading i * (R.slotAction g *ᵥ e₀.1) i = 1).card : L.K) := by
    rw [hz, reading_sum, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    rcases reading_idem laws (hat g).1.1 (hat g).2.2.1 with h | h
    · rw [h]; simp
    · rw [h]; simp
  have hc0 : c ≠ 0 := by
    intro h0
    have hz0 : ∑ i, R.reading i * z i = 0 := by
      rw [hc, h0, zero_smul]; simp
    rw [hread] at hz0
    have hone : (1 : R.Perms) ∈ Finset.univ.filter
        (fun g : R.Perms => ∑ i, R.reading i * (R.slotAction g *ᵥ e₀.1) i = 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [laws.slotAction_one, Matrix.one_mulVec]
      exact he₀
    have hpos : 0 < (Finset.univ.filter
        (fun g : R.Perms => ∑ i, R.reading i * (R.slotAction g *ᵥ e₀.1) i = 1)).card :=
      Finset.card_pos.mpr ⟨1, hone⟩
    have hchar : CharZero L.K := RingHom.charZero L.complexEmbedding
    exact (Nat.cast_ne_zero.mpr hpos.ne') hz0
  -- `e` meets some translate
  by_contra hne
  push Not at hne
  have hzero : ∀ g : R.Perms, R.prod e.1 (R.slotAction g *ᵥ e₀.1) = 0 := by
    intro g
    rcases atom_orth (W := W) e.2 (hat g) with h | h
    · exact absurd (Subtype.ext h.symm) (hne g (hmem g))
    · exact h
  have hez : R.prod e.1 z = c • e.1 := by
    rw [hc, R.prod_smul_right, R.prod_unit_right' laws]
  have hez0 : R.prod e.1 z = 0 := by
    rw [hz, R.prod_sum_right]
    exact Finset.sum_eq_zero fun g _ => hzero g
  rw [hez0] at hez
  exact e.2.2.2.2.1 ((smul_eq_zero.mp hez.symm).resolve_left hc0)

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
