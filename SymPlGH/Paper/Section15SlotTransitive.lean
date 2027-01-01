module

public import SymPlGH.Evaluation.Odd.Record.ReadingAtom
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachAtStart
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The slot moves are transitive on the atoms of the scalars

The decomposition `E = R ⊗ R = ⊕_g L_g` of the reference pair by the maps `π_g = m (1 ⊗ α_g)`
leaves no room for a central element fixed by every slot move other than the multiples of the
unit: on `x ⊗ y` both `z x ⊗ y` and `x ⊗ z y` are carried by `π_g` to `z x α_g(y)`, so the two
multiplications by `z` agree on `E`, and `z` is a scalar multiple of the unit.

* `eq_smul_unit_of_slotInvariant`: a central element fixed by every slot move is a multiple of the
  unit;
* `WholeLifts.exists_slot_reads`: when the slot group of the whole lifts is the group of all slot
  moves, every atom of the scalars is carried by some slot move to an atom read as one; the sum
  of the translates of an atom is fixed by every move, hence a multiple of the unit, and this
  multiple is not zero, since the atom is one of the summands and the translates are atoms;
* `WholeLifts.exists_slot_below`: for every atom `e` and every atom `c₀` of an algebra of scalars
  read as one, `e = α_g e'` for an atom `e'` below `c₀` read as one.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- `π_g` on a product vector `x ⊗ y` is `x α_g(y)`. -/
theorem pi_mulVec_tensor (g : R.Perms) (x y : R.Reg → L.K) :
    R.pi g *ᵥ (fun p : R.Reg × R.Reg => x p.1 * y p.2) = R.prod x (R.slotAction g *ᵥ y) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, RecordDatum.pi, Matrix.of_apply, RecordDatum.prod,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

/-- The left factor of `E` multiplied by `M`. -/
theorem kron_one_mulVec_tensor (M : Matrix R.Reg R.Reg L.K) (x y : R.Reg → L.K) :
    (M ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *ᵥ (fun p : R.Reg × R.Reg => x p.1 * y p.2) =
      fun p => (M *ᵥ x) p.1 * y p.2 := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- The right factor of `E` multiplied by `M`. -/
theorem one_kron_mulVec_tensor (M : Matrix R.Reg R.Reg L.K) (x y : R.Reg → L.K) :
    ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ M) *ᵥ (fun p : R.Reg × R.Reg => x p.1 * y p.2) =
      fun p => x p.1 * (M *ᵥ y) p.2 := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Two matrices on `E` that agree on the product vectors are equal. -/
theorem matrix_eq_of_tensor {M M' : Matrix R.Reg (R.Reg × R.Reg) L.K}
    (h : ∀ x y : R.Reg → L.K, M *ᵥ (fun p : R.Reg × R.Reg => x p.1 * y p.2) =
      M' *ᵥ (fun p : R.Reg × R.Reg => x p.1 * y p.2)) : M = M' := by
  classical
  ext i ⟨a, b⟩
  have hs : (fun p : R.Reg × R.Reg => (Pi.single a (1 : L.K) : R.Reg → L.K) p.1 *
      (Pi.single b (1 : L.K) : R.Reg → L.K) p.2) = Pi.single (a, b) 1 := by
    ext ⟨a', b'⟩
    by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
  have e := congrFun (h (Pi.single a 1) (Pi.single b 1)) i
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  simpa using e

/-- **A central element fixed by every slot move is a multiple of the unit.** -/
theorem eq_smul_unit_of_slotInvariant (laws : R.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hinv : ∀ g, R.slotAction g *ᵥ z = z) : ∃ c : L.K, z = c • R.unit := by
  classical
  have hpi : ∀ g, R.pi g * (R.leftMul z ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) =
      R.pi g * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.leftMul z) := by
    intro g
    refine matrix_eq_of_tensor fun x y => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_one_mulVec_tensor, one_kron_mulVec_tensor,
      pi_mulVec_tensor, pi_mulVec_tensor, ← R.prod_eq_leftMul_mulVec, ← R.prod_eq_leftMul_mulVec,
      R.slotAction_prod laws, hinv g, ← R.prod_assoc laws x z, ← prod_comm_of_central hz x]
  have hK : R.leftMul z ⊗ₖ (1 : Matrix R.Reg R.Reg L.K) = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.leftMul z := by
    calc R.leftMul z ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)
        = (∑ g, R.adj (R.pi g) * R.pi g) * (R.leftMul z ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) := by
          rw [laws.pi_complete, Matrix.one_mul]
      _ = ∑ g, R.adj (R.pi g) * (R.pi g * (R.leftMul z ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) := by
          rw [Finset.sum_mul]; simp only [Matrix.mul_assoc]
      _ = ∑ g, R.adj (R.pi g) * (R.pi g * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.leftMul z)) := by
          simp only [hpi]
      _ = (∑ g, R.adj (R.pi g) * R.pi g) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.leftMul z) := by
          rw [Finset.sum_mul]; simp only [Matrix.mul_assoc]
      _ = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.leftMul z := by
          rw [laws.pi_complete, Matrix.one_mul]
  by_cases hne : Nonempty R.Reg
  · obtain ⟨b⟩ := hne
    refine ⟨R.leftMul z b b, ?_⟩
    have hL : R.leftMul z = R.leftMul z b b • (1 : Matrix R.Reg R.Reg L.K) := by
      ext a a'
      have e := congrFun (congrFun hK (a, b)) (a', b)
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one] at e
      rw [e, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    calc z = R.leftMul z *ᵥ R.unit := (leftMul_mulVec_unit laws z).symm
      _ = _ := by rw [hL, Matrix.smul_mulVec, Matrix.one_mulVec, ← hL]
  · refine ⟨0, ?_⟩
    ext i
    exact absurd ⟨i⟩ hne

/-- The product distributes over a finite sum on the right. -/
theorem prod_finsum_right {ι : Type} (s : Finset ι) (x : R.Reg → L.K) (f : ι → R.Reg → L.K) :
    R.prod x (∑ g ∈ s, f g) = ∑ g ∈ s, R.prod x (f g) := by
  ext i
  simp only [RecordDatum.prod, Finset.sum_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- A finite sum of central elements is central. -/
theorem isCentral_finsum {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) (h : ∀ g ∈ s, R.IsCentral (f g)) :
    R.IsCentral (∑ g ∈ s, f g) := by
  have hl : ∀ z : R.Reg → L.K, R.leftMul z =
      (Matrix.of fun (i b : R.Reg) => ∑ a : R.Reg, R.mul i (a, b) * z a : Matrix R.Reg R.Reg L.K) := fun _ => rfl
  have hr : ∀ z : R.Reg → L.K, R.rightMul z =
      (Matrix.of fun (i a : R.Reg) => ∑ b : R.Reg, R.mul i (a, b) * z b : Matrix R.Reg R.Reg L.K) := fun _ => rfl
  unfold RecordDatum.IsCentral
  ext i b
  rw [hl, hr]
  simp only [Matrix.of_apply, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  have e := congrFun (congrFun (h g hg) i) b
  rw [hl, hr] at e
  simpa only [Matrix.of_apply] using e

namespace WholeLifts

variable {laws : R.Laws} {W : R.WholeLifts laws}

/-- **Every atom of the scalars is carried by a slot move to an atom read as one**, when every
slot move lies in the slot group of the whole lifts. -/
theorem exists_slot_reads (hW : W.Laws) (hall : ∀ g, g ∈ W.slotGroup) (e : W.Atom) :
    ∃ g : R.Perms, ∑ i, R.reading i * (R.slotAction g *ᵥ e.1) i = 1 := by
  classical
  have : CharZero L.K := algebraRat.charZero L.K
  by_contra hno
  push Not at hno
  let z : R.Reg → L.K := ∑ g, R.slotAction g *ᵥ e.1
  have hcen : ∀ g : R.Perms, R.IsCentral (R.slotAction g *ᵥ e.1) := fun g =>
    (W.scalar_slot hW g (hall g) e.1 e.2.1).1
  have hzc : R.IsCentral z := isCentral_finsum _ _ fun g _ => hcen g
  have hinv : ∀ h, R.slotAction h *ᵥ z = z := by
    intro h
    show R.slotAction h *ᵥ ∑ g, R.slotAction g *ᵥ e.1 = ∑ g, R.slotAction g *ᵥ e.1
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_mulVec, ← laws.slotAction_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl
  obtain ⟨c, hcz⟩ := eq_smul_unit_of_slotInvariant laws hzc hinv
  have hread0 : ∀ g : R.Perms, ∑ i, R.reading i * (R.slotAction g *ᵥ e.1) i = 0 := by
    intro g
    have hid : R.prod (R.slotAction g *ᵥ e.1) (R.slotAction g *ᵥ e.1) = R.slotAction g *ᵥ e.1 := by
      rw [← R.slotAction_prod laws, e.2.2.2.1]
    rcases reading_idem laws (hcen g) hid with h0 | h1
    · exact h0
    · exact absurd h1 (hno g)
  have hzr : ∑ i, R.reading i * z i = 0 := by
    show ∑ i, R.reading i * (∑ g, R.slotAction g *ᵥ e.1) i = 0
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun g _ => hread0 g
  have hc0 : c = 0 := by
    have h := hzr
    rw [hcz] at h
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, laws.reading_unit, mul_one] at h
    exact h
  have hz0 : z = 0 := by rw [hcz, hc0, zero_smul]
  have hterm : ∀ g : R.Perms, R.prod e.1 (R.slotAction g *ᵥ e.1) =
      if slotAtom hW g (hall g) e = e then e.1 else 0 := by
    intro g
    rcases atom_eq_or_orth e (slotAtom hW g (hall g) e) with h | h
    · simp only [h.symm, ↓reduceIte]
      have h1 : R.slotAction g *ᵥ e.1 = e.1 := congrArg Subtype.val h.symm
      rw [h1, e.2.2.2.1]
    · have hne : ¬ slotAtom hW g (hall g) e = e := fun h' => by
        have h1 : (slotAtom hW g (hall g) e).1 = e.1 := congrArg Subtype.val h'
        rw [h1, e.2.2.2.1] at h
        exact e.2.2.2.2.1 h
      simp only [hne, ↓reduceIte]
      exact h
  have hsum : R.prod e.1 z = (Finset.univ.filter fun g => slotAtom hW g (hall g) e = e).card • e.1 := by
    show R.prod e.1 (∑ g, R.slotAction g *ᵥ e.1) = _
    rw [prod_finsum_right, Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const]
  have hone : (1 : R.Perms) ∈ Finset.univ.filter fun g => slotAtom hW g (hall g) e = e := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Subtype.ext
    show R.slotAction 1 *ᵥ e.1 = e.1
    rw [laws.slotAction_one, Matrix.one_mulVec]
  have hpos : (Finset.univ.filter fun g => slotAtom hW g (hall g) e = e).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨_, hone⟩
  have h0 : R.prod e.1 z = 0 := by
    rw [hz0]
    ext i
    simp [RecordDatum.prod]
  rw [hsum, ← Nat.cast_smul_eq_nsmul L.K, smul_eq_zero] at h0
  rcases h0 with h | h
  · exact hpos (by exact_mod_cast h)
  · exact e.2.2.2.2.1 h

/-- **An atom read as one lies below every atom read as one of an algebra of scalars passing a set
of letters.** -/
theorem prod_eq_of_reads (hW : W.Laws) {ls : Set (Fin R.letters)} {c₀ : R.Reg → L.K}
    (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀) (hζ : ∑ i, R.reading i * c₀ i = 1) (e : W.Atom)
    (he : ∑ i, R.reading i * e.1 i = 1) : R.prod e.1 c₀ = e.1 := by
  have hcC : R.IsCentral c₀ := hc₀.1.1.1
  have heC : R.IsCentral e.1 := e.2.1.1
  have hidem : R.prod (R.prod e.1 c₀) (R.prod e.1 c₀) = R.prod e.1 c₀ := by
    rw [R.prod_assoc laws, ← R.prod_assoc laws c₀, prod_comm_of_central hcC e.1, R.prod_assoc laws e.1 c₀ c₀,
      hc₀.2.2.1, ← R.prod_assoc laws, e.2.2.2.1]
  have hcen : R.IsCentral (R.prod e.1 c₀) := R.isCentral_prod laws heC hcC
  have hS : W.Scalar (R.prod e.1 c₀) := W.scalar_prod e.2.1 hc₀.1.2
  have hst : R.star (R.prod e.1 c₀) = R.prod e.1 c₀ := star_eq_of_centralIdem laws hcen hidem
  have hle : R.prod e.1 (R.prod e.1 c₀) = R.prod e.1 c₀ := by rw [← R.prod_assoc laws, e.2.2.2.1]
  rcases e.2.2.2.2.2 _ hS hst hidem hle with h0 | h1
  · exfalso
    have hr := laws.reading_mul e.1 c₀ heC hcC
    rw [h0, he, hζ, mul_one] at hr
    simp at hr
  · exact h1

/-- **Every atom of the scalars is a slot translate of an atom below `c₀` read as one**, for an atom
`c₀` read as one of an algebra of scalars passing a set of letters, when every slot move lies in
the slot group of the whole lifts. -/
theorem exists_slot_below (hW : W.Laws) (hall : ∀ g, g ∈ W.slotGroup) {ls : Set (Fin R.letters)}
    {c₀ : R.Reg → L.K} (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀) (hζ : ∑ i, R.reading i * c₀ i = 1)
    (e : W.Atom) :
    ∃ (g : R.Perms) (e' : W.Atom), R.prod e'.1 c₀ = e'.1 ∧ ∑ i, R.reading i * e'.1 i = 1 ∧
      e.1 = R.slotAction g *ᵥ e'.1 := by
  obtain ⟨g, hg⟩ := exists_slot_reads hW hall e
  refine ⟨g⁻¹, slotAtom hW g (hall g) e, prod_eq_of_reads hW hc₀ hζ _ hg, hg, ?_⟩
  show e.1 = R.slotAction g⁻¹ *ᵥ (R.slotAction g *ᵥ e.1)
  rw [Matrix.mulVec_mulVec, ← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one, Matrix.one_mulVec]

end WholeLifts

end SymPlGH.Paper.EntryForm
