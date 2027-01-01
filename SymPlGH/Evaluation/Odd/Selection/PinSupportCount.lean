module

public import SymPlGH.Evaluation.Odd.Selection.PinCornerOrbit
public import SymPlGH.Evaluation.Odd.Selection.PinCornerWeighted

/-!
# The blocks met by a pin block, with the scales of the two vacua (Lemma 15.17)

See Lemma 15.17.

For a matching cut `A` on the strand, a family of block units `Z` and pin blocks `Q_t` commuting with every grade with
full pin corners (`Σ_t (Tr Q_t)² ≤ dim C`), the blocks `S_o` met by the pin block `Q_o` form one orbit of the moves,
and **every block of `S_o` has the same stabilizer** (`CentralBlocks.stab_eq_of_mem_pinSupport`: the grades form an
abelian group). So with `n` the order of that stabilizer and `|G| = s_T s_F`:

* `CentralBlocks.card_pinSupport_mul_stab_eq_scales`: **`|S_o| n = s_T s_F`**, for every number `t` of orbits of the
  blocks (no block is assumed to meet every pin);
* `CentralBlocks.pinSupport_inputs`: the inputs of the count at the copied pin read from the blocks: the block units
  are orthogonal idempotents summing to `1`, commuting with `Q_o`, `Q_o` kills the blocks outside `S_o`, every block of
  `S_o` has stabilizer of order `n`, and `|S_o| n = s_T s_F`;
* `MatchingCutAlgebra.finrank_C_eq`: `dim C = |G| s · |ι|`, `s` the Gram scalar (the corner of `C` at `1`);
* `CentralBlocks.pinSupport_inputs_of_traces`: the same inputs when all pin blocks have one trace `τ` and
  `dim C = τ |ι|` (pins of trace `|S| |T| / q` on a strand of dimension `q` with `dim C = |S| |T|`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

/-- **The moves commute**: `σ_h σ_g = σ_g σ_h`. -/
theorem move_comm (g h : A.G) (a : Fin Z.r) : Z.move h (Z.move g a) = Z.move g (Z.move h a) := by
  rw [Z.move_add, Z.move_add, add_comm]

/-- **Blocks of one orbit have the same stabilizer** (the grades form an abelian group). -/
theorem move_fix_iff_of_move (g h : A.G) (a : Fin Z.r) :
    Z.move h (Z.move g a) = Z.move g a ↔ Z.move h a = a := by
  rw [Z.move_comm]
  exact (move_bijective Z g).1.eq_iff

variable {B : Matrix A.ι A.ι ℂ}

theorem mul_p_eq_zero_of_not_mem {a : Fin Z.r} (h : a ∉ Z.pinSupport B) : B * Z.p a = 0 := by
  by_contra h'
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

theorem mul_p_ne_zero_of_mem {a : Fin Z.r} (h : a ∈ Z.pinSupport B) : B * Z.p a ≠ 0 :=
  (Finset.mem_filter.mp h).2

/-- **The blocks met by a minimal central projection of the strand have one stabilizer.** -/
theorem stab_eq_of_mem_pinSupport (hB : ∀ g, ∀ c ∈ A.part g, B * c = c * B)
    (hmin : ∀ z ∈ A.part 0, (∀ g, ∀ c ∈ A.part g, z * c = c * z) → z * z = z → B * z = B ∨ B * z = 0)
    {a₀ b : Fin Z.r} (ha₀ : a₀ ∈ Z.pinSupport B) (hb : b ∈ Z.pinSupport B) (h : A.G) :
    Z.move h b = b ↔ Z.move h a₀ = a₀ := by
  rw [Z.pinSupport_eq_orbit hB hmin ha₀] at hb
  obtain ⟨g, rfl⟩ := (Z.mem_orbitSet_iff a₀ b).mp hb
  exact Z.move_fix_iff_of_move g h a₀

theorem card_stab_eq_of_mem_pinSupport (hB : ∀ g, ∀ c ∈ A.part g, B * c = c * B)
    (hmin : ∀ z ∈ A.part 0, (∀ g, ∀ c ∈ A.part g, z * c = c * z) → z * z = z → B * z = B ∨ B * z = 0)
    {a₀ b : Fin Z.r} (ha₀ : a₀ ∈ Z.pinSupport B) (hb : b ∈ Z.pinSupport B) :
    Fintype.card {g : A.G // Z.move g b = b} = Fintype.card {g : A.G // Z.move g a₀ = a₀} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun h => Z.stab_eq_of_mem_pinSupport hB hmin ha₀ hb h)

variable {T : Type} [Fintype T] [DecidableEq T] (Q : T → Matrix A.ι A.ι ℂ)

omit [Fintype T] [DecidableEq T] in
/-- A pin block commuting with every grade commutes with every block unit. -/
theorem pin_mul_p_comm (hQ : ∀ t g, ∀ c ∈ A.part g, Q t * c = c * Q t) (t : T) (a : Fin Z.r) :
    Q t * Z.p a = Z.p a * Q t :=
  hQ t 0 _ (Z.central a).1

/-- **The blocks met by a pin block, counted with the scales of the two vacua** (Lemma 15.17):
`|S_o| n = s_T s_F`, `n` the order of the stabilizer of a block met by the pin. -/
theorem card_pinSupport_mul_stab_eq_scales (hherm : ∀ t, (Q t)ᴴ = Q t)
    (horth : ∀ t s, Q t * Q s = if t = s then Q t else 0) (hsum : ∑ t, Q t = 1)
    (hQ : ∀ t g, ∀ c ∈ A.part g, Q t * c = c * Q t) (cs : T → ℕ) (htr : ∀ t, (Q t).trace = cs t)
    (hdim : ∑ t, cs t ^ 2 ≤ Module.finrank ℂ A.C) (o : T) {a₀ : Fin Z.r} (ha₀ : a₀ ∈ Z.pinSupport (Q o))
    {sT sF : ℕ} (hG : Fintype.card A.G = sT * sF) :
    ((Z.pinSupport (Q o)).card : ℂ) * (Fintype.card {g : A.G // Z.move g a₀ = a₀} : ℂ) = (sT : ℂ) * (sF : ℂ) := by
  have h := Z.card_pinSupport_mul_card_stab_of_pins Q hherm horth hsum hQ cs htr hdim o ha₀
  rw [hG] at h
  exact_mod_cast h

/-- **The inputs of the count at a pin, read from the blocks** (Lemma 15.17): for a nonzero
pin block `Q_o` with full pin corners and `|G| = s_T s_F`, there is `n` with: the block units are orthogonal
idempotents summing to `1` and commuting with `Q_o`; `Q_o` kills every block outside the blocks `S_o` it meets; every
block of `S_o` has a stabilizer of order `n`; and `|S_o| n = s_T s_F`. -/
theorem pinSupport_inputs (hherm : ∀ t, (Q t)ᴴ = Q t)
    (horth : ∀ t s, Q t * Q s = if t = s then Q t else 0) (hsum : ∑ t, Q t = 1)
    (hQ : ∀ t g, ∀ c ∈ A.part g, Q t * c = c * Q t) (cs : T → ℕ) (htr : ∀ t, (Q t).trace = cs t)
    (hdim : ∑ t, cs t ^ 2 ≤ Module.finrank ℂ A.C) (o : T) (hQo : Q o ≠ 0) {sT sF : ℕ}
    (hG : Fintype.card A.G = sT * sF) :
    ∃ n : ℕ, (∑ a, Z.p a = 1) ∧ (∀ a b, Z.p a * Z.p b = if a = b then Z.p a else 0) ∧
      (∀ a, Q o * Z.p a = Z.p a * Q o) ∧ (∀ a, a ∉ Z.pinSupport (Q o) → Q o * Z.p a = 0) ∧
      (∀ a ∈ Z.pinSupport (Q o), Fintype.card {g : A.G // Z.move g a = a} = n) ∧
      ((Z.pinSupport (Q o)).card : ℂ) * (n : ℂ) = (sT : ℂ) * (sF : ℂ) := by
  obtain ⟨a₀, ha₀⟩ := Z.pinSupport_nonempty hQo
  have hmin := A.pin_minimal_of_finrank Q hherm horth hsum hQ cs htr hdim o
  refine ⟨Fintype.card {g : A.G // Z.move g a₀ = a₀}, Z.sum, Z.mul, Z.pin_mul_p_comm Q hQ o,
    fun a ha => Z.mul_p_eq_zero_of_not_mem ha, fun a ha => Z.card_stab_eq_of_mem_pinSupport (hQ o) hmin ha₀ ha,
    Z.card_pinSupport_mul_stab_eq_scales Q hherm horth hsum hQ cs htr hdim o ha₀ hG⟩

/-- The trace of an orthogonal projection is a natural number. -/
theorem exists_trace_eq_nat {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℂ) (hh : Pᴴ = P)
    (hp : P * P = P) : ∃ c : ℕ, P.trace = c := by
  obtain ⟨r, v, hv, hvv⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection P hh hp
  exact ⟨r, by rw [← hvv, Matrix.trace_mul_comm, hv, Matrix.trace_one, Fintype.card_fin]⟩

/-- **The inputs of the count at a pin, with pin blocks of one trace** (Lemma 15.17): as
`pinSupport_inputs`, with full pin corners read from `Tr Q_t = τ` for every pin and `dim C = τ |ι|`. -/
theorem pinSupport_inputs_of_traces (hherm : ∀ t, (Q t)ᴴ = Q t)
    (horth : ∀ t s, Q t * Q s = if t = s then Q t else 0) (hsum : ∑ t, Q t = 1)
    (hQ : ∀ t g, ∀ c ∈ A.part g, Q t * c = c * Q t) (τ : ℂ) (htr : ∀ t, (Q t).trace = τ)
    (hdim : (Module.finrank ℂ A.C : ℂ) = τ * (Fintype.card A.ι : ℂ)) (o : T) (hQo : Q o ≠ 0) {sT sF : ℕ}
    (hG : Fintype.card A.G = sT * sF) :
    ∃ n : ℕ, (∑ a, Z.p a = 1) ∧ (∀ a b, Z.p a * Z.p b = if a = b then Z.p a else 0) ∧
      (∀ a, Q o * Z.p a = Z.p a * Q o) ∧ (∀ a, a ∉ Z.pinSupport (Q o) → Q o * Z.p a = 0) ∧
      (∀ a ∈ Z.pinSupport (Q o), Fintype.card {g : A.G // Z.move g a = a} = n) ∧
      ((Z.pinSupport (Q o)).card : ℂ) * (n : ℂ) = (sT : ℂ) * (sF : ℂ) := by
  choose cs hcs using fun t => exists_trace_eq_nat (Q t) (hherm t) (by rw [horth, ite_eq_left rfl])
  have hsq : ((∑ t, cs t ^ 2 : ℕ) : ℂ) = (Module.finrank ℂ A.C : ℂ) := by
    push_cast
    calc ∑ t, (cs t : ℂ) ^ 2 = ∑ t, τ * (Q t).trace := Finset.sum_congr rfl fun t _ => by
          rw [sq, ← hcs t, htr t]
      _ = τ * (Fintype.card A.ι : ℂ) := by
          rw [← Finset.mul_sum, ← Matrix.trace_sum, hsum, Matrix.trace_one]
      _ = _ := hdim.symm
  have hle : ∑ t, cs t ^ 2 ≤ Module.finrank ℂ A.C := (Nat.cast_injective hsq).le
  exact Z.pinSupport_inputs Q hherm horth hsum hQ cs (fun t => hcs t) hle o hQo hG

end CentralBlocks

namespace MatchingCutAlgebra

/-- **The dimension of the span of the grades** (Lemma 15.17): `dim C = |G| s |ι|`, `s` the Gram scalar. -/
theorem finrank_C_eq (A : MatchingCutAlgebra) :
    (Module.finrank ℂ A.C : ℂ) = (Fintype.card A.G : ℂ) * ((A.gramScalar : ℂ) * (Fintype.card A.ι : ℂ)) := by
  have h1 : (1 : Matrix A.ι A.ι ℂ) ∈ A.C := A.part_le_C 0 A.one_mem
  have h := A.finrank_cutCorner_of_grades_C h1 (Matrix.conjTranspose_one) (Matrix.mul_one 1) (fun _ => True)
    (fun _ _ b _ => by rw [Matrix.mul_one, Matrix.one_mul]) (fun _ hg => absurd trivial hg)
  have hc : A.cutCorner 1 = A.C := by
    ext y
    rw [mem_cutCorner, Matrix.one_mul, Matrix.mul_one, and_iff_left rfl]
  rw [hc, Matrix.trace_one, Finset.filter_true_of_mem fun _ _ => trivial, Finset.card_univ] at h
  exact h

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
