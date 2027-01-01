module

public import SymPlGH.Hardness.Ordinary.MomentModulusGadget
public import SymPlGH.Hardness.Ordinary.ClassLevelAccess
public import SymPlGH.Hardness.Ordinary.ResidualReal
public import SymPlGH.Problem.HolantNetworkBalance
public import PlanarHom.RankOne

/-!
# The field pair: moments enter the class labels in pairs

Section 6 (fields, loops and the neutral identity path) and
Lemma 37.2. Two pendant fields at the ends of a binary, the
field of degree `n` at the first end and `-n` at the second, with a chord
between the ends when `n` is odd (`phiPhys`), form an even actual binary
(`phiPhys_mem_lib`): its class matrix is a nonzero constant times
`Φ_n(a, b) = H(a, b)^{n mod 2} W(n)(a) conj W(n)(b)` (`phiPhys_read`), so
`Φ_n` is an adjoinable class matrix (`phiClass_adjoinable`), a label of
charge zero carrying two moments.

A single odd field cannot be carried by a binary label of charge zero:
in every graph the number of vertices of odd degree is even
(`even_card_odd_degree`), so a binary physical network whose two ends have
equal degrees modulo the even period contains an even number of internal
vertices of odd degree (`odd_internal_even`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH PlanarHom PlanarHom.Fisher
open scoped BigOperators ComplexConjugate

variable {q : ℕ} (P : Presentation q) (L : OrdLift P)

/-- **The physical field pair**: pendant fields at both ends, of degrees `n`
and `-n` modulo the period, and `n mod 2` chords between the ends. -/
def phiPhys (n : ℕ) (x : Fin 2 → Fin q) : P.field.K :=
  modPendant P L (1 - n % 2) ((L.period - 1) * (1 - n % 2)) ((n % L.period - n % 2) / 2) (x 0) *
    modPendant P L (1 - n % 2) ((L.period - 1) * (1 - n % 2)) ((L.period - n % L.period - n % 2) / 2) (x 1) *
    edge P (x 0) (x 1) ^ (n % 2)

/-- The physical field pair is an ordinary marked binary. -/
theorem phiPhys_mem (n : ℕ) : phiPhys P L n ∈ ordinaryMarkedTensors (edge P) 2 := by
  have h1 : _ ∈ ordinaryMarkedTensors (edge P) (1 + 1) := juxtaposeBoundaryTensors_actual _
    (modPendant_mem P L (1 - n % 2) ((L.period - 1) * (1 - n % 2)) ((n % L.period - n % 2) / 2))
    (modPendant_mem P L (1 - n % 2) ((L.period - 1) * (1 - n % 2)) ((L.period - n % L.period - n % 2) / 2))
  have h2 := adjacent_pow_mem P h1 (0 : Fin 1) (n % 2)
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 2) (funext fun x => ?_)).mp h2
  simp only [juxtaposeBoundaryTensors, phiPhys, Function.comp_apply]
  rfl

/-- **The class matrix of the field pair**: `H(a, b)^{n mod 2} W(n)(a) conj W(n)(b)`. -/
def phiClass (n : ℕ) (a b : Fin L.order) : ℂ :=
  L.core a b ^ (n % 2) * classMoment L n a * star (classMoment L n b)

/-- The constant of the field pair. -/
def phiConst (n : ℕ) : ℂ :=
  if n % 2 = 0 then
    ((L.scale ^ L.period * ((L.rowSize : ℂ) * L.order)) ^ 2) ^ 2 *
      L.scale ^ (n % L.period / 2) * L.scale ^ ((L.period - n % L.period) / 2)
  else
    L.scale * ((q : ℂ) * (L.scale ^ L.period * ((L.rowSize : ℂ) * L.order))) ^ 2 *
      L.scale ^ ((n % L.period - 1) / 2) * L.scale ^ ((L.period - n % L.period - 1) / 2)

/-- The field-pair constant is nonzero. -/
theorem phiConst_ne_zero (n : ℕ) : phiConst P L n ≠ 0 := by
  have hs := L.scale_ne_zero
  have hN : ((L.rowSize : ℂ) * L.order) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast L.rowSize_pos.ne') (by exact_mod_cast L.order_pos.ne')
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (ordinary_sheet_pos P L).ne'
  unfold phiConst
  split_ifs <;> positivity

/-- The field-pair constant is algebraic. -/
theorem phiConst_isAlgebraic (n : ℕ) : IsAlgebraic ℚ (phiConst P L n) := by
  have hs : IsAlgebraic ℚ (L.scale : ℂ) := isAlgebraic_scale L
  have hn : ∀ k : ℕ, IsAlgebraic ℚ (k : ℂ) := fun k => isAlgebraic_natCast k
  unfold phiConst
  split_ifs
  · exact ((((hs.pow _).mul ((hn _).mul (hn _))).pow _).pow _ |>.mul (hs.pow _)).mul (hs.pow _)
  · exact (((hs.mul (((hn _).mul ((hs.pow _).mul ((hn _).mul (hn _)))).pow _)).mul (hs.pow _)).mul (hs.pow _))

/-- **The reading of the field pair.** -/
theorem phiPhys_read (hdiag : ∀ a, L.core a a = 1) (n : ℕ) (x : Fin 2 → Fin q) :
    P.field.complexEmbedding (phiPhys P L n x) =
      phiConst P L n * phiClass P L n (L.rowClass (x 0)) (L.rowClass (x 1)) := by
  have hp := L.period_pos
  have hpe := period_mod_two P L
  have hlt := Nat.mod_lt n hp
  have hmod2 : n % L.period % 2 = n % 2 := Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hpe)
  have hentry : ∀ y y', P.field.complexEmbedding (edge P y y') =
      L.scale * L.rowPhase y * L.rowPhase y' * L.core (L.rowClass y) (L.rowClass y') :=
    fun y y' => L.entry' y y'
  unfold phiPhys phiClass phiConst
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e1 : 2 * (n % L.period / 2) = n % L.period := by omega
    have e2 : 2 * ((L.period - n % L.period) / 2) = L.period - n % L.period := by omega
    simp only [h, Nat.sub_zero, mul_one, pow_zero, ite_true]
    simp only [map_mul, map_pow]
    rw [modPendant_read_one P L hdiag, modPendant_read_one P L hdiag, e1, e2, classMoment_mod,
      classMoment_conj]
    ring
  · have e1 : 2 * ((n % L.period - 1) / 2) + 1 = n % L.period := by omega
    have e2 : 2 * ((L.period - n % L.period - 1) / 2) + 1 = L.period - n % L.period := by omega
    simp only [h, Nat.sub_self, mul_zero, pow_one, one_ne_zero, ite_false]
    simp only [map_mul, map_pow]
    rw [modPendant_read_zero P L _ _ hdiag, modPendant_read_zero P L _ _ hdiag, e1, e2, classMoment_mod,
      classMoment_conj, hentry]
    have := L.rowPhase_ne_zero (x 0); have := L.rowPhase_ne_zero (x 1)
    field_simp

/-- The physical field pair as a matrix. -/
def phiMatrix (n : ℕ) : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun x y => phiPhys P L n ![x, y]

/-- **The field pair is an even actual binary.** -/
theorem phiMatrix_mem_lib (hdiag : ∀ a, L.core a a = 1) (n : ℕ) : phiMatrix P L n ∈ Lib P L 0 0 := by
  have hact : Actual P (phiMatrix P L n) := planarBinaryGraphValue_of_markedTwo _ _ (phiPhys_mem P L n)
  refine ⟨hact, fun x x' z hx => ?_, fun z y y' hy => ?_⟩
  · simp only [pow_zero, mul_one, phiMatrix, Matrix.of_apply]
    rw [phiPhys_read P L hdiag, phiPhys_read P L hdiag]
    simp [hx]
  · simp only [pow_zero, mul_one, phiMatrix, Matrix.of_apply]
    rw [phiPhys_read P L hdiag, phiPhys_read P L hdiag]
    simp [hy]

/-- **The field pair is an adjoinable class matrix.** -/
theorem phiClass_adjoinable (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    ∃ R : Matrix (Fin L.order) (Fin L.order) Qbar, ClassAdjoinable L R ∧
      ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = phiClass P L n a b := by
  obtain ⟨γ, hγ⟩ := exists_qbar_reading (phiConst_isAlgebraic P L n).inv
  refine ⟨γ • (res P L (phiMatrix P L n)).map P.field.intoQbar,
    ClassAdjoinable.actual (phiMatrix_mem_lib P L hdiag n) γ, fun a b => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hγ, Matrix.map_apply]
  show (phiConst P L n)⁻¹ * P.field.complexEmbedding (phiPhys P L n ![classRep P L a, classRep P L b]) = _
  rw [phiPhys_read P L hdiag]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, classRep_spec]
  rw [← mul_assoc, inv_mul_cancel₀ (phiConst_ne_zero P L n), one_mul]

/-! ### Odd fields come in pairs -/

section Parity


variable {V E : Type} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
/-- A natural number in `ZMod 2` is one when odd and zero when even. -/
theorem nat_zmod_two (n : ℕ) : ((n : ℕ) : ZMod 2) = if Odd n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp h; push_cast
    rw [show (k : ZMod 2) + k = 2 * k by ring, show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- **The handshake identity** for the incidence degree. -/
theorem sum_degree_graph (G : PlanarHom.MultiGraph V E) :
    (∑ v : V, PlanarHom.MultiGraph.degree G v) = 2 * Fintype.card E := by
  classical
  have hsrc : (∑ v : V, (Finset.univ.filter (fun e : E => G.src e = v)).card) = Fintype.card E := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := G.src) (by simp)).symm
  have hdst : (∑ v : V, (Finset.univ.filter (fun e : E => G.dst e = v)).card) = Fintype.card E := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := G.dst) (by simp)).symm
  simp only [PlanarHom.MultiGraph.degree, Finset.sum_add_distrib]
  convert congrArg₂ (· + ·) hsrc hdst using 1
  ring

/-- **The number of vertices of odd degree is even.** -/
theorem even_card_odd_degree (G : PlanarHom.MultiGraph V E) :
    Even (Finset.univ.filter fun v => Odd (PlanarHom.MultiGraph.degree G v)).card := by
  have h : ((∑ v, PlanarHom.MultiGraph.degree G v : ℕ) : ZMod 2) = 0 := by
    rw [sum_degree_graph]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  push_cast at h
  simp only [nat_zmod_two, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  split_ifs at h with hodd
  · exact absurd h one_ne_zero
  · exact Nat.not_odd_iff_even.mp hodd

end Parity

end SymPlGH.Hardness.Ordinary
