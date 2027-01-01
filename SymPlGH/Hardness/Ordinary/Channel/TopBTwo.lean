module

public import SymPlGH.Hardness.Ordinary.Channel.Level
public import SymPlGH.Hardness.Ordinary.ClassLevel
public import SymPlGH.Evaluation.Ordinary.ClassPlacement
public import SymPlGH.Hardness.Ordinary.Channel.WordBridge

/-!
# `B₂` is an exact adjoinable class matrix

Section 16 with Lemma 33.1: the
ring of four bowties is a two-mark class network of value `n⁸ (T² E_ab)(a,b) =
n⁷ B₂(a,b)` whose marks have degree twice the period
(`bTwo_classNet_period`). Read on one colour per class it is an actual even
binary of the library `Lib P L 0 0` (`ringBinary_mem_lib`), so `B₂`, scaled by
the inverse of its value at a diagonal pair, is an exact adjoinable class
matrix (`exactAdjoinable_bTwoRe`): the field `bTwo_mem` of the top level.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.FiniteType
open scoped BigOperators Classical

section Ring

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)

set_option maxHeartbeats 1600000 in
include hdiag in
/-- **The ring of four bowties** with the degrees of its marks. -/
theorem bTwo_classNet_period :
    ∃ d, (L.period ∣ d 0 ∧ L.period ∣ d 1) ∧ ClassNet ι L [0, 1] d (fun v => (L.order : ℂ) ^ 8 *
      chainX L (triangleDataOfLift L hdiag) 4 (v 0) (v 1) (v 0) (v 1)) := by
  set D := triangleDataOfLift L hdiag
  have h2 : 2 ≤ L.period := L.toPeriodicLift.two_le_period
  have N0 : ClassNet ι L [0, 1] (fun _ => 0) (fun v => L.core (v 0) (v 1) ^ 0) :=
    ClassNet.base (by decide) 0 rfl rfl
  have N1 := N0.stepFirst (A := 0) (B := 1) (Po := 2) (Ro := 3) (C := 4) (by decide)
    (L.period - 1) 1 (L.period - 1) (L.period - 1) 1 1 rfl rfl rfl ⟨2, by omega⟩
  have N1' := N1.congr (g' := fun v => (L.order : ℂ) ^ 2 * chainX L D 1 (v 0) (v 1) (v 2) (v 3))
    (fun v => by
      simp only [chainX, Nat.zero_mod, ite_true]
      rw [D.Q_entry, TriangleData.sum_unit]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [qTie_lift L hdiag]
      simp)
  have N2 := N1'.step_mid (A := 0) (P := 2) (R := 3) (B := 1) (Po := 5) (Ro := 6) (C := 7)
    (by decide) (L.period - 1) 1 (L.period - 1) 1 (L.period - 1) 1 (by simp) (by simp) (by simp) ⟨2, by omega⟩
    (by simp; exact ⟨2, by omega⟩) (by simp; exact ⟨2, by omega⟩)
  have N2' := N2.congr (g' := fun v => (L.order : ℂ) ^ 4 * chainX L D 2 (v 0) (v 1) (v 5) (v 6))
    (fun v => by
      simp only [chainX, Nat.zero_mod, ite_true, Nat.one_mod, one_ne_zero, ite_false]
      rw [show (L.order : ℂ) ^ 4 = (L.order : ℂ) ^ 2 * (L.order : ℂ) ^ 2 by ring, mul_assoc,
        D.Qs_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [qsTie_lift L hdiag]
      simp only [Function.update_apply]
      simp
      ring)
  have N3 := N2'.step_mid (A := 0) (P := 5) (R := 6) (B := 1) (Po := 8) (Ro := 9) (C := 10)
    (by decide) (L.period - 1) 1 (L.period - 1) (L.period - 1) 1 1 (by simp) (by simp) (by simp) ⟨2, by omega⟩
    (by simp; exact ⟨2, by omega⟩) (by simp; exact ⟨2, by omega⟩)
  have N3' := N3.congr (g' := fun v => (L.order : ℂ) ^ 6 * chainX L D 3 (v 0) (v 1) (v 8) (v 9))
    (fun v => by
      simp only [chainX]
      rw [show (L.order : ℂ) ^ 6 = (L.order : ℂ) ^ 4 * (L.order : ℂ) ^ 2 by ring, mul_assoc]
      simp only [show (2 : ℕ) % 2 = 0 from rfl, ite_true]
      rw [D.Q_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [qTie_lift L hdiag]
      simp only [Function.update_apply]
      simp
      ring)
  have N4 := N3'.stepLast (A := 0) (P := 8) (R := 9) (B := 1) (C := 11)
    (by decide) (L.period - 1) 1 (L.period - 1) 1 (L.period - 1) 1 (by simp) ⟨2, by omega⟩
    (by simp; exact ⟨2, by omega⟩) (by simp; exact ⟨2, by omega⟩)
  refine ⟨_, ⟨?_, ?_⟩, N4.congr fun v => ?_⟩
  · simp
    exact ⟨2, by omega⟩
  · simp
    exact ⟨2, by omega⟩
  simp only [chainX, Nat.reduceMod, ite_true, one_ne_zero, ite_false, Nat.zero_mod]
  symm
  rw [show (L.order : ℂ) ^ 8 = (L.order : ℂ) ^ 6 * (L.order : ℂ) ^ 2 by ring, mul_assoc,
    D.Qs_entry]
  simp only [Finset.mul_sum]
  rw [sum_rev3]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun p _ => ?_
  rw [qsTie_lift L hdiag, lift_core_symm L (v 0) p, lift_core_symm L r (v 1)]
  simp only [Function.update_apply]
  simp
  ring

end Ring

/-- The core of an ordinary lift is a complex Hadamard matrix. -/
theorem core_isHadamard {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) : L.core.IsHadamard := by
  have unit : ∀ a b, L.core a b ∈ unitary ℂ := fun a b => by
    obtain ⟨k, hk, hpow⟩ := L.core_torsion a b
    rw [Unitary.mem_iff, mul_comm (L.core a b), and_self]
    exact star_mul_self_of_torsion hk hpow
  have hn : ((Fintype.card (Fin L.order) : ℕ) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact_mod_cast L.order_pos.ne'
  refine ⟨unit, by rw [Fintype.card_fin]; exact L.hadamard, ?_⟩
  have h1 : L.core * (((Fintype.card (Fin L.order) : ℂ))⁻¹ • L.core.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, Fintype.card_fin, L.hadamard, smul_smul, inv_mul_cancel₀ (by simpa using hn),
      one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  have := congrArg (fun A => ((Fintype.card (Fin L.order) : ℂ)) • A) h2
  simp only [smul_smul, mul_inv_cancel₀ hn, one_smul] at this
  exact this

/-- A two-port ordered drawing over one table is a plane binary graph value. -/
theorem planarBinaryGraphValue_of_ordered {C K : Type} [Fintype C] [Field K] {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) (R : OrderedBoundaryDrawing G) (M : Matrix C C K) :
    PlanarBinaryGraphValue ({M} : Set (Matrix C C K))
      (Matrix.of fun x y => boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x, y]) := by
  let labels : Fin 2 ⊕ V ≃ Bool ⊕ V := finTwoEquiv.sumCongr (Equiv.refl V)
  let H₀ : TwoTerminal V E := G.reindex labels (Equiv.refl E)
  let compare := G.reindexEquiv labels (Equiv.refl E)
  have upper (p : Plane) (member : p ∈ R.drawing.support) : 0 ≤ p.2 := by
    rcases member with (⟨v,rfl⟩ | onEdge)
    · rcases v with i | v
      · exact (R.boundaryAxis i).ge
      · exact (R.privateVertices v).le
    · simp only [Set.mem_iUnion,Set.mem_range] at onEdge
      obtain ⟨e,t,rfl⟩ := onEdge
      rcases eq_or_ne t 0 with rfl | h0
      · rw [R.drawing.curve_zero]
        rcases G.src e with i | v
        · exact (R.boundaryAxis i).ge
        · exact (R.privateVertices v).le
      rcases eq_or_ne t 1 with rfl | h1
      · rw [R.drawing.curve_one]
        rcases G.dst e with i | v
        · exact (R.boundaryAxis i).ge
        · exact (R.privateVertices v).le
      · exact (R.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).le
  have outside := R.drawing.outerCofacial_of_upperHalfPlane upper (.inl 0) (.inl 1)
    (R.boundaryAxis 0) (R.boundaryAxis 1)
  have plane₀ : TwoTerminal.PlanarEdgeGadget H₀ :=
    ⟨R.drawing.transport compare, (R.drawing.outerCofacial_transport_iff compare (.inl 0) (.inl 1)).mpr outside⟩
  refine ⟨V, E, inferInstance, inferInstance, H₀, plane₀, fun _ => M, fun _ => rfl, 1, ?_⟩
  ext x y
  rw [Matrix.of_apply, Units.val_one, one_smul]
  unfold boundaryGraphValue TwoTerminal.coloredSignature
  apply Finset.sum_congr rfl
  intro colour _
  have pins (v : Fin 2 ⊕ V) :
      TwoTerminal.extend x y colour (labels v) = Sum.elim (![x,y] : Fin 2 → C) colour v := by
    rcases v with i | v
    · fin_cases i <;> rfl
    · rfl
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro e _
  change M (Sum.elim ![x,y] colour (G.src e)) (Sum.elim ![x,y] colour (G.dst e)) =
    M (TwoTerminal.extend x y colour (labels (G.src e))) (TwoTerminal.extend x y colour (labels (G.dst e)))
  rw [pins, pins]

section Bridge

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Hardness.Ordinary

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)

include hdiag in
/-- **`B₂` is an exact adjoinable class matrix** (the field `bTwo_mem` of the
top level). -/
theorem exactAdjoinable_bTwoRe : ExactAdjoinable L (bTwoRe L.core) := by
  let ι := P.field.complexEmbedding
  let M : Matrix (Fin q) (Fin q) P.field.K := Matrix.of P.interaction.table
  let L' : OrdinaryLift fun x y => ι (M x y) := L
  have hdiag' : ∀ a, L'.core a a = 1 := hdiag
  obtain ⟨d, ⟨hd0, hd1⟩, N⟩ := bTwo_classNet_period L' hdiag'
  obtain ⟨hw, -, f, hf, κ, hκ, hval⟩ := N
  have hn : (L'.order : ℂ) ≠ 0 := (triangleDataOfLift L' hdiag').n_ne_zero
  have hG : ∀ x y : Fin L'.order, (L'.order : ℂ) ^ 8 * chainX L' (triangleDataOfLift L' hdiag') 4 x y x y =
      (L'.order : ℂ) ^ 7 * (triangleDataOfLift L' hdiag').B2 x y := by
    intro x y
    rw [chainX_four, TriangleData.B2, TriangleData.ip_unit]
    field_simp
  let T : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun x y => f ![x, y]
  have read : ∀ x y, ι (T x y) =
      κ * ((L'.order : ℂ) ^ 7 * (triangleDataOfLift L' hdiag').B2 (L'.rowClass x) (L'.rowClass y)) := by
    intro x y
    change ι (f ![x, y]) = _
    rw [hval]
    have one : ∏ i, L'.rowPhase (![x, y] i) ^ d ([0, 1].get i) = 1 := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, List.get_eq_getElem,
        Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [L'.toPeriodicLift.period_dvd_rowPhase x hd0, L'.toPeriodicLift.period_dvd_rowPhase y hd1,
        one_mul]
    have a0 : assign L' [0, 1] ![x, y] 0 = L'.rowClass x := assign_get L' hw ![x, y] 0
    have a1 : assign L' [0, 1] ![x, y] 1 = L'.rowClass y := assign_get L' hw ![x, y] 1
    simp only [a0, a1, hG]
    refine (congrArg (fun t => (κ * t) *
      ((L'.order : ℂ) ^ 7 * (triangleDataOfLift L' hdiag').B2 (L'.rowClass x) (L'.rowClass y))) one).trans ?_
    rw [mul_one]
  have hT : T ∈ Lib P L 0 0 := by
    refine ⟨?_, fun x x' z hx => ?_, fun z y y' hy => ?_⟩
    · obtain ⟨V, E, _, _, G, ⟨R⟩, -, rfl⟩ := hf
      exact planarBinaryGraphValue_of_ordered G R M
    · change ι (T x z) * _ = ι (T x' z) * _
      have hx' : L'.rowClass x = L'.rowClass x' := hx
      simp only [read, hx', pow_zero]
    · change ι (T z y) * _ = ι (T z y') * _
      have hy' : L'.rowClass y = L'.rowClass y' := hy
      simp only [read, hy', pow_zero]
  let a₀ : Fin L.order := ⟨0, L.order_pos⟩
  let t₀ := T (classRep P L a₀) (classRep P L a₀)
  have ht₀ : ι t₀ = κ * (L'.order : ℂ) ^ 7 := by
    change ι (T _ _) = _
    rw [read]
    have : L'.rowClass (classRep P L a₀) = a₀ := classRep_spec P L a₀
    rw [this, (triangleDataOfLift L' hdiag').B2_self, mul_one]
  refine ⟨(P.field.intoQbar t₀)⁻¹ • (res P L T).map P.field.intoQbar, .actual hT _, fun a b => ?_⟩
  have qb : ∀ k : P.field.K, SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar k) = ι k :=
    fun _ => rfl
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, Matrix.map_apply, qb, qb, ht₀]
  change (κ * (L'.order : ℂ) ^ 7)⁻¹ * ι (T (classRep P L a) (classRep P L b)) = _
  rw [read]
  have ra : L'.rowClass (classRep P L a) = a := classRep_spec P L a
  have rb : L'.rowClass (classRep P L b) = b := classRep_spec P L b
  rw [ra, rb]
  have e : bTwo L'.core a b = (triangleDataOfLift L' hdiag').B2 a b :=
    TriangleBridge.bTwo_eq_B2 (triangleDataOfLift L' hdiag') a b
  have core : ((bTwoRe L.core a b : ℝ) : ℂ) = bTwo L.core a b :=
    bTwo_re (core_isHadamard L) (fun i j => lift_core_symm L' i j) hdiag a b
  rw [core]
  change _ = bTwo L'.core a b
  rw [e]
  field_simp

end Bridge

end SymPlGH.Hardness.Ordinary.Channel
