module

public import SymPlGH.Paper.BandNetwork
public import SymPlGH.Hardness.Ordinary.ClassDiamond
public import SymPlGH.Hardness.Ordinary.Chart.ChartLattice
public import SymPlGH.Problem.Actual.ActualBinaryProjectivePowers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The band of an insertable matrix is insertable

The network of the band over the bits is plane, and all its vertices are even once loops are added: one
loop at `a'` and `ℓ - 1` loops at `y'` (`ℓ` the period, a conjugate edge being `ℓ - 1` parallel
edges). With the physical edge on its `H`-edges, the pullback of the indicator of the
components on its two component wires and the pullback of an insertable `Y` on its last edge, it
is a plane two-terminal network on physical colours (`physBand`, `physBand_plane`), and its value
is the pullback of `ℓ_s^{4ℓ} t⁴` times the network on the class alphabet (`physBand_image`), that
is, of a positive multiple of the band of `Y` (`bandNet_eq`). Hence the band of an insertable
matrix is insertable (`bandChannel_realAdjoinable`).
-/

noncomputable section

namespace SymPlGH.Paper.Band

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Hardness.Ordinary.Moments
open scoped BigOperators ComplexConjugate Matrix

local notation "φ" => SymPlGH.Bridge.qbarComplexEmbedding

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

section Physical

theorem img_edge (x y : Fin q) :
    φ (edgeQbar P x y) = L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) :=
  edge_entry P L x y

theorem phase_conj_mul (x : Fin q) : conj (L.rowPhase x) * L.rowPhase x = 1 :=
  star_mul_self_of_torsion L.period_pos (phase_pow_period P L x)

theorem phase_pow_pred (x : Fin q) : L.rowPhase x ^ (L.period - 1) = conj (L.rowPhase x) :=
  (star_eq_pow_pred_of_torsion L.period_pos (phase_pow_period P L x)).symm

theorem core_pow_pred (c d : Fin L.order) : L.core c d ^ (L.period - 1) = conj (L.core c d) :=
  (star_eq_pow_pred_of_torsion L.period_pos (OrdinaryLift.core_torsion' (M := edge P) L c d)).symm

theorem img_edgePred (x y : Fin q) :
    φ (edgeQbar P x y ^ (L.period - 1)) = L.scale ^ (L.period - 1) * conj (L.rowPhase x) *
      conj (L.rowPhase y) * conj (L.core (L.rowClass x) (L.rowClass y)) := by
  rw [map_pow, img_edge, mul_pow, mul_pow, mul_pow, phase_pow_pred, phase_pow_pred, core_pow_pred]

variable (hdiag : ∀ a, L.core a a = 1)
include hdiag

theorem img_loop (y : Fin q) : φ (edgeQbar P y y) = L.scale * L.rowPhase y * L.rowPhase y := by
  rw [img_edge, hdiag, mul_one]

theorem img_loopPred (y : Fin q) :
    φ (edgeQbar P y y ^ (L.period - 1)) = L.scale ^ (L.period - 1) * conj (L.rowPhase y) *
      conj (L.rowPhase y) := by
  rw [img_edgePred, hdiag, map_one, mul_one]

end Physical

/-- Summing a function of the class over physical colours. -/
theorem sum_cl (g : Fin L.order → ℂ) : ∑ z : Fin q, g (L.rowClass z) = (L.rowSize : ℂ) * ∑ c, g c := by
  rw [sum_rowClass (L := L) g, nsmul_eq_mul]

variable (L) in
/-- The conjugate edge: `ℓ - 1` parallel edges. -/
def edgePred : Matrix (Fin q) (Fin q) Qbar := Matrix.of fun i j => edgeQbar P i j ^ (L.period - 1)

variable (L) in
/-- The edge `y y'` carrying `H` and `Y`, with the `ℓ - 1` loops at `y'`. -/
def bandW1 (RY : Matrix (Fin L.order) (Fin L.order) Qbar) : Matrix (Fin q) (Fin q) Qbar :=
  Matrix.of fun i j => edgeQbar P i i ^ 0 *
    (Matrix.of fun i j => edgeQbar P i j * classPullback L RY i j) i j * edgeQbar P j j ^ (L.period - 1)

variable (L) in
/-- The triangle `y, y', y₂`. -/
def bandW3 (RY : Matrix (Fin L.order) (Fin L.order) Qbar) : Matrix (Fin q) (Fin q) Qbar :=
  Matrix.of fun i j => (bandW1 L RY * edgeQbar P) i j * edgePred L i j

variable (L) in
/-- The two component wires attached, and the edge `a y₁`. -/
def bandW5 (RY RC : Matrix (Fin L.order) (Fin L.order) Qbar) : Matrix (Fin q) (Fin q) Qbar :=
  Matrix.of fun i j => (classPullback L RC * bandW3 L RY * classPullback L RC) i j * edgeQbar P i j

variable (L) in
/-- The edge `y₁ a'`, with the loop at `a'`. -/
def bandW7 (RY RC : Matrix (Fin L.order) (Fin L.order) Qbar) : Matrix (Fin q) (Fin q) Qbar :=
  Matrix.of fun i j => edgeQbar P i i ^ 0 * (bandW5 L RY RC * (edgePred L)ᵀ) i j * edgeQbar P j j ^ 1

variable (L) in
/-- **The physical network of the band**, with the edge `a a'`. -/
def physBand (RY RC : Matrix (Fin L.order) (Fin L.order) Qbar) : Matrix (Fin q) (Fin q) Qbar :=
  Matrix.of fun i j => bandW7 L RY RC i j * edgePred L i j

/-- **The physical network of the band is a plane two-terminal network** over the edge and the
pullbacks of `RY` and `RC`. -/
theorem physBand_plane (RY RC : Matrix (Fin L.order) (Fin L.order) Qbar) :
    PlanarBinaryGraphValue (insert (edgeQbar P) (Set.range fun i => classPullback L (![RY, RC] i)))
      (physBand L RY RC) := by
  have hE : PlanarBinaryGraphValue (insert (edgeQbar P)
      (Set.range fun i => classPullback L (![RY, RC] i))) (edgeQbar P) :=
    PlanarBinaryGraphValue.of_mem (Set.mem_insert _ _)
  have hY : PlanarBinaryGraphValue (insert (edgeQbar P)
      (Set.range fun i => classPullback L (![RY, RC] i))) (classPullback L RY) :=
    PlanarBinaryGraphValue.of_mem (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hC : PlanarBinaryGraphValue (insert (edgeQbar P)
      (Set.range fun i => classPullback L (![RY, RC] i))) (classPullback L RC) :=
    PlanarBinaryGraphValue.of_mem (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have hp : 0 < L.period - 1 := by have := L.two_le_period; omega
  have hEc := hE.pointwise_pow (L.period - 1) hp
  have hW1 := (hE.hadamard hY).endpoint_loops (edgeQbar P) (Set.mem_insert _ _) 0 (L.period - 1)
  have hW3 := (hW1.mul hE).hadamard hEc
  have hW5 := ((hC.mul hW3).mul hC).hadamard hE
  have hW7 := (hW5.mul hEc.transpose).endpoint_loops (edgeQbar P) (Set.mem_insert _ _) 0 1
  exact hW7.hadamard hEc

/-! ### The value of the physical network -/

section Image

variable (RY RC : Matrix (Fin L.order) (Fin L.order) Qbar)

/-- The triangle `y, y', y₂` on classes before the edge `y y₂`. -/
def classB1 (c d : Fin L.order) : ℂ := ∑ e, L.core c e * φ (RY c e) * L.core e d

/-- The triangle `y, y', y₂` on classes. -/
def classB2 (c d : Fin L.order) : ℂ := classB1 RY c d * conj (L.core c d)

/-- The component wires attached. -/
def classB3 (c e : Fin L.order) : ℂ := ∑ d, (∑ b, φ (RC c b) * classB2 RY b d) * φ (RC d e)

/-- The triangle `a, y₁, a'` attached, without the edge `a a'`. -/
def classB4 (c c' : Fin L.order) : ℂ := ∑ e, classB3 RY RC c e * L.core c e * conj (L.core c' e)

variable (hdiag : ∀ a, L.core a a = 1)
include hdiag

theorem img_W1 (y y' : Fin q) :
    φ (bandW1 L RY y y') = L.scale * L.scale ^ (L.period - 1) * L.rowPhase y *
      conj (L.rowPhase y') * L.core (L.rowClass y) (L.rowClass y') *
        φ (RY (L.rowClass y) (L.rowClass y')) := by
  simp only [bandW1, Matrix.of_apply, pow_zero, one_mul, map_mul]
  rw [img_edge, img_loopPred hdiag]
  change _ * φ (RY (L.rowClass y) (L.rowClass y')) * _ = _
  linear_combination (L.scale * L.scale ^ (L.period - 1) * L.rowPhase y * conj (L.rowPhase y') *
    L.core (L.rowClass y) (L.rowClass y') * φ (RY (L.rowClass y) (L.rowClass y'))) *
      phase_conj_mul y'

theorem img_W2 (y y₂ : Fin q) :
    φ ((bandW1 L RY * edgeQbar P) y y₂) = L.scale * L.scale ^ (L.period - 1) * L.scale *
      (L.rowSize : ℂ) * L.rowPhase y * L.rowPhase y₂ * classB1 RY (L.rowClass y) (L.rowClass y₂) := by
  rw [Matrix.mul_apply, map_sum]
  have term : ∀ y', φ (bandW1 L RY y y' * edgeQbar P y' y₂) =
      (L.scale * L.scale ^ (L.period - 1) * L.scale * L.rowPhase y * L.rowPhase y₂) *
        (L.core (L.rowClass y) (L.rowClass y') * φ (RY (L.rowClass y) (L.rowClass y')) *
          L.core (L.rowClass y') (L.rowClass y₂)) := by
    intro y'
    rw [map_mul, img_W1 RY hdiag, img_edge]
    linear_combination (L.scale * L.scale ^ (L.period - 1) * L.scale * L.rowPhase y * L.rowPhase y₂ *
      (L.core (L.rowClass y) (L.rowClass y') * φ (RY (L.rowClass y) (L.rowClass y')) *
        L.core (L.rowClass y') (L.rowClass y₂))) * phase_conj_mul y'
  rw [Finset.sum_congr rfl fun y' _ => term y', ← Finset.mul_sum,
    sum_cl (L := L) (fun e => L.core (L.rowClass y) e * φ (RY (L.rowClass y) e) *
      L.core e (L.rowClass y₂))]
  unfold classB1
  ring

theorem img_W3 (y y₂ : Fin q) :
    φ (bandW3 L RY y y₂) = (L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ) *
      classB2 RY (L.rowClass y) (L.rowClass y₂) := by
  simp only [bandW3, edgePred, Matrix.of_apply, map_mul]
  rw [img_W2 RY hdiag, img_edgePred]
  unfold classB2
  set K := (L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ) *
    (classB1 RY (L.rowClass y) (L.rowClass y₂) * conj (L.core (L.rowClass y) (L.rowClass y₂)))
  linear_combination (K * (conj (L.rowPhase y₂) * L.rowPhase y₂)) * phase_conj_mul y +
    K * phase_conj_mul y₂

theorem img_CW3 (a y₂ : Fin q) :
    φ ((classPullback L RC * bandW3 L RY) a y₂) =
      (L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ) * (L.rowSize : ℂ) *
        ∑ b, φ (RC (L.rowClass a) b) * classB2 RY b (L.rowClass y₂) := by
  rw [Matrix.mul_apply, map_sum]
  simp_rw [map_mul, img_W3 RY hdiag]
  change ∑ y, φ (RC (L.rowClass a) (L.rowClass y)) * _ = _
  have e : ∀ y : Fin q, φ (RC (L.rowClass a) (L.rowClass y)) *
      ((L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ) *
        classB2 RY (L.rowClass y) (L.rowClass y₂)) =
      ((L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ)) *
        (φ (RC (L.rowClass a) (L.rowClass y)) * classB2 RY (L.rowClass y) (L.rowClass y₂)) := by
    intro y; ring
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum,
    sum_cl (L := L) (fun b => φ (RC (L.rowClass a) b) * classB2 RY b (L.rowClass y₂))]
  ring

theorem img_W4 (a y₁ : Fin q) :
    φ ((classPullback L RC * bandW3 L RY * classPullback L RC) a y₁) =
      (L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ) ^ 3 *
        classB3 RY RC (L.rowClass a) (L.rowClass y₁) := by
  rw [Matrix.mul_apply, map_sum]
  simp_rw [map_mul, img_CW3 RY RC hdiag]
  change ∑ y₂, _ * φ (RC (L.rowClass y₂) (L.rowClass y₁)) = _
  have e : ∀ y₂ : Fin q, (L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ) *
      (L.rowSize : ℂ) * (∑ b, φ (RC (L.rowClass a) b) * classB2 RY b (L.rowClass y₂)) *
        φ (RC (L.rowClass y₂) (L.rowClass y₁)) =
      ((L.scale * L.scale ^ (L.period - 1)) ^ 2 * (L.rowSize : ℂ) * (L.rowSize : ℂ)) *
        ((∑ b, φ (RC (L.rowClass a) b) * classB2 RY b (L.rowClass y₂)) *
          φ (RC (L.rowClass y₂) (L.rowClass y₁))) := by
    intro y₂; ring
  rw [Finset.sum_congr rfl fun y₂ _ => e y₂, ← Finset.mul_sum,
    sum_cl (L := L) (fun d => (∑ b, φ (RC (L.rowClass a) b) * classB2 RY b d) *
      φ (RC d (L.rowClass y₁)))]
  unfold classB3
  ring

theorem img_W6 (a a' : Fin q) :
    φ ((bandW5 L RY RC * (edgePred L)ᵀ) a a') =
      (L.scale * L.scale ^ (L.period - 1)) ^ 3 * (L.rowSize : ℂ) ^ 4 * L.rowPhase a *
        conj (L.rowPhase a') * classB4 RY RC (L.rowClass a) (L.rowClass a') := by
  rw [Matrix.mul_apply, map_sum]
  have term : ∀ y₁, φ (bandW5 L RY RC a y₁ * (edgePred L)ᵀ y₁ a') =
      ((L.scale * L.scale ^ (L.period - 1)) ^ 3 * (L.rowSize : ℂ) ^ 3 * L.rowPhase a *
        conj (L.rowPhase a')) *
        (classB3 RY RC (L.rowClass a) (L.rowClass y₁) * L.core (L.rowClass a) (L.rowClass y₁) *
          conj (L.core (L.rowClass a') (L.rowClass y₁))) := by
    intro y₁
    simp only [bandW5, edgePred, Matrix.transpose_apply, Matrix.of_apply, map_mul]
    rw [img_W4 RY RC hdiag, img_edge, img_edgePred]
    linear_combination ((L.scale * L.scale ^ (L.period - 1)) ^ 3 * (L.rowSize : ℂ) ^ 3 *
      L.rowPhase a * conj (L.rowPhase a') *
        (classB3 RY RC (L.rowClass a) (L.rowClass y₁) * L.core (L.rowClass a) (L.rowClass y₁) *
          conj (L.core (L.rowClass a') (L.rowClass y₁)))) * phase_conj_mul y₁
  rw [Finset.sum_congr rfl fun y₁ _ => term y₁, ← Finset.mul_sum,
    sum_cl (L := L) (fun e => classB3 RY RC (L.rowClass a) e * L.core (L.rowClass a) e *
      conj (L.core (L.rowClass a') e))]
  unfold classB4
  ring

/-- **The value of the physical network of the band**: on physical colours it is the pullback of
`(ℓ_s^ℓ)⁴ t⁴` times the class network `classB4 · H̄`. -/
theorem physBand_image (a a' : Fin q) :
    φ (physBand L RY RC a a') =
      (L.scale * L.scale ^ (L.period - 1)) ^ 4 * (L.rowSize : ℂ) ^ 4 *
        (classB4 RY RC (L.rowClass a) (L.rowClass a') * conj (L.core (L.rowClass a) (L.rowClass a'))) := by
  simp only [physBand, bandW7, Matrix.of_apply, pow_zero, one_mul, pow_one, map_mul]
  rw [img_W6 RY RC hdiag, img_loop hdiag]
  simp only [edgePred, Matrix.of_apply]
  rw [img_edgePred]
  set K := (L.scale * L.scale ^ (L.period - 1)) ^ 4 * (L.rowSize : ℂ) ^ 4 *
    (classB4 RY RC (L.rowClass a) (L.rowClass a') * conj (L.core (L.rowClass a) (L.rowClass a')))
  linear_combination (K * (conj (L.rowPhase a') * L.rowPhase a') ^ 2) * phase_conj_mul a +
    (K * (conj (L.rowPhase a') * L.rowPhase a' + 1)) * phase_conj_mul a'

end Image

/-! ### The band of an insertable matrix -/

section Final

variable (RY RC : Matrix (Fin L.order) (Fin L.order) Qbar)

/-- The class matrix of the physical network of the band. -/
def classBand : Matrix (Fin L.order) (Fin L.order) Qbar :=
  fun i j => physBand L RY RC (classRep P L i) (classRep P L j)

theorem classBand_image (hdiag : ∀ a, L.core a a = 1) (i j : Fin L.order) :
    φ (classBand RY RC i j) = (L.scale * L.scale ^ (L.period - 1)) ^ 4 * (L.rowSize : ℂ) ^ 4 *
      (classB4 RY RC i j * conj (L.core i j)) := by
  unfold classBand
  rw [physBand_image RY RC hdiag, classRep_spec, classRep_spec]

theorem classPullback_classBand (hdiag : ∀ a, L.core a a = 1) :
    classPullback L (classBand RY RC) = physBand L RY RC := by
  ext x y
  apply SymPlGH.Bridge.qbarComplexEmbedding.injective
  change φ (classBand RY RC (L.rowClass x) (L.rowClass y)) = _
  rw [classBand_image RY RC hdiag, physBand_image RY RC hdiag]

/-- **The class matrix of the network of the band is adjoinable** when `RY` and `RC` are. -/
theorem classBand_adjoinable (hdiag : ∀ a, L.core a a = 1) (hY : ClassAdjoinable L RY)
    (hC : ClassAdjoinable L RC) : ClassAdjoinable L (classBand RY RC) := by
  refine .physicalNetwork ![RY, RC] (fun i => by fin_cases i; exacts [hY, hC]) ?_
  rw [classPullback_classBand RY RC hdiag]
  exact physBand_plane RY RC

/-- Four nested sums reordered. -/
theorem sum_reorder {α : Type} [Fintype α] (f : α → α → α → α → ℂ) :
    ∑ e, ∑ d, ∑ b, ∑ e', f e d b e' = ∑ b, ∑ e', ∑ e, ∑ d, f e d b e' := by
  calc _ = ∑ e, ∑ b, ∑ d, ∑ e', f e d b e' := Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ b, ∑ e, ∑ d, ∑ e', f e d b e' := Finset.sum_comm
    _ = ∑ b, ∑ e', ∑ e, ∑ d, f e d b e' := Finset.sum_congr rfl fun b _ => by
          calc _ = ∑ e, ∑ e', ∑ d, f e d b e' := Finset.sum_congr rfl fun e _ => Finset.sum_comm
            _ = _ := Finset.sum_comm

variable {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The class network is a multiple of the network of the band when `RC` reads the component
indicator. -/
theorem classB4_eq (C : SeparatedChart P L X) (sC : ℂ)
    (hRC : ∀ a b, φ (RC a b) = sC * fIndicator C a b) (c c' : Fin L.order) :
    classB4 RY RC c c' * conj (L.core c c') = sC ^ 2 * bandNet C (fun a b => φ (RY a b)) c c' := by
  unfold classB4 classB3 classB2 classB1 bandNet bandQ
  simp_rw [hRC]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem bandChannel_smul (C : SeparatedChart P L X) (c : ℂ)
    (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (u v : Fin L.order) :
    bandChannel C (c • Y) u v = c * bandChannel C Y u v := by
  unfold bandChannel
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The support of the extremal pump is the partition into components. -/
theorem pump_ne_zero_iff (C : SeparatedChart P L X) (a b : Fin L.order) :
    X a b ≠ 0 ↔ (Setoid.ker (fClass C)).r a b := by
  change _ ↔ fClass C a = fClass C b
  rw [C.pump_form a b]
  simp only [fClass, Prod.mk.injEq]
  constructor
  · intro h
    by_contra hc
    rw [ite_eq_right hc, mul_zero] at h
    exact h rfl
  · intro hc
    rw [ite_eq_left hc]
    refine mul_ne_zero C.scale_pos.ne' (Finset.prod_pos fun c _ => ?_).ne'
    split_ifs
    · exact one_pos
    · exact C.ρ_pos _ c

/-- **The band of an insertable matrix is insertable**:
with unit diagonal of the core, for an extremal pump with its separated chart, if `Y` is real and
insertable, then the band over the bits of `Y`, which is real (`bandChannel_ofReal`), is
insertable. -/
theorem bandChannel_realAdjoinable (hdiag : ∀ a, L.core a a = 1) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {Y : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hY : RealAdjoinable L Y) :
    RealAdjoinable L (fun a b => (bandChannel C (Y.map Complex.ofRealHom) a b).re) := by
  obtain ⟨RY, sY, hsY, hRY, readY⟩ := hY
  have hXr : RealAdjoinable L X := realAdjoinable_of_classActual hX.1.2 hX.1.1.1
  obtain ⟨RC, sC, hsC, hRC, readC⟩ :=
    realAdjoinable_indicator_of_supp hXr _ (pump_ne_zero_iff C)
  have hB := classBand_adjoinable RY RC hdiag hRY hRC
  have hRC' : ∀ a b, φ (RC a b) = (sC : ℂ) * fIndicator C a b := by
    intro a b
    rw [readC a b]
    unfold setoidIndicator fIndicator
    by_cases h : fClass C a = fClass C b
    · simp [h]
    · simp [h]
  have hYs : (fun a b => φ (RY a b)) = (sY : ℂ) • Y.map Complex.ofRealHom := by
    funext a b
    rw [readY a b]
    simp
  let x0 := classRep P L ⟨0, L.order_pos⟩
  let A := armQbar L x0 x0 x0 x0
  have hA : φ A = L.scale ^ (2 * L.period) := by
    rw [armQbar_image]
    simp only [diamW, hdiag, map_one, mul_one]
  have hA' : φ A = (L.scale ^ L.period) ^ 2 := by rw [hA, ← pow_mul, mul_comm]
  set K0 : ℕ := (C.h * 2 ^ C.e) ^ 2 * C.s * (2 ^ C.e * C.h ^ 2)
  have hK0 : (K0 : ℂ) = ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ 2 * C.s * ((2 : ℂ) ^ C.e * (C.h : ℂ) ^ 2) := by
    simp only [K0]; push_cast; ring
  have hK0ne : (K0 : ℂ) ≠ 0 := by
    have h1 : 0 < C.h := by have := C.two_le_h; omega
    have : 0 < K0 := by
      simp only [K0]
      have := C.s_pos
      positivity
    exact_mod_cast this.ne'
  have hk : L.scale * L.scale ^ (L.period - 1) = L.scale ^ L.period := by
    rw [← pow_succ', Nat.sub_add_cancel L.period_pos]
  have hs : L.scale ^ L.period ≠ 0 := pow_ne_zero _ L.scale_ne_zero
  have ht : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  refine ⟨(A ^ 2 * (L.rowSize : Qbar) ^ 4 * (K0 : Qbar))⁻¹ • classBand RY RC, sC ^ 2 * sY,
    mul_pos (pow_pos hsC 2) hsY, hB.smul _, fun a b => ?_⟩
  have hN := bandNet_eq C (fun a b => φ (RY a b)) a b
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, classBand_image RY RC hdiag, classB4_eq RY RC C sC hRC',
    hN, hYs, bandChannel_smul, bandChannel_ofReal C Y a b, map_inv₀, map_mul, map_mul,
    map_pow, map_pow, hA', map_natCast, map_natCast, hk, ← hK0]
  field_simp
  push_cast
  ring

end Final

end SymPlGH.Paper.Band
