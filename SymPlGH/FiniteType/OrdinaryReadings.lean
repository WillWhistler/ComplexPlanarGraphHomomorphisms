module

public import SymPlGH.FiniteType.Comparison
public import SymPlGH.FiniteType.SheetAlgebra
public import SymPlGH.Problem.Ordinary.OrdinaryBoundaryPowerLabels

/-!
# Both readings of an ordinary comparison are exact neutral tables

Lemma 7.9: both
readings `B, D` of a closing are actual neutral `L, L` tables up to the
positive norm divisor.

For an ordinary sheet with full period `h`:

* the conjugate of an ordinary boundary value is, up to a nonzero
  scalar, the value of the same graph with `h-1` parallel copies of
  each edge (`exists_ordinaryBoundaryGraphValue_conjugate`);
* at every cap of the comparison of two degree-one words both readings
  are, up to a nonzero complex scalar, the images of two-mark ordered
  values (`pairing_seam`, `diag_cross`, `diagPairs`);
* both readings are constant on twin classes, since a degree-one mark
  changes inside its class by a phase of modulus one.

The last step, from a twin-constant two-mark value to a connected
table with both marks of degree exactly `h` (deletion of closed
components, the bundle join and the reset), is the proposition
`OrdinaryConnect`, proved in `SymPlGH.FiniteType.OrdinaryConnect`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators ComplexConjugate

section General

variable {C K : Type} [Fintype C] [Field K]

omit [Fintype C] in
/-- A scalar multiple of a realised table is realised. -/
theorem realizedBy_smul {ι : K →+* ℂ} {Ex : Set (Matrix C C K)} {T : Matrix C C ℂ}
    (hT : RealizedBy ι Ex T) (s : ℂ) : RealizedBy ι Ex (s • T) := by
  obtain ⟨t, ht, c, rfl⟩ := hT
  exact ⟨t, ht, s * c, by rw [smul_smul]⟩

end General

section Ordinary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- Twin-constant complex tables. -/
def TwinConstant {n : ℕ} (cl : Fin q → Fin n) (T : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ x x' y y', cl x = cl x' → cl y = cl y' → T x y = T x' y'

/-- **The connection step** (Lemma 7.5: passing to connected tests
costs nothing, and the two degrees are made exactly `h`): a two-mark
ordered value whose complex image is constant on twin classes is a
complex multiple of a connected table with both marks of degree
exactly `h`. -/
def OrdinaryConnect {n : ℕ} (M : Matrix (Fin q) (Fin q) K) (h : ℕ) (ι : K →+* ℂ) (cl : Fin q → Fin n) :
    Prop :=
  ∀ t ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2,
    TwinConstant cl (Matrix.of fun x y => ι (t ![x, y])) →
      RealizedBy ι (ordinaryExactTables M h) (Matrix.of fun x y => ι (t ![x, y]))

include L in
/-- The conjugate of an ordinary value of a sheet, read in the base
field up to a nonzero scalar (Lemma 6.2: the conjugate edge is `h-1`
parallel edges). -/
theorem ordinary_conj {n : ℕ} {f : (Fin n → Fin q) → K}
    (hf : f ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) n) :
    ∃ g ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) n, ∃ s : ℂ, s ≠ 0 ∧
      ∀ p, conj (ι (f p)) = s * ι (g p) := by
  let H : Matrix (Fin q) (Fin q) ℂ := fun x y =>
    L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y)
  have block : ∀ i j, ι (M i j) = L.scale * H i j := fun i j => by
    rw [L.entry']
    simp only [H]
    ring
  have torsion : ∀ i j, H i j ^ L.period = 1 := fun i j => by
    simp only [H, mul_pow, L.rowPhase_torsion', L.core_torsion', one_mul]
  obtain ⟨g, hg, edges, hval⟩ := exists_ordinaryBoundaryGraphValue_conjugate M ι L.scale
    L.scale_ne_zero H L.toPeriodicLift.two_le_period block torsion hf
  have hs : L.scale ^ (L.period - 1) / star L.scale ≠ 0 :=
    div_ne_zero (pow_ne_zero _ L.scale_ne_zero) (star_ne_zero.mpr L.scale_ne_zero)
  refine ⟨g, hg, ((L.scale ^ (L.period - 1) / star L.scale) ^ edges)⁻¹,
    inv_ne_zero (pow_ne_zero _ hs), fun p => ?_⟩
  rw [hval p, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), one_mul]
  rfl

/-- Product of phases over a joined word. -/
theorem prod_phase_append_snoc {m j w : ℕ} (hw : m + 1 + j = w) (β : Fin q → ℂ)
    (a : Fin m → Fin q) (x : Fin q) (c : Fin j → Fin q) :
    ∏ i, β ((Fin.append (Fin.snoc (α := fun _ => Fin q) a x) c ∘ Fin.cast hw.symm) i) =
      (∏ i, β (a i)) * β x * ∏ i, β (c i) := by
  rw [show (∏ i, β ((Fin.append (Fin.snoc (α := fun _ => Fin q) a x) c ∘ Fin.cast hw.symm) i)) =
      ∏ i : Fin (m + 1 + j), β (Fin.append (Fin.snoc (α := fun _ => Fin q) a x) c i) from
    Fintype.prod_equiv (finCongr hw.symm) _ _ (fun i => rfl)]
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]

/-- Twin covariance of a degree-one word at one slot. -/
theorem degreeOne_twin {w : ℕ} {F : (Fin w → Fin q) → K}
    (hF : F ∈ ordinaryDegreeOneTensors M w) {m j : ℕ} (hw : m + 1 + j = w)
    (a : Fin m → Fin q) (x x' : Fin q) (hx : L.rowClass x = L.rowClass x') (c : Fin j → Fin q) :
    ι (F (Fin.append (Fin.snoc (α := fun _ => Fin q) a x') c ∘ Fin.cast hw.symm)) *
        L.rowPhase x =
      ι (F (Fin.append (Fin.snoc (α := fun _ => Fin q) a x) c ∘ Fin.cast hw.symm)) *
        L.rowPhase x' := by
  obtain ⟨V, E, _, _, G, -, hdeg, rfl⟩ := hF
  have hcl : ∀ i, L.rowClass ((Fin.append (Fin.snoc (α := fun _ => Fin q) a x) c ∘
      Fin.cast hw.symm) i) = L.rowClass ((Fin.append (Fin.snoc (α := fun _ => Fin q) a x') c ∘
      Fin.cast hw.symm) i) := by
    intro i
    simp only [Function.comp_apply, append_apply_val, snoc_apply_val]
    split_ifs <;> simp_all
  have tw := ordinary_twin ι L G _ _ hcl
  simp only [hdeg, pow_one, prod_phase_append_snoc hw] at tw
  have hA : (∏ i, L.rowPhase (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => L.rowPhase_ne_zero _
  have hC : (∏ i, L.rowPhase (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => L.rowPhase_ne_zero _
  have := mul_right_cancel₀ hC (by linear_combination -tw :
    (ι (boundaryGraphValue G (fun _ => M) (fun _ => 1)
      (Fin.append (Fin.snoc (α := fun _ => Fin q) a x') c ∘ Fin.cast hw.symm)) *
        L.rowPhase x) * (∏ i, L.rowPhase (a i)) * ∏ i, L.rowPhase (c i) =
    (ι (boundaryGraphValue G (fun _ => M) (fun _ => 1)
      (Fin.append (Fin.snoc (α := fun _ => Fin q) a x) c ∘ Fin.cast hw.symm)) *
        L.rowPhase x') * (∏ i, L.rowPhase (a i)) * ∏ i, L.rowPhase (c i))
  exact mul_right_cancel₀ hA this

/-- Twin covariance of the comparison disk at its last slots. -/
theorem seamDisk_twin {w : ℕ} {F G : (Fin w → Fin q) → K}
    (hF : F ∈ ordinaryDegreeOneTensors M w) (hG : G ∈ ordinaryDegreeOneTensors M w)
    {m j : ℕ} (hw : m + 1 + j = w) (a b : Fin m → Fin q) (x x' y y' : Fin q)
    (hx : L.rowClass x = L.rowClass x') (hy : L.rowClass y = L.rowClass y') :
    seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw
        (Fin.snoc a x') (Fin.snoc b y') * (L.rowPhase x * conj (L.rowPhase y)) =
      seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw
        (Fin.snoc a x) (Fin.snoc b y) * (L.rowPhase x' * conj (L.rowPhase y')) := by
  simp only [seamDisk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := degreeOne_twin L hF hw a x x' hx c
  have h2 := congrArg conj (degreeOne_twin L hG hw b y y' hy c)
  simp only [map_mul] at h2
  linear_combination (conj (ι (G (Fin.append (Fin.snoc (α := fun _ => Fin q) b y') c ∘
      Fin.cast hw.symm))) * conj (L.rowPhase y)) * h1 +
    (ι (F (Fin.append (Fin.snoc (α := fun _ => Fin q) a x) c ∘ Fin.cast hw.symm)) *
      L.rowPhase x') * h2

/-- Row phases have unit modulus. -/
theorem conj_mul_self_phase (x : Fin q) : conj (L.rowPhase x) * L.rowPhase x = 1 :=
  star_mul_self_of_torsion L.period_pos (L.rowPhase_torsion' x)

/-- Both readings at a cap of the comparison are constant on twin classes. -/
theorem readings_twinConstant {w : ℕ} {F G : (Fin w → Fin q) → K}
    (hF : F ∈ ordinaryDegreeOneTensors M w) (hG : G ∈ ordinaryDegreeOneTensors M w)
    {m j : ℕ} (hw : m + 1 + j = w) :
    TwinConstant L.rowClass (readB (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw)) ∧
      TwinConstant L.rowClass
        (readD (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw)) := by
  set X := seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw
  have tw : ∀ (a b : Fin m → Fin q) (x x' y y' : Fin q), L.rowClass x = L.rowClass x' →
      L.rowClass y = L.rowClass y' →
      X (Fin.snoc a x') (Fin.snoc b y') * (L.rowPhase x * conj (L.rowPhase y)) =
        X (Fin.snoc a x) (Fin.snoc b y) * (L.rowPhase x' * conj (L.rowPhase y')) :=
    seamDisk_twin L hF hG hw
  have hu : ∀ x, L.rowPhase x ≠ 0 := L.rowPhase_ne_zero
  constructor
  · intro x x' y y' hx hy
    simp only [readB, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e := tw a b x' x y' y hx.symm hy.symm
    have e' := congrArg conj e
    simp only [map_mul, Complex.conj_conj] at e'
    have px := conj_mul_self_phase L x
    have px' := conj_mul_self_phase L x'
    have py := conj_mul_self_phase L y
    have py' := conj_mul_self_phase L y'
    have key : X (Fin.snoc a x) (Fin.snoc b y) * conj (X (Fin.snoc a x) (Fin.snoc b y)) *
        ((L.rowPhase x' * conj (L.rowPhase y')) * conj (L.rowPhase x' * conj (L.rowPhase y'))) =
        X (Fin.snoc a x') (Fin.snoc b y') * conj (X (Fin.snoc a x') (Fin.snoc b y')) *
        ((L.rowPhase x * conj (L.rowPhase y)) * conj (L.rowPhase x * conj (L.rowPhase y))) := by
      simp only [map_mul, Complex.conj_conj] at *
      linear_combination (X (Fin.snoc a x) (Fin.snoc b y) * L.rowPhase x' *
        conj (L.rowPhase y')) * e' +
        (conj (X (Fin.snoc a x') (Fin.snoc b y')) * conj (L.rowPhase x) * L.rowPhase y) * e
    have n1 : (L.rowPhase x' * conj (L.rowPhase y')) * conj (L.rowPhase x' * conj (L.rowPhase y'))
        = 1 := by
      simp only [map_mul, Complex.conj_conj]
      linear_combination (conj (L.rowPhase y') * L.rowPhase y') * px' + py'
    have n2 : (L.rowPhase x * conj (L.rowPhase y)) * conj (L.rowPhase x * conj (L.rowPhase y))
        = 1 := by
      simp only [map_mul, Complex.conj_conj]
      linear_combination (conj (L.rowPhase y) * L.rowPhase y) * px + py
    rw [n1, n2, mul_one, mul_one] at key
    exact key
  · intro x x' y y' hx hy
    simp only [readD, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e1 := tw a b x' x x' x hx.symm hx.symm
    have e2 := tw a b y' y y' y hy.symm hy.symm
    have px := conj_mul_self_phase L x
    have px' := conj_mul_self_phase L x'
    have py := conj_mul_self_phase L y
    have py' := conj_mul_self_phase L y'
    have n (z : Fin q) : L.rowPhase z * conj (L.rowPhase z) = 1 := by
      rw [mul_comm]; exact conj_mul_self_phase L z
    rw [n, n] at e1 e2
    rw [mul_one, mul_one] at e1 e2
    rw [e1, e2]

include L in
/-- **Both readings of one cap of the comparison** are complex multiples
of the images of two-mark ordered values, with a nonzero scalar. -/
theorem readings_actual {w : ℕ} {F G : (Fin w → Fin q) → K}
    (hF : F ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) w)
    (hG : G ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) w)
    {m j : ℕ} (hw : m + 1 + j = w) :
    ∃ s : ℂ, s ≠ 0 ∧
      (∃ T ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2,
        readB (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw) =
          s • Matrix.of fun x y => ι (T ![x, y])) ∧
      (∃ T ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2,
        readD (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw) =
          s • Matrix.of fun x y => ι (T ![x, y])) := by
  let Lib := OrderedTensorLibrary.ordinary ({M} : Set (Matrix (Fin q) (Fin q) K))
  obtain ⟨g, hg, s, hs, hconj⟩ := ordinary_conj L hG
  have hF' := Lib.cast hw.symm hF
  have hg' := Lib.cast hw.symm hg
  have hΞ := Lib.joinSeam hF' hg'
  obtain ⟨g2, hg2, s2, hs2, hconj2⟩ := ordinary_conj L hΞ
  set Ξ := boundarySeamContraction (fun p : Fin (m + 1 + j) → Fin q => F (p ∘ Fin.cast hw.symm))
    (fun p : Fin (m + 1 + j) → Fin q => g (p ∘ Fin.cast hw.symm))
  -- the disk is the seam contraction
  have hX : ∀ a b : Fin m → Fin q, ∀ x y : Fin q,
      seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw (Fin.snoc a x) (Fin.snoc b y) =
        s * ι (Ξ (diskWord a x y b)) := by
    intro a b x y
    simp only [seamDisk, Ξ, boundarySeamContraction, diskWord, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e1 : (fun i : Fin (m + 1) => Fin.append (Fin.snoc (α := fun _ => Fin q) a x)
        (Fin.snoc (α := fun _ => Fin q) b y ∘ Fin.rev) (Fin.castAdd (m + 1) i)) =
        Fin.snoc (α := fun _ => Fin q) a x := by
      funext i; rw [Fin.append_left]
    have e2 : (fun i : Fin (m + 1) => Fin.append (Fin.snoc (α := fun _ => Fin q) a x)
        (Fin.snoc (α := fun _ => Fin q) b y ∘ Fin.rev) (Fin.natAdd (m + 1) i.rev)) =
        Fin.snoc (α := fun _ => Fin q) b y := by
      funext i; rw [Fin.append_right, Function.comp_apply, Fin.rev_rev]
    rw [e1, e2, map_mul, hconj]
    ring
  obtain ⟨S, hS, hSval⟩ := pairing_seam ({M} : Set (Matrix (Fin q) (Fin q) K)) hΞ hg2
  refine ⟨s * conj s * s2, mul_ne_zero (mul_ne_zero hs ((map_ne_zero _).mpr hs)) hs2,
    ⟨_, diag_cross _ hS, ?_⟩, ⟨_, diagPairs _ hS, ?_⟩⟩
  · ext x y
    simp only [readB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hX]
    have : S ![x, y, y, x] = ∑ a : Fin m → Fin q, ∑ b : Fin m → Fin q,
        Ξ (diskWord a x y b) * g2 (diskWord a x y b) := hSval x y x y
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [this, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, hconj2]
    ring
  · ext x y
    simp only [readD, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hX]
    have : S ![x, x, y, y] = ∑ a : Fin m → Fin q, ∑ b : Fin m → Fin q,
        Ξ (diskWord a x x b) * g2 (diskWord a y y b) := hSval x x y y
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [this, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, hconj2]
    ring

/-- Realization of one reading from the connection step. -/
theorem realizedBy_of_reading (connect : OrdinaryConnect M L.period ι L.rowClass)
    {R : Matrix (Fin q) (Fin q) ℂ} (hR : TwinConstant L.rowClass R) {s : ℂ} (hs : s ≠ 0)
    {T : (Fin 2 → Fin q) → K}
    (hT : T ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2)
    (heq : R = s • Matrix.of fun x y => ι (T ![x, y])) :
    RealizedBy ι (ordinaryExactTables M L.period) R := by
  rw [heq]
  refine realizedBy_smul (connect T hT ?_) s
  intro x x' y y' hx hy
  have h := hR x x' y y' hx hy
  rw [heq] at h
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h ⊢
  exact mul_left_cancel₀ hs h

/-- The readings of the seam disk lie among the realised readings. -/
theorem readingsIn_seamDisk (connect : OrdinaryConnect M L.period ι L.rowClass) {w : ℕ}
    {F G : (Fin w → Fin q) → K}
    (hF : F ∈ ordinaryDegreeOneTensors M w) (hG : G ∈ ordinaryDegreeOneTensors M w) :
    ∀ (m j : ℕ) (hw : m + j = w),
      ReadingsIn (RealizedBy ι (ordinaryExactTables M L.period)) m
        (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) m j hw)
  | 0, _, _ => trivial
  | m + 1, j, hw => by
    have hF' : F ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) w := by
      obtain ⟨V, E, _, _, G, hD, -, rfl⟩ := hF
      exact ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩
    have hG' : G ∈ orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) w := by
      obtain ⟨V, E, _, _, G, hD, -, rfl⟩ := hG
      exact ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩
    obtain ⟨s, hs, ⟨TB, hTB, eB⟩, ⟨TD, hTD, eD⟩⟩ := readings_actual L hF' hG' hw
    obtain ⟨tB, tD⟩ := readings_twinConstant L hF hG hw
    refine ⟨fun _ => ⟨realizedBy_of_reading L connect tB hs hTB eB,
      realizedBy_of_reading L connect tD hs hTD eD⟩, ?_⟩
    rw [capLast_seamDisk]
    exact readingsIn_seamDisk connect hF hG m (j + 1) _

/-- **`OrdinaryReadings` for a sheet**, from the connection step. -/
theorem ordinaryReadings_of_connect (connect : OrdinaryConnect M L.period ι L.rowClass) :
    OrdinaryReadings M L.period ι := by
  intro w F hF G hG
  have h := readingsIn_seamDisk L connect hF hG w 0 (Nat.add_zero w)
  rwa [seamDisk_zero] at h

end Ordinary

end SymPlGH.FiniteType
