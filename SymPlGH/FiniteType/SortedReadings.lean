module

public import SymPlGH.FiniteType.SortedAlgebra
public import SymPlGH.FiniteType.SortedOps
public import SymPlGH.FiniteType.OrdinaryReadings

/-!
# Both readings of a sorted comparison are exact neutral tables

Lemma 7.9, in sorted mode with
the row shore as the chosen shore `L`: both readings `B, D`
of a closing are actual neutral `L, L` tables up to the positive norm
divisor.

For a sorted sheet with full period `h`:

* the conjugate of a row-shore tensor is, up to a nonzero scalar, the
  tensor of the same graph with `h-1` parallel copies of each edge
  (`sorted_conj`);
* at every cap of the comparison of two degree-one words both readings
  are, up to a nonzero complex scalar, the row-colour images of
  two-mark row-shore tensors (`sorted_readings_actual`); the internal
  sums over the colours of the row shore are the sums over all colours,
  since a row-shore tensor vanishes at a column colour;
* both readings are constant on row twin classes
  (`sorted_readings_twinConstant`).

The step from a twin-constant two-mark tensor to a connected table with
both marks of degree exactly `h` is the proposition `SortedConnect`,
proved in `SymPlGH.FiniteType.SortedConnect`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators ComplexConjugate

section General

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

/-- A row-shore tensor vanishes at a column colour. -/
theorem rowTensors_zero {B : Matrix L R K} {n : ℕ} {f : (Fin n → L ⊕ R) → K}
    (hf : f ∈ rowTensors B n) (p : Fin n → L ⊕ R) (i : Fin n) (y : R) (hy : p i = Sum.inr y) :
    f p = 0 := by
  obtain ⟨V, E, _, _, G, -, sort, rfl⟩ := hf
  exact typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i (by rw [hy]; simp [shoreOf])

/-- A sum over all colours of a function vanishing at every column
colour is the sum over row colours. -/
theorem sum_rows {M : Type*} [AddCommMonoid M] :
    ∀ (j : ℕ) (φ : (Fin j → L ⊕ R) → M), (∀ z i y, z i = Sum.inr y → φ z = 0) →
      ∑ z, φ z = ∑ c : Fin j → L, φ (fun i => Sum.inl (c i))
  | 0, φ, _ => by
    rw [Fintype.sum_unique, Fintype.sum_unique]
    congr 1
    funext i
    exact i.elim0
  | j + 1, φ, hφ => by
    rw [sum_cons, sum_cons, Fintype.sum_sum_type]
    have hR : ∑ c : R, ∑ a : Fin j → L ⊕ R, φ (Fin.cons (Sum.inr c) a) = 0 :=
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
        hφ _ 0 c (by simp)
    rw [hR, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_rows j (fun a => φ (Fin.cons (Sum.inl c) a))
      (fun z i y h => hφ _ i.succ y (by simpa using h))]
    refine Finset.sum_congr rfl fun a _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp

/-- Sorted degree-one words are row-shore tensors read on row colours. -/
theorem sortedDegreeOne_lift {B : Matrix L R K} {w : ℕ} {F : (Fin w → L) → K}
    (hF : F ∈ sortedDegreeOneTensors B w) :
    ∃ f ∈ rowTensors B w, ∀ x, F x = f (fun i => Sum.inl (x i)) := by
  obtain ⟨V, E, _, _, G, hD, -, sort, rfl⟩ := hF
  exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, sort, rfl⟩, fun x => rfl⟩

omit [Fintype L] [Fintype R] [Field K] in
/-- Embedding an appended `snoc` word on the left side. -/
theorem inl_append_snoc {m j w : ℕ} (hw : m + 1 + j = w) (a : Fin m → L) (x : L)
    (c : Fin j → L) :
    (fun i => (Sum.inl ((Fin.append (Fin.snoc (α := fun _ => L) a x) c ∘ Fin.cast hw.symm) i) :
      L ⊕ R)) =
      Fin.append (Fin.snoc (α := fun _ => L ⊕ R) (fun i => Sum.inl (a i)) (Sum.inl x))
        (fun i => Sum.inl (c i)) ∘ Fin.cast hw.symm := by
  funext i
  simp only [Function.comp_apply, append_apply_val, snoc_apply_val]
  split_ifs <;> rfl

end General

section Sorted

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- **The connection step, sorted mode** (Lemma 7.5: passing to
connected tests costs nothing, and the two degrees are made exactly
`h`): a two-mark row-shore tensor whose complex image on row colours
is constant on row twin classes is a complex multiple of a connected
table with both marks of degree exactly `h`. -/
def SortedConnect {n : ℕ} (B : Fin l → Fin r → K) (h : ℕ) (ι : K →+* ℂ) (cl : Fin l → Fin n) : Prop :=
  ∀ t ∈ rowTensors (Matrix.of B) 2,
    TwinConstant cl (Matrix.of fun x y => ι (t ![Sum.inl x, Sum.inl y])) →
      RealizedBy ι (sortedExactTables (Matrix.of B) h)
        (Matrix.of fun x y => ι (t ![Sum.inl x, Sum.inl y]))

/-- The sorted phase on a left state is the row phase. -/
theorem sPhase_inl (x : Fin l) : sPhase ι P (Sum.inl x) = P.rowPhase x := rfl

/-- The sorted class of a row index is its row class. -/
theorem sClass_inl (x : Fin l) : sClass ι P (Sum.inl x) = Sum.inl (P.rowClass x) := rfl

/-- Conjugate typed values: `h-1` parallel copies of every edge. -/
theorem sorted_conj_value {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (p : Fin n → Fin l ⊕ Fin r) :
    ι (typedBoundaryGraphValue G
        (fun _ => Matrix.of fun i j => doubleTable (Matrix.of B) i j ^ (P.period - 1))
        shoreOf sort p) =
      (P.scale ^ (P.period - 1) / star P.scale) ^ Fintype.card E *
        star (ι (typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf sort p)) := by
  rw [typedBoundaryGraphValue_eq_taggedSum, typedBoundaryGraphValue_eq_taggedSum, map_sum, map_sum,
    star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [map_mul, map_prod, Matrix.of_apply, sorted_doubleTable_conj ι P, star_mul, star_prod,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, apply_ite (⇑ι), map_one, map_zero,
    apply_ite star, star_one, star_zero]
  ring

include P in
/-- The conjugate of a row-shore tensor, read in the base field up to a nonzero scalar (Lemma 6.2:
the conjugate edge is `h-1` parallel edges). -/
theorem sorted_conj {n : ℕ} {f : (Fin n → Fin l ⊕ Fin r) → K}
    (hf : f ∈ rowTensors (Matrix.of B) n) :
    ∃ g ∈ rowTensors (Matrix.of B) n, ∃ s : ℂ, s ≠ 0 ∧ ∀ p, conj (ι (f p)) = s * ι (g p) := by
  obtain ⟨V, E, _, _, G, hD, sort, rfl⟩ := hf
  have hs : P.scale ^ (P.period - 1) / star P.scale ≠ 0 :=
    div_ne_zero (pow_ne_zero _ P.scale_ne_zero) (star_ne_zero.mpr P.scale_ne_zero)
  refine ⟨_, rowTensors_replicate (Matrix.of B) G hD sort (P.period - 1),
    ((P.scale ^ (P.period - 1) / star P.scale) ^ Fintype.card E)⁻¹,
    inv_ne_zero (pow_ne_zero _ hs), fun p => ?_⟩
  rw [sorted_conj_value P, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), one_mul]
  rfl

/-- Twin covariance of a sorted degree-one word at one slot. -/
theorem sorted_degreeOne_twin {w : ℕ} {F : (Fin w → Fin l) → K}
    (hF : F ∈ sortedDegreeOneTensors (Matrix.of B) w) {m j : ℕ} (hw : m + 1 + j = w)
    (a : Fin m → Fin l) (x x' : Fin l) (hx : P.rowClass x = P.rowClass x') (c : Fin j → Fin l) :
    ι (F (Fin.append (Fin.snoc (α := fun _ => Fin l) a x') c ∘ Fin.cast hw.symm)) *
        P.rowPhase x =
      ι (F (Fin.append (Fin.snoc (α := fun _ => Fin l) a x) c ∘ Fin.cast hw.symm)) *
        P.rowPhase x' := by
  obtain ⟨V, E, _, _, G, -, hdeg, sort, rfl⟩ := hF
  set u := Fin.append (Fin.snoc (α := fun _ => Fin l) a x) c ∘ Fin.cast hw.symm
  set u' := Fin.append (Fin.snoc (α := fun _ => Fin l) a x') c ∘ Fin.cast hw.symm
  have hcl : ∀ i, sClass ι P (Sum.inl (u i)) = sClass ι P (Sum.inl (u' i)) := by
    intro i
    simp only [sClass_inl, u, u', Function.comp_apply, append_apply_val, snoc_apply_val]
    split_ifs <;> simp_all
  have tw := sorted_twin ι P G (Sum.elim (fun _ => 0) sort) (fun i => Sum.inl (u i))
    (fun i => Sum.inl (u' i)) hcl
  simp only [hdeg, pow_one, sPhase_inl] at tw
  simp only [u, u', prod_phase_append_snoc hw] at tw
  have hA : (∏ i, P.rowPhase (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sPhase_ne_zero ι P (Sum.inl _)
  have hC : (∏ i, P.rowPhase (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sPhase_ne_zero ι P (Sum.inl _)
  have := mul_right_cancel₀ hC (by linear_combination -tw :
    (ι (typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf
      (Sum.elim (fun _ => 0) sort) (fun i => Sum.inl (u' i))) *
        P.rowPhase x) * (∏ i, P.rowPhase (a i)) * ∏ i, P.rowPhase (c i) =
    (ι (typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf
      (Sum.elim (fun _ => 0) sort) (fun i => Sum.inl (u i))) *
        P.rowPhase x') * (∏ i, P.rowPhase (a i)) * ∏ i, P.rowPhase (c i))
  exact mul_right_cancel₀ hA this

/-- Twin covariance of the comparison disk at its last slots. -/
theorem sorted_seamDisk_twin {w : ℕ} {F G : (Fin w → Fin l) → K}
    (hF : F ∈ sortedDegreeOneTensors (Matrix.of B) w)
    (hG : G ∈ sortedDegreeOneTensors (Matrix.of B) w)
    {m j : ℕ} (hw : m + 1 + j = w) (a b : Fin m → Fin l) (x x' y y' : Fin l)
    (hx : P.rowClass x = P.rowClass x') (hy : P.rowClass y = P.rowClass y') :
    seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw
        (Fin.snoc a x') (Fin.snoc b y') * (P.rowPhase x * conj (P.rowPhase y)) =
      seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw
        (Fin.snoc a x) (Fin.snoc b y) * (P.rowPhase x' * conj (P.rowPhase y')) := by
  simp only [seamDisk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := sorted_degreeOne_twin P hF hw a x x' hx c
  have h2 := congrArg conj (sorted_degreeOne_twin P hG hw b y y' hy c)
  simp only [map_mul] at h2
  linear_combination (conj (ι (G (Fin.append (Fin.snoc (α := fun _ => Fin l) b y') c ∘
      Fin.cast hw.symm))) * conj (P.rowPhase y)) * h1 +
    (ι (F (Fin.append (Fin.snoc (α := fun _ => Fin l) a x) c ∘ Fin.cast hw.symm)) *
      P.rowPhase x') * h2

/-- The row phase has modulus one. -/
theorem conj_mul_self_rowPhase (x : Fin l) : conj (P.rowPhase x) * P.rowPhase x = 1 :=
  star_mul_self_of_torsion P.period_pos (P.rowPhase_pow_period x)

/-- Both readings at a cap of the sorted comparison are constant on row
twin classes. -/
theorem sorted_readings_twinConstant {w : ℕ} {F G : (Fin w → Fin l) → K}
    (hF : F ∈ sortedDegreeOneTensors (Matrix.of B) w)
    (hG : G ∈ sortedDegreeOneTensors (Matrix.of B) w) {m j : ℕ} (hw : m + 1 + j = w) :
    TwinConstant P.rowClass (readB (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw)) ∧
      TwinConstant P.rowClass
        (readD (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw)) := by
  set X := seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw
  have tw : ∀ (a b : Fin m → Fin l) (x x' y y' : Fin l), P.rowClass x = P.rowClass x' →
      P.rowClass y = P.rowClass y' →
      X (Fin.snoc a x') (Fin.snoc b y') * (P.rowPhase x * conj (P.rowPhase y)) =
        X (Fin.snoc a x) (Fin.snoc b y) * (P.rowPhase x' * conj (P.rowPhase y')) :=
    sorted_seamDisk_twin P hF hG hw
  constructor
  · intro x x' y y' hx hy
    simp only [readB, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e := tw a b x' x y' y hx.symm hy.symm
    have e' := congrArg conj e
    simp only [map_mul, Complex.conj_conj] at e'
    have px := conj_mul_self_rowPhase P x
    have px' := conj_mul_self_rowPhase P x'
    have py := conj_mul_self_rowPhase P y
    have py' := conj_mul_self_rowPhase P y'
    have key : X (Fin.snoc a x) (Fin.snoc b y) * conj (X (Fin.snoc a x) (Fin.snoc b y)) *
        ((P.rowPhase x' * conj (P.rowPhase y')) * conj (P.rowPhase x' * conj (P.rowPhase y'))) =
        X (Fin.snoc a x') (Fin.snoc b y') * conj (X (Fin.snoc a x') (Fin.snoc b y')) *
        ((P.rowPhase x * conj (P.rowPhase y)) * conj (P.rowPhase x * conj (P.rowPhase y))) := by
      simp only [map_mul, Complex.conj_conj] at *
      linear_combination (X (Fin.snoc a x) (Fin.snoc b y) * P.rowPhase x' *
        conj (P.rowPhase y')) * e' +
        (conj (X (Fin.snoc a x') (Fin.snoc b y')) * conj (P.rowPhase x) * P.rowPhase y) * e
    have n1 : (P.rowPhase x' * conj (P.rowPhase y')) * conj (P.rowPhase x' * conj (P.rowPhase y'))
        = 1 := by
      simp only [map_mul, Complex.conj_conj]
      linear_combination (conj (P.rowPhase y') * P.rowPhase y') * px' + py'
    have n2 : (P.rowPhase x * conj (P.rowPhase y)) * conj (P.rowPhase x * conj (P.rowPhase y))
        = 1 := by
      simp only [map_mul, Complex.conj_conj]
      linear_combination (conj (P.rowPhase y) * P.rowPhase y) * px + py
    rw [n1, n2, mul_one, mul_one] at key
    exact key
  · intro x x' y y' hx hy
    simp only [readD, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e1 := tw a b x' x x' x hx.symm hx.symm
    have e2 := tw a b y' y y' y hy.symm hy.symm
    have n (z : Fin l) : P.rowPhase z * conj (P.rowPhase z) = 1 := by
      rw [mul_comm]; exact conj_mul_self_rowPhase P z
    rw [n, n] at e1 e2
    rw [mul_one, mul_one] at e1 e2
    rw [e1, e2]

include P in
/-- **Both readings of one cap of the sorted comparison** are complex
multiples of the row-colour images of two-mark row-shore tensors, with a
nonzero scalar. -/
theorem sorted_readings_actual {w : ℕ} {F G : (Fin w → Fin l) → K}
    (hF : F ∈ sortedDegreeOneTensors (Matrix.of B) w)
    (hG : G ∈ sortedDegreeOneTensors (Matrix.of B) w) {m j : ℕ} (hw : m + 1 + j = w) :
    ∃ s : ℂ, s ≠ 0 ∧
      (∃ T ∈ rowTensors (Matrix.of B) 2,
        readB (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw) =
          s • Matrix.of fun x y => ι (T ![Sum.inl x, Sum.inl y])) ∧
      (∃ T ∈ rowTensors (Matrix.of B) 2,
        readD (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw) =
          s • Matrix.of fun x y => ι (T ![Sum.inl x, Sum.inl y])) := by
  let Lib := rowLibrary (Matrix.of B)
  obtain ⟨f, hf, hFf⟩ := sortedDegreeOne_lift hF
  obtain ⟨g0, hg0, hGg⟩ := sortedDegreeOne_lift hG
  obtain ⟨g, hg, s, hs, hconj⟩ := sorted_conj P hg0
  have hf' := Lib.cast hw.symm hf
  have hg' := Lib.cast hw.symm hg
  have hΞ := Lib.joinSeam hf' hg'
  obtain ⟨g2, hg2, s2, hs2, hconj2⟩ := sorted_conj P hΞ
  set Ξ := boundarySeamContraction
    (fun p : Fin (m + 1 + j) → Fin l ⊕ Fin r => f (p ∘ Fin.cast hw.symm))
    (fun p : Fin (m + 1 + j) → Fin l ⊕ Fin r => g (p ∘ Fin.cast hw.symm))
  have hgz : ∀ p i y, p i = Sum.inr y → g p = 0 := fun p i y h => by
    have := hconj p
    rw [rowTensors_zero hg0 p i y h, map_zero, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hs |> (map_eq_zero ι).mp
  -- the disk is the seam contraction, on row colours
  have hX : ∀ a b : Fin m → Fin l, ∀ x y : Fin l,
      seamDisk (fun p => ι (F p)) (fun p => ι (G p)) (m + 1) j hw (Fin.snoc a x) (Fin.snoc b y) =
        s * ι (Ξ (diskWord (fun i => Sum.inl (a i)) (Sum.inl x) (Sum.inl y)
          (fun i => Sum.inl (b i)))) := by
    intro a b x y
    simp only [Ξ, boundarySeamContraction, diskWord]
    have e1 : (fun i : Fin (m + 1) => Fin.append
        (Fin.snoc (α := fun _ => Fin l ⊕ Fin r) (fun i => Sum.inl (a i)) (Sum.inl x))
        (Fin.snoc (α := fun _ => Fin l ⊕ Fin r) (fun i => Sum.inl (b i)) (Sum.inl y) ∘ Fin.rev)
          (Fin.castAdd (m + 1) i)) =
        Fin.snoc (α := fun _ => Fin l ⊕ Fin r) (fun i => Sum.inl (a i)) (Sum.inl x) := by
      funext i; rw [Fin.append_left]
    have e2 : (fun i : Fin (m + 1) => Fin.append
        (Fin.snoc (α := fun _ => Fin l ⊕ Fin r) (fun i => Sum.inl (a i)) (Sum.inl x))
        (Fin.snoc (α := fun _ => Fin l ⊕ Fin r) (fun i => Sum.inl (b i)) (Sum.inl y) ∘ Fin.rev)
          (Fin.natAdd (m + 1) i.rev)) =
        Fin.snoc (α := fun _ => Fin l ⊕ Fin r) (fun i => Sum.inl (b i)) (Sum.inl y) := by
      funext i; rw [Fin.append_right, Function.comp_apply, Fin.rev_rev]
    rw [e1, e2]
    rw [sum_rows j _ (fun z i y' h => by
      rw [rowTensors_zero hf _ (Fin.cast hw (Fin.natAdd (m + 1) i)) y'
        (by simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right, h]),
        zero_mul])]
    simp only [seamDisk, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hFf, hGg, inl_append_snoc hw a x c, inl_append_snoc hw b y c, map_mul, hconj]
    ring
  obtain ⟨S, hS, hSval⟩ := rowTensors_pairing_seam (Matrix.of B) hΞ hg2
  have hΞz : ∀ p i y, p i = Sum.inr y → Ξ p = 0 := fun p i y h => rowTensors_zero hΞ p i y h
  have hg2z : ∀ p i y, p i = Sum.inr y → g2 p = 0 := fun p i y h => rowTensors_zero hg2 p i y h
  -- the pairing on row colours
  have hpair : ∀ x y x' y' : Fin l,
      S ![Sum.inl x, Sum.inl y, Sum.inl y', Sum.inl x'] =
        ∑ a : Fin m → Fin l, ∑ b : Fin m → Fin l,
          Ξ (diskWord (fun i => Sum.inl (a i)) (Sum.inl x) (Sum.inl y) (fun i => Sum.inl (b i))) *
          g2 (diskWord (fun i => Sum.inl (a i)) (Sum.inl x') (Sum.inl y')
            (fun i => Sum.inl (b i))) := by
    intro x y x' y'
    rw [hSval]
    have slotA : ∀ (a b : Fin m → Fin l ⊕ Fin r) (u v : Fin l ⊕ Fin r) (i : Fin m) (yy : Fin r),
        a i = Sum.inr yy → diskWord a u v b (Fin.castAdd (m + 1) i.castSucc) = Sum.inr yy := by
      intro a b u v i yy h
      simp only [diskWord, Fin.append_left, Fin.snoc_castSucc, h]
    have slotB : ∀ (a b : Fin m → Fin l ⊕ Fin r) (u v : Fin l ⊕ Fin r) (i : Fin m) (yy : Fin r),
        b i = Sum.inr yy →
          diskWord a u v b (Fin.natAdd (m + 1) (i.castSucc).rev) = Sum.inr yy := by
      intro a b u v i yy h
      simp only [diskWord, Fin.append_right, Function.comp_apply, Fin.rev_rev, Fin.snoc_castSucc, h]
    rw [sum_rows m _ (fun a i yy h => Finset.sum_eq_zero fun b _ => by
      rw [hΞz _ _ yy (slotA a b _ _ i yy h), zero_mul])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_rows m _ (fun b i yy h => by
      rw [hΞz _ _ yy (slotB _ b _ _ i yy h), zero_mul])]
  refine ⟨s * conj s * s2, mul_ne_zero (mul_ne_zero hs ((map_ne_zero _).mpr hs)) hs2,
    ⟨_, rowTensors_diagCross _ hS, ?_⟩, ⟨_, rowTensors_diagPairs _ hS, ?_⟩⟩
  · ext x y
    simp only [readB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hX]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hpair x y x y, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, hconj2]
    ring
  · ext x y
    simp only [readD, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hX]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hpair x x y y, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, hconj2]
    ring

/-- Realization of one reading from the connection step. -/
theorem sorted_realizedBy_of_reading
    (connect : SortedConnect B P.period ι P.rowClass)
    {R : Matrix (Fin l) (Fin l) ℂ} (hR : TwinConstant P.rowClass R) {s : ℂ} (hs : s ≠ 0)
    {T : (Fin 2 → Fin l ⊕ Fin r) → K} (hT : T ∈ rowTensors (Matrix.of B) 2)
    (heq : R = s • Matrix.of fun x y => ι (T ![Sum.inl x, Sum.inl y])) :
    RealizedBy ι (sortedExactTables (Matrix.of B) P.period) R := by
  rw [heq]
  refine realizedBy_smul (connect T hT ?_) s
  intro x x' y y' hx hy
  have h := hR x x' y y' hx hy
  rw [heq] at h
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h ⊢
  exact mul_left_cancel₀ hs h

/-- The readings of the sorted seam disk lie among the realised readings. -/
theorem sorted_readingsIn_seamDisk (connect : SortedConnect B P.period ι P.rowClass) {w : ℕ}
    {F G : (Fin w → Fin l) → K}
    (hF : F ∈ sortedDegreeOneTensors (Matrix.of B) w)
    (hG : G ∈ sortedDegreeOneTensors (Matrix.of B) w) :
    ∀ (m j : ℕ) (hw : m + j = w),
      ReadingsIn (RealizedBy ι (sortedExactTables (Matrix.of B) P.period)) m
        (seamDisk (fun p => ι (F p)) (fun p => ι (G p)) m j hw)
  | 0, _, _ => trivial
  | m + 1, j, hw => by
    obtain ⟨s, hs, ⟨TB, hTB, eB⟩, ⟨TD, hTD, eD⟩⟩ := sorted_readings_actual P hF hG hw
    obtain ⟨tB, tD⟩ := sorted_readings_twinConstant P hF hG hw
    refine ⟨fun _ => ⟨sorted_realizedBy_of_reading P connect tB hs hTB eB,
      sorted_realizedBy_of_reading P connect tD hs hTD eD⟩, ?_⟩
    rw [capLast_seamDisk]
    exact sorted_readingsIn_seamDisk connect hF hG m (j + 1) _

/-- **`SortedReadings` for a sorted sheet**, from the connection step. -/
theorem sortedReadings_of_connect (connect : SortedConnect B P.period ι P.rowClass) :
    SortedReadings (Matrix.of B) P.period ι := by
  intro w F hF G hG
  have h := sorted_readingsIn_seamDisk P connect hF hG w 0 (Nat.add_zero w)
  rwa [seamDisk_zero] at h

end Sorted

end SymPlGH.FiniteType
