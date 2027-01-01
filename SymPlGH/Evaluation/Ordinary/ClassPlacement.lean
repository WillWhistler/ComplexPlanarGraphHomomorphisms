module

public import SymPlGH.Evaluation.Ordinary.ClassLibrary
public import SymPlGH.Evaluation.Parity.WeightStar
public import SymPlGH.Problem.Ordinary.OrdinaryBoundaryPowerLabels

/-!
# Class networks in the class library

Lemma 17.2: at an all-even boundary the
phase is one. A class network of an ordinary sheet whose physical
degrees at the marks are multiples of the period has no phase, so its class
value lies in the class library of the sheet (`ClassNet.mem_classLibrary`).
The class library is also closed under nonzero scalars and under complex
conjugation (bundles of `h - 1` parallel edges, `classLibrary_star`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The class library of an ordinary sheet**: class tensors whose pullback
along the class map is, up to a nonzero scalar, a physical boundary tensor. -/
def classLibrary : OrderedTensorLibrary (Fin L.order) ℂ :=
  pullLibrary (M.map ι) (π := L.rowClass) L.row_card L.rowSize_pos

/-- The class read at the names of a word. -/
def namesOf (w : List ℕ) (y : Fin w.length → Fin L.order) : ℕ → Fin L.order := fun nm =>
  if h : w.idxOf nm < w.length then y ⟨_, h⟩ else ⟨0, L.order_pos⟩

/-- The assignment of a list of names is the name map of the row classes. -/
theorem assign_eq_namesOf (w : List ℕ) (x : Fin w.length → Fin q) :
    assign L w x = namesOf L w (fun i => L.rowClass (x i)) := rfl

/-- **A class network without phase lies in the class library.** -/
theorem ClassNet.mem_classLibrary {w : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L w d g) (hper : ∀ i : Fin w.length, L.period ∣ d (w.get i)) :
    (fun y => g (namesOf L w y)) ∈ (classLibrary L).values w.length := by
  obtain ⟨_, _, f, hf, κ, hκ, hval⟩ := h
  refine ⟨fun x => ι (f x), ?_, κ, hκ, ?_⟩
  · have hm := degTensors_mem_values hf
    rw [show orderedBoundaryGraphValues ({M.map ι} : Set (Matrix (Fin q) (Fin q) ℂ)) w.length =
      ordinaryMarkedTensors (M.map ι) w.length from rfl, ordinaryMarkedTensors_map]
    exact ⟨f, hm, rfl⟩
  · funext x
    rw [hval]
    have one : ∏ i, L.rowPhase (x i) ^ d (w.get i) = 1 :=
      Finset.prod_eq_one fun i _ => L.toPeriodicLift.period_dvd_rowPhase (x i) (hper i)
    rw [one, mul_one, assign_eq_namesOf]
    rfl

/-- The values of the class library are closed under nonzero scalar multiples. -/
theorem classLibrary_smul {m : ℕ} {f : (Fin m → Fin L.order) → ℂ} (hf : f ∈ (classLibrary L).values m)
    {r : ℂ} (hr : r ≠ 0) : r • f ∈ (classLibrary L).values m := by
  obtain ⟨g, hg, c, hc, rfl⟩ := hf
  refine ⟨_, hg, c / r, div_ne_zero hc hr, ?_⟩
  rw [map_smul, smul_smul, div_mul_cancel₀ _ hr]

/-- **Complex conjugation** of class tensors (bundles of `h - 1` edges). -/
theorem classLibrary_star (scale : L.scale = 1) {m : ℕ} {f : (Fin m → Fin L.order) → ℂ}
    (hf : f ∈ (classLibrary L).values m) : (fun y => star (f y)) ∈ (classLibrary L).values m := by
  obtain ⟨g, hg, c, hc, rfl⟩ := hf
  have block : ∀ i j, RingHom.id ℂ ((M.map ι) i j) = 1 * (M.map ι) i j := fun i j => by simp
  obtain ⟨h, hh, edges, hread⟩ := exists_ordinaryBoundaryGraphValue_conjugate (M.map ι) (RingHom.id ℂ)
    1 one_ne_zero (M.map ι) L.toPeriodicLift.two_le_period block (fun i j => by
      simp only [Matrix.map_apply]
      rw [L.entry', scale, one_mul, mul_pow, mul_pow, L.toPeriodicLift.rowPhase_pow_period,
        L.toPeriodicLift.rowPhase_pow_period, L.toPeriodicLift.core_pow_period]
      ring) hg
  refine ⟨h, hh, star c, star_ne_zero.mpr hc, ?_⟩
  funext x
  have := hread x
  simp only [RingHom.id_apply, one_pow, star_one, div_one, one_mul] at this
  rw [this]
  simp [coverPullback]

/-- Middle names for the twin paths of a gadget. -/
def twinNames (L : OrdinaryLift fun x y => ι (M x y)) (shift : ℕ) : List ℕ :=
  (List.range L.period).map (· + shift)

/-- There are `period` twin names. -/
theorem twinNames_length (shift : ℕ) : (twinNames L shift).length = L.period := by
  simp [twinNames]

/-- Every twin name is at least the shift. -/
theorem mem_twinNames {shift nm : ℕ} (h : nm ∈ twinNames L shift) : shift ≤ nm := by
  simp only [twinNames, List.mem_map, List.mem_range] at h
  obtain ⟨a, -, rfl⟩ := h
  omega

/-- The twin names are distinct. -/
theorem twinNames_nodup (shift : ℕ) : (twinNames L shift).Nodup := by
  unfold twinNames
  exact (List.nodup_range).map fun a b h => by simpa using h

/-- **The wire**: `period` twin paths between two marks, a class network
of degrees multiples of the period with value `n^h [C(1) = C(0)]`. -/
theorem wire_net : ClassNet ι L [0, 1] (twinDeg L (fun _ => 0) 0 1 (twinNames L 2))
    (fun v => L.core (v 0) (v 1) ^ 0 * ((L.order : ℂ) * if v 1 = v 0 then 1 else 0) ^
      (twinNames L 2).length) := by
  have base : ClassNet ι L [0, 1] (fun _ => 0) (fun v => L.core (v 0) (v 1) ^ 0) :=
    ClassNet.base (by decide) 0 rfl rfl
  refine (ClassNet.attach_twins (R := []) base ?_ ?_)
  · rw [List.nodup_append]
    refine ⟨twinNames_nodup L 2, by decide, ?_⟩
    intro a ha b hb
    have := mem_twinNames L ha
    simp only [List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> omega
  · intro _ _; rfl

/-- Each twin degree of the wire net is divisible by the period. -/
theorem wireNet_period : ∀ i : Fin [0, 1].length,
    L.period ∣ twinDeg L (fun _ => 0) 0 1 (twinNames L 2) ([0, 1].get i) := by
  have hz : (0 : ℕ) ∉ twinNames L 2 := fun h => by have := mem_twinNames L h; omega
  have hl : (1 : ℕ) ∉ twinNames L 2 := fun h => by have := mem_twinNames L h; omega
  intro i
  fin_cases i
  · show L.period ∣ twinDeg L (fun _ => 0) 0 1 (twinNames L 2) 0
    rw [twinDeg_mark (L := L) (fun _ => 0) (by decide) hz, twinNames_length, zero_add]
    exact Dvd.intro_left _ rfl
  · show L.period ∣ twinDeg L (fun _ => 0) 0 1 (twinNames L 2) 1
    rw [twinDeg_leaf (L := L) (fun _ => 0) (by decide) hl, twinNames_length]
    simp

/-- **The wire lies in the class library**: the equality `[y₁ = y₀]`. -/
theorem wire_mem : (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then (1 : ℂ) else 0) ∈
    (classLibrary L).values 2 := by
  have h := ClassNet.mem_classLibrary L (wire_net L) (wireNet_period L)
  have hn : ((L.order : ℂ) ^ L.period) ≠ 0 := pow_ne_zero _ (by exact_mod_cast L.order_pos.ne')
  have e : (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then (1 : ℂ) else 0) =
      ((L.order : ℂ) ^ L.period)⁻¹ • fun y => L.core (namesOf L [0, 1] y 0) (namesOf L [0, 1] y 1) ^ 0 *
        ((L.order : ℂ) * if namesOf L [0, 1] y 1 = namesOf L [0, 1] y 0 then 1 else 0) ^
          (twinNames L 2).length := by
    funext y
    have n0 : namesOf L [0, 1] y 0 = y 0 := by simp [namesOf]
    have n1 : namesOf L [0, 1] y 1 = y 1 := by simp [namesOf]
    rw [twinNames_length, Pi.smul_apply, smul_eq_mul, n0, n1, pow_zero, one_mul, mul_pow]
    have hp : L.period ≠ 0 := L.toPeriodicLift.period_pos.ne'
    by_cases hy : y 1 = y 0
    · simp [hy, hn]
    · simp [hy, zero_pow hp]
  rw [e]
  exact classLibrary_smul L h (inv_ne_zero hn)

/-- The unit of COPY: the constant tensor on one port. -/
theorem unit_mem : (fun _ : Fin 1 → Fin L.order => (1 : ℂ)) ∈ (classLibrary L).values 1 := by
  have hz : (0 : ℕ) ∉ twinNames L 2 := fun h => by have := mem_twinNames L h; omega
  have hl : (1 : ℕ) ∉ twinNames L 2 := fun h => by have := mem_twinNames L h; omega
  have hidden := (wire_net L).hide (by
    rw [twinDeg_mark (L := L) (fun _ => 0) (by decide) hz, twinNames_length, zero_add]
    exact Dvd.intro_left _ rfl)
  have h := ClassNet.mem_classLibrary L hidden (by
    intro i
    fin_cases i
    show L.period ∣ twinDeg L (fun _ => 0) 0 1 (twinNames L 2) 1
    rw [twinDeg_leaf (L := L) (fun _ => 0) (by decide) hl, twinNames_length]
    simp)
  have hn : ((L.order : ℂ) ^ L.period) ≠ 0 := pow_ne_zero _ (by exact_mod_cast L.order_pos.ne')
  have e : (fun _ : Fin 1 → Fin L.order => (1 : ℂ)) = ((L.order : ℂ) ^ L.period)⁻¹ • fun y =>
      ∑ a, L.core (Function.update (namesOf L [1] y) 0 a 0) (Function.update (namesOf L [1] y) 0 a 1) ^ 0 *
        ((L.order : ℂ) * if Function.update (namesOf L [1] y) 0 a 1 = Function.update (namesOf L [1] y) 0 a 0
          then 1 else 0) ^ (twinNames L 2).length := by
    funext y
    have hp : L.period ≠ 0 := L.toPeriodicLift.period_pos.ne'
    simp only [Pi.smul_apply, smul_eq_mul, Function.update_self, pow_zero, one_mul, twinNames_length,
      Function.update_of_ne (show (1 : ℕ) ≠ 0 by decide), mul_pow]
    rw [Finset.sum_eq_single (namesOf L [1] y 1)]
    · simp [hn]
    · intro b _ hb
      simp [Ne.symm hb, zero_pow hp]
    · simp
  rw [e]
  exact classLibrary_smul L h (inv_ne_zero hn)

/-- Every twin name is below `shift + period`. -/
theorem twinNames_lt {shift nm : ℕ} (h : nm ∈ twinNames L shift) : nm < shift + L.period := by
  simp only [twinNames, List.mem_map, List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- **COPY lies in the class library**: `[y₁ = y₀ ∧ y₂ = y₀]`. -/
theorem copy_mem : (fun y : Fin 3 → Fin L.order => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
    (classLibrary L).values 3 := by
  have h3 : ∀ {nm}, nm ∈ twinNames L 3 → 3 ≤ nm := fun h => mem_twinNames L h
  have h3' : ∀ {nm}, nm ∈ twinNames L 3 → nm < 3 + L.period := fun h => twinNames_lt L h
  have hh : ∀ {nm}, nm ∈ twinNames L (3 + L.period) → 3 + L.period ≤ nm := fun h => mem_twinNames L h
  have base : ClassNet ι L [1, 2] (fun _ => 0) (fun v => L.core (v 1) (v 2) ^ 0) :=
    ClassNet.base (by decide) 0 rfl rfl
  have net1 := ClassNet.attach_twins (R := []) base (ms := twinNames L 3) (by
    rw [List.nodup_append]
    refine ⟨twinNames_nodup L 3, by decide, ?_⟩
    intro a ha b hb
    have := h3 ha
    simp only [List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> omega) (fun _ _ => rfl)
  have d₁0 : twinDeg L (fun _ => 0) 1 2 (twinNames L 3) 0 = 0 :=
    twinDeg_other (L := L) (fun _ => 0) 1 2 (fun h => by have := h3 h; omega) (by decide) (by decide)
  have d₁1 : twinDeg L (fun _ => 0) 1 2 (twinNames L 3) 1 = (L.period - 1) * L.period := by
    rw [twinDeg_mark (L := L) (fun _ => 0) (z := 1) (l := 2) (by decide)
      (fun h => by have := h3 h; omega), twinNames_length, zero_add]
  have d₁2 : twinDeg L (fun _ => 0) 1 2 (twinNames L 3) 2 = L.period := by
    rw [twinDeg_leaf (L := L) (fun _ => 0) (z := 1) (l := 2) (by decide)
      (fun h => by have := h3 h; omega), twinNames_length, zero_add]
  have net2 : ClassNet ι L (1 :: ([2] ++ [0])) (twinDeg L (fun _ => 0) 1 2 (twinNames L 3)) _ :=
    (net1.prepend (u := 0) (by decide) d₁0).rotateOne
  have net3 := ClassNet.attach_twins net2 (ms := twinNames L (3 + L.period)) (by
    rw [List.nodup_append]
    refine ⟨twinNames_nodup L _, by decide, ?_⟩
    intro a ha b hb
    have := hh ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> omega) (fun m hm => by
      have := hh hm
      exact twinDeg_other (L := L) (fun _ => 0) 1 2 (fun h' => by have := h3' h'; omega)
        (by omega) (by omega))
  have net4 : ClassNet ι L [0, 1, 2] (twinDeg L (twinDeg L (fun _ => 0) 1 2 (twinNames L 3)) 1 0
      (twinNames L (3 + L.period))) _ := net3.rotateN 2
  have notIn : ∀ {nm : ℕ}, nm < 3 → nm ∉ twinNames L (3 + L.period) := fun hn h => by
    have := hh h; omega
  have h := ClassNet.mem_classLibrary L net4 (by
    intro i
    fin_cases i
    · show L.period ∣ twinDeg L (twinDeg L (fun _ => 0) 1 2 (twinNames L 3)) 1 0
        (twinNames L (3 + L.period)) 0
      rw [twinDeg_leaf (L := L) _ (z := 1) (l := 0) (by decide) (notIn (by decide)), d₁0,
        twinNames_length]
      simp
    · show L.period ∣ twinDeg L (twinDeg L (fun _ => 0) 1 2 (twinNames L 3)) 1 0
        (twinNames L (3 + L.period)) 1
      rw [twinDeg_mark (L := L) _ (z := 1) (l := 0) (by decide) (notIn (by decide)), d₁1,
        twinNames_length]
      exact Dvd.dvd.add (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
    · show L.period ∣ twinDeg L (twinDeg L (fun _ => 0) 1 2 (twinNames L 3)) 1 0
        (twinNames L (3 + L.period)) 2
      rw [twinDeg_other (L := L) _ 1 0 (notIn (by decide)) (by decide) (by decide), d₁2])
  have hn : ((L.order : ℂ) ^ L.period * (L.order : ℂ) ^ L.period) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast L.order_pos.ne'))
      (pow_ne_zero _ (by exact_mod_cast L.order_pos.ne'))
  have hp : L.period ≠ 0 := L.toPeriodicLift.period_pos.ne'
  convert classLibrary_smul L h (inv_ne_zero hn) using 1
  funext y
  have n0 : namesOf L [0, 1, 2] y 0 = y 0 := by simp [namesOf]
  have n1 : namesOf L [0, 1, 2] y 1 = y 1 := by simp [namesOf]
  have n2 : namesOf L [0, 1, 2] y 2 = y 2 := by simp [namesOf]
  simp only [Pi.smul_apply, smul_eq_mul, n0, n1, n2, twinNames_length, pow_zero, one_mul, mul_pow]
  have hn1 : ((L.order : ℂ) ^ L.period) ≠ 0 := pow_ne_zero _ (by exact_mod_cast L.order_pos.ne')
  by_cases a : y 1 = y 0 <;> by_cases c : y 2 = y 1
  · simp_all
    field_simp
  · have b : ¬ y 2 = y 0 := fun b => c (b.trans a.symm)
    simp_all [zero_pow hp]
  · have b : ¬ y 0 = y 1 := fun b => a b.symm
    simp_all [zero_pow hp]
  · have b : ¬ y 0 = y 1 := fun b => a b.symm
    simp_all [zero_pow hp]

/-- **The four-cycle lies in the class library**: at the ports `(y₀, y₁, y₂, y₃)`,
`S(y₂,y₃) S(y₁,y₀) S̄(y₂,y₁) S̄(y₃,y₀)`. -/
theorem four_mem : (fun y : Fin 4 → Fin L.order => L.core (y 2) (y 3) * L.core (y 1) (y 0) *
    star (L.core (y 2) (y 1)) * star (L.core (y 3) (y 0))) ∈ (classLibrary L).values 4 := by
  have hp := L.toPeriodicLift.period_pos
  let d₀ : ℕ → ℕ := fun nm => if nm = 2 ∨ nm = 3 then 1 else 0
  have n1 : ClassNet ι L [2, 3] d₀ (fun v => L.core (v 2) (v 3) ^ 1) :=
    ClassNet.base (by decide) 1 (by simp [d₀]) (by simp [d₀])
  have n2 := (n1.prepend (u := 1) (by decide) (by simp [d₀])).edge (L.period - 1)
  have n3 := (n2.prepend (u := 0) (by decide) (by simp [d₀, addDeg])).edge 1
  have n4 : ClassNet ι L [3, 0, 1, 2] _ _ := n3.rotateN 3
  have n5 : ClassNet ι L [0, 1, 2, 3] _ _ := (n4.edge (L.period - 1)).rotateOne
  have e1 : 1 + (L.period - 1) = L.period := by omega
  have e2 : L.period - 1 + 1 = L.period := by omega
  have h := ClassNet.mem_classLibrary L n5 (by
    intro i
    fin_cases i <;> simp [addDeg, d₀, e1, e2])
  convert h using 1
  funext y
  have n0 : namesOf L [0, 1, 2, 3] y 0 = y 0 := by simp [namesOf]
  have n1' : namesOf L [0, 1, 2, 3] y 1 = y 1 := by simp [namesOf]
  have n2' : namesOf L [0, 1, 2, 3] y 2 = y 2 := by simp [namesOf]
  have n3' : namesOf L [0, 1, 2, 3] y 3 = y 3 := by simp [namesOf]
  simp only [n0, n1', n2', n3', pow_one, lift_core_pow_pred]
  rw [lift_core_symm L (y 1) (y 2), lift_core_symm L (y 0) (y 1)]
  ring

end SymPlGH.Evaluation.Ordinary
