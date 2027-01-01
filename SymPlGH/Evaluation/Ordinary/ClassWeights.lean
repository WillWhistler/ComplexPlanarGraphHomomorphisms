module

public import SymPlGH.Evaluation.Ordinary.ClassCodeOpening
public import SymPlGH.Evaluation.Parity.Moments

/-!
# The even weights in the class library

Lemmas 17.2 and 17.9 and Theorem 17.23.
In class coordinates the even weight of residue `r` is the class moment vector
`W_C(r) = Σ_{x ∈ C} β_x^r`. A class-library tensor has mark degrees divisible by the period, so
the weight enters as the diagonal binary `[C = D] W_C(r)` on the even strand: `t` edges, `(h − 1) t`
twin paths and a weight leaf of `2 t` twin paths give the class value
`n^{(h-1)t + 2t} [C = D] W_C(2t)` with both mark degrees multiples of `h` (`evenWeight_mem`); odd
residues are not even weights (they are fields on the odd strand). The finite raw type of the code
alphabet at a lift is `liftCode_finiteRawType`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Finite raw type of the code alphabet of an ordinary sheet** at every typed boundary. -/
theorem liftCode_finiteRawType (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (X Y : Word Unit) :
    (projectiveRay ℂ '' Set.range (fun d : Diagram (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))).Gen X Y =>
        (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))).read' d)).Finite :=
  code_finiteRawType_of_library (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
    L.order_pos (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L) (wire_mem L) (copy_mem L)
    (four_mem L) (code_pk_place L (liftCodeModel L frt))
    (fun m => pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
      ((ordinaryFRT_map_iff M ι).mpr frt) m) X Y

/-- Fresh names starting at `shift`. -/
def freshNames (shift len : ℕ) : List ℕ := (List.range len).map (· + shift)

/-- The list of fresh names has the requested length. -/
theorem freshNames_length (shift len : ℕ) : (freshNames shift len).length = len := by
  simp [freshNames]

/-- Every fresh name lies in the interval `[shift, shift + len)`. -/
theorem mem_freshNames {shift len nm : ℕ} (h : nm ∈ freshNames shift len) :
    shift ≤ nm ∧ nm < shift + len := by
  simp only [freshNames, List.mem_map, List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- The fresh names are pairwise distinct. -/
theorem freshNames_nodup (shift len : ℕ) : (freshNames shift len).Nodup := by
  unfold freshNames
  exact (List.nodup_range).map fun a b h => by simpa using h

/-- The base degrees: `t` at the two marks `0, 1`. -/
def baseDeg (t : ℕ) : ℕ → ℕ := fun nm => if nm ≤ 1 then t else 0

/-- The twin names of the weight net. -/
def weightTwins (t : ℕ) : List ℕ := freshNames 2 ((L.period - 1) * t)

/-- The leaf of the weight net. -/
def weightLeafName (t : ℕ) : ℕ := 2 + (L.period - 1) * t

/-- The twin names of the weight leaf. -/
def weightLeafTwins (t : ℕ) : List ℕ := freshNames (3 + (L.period - 1) * t) (2 * t)

/-- The degrees of the weight net. -/
def weightDeg (t : ℕ) : ℕ → ℕ :=
  twinDeg L (twinDeg L (baseDeg t) 0 1 (weightTwins L t)) 0 (weightLeafName L t) (weightLeafTwins L t)

/-- **The weight net**: `t` edges, `(h − 1) t` twin paths and a weight leaf of `2t` twin paths. -/
theorem even_weight_net (t : ℕ) (ht : 1 ≤ t) :
    ClassNet ι L [0, 1] (weightDeg L t)
      (fun v => L.core (v 0) (v 1) ^ t * ((L.order : ℂ) * if v 1 = v 0 then 1 else 0) ^
        (weightTwins L t).length * ((L.order : ℂ) ^ (weightLeafTwins L t).length *
          liftMoment L (v 0) (weightLeafTwins L t).length)) := by
  have base : ClassNet ι L [0, 1] (baseDeg t) (fun v => L.core (v 0) (v 1) ^ t) :=
    ClassNet.base (by decide) t (by simp [baseDeg]) (by simp [baseDeg])
  have tw := ClassNet.attach_twins (R := []) base (ms := weightTwins L t) (by
      rw [List.nodup_append]
      refine ⟨freshNames_nodup _ _, by decide, ?_⟩
      intro a ha b hb
      have := (mem_freshNames ha).1
      simp only [List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hb
      rcases hb with rfl | rfl <;> omega)
    (fun m hm => by
      have := (mem_freshNames hm).1
      unfold baseDeg
      split_ifs <;> omega)
  have hl0 : weightLeafName L t ∉ weightTwins L t := fun h => by
    have := (mem_freshNames h).2; simp [weightLeafName] at this
  refine ClassNet.weight_leaf (R := [1]) tw ?_ ?_ ?_ ?_
  · rw [twinDeg_other (L := L) _ 0 1 hl0 (by unfold weightLeafName; omega)
      (by unfold weightLeafName; omega)]
    unfold baseDeg weightLeafName
    split_ifs <;> omega
  · rw [List.nodup_append]
    refine ⟨freshNames_nodup _ _, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, by decide⟩
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, weightLeafName]
      omega
    · intro a ha b hb
      have := (mem_freshNames ha).1
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, weightLeafName] at hb
      rcases hb with rfl | rfl | rfl <;> omega
  · intro m hm
    have hm' := (mem_freshNames hm).1
    have hmt : m ∉ weightTwins L t := fun h => by
      have := (mem_freshNames h).2; omega
    rw [twinDeg_other (L := L) _ 0 1 hmt (by omega) (by omega)]
    unfold baseDeg
    split_ifs <;> omega
  · intro h
    have := congrArg List.length h
    simp [weightLeafTwins, freshNames_length] at this
    omega

/-- Each weight degree is divisible by the period. -/
theorem weightDeg_period (t : ℕ) : ∀ i : Fin [0, 1].length, L.period ∣ weightDeg L t ([0, 1].get i) := by
  have hp := L.toPeriodicLift.period_pos
  obtain ⟨p, hpp⟩ : ∃ p, L.period = p + 1 := ⟨L.period - 1, by omega⟩
  have h0t : (0 : ℕ) ∉ weightTwins L t := fun h => by have := (mem_freshNames h).1; omega
  have h1t : (1 : ℕ) ∉ weightTwins L t := fun h => by have := (mem_freshNames h).1; omega
  have h0l : (0 : ℕ) ∉ weightLeafTwins L t := fun h => by have := (mem_freshNames h).1; omega
  have h1l : (1 : ℕ) ∉ weightLeafTwins L t := fun h => by have := (mem_freshNames h).1; omega
  have hl0 : weightLeafName L t ≠ 0 := by unfold weightLeafName; omega
  have hl1 : (1 : ℕ) ≠ weightLeafName L t := by unfold weightLeafName; omega
  intro i
  fin_cases i
  · show L.period ∣ weightDeg L t 0
    unfold weightDeg
    rw [twinDeg_mark (L := L) _ hl0 h0l, twinDeg_mark (L := L) _ (by decide) h0t]
    simp only [baseDeg, weightTwins, weightLeafTwins, freshNames_length, hpp]
    simp only [show (0 : ℕ) ≤ 1 from by decide, ite_true, Nat.add_sub_cancel]
    exact ⟨t * (p + 1), by ring⟩
  · show L.period ∣ weightDeg L t 1
    unfold weightDeg
    rw [twinDeg_other (L := L) _ 0 _ h1l (by decide) hl1, twinDeg_leaf (L := L) _ (by decide) h1t]
    simp only [baseDeg, weightTwins, freshNames_length, hpp]
    simp only [show (1 : ℕ) ≤ 1 from le_refl 1, ite_true, Nat.add_sub_cancel]
    exact ⟨t, by ring⟩

/-- **The even weight lies in the class library** as the diagonal binary
`[y₁ = y₀] W_{y₀}(2t)`. -/
theorem evenWeight_mem (hdiag : ∀ a, L.core a a = 1) (t : ℕ) (ht : 1 ≤ t) :
    (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then liftMoment L (y 0) (2 * t) else 0) ∈
      (classLibrary L).values 2 := by
  have h := ClassNet.mem_classLibrary L (even_weight_net L t ht) (weightDeg_period L t)
  have hp := L.toPeriodicLift.two_le_period
  have ha : (weightTwins L t).length ≠ 0 := by
    simp only [weightTwins, freshNames_length]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  set c : ℂ := (L.order : ℂ) ^ (weightTwins L t).length * (L.order : ℂ) ^ (2 * t) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)
  have e : (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then liftMoment L (y 0) (2 * t) else 0) =
      c⁻¹ • fun y => L.core (namesOf L [0, 1] y 0) (namesOf L [0, 1] y 1) ^ t *
        ((L.order : ℂ) * if namesOf L [0, 1] y 1 = namesOf L [0, 1] y 0 then 1 else 0) ^
          (weightTwins L t).length * ((L.order : ℂ) ^ (weightLeafTwins L t).length *
            liftMoment L (namesOf L [0, 1] y 0) (weightLeafTwins L t).length) := by
    funext y
    have n0 : namesOf L [0, 1] y 0 = y 0 := by simp [namesOf]
    have n1 : namesOf L [0, 1] y 1 = y 1 := by simp [namesOf]
    have hl : (weightLeafTwins L t).length = 2 * t := by simp [weightLeafTwins, freshNames_length]
    rw [Pi.smul_apply, smul_eq_mul, n0, n1, hl, mul_pow]
    by_cases hy : y 1 = y 0
    · simp only [hy, ite_true, hdiag, one_pow, one_mul, mul_one]
      rw [hc]
      field_simp
    · simp only [hy, ite_false, mul_zero, zero_pow ha, zero_mul]
  rw [e]
  exact classLibrary_smul L h (inv_ne_zero hc0)

/-- The lift moment of degree zero is the row size of the library. -/
theorem liftMoment_zero (a : Fin L.order) : liftMoment L a 0 = L.rowSize := by
  unfold liftMoment
  simp only [pow_zero]
  rw [Finset.sum_boole]
  have := L.row_card a
  rw [Fintype.card_subtype] at this
  exact_mod_cast this

/-- **The even weight of residue zero** is the class size times the wire. -/
theorem evenWeight_zero_mem :
    (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then liftMoment L (y 0) 0 else 0) ∈
      (classLibrary L).values 2 := by
  have hs : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  have e : (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then liftMoment L (y 0) 0 else 0) =
      (L.rowSize : ℂ) • fun y : Fin 2 → Fin L.order => if y 1 = y 0 then (1 : ℂ) else 0 := by
    funext y
    simp only [liftMoment_zero, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [e]
  exact classLibrary_smul L (wire_mem L) hs

/-- **Every even weight lies in the class library**: `[y₁ = y₀] W_{y₀}(r)` for even `r`. -/
theorem evenWeight_mem' (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Even r) :
    (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then liftMoment L (y 0) r else 0) ∈
      (classLibrary L).values 2 := by
  obtain ⟨t, rfl⟩ := hr
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact evenWeight_zero_mem L
  · have := evenWeight_mem L hdiag t ht
    rwa [show t + t = 2 * t by ring]

end SymPlGH.Evaluation.Ordinary
