module

public import SymPlGH.Paper.NormalForm.HardnessLift
public import SymPlGH.Paper.NormalForm.Basic
public import SymPlGH.Paper.NormalForm.HardnessWitness
public import SymPlGH.Paper.NormalForm.Multiplicities
public import SymPlGH.Paper.Choices.Producers

@[expose] public section

attribute [local simp] Function.swap

/-!
# A normal form passes the reduction

Sections 20 and 40 against a normal form (the proof of Theorem 40.1). Let `A` be a zero-free
symmetric matrix of algebraic numbers
with a normal form `F`. A purification `B` of its complex image exists (the
prime purification of a presentation of `A`). The normal form passes to `B`
with positive rational magnitudes (`NormalForm.positiveForm`); `B` passes the
class tests, and its lift at an admissible power has a reduced ordinary
presentation (`NormalForm.liftPresentation`). This is a passing run, and its
zero sheet is a twinned expansion of the Hadamard factor of `F` whose power
sums are, degree by degree, one nonzero multiple of those of the Hadamard part
of `F` for any admissible multiplicities: both are `ε_a(d)` times a sum over
the magnitudes, nonzero at a degree where some class does not vanish, by the
admissibility of the two choices of multiplicities (`runWitnessOfNormalForm`).
-/

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
  SymPlGH.Assembly
open SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

/-- The fixed embedding of the algebraic numbers into the complex numbers. -/
abbrev qbarι : Qbar →+* ℂ := SymPlGH.Bridge.qbarComplexEmbedding

/-- A zero-free symmetric matrix of algebraic numbers has a purification of its
complex image (Lemma 18.4). -/
theorem exists_purification {q : ℕ} (A : Fin q → Fin q → Qbar) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) :
    ∃ B : Fin q → Fin q → ℂ, IsPurification (fun x y => qbarι (A x y)) B := by
  obtain ⟨P, hP⟩ := presentationCoverage q ⟨A, symm⟩
  have hT : ∀ x y, P.denotation.table x y = A x y := fun x y => by rw [hP]
  have zf : ∀ i j, P.interaction.table i j ≠ 0 := fun i j h => hA i j (by
    rw [← hT]
    change P.field.intoQbar (P.interaction.table i j) = 0
    rw [h, map_zero])
  obtain ⟨P', -, -, -, hpur⟩ := exists_ordinaryPurification P zf
  have he : (EdgeProblem.ordinary P).entry = fun x y => qbarι (A x y) := by
    funext x y
    exact congrArg qbarι (hT x y)
  rw [he] at hpur
  exact ⟨_, hpur⟩

section Converse

variable {q : ℕ} {A : Fin q → Fin q → Qbar} (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
  (symm : ∀ x y, A x y = A y x) (F : NormalForm A)

include hA in
/-- The complex image of `A` is zero-free. -/
theorem image_ne_zero : ∀ x y, qbarι (A x y) ≠ 0 := fun x y => (map_ne_zero _).mpr (hA x y)

/-- A purification of the complex image. -/
abbrev convB : Fin q → Fin q → ℂ := (exists_purification A hA symm).choose

theorem convB_purification : IsPurification (fun x y => qbarι (A x y)) (convB hA symm) :=
  (exists_purification A hA symm).choose_spec

/-- The map back from the purification. -/
abbrev convT : BackTransport (convB hA symm) (fun x y => qbarι (A x y)) :=
  (convB_purification hA symm).backTransport (image_ne_zero hA)

/-- The normal form of the complex image. -/
abbrev convFC : NormalForm (fun x y => qbarι (A x y)) := F.map qbarι qbarι.injective

/-- The normal form of the purification, with positive magnitudes. -/
abbrev convFB : NormalForm (convB hA symm) := (convFC F).positiveForm (T := convT hA symm)

theorem convFB_pos : ∀ k, ∃ r : ℚ, 0 < r ∧ (convFB hA symm F).magnitude k = r :=
  fun _ => ⟨_, (convT hA symm).positive _, rfl⟩

theorem convB_symm : ∀ x y, convB hA symm x y = convB hA symm y x := fun x y =>
  (congrFun (congrFun (transposeTable_eq_of_purification (image_ne_zero hA)
    (fun x y => by rw [symm x y]) (convB_purification hA symm)) y) x)

/-- An admissible power for the purification. -/
abbrev convK : ℕ :=
  (exists_liftPower (convB hA symm) hq hq (convB_purification hA symm).1
    (convB_purification hA symm).2.1).choose

theorem convK_power : LiftPower (convB hA symm) (convK hq hA symm) :=
  (exists_liftPower (convB hA symm) hq hq (convB_purification hA symm).1
    (convB_purification hA symm).2.1).choose_spec

/-- The lift of the purification. -/
abbrev convL : OrdinaryLiftData (convB hA symm) :=
  liftOf hq (convB_purification hA symm).2.1 (convK hq hA symm) (convK_power hq hA symm)

/-- The presentation of the lift. -/
abbrev convG : GridPresentation (convL hq hA symm).table :=
  (convFB hA symm F).liftPresentation (convFB_pos hA symm F) hq (convB_purification hA symm).2.1
    (convK hq hA symm) (convK_power hq hA symm)

/-- The run of a normal form. -/
abbrev convRun : OrdinaryRun fun x y => qbarι (A x y) :=
  ⟨convB hA symm, convB_purification hA symm, convL hq hA symm⟩

include F in
theorem convRun_pass : M1Pass (convRun hq hA symm).B :=
  (convFB hA symm F).m1Pass (convFB_pos hA symm F) hq (convB_purification hA symm).2.1
    (convK hq hA symm) (convK_power hq hA symm) (convB_purification hA symm).1 (convB_symm hA symm)

/-- The zero sheet of the presentation of the lift, as a twinned expansion of
the Hadamard factor of `F`. -/
def convExpansion : TwinnedExpansion (F.hadamard.map qbarι)
    ((convG hq hA symm F).ordinarySheet fun _ => false) where
  index i := (convG hq hA symm F).leftCore i.1
  index_surjective a := by
    obtain ⟨i, hc, hw⟩ := (convG hq hA symm F).left_onto a fun _ => false
    exact ⟨⟨i, hw⟩, hc⟩
  scale := (convG hq hA symm F).scale
  scale_ne_zero := (convG hq hA symm F).scale_ne_zero
  phase i := (convG hq hA symm F).leftPhase i.1
  phase_finOrder i := (convG hq hA symm F).leftPhase_torsion i.1
  entry i j := by
    change (convL hq hA symm).table i.1 j.1 = _
    rw [(convG hq hA symm F).entry]
    have hi : (convG hq hA symm F).leftWord i.1 = fun _ => false := i.2
    have hj : (convG hq hA symm F).rightWord j.1 = fun _ => false := j.2
    rw [hi, hj, wordFactor_self, mul_one]
    rfl


/-- The power sums of the zero sheet are the moments of the presentation at the
labels of word zero. -/
theorem convExpansion_powerSum_eq (a : Fin F.order) (d : ℕ) :
    (convExpansion hq hA symm F).powerSum a d =
      labelMoment (convG hq hA symm F).leftCore (convG hq hA symm F).leftWord
        (convG hq hA symm F).leftPhase a (fun _ => false) d := by
  classical
  unfold TwinnedExpansion.powerSum labelMoment
  rw [Finset.sum_filter]
  have key := sum_subtype_ite (fun i => (convG hq hA symm F).leftWord i = fun _ => false)
    (fun i => (convG hq hA symm F).leftCore i = a) (fun i => (convG hq hA symm F).leftPhase i ^ d)
  refine Eq.trans ?_ (key.trans ?_)
  · convert rfl <;> rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (convG hq hA symm F).leftCore i = a <;> by_cases h2 : (convG hq hA symm F).leftWord
    i = fun _ => false
  · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩]
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]

/-- The moments of the presentation at the labels of word zero, through the
profiles of the normal form. -/
theorem convLabelMoment_eq (a : Fin F.order) (d : ℕ) :
    labelMoment (convG hq hA symm F).leftCore (convG hq hA symm F).leftWord
        (convG hq hA symm F).leftPhase a (fun _ => false) d =
      ∑ v ∈ Finset.univ.image (convFB hA symm F).magnitude,
        (convFB hA symm F).copiesAt hq (convB_purification hA symm).2.1 (convK hq hA symm) v *
          (convFC F).posProfile (T := convT hA symm) d
            (phaseProfile (convFC F).phase (convFC F).magnitude 0 a d) v := by
  classical
  rw [show labelMoment (convG hq hA symm F).leftCore (convG hq hA symm F).leftWord
      (convG hq hA symm F).leftPhase a (fun _ => false) d = _ from
    (convFB hA symm F).labelMoment_lift hq ((convB_purification hA symm).2.1) (convK hq hA symm)
      (convK_power hq hA
        symm) a (fun _ => false) d]
  have hz : (fun j => boolBit ((fun _ : Fin (convFB hA symm F).bits => false) j)) =
    (0 : Fin (convFB hA symm F).bits → Fin
      2) :=
    funext fun _ => rfl
  rw [hz]
  have step : (∑ x, if ((convFB hA symm F).colour x).1 = 0 ∧
    ((convFB hA symm F).colour x).2.1 = a then
      ((natLevel hq ((convB_purification hA symm).2.1) x ^ (convK hq hA symm) : ℕ) : ℂ) *
        (convFB hA symm F).phase
          ((convFB hA symm F).colour x).1 ((convFB hA symm F).colour x).2.1
            ((convFB hA symm F).colour x).2.2 ^ d
      else 0) = ∑ kk, (convFB hA symm F).copiesAt hq ((convB_purification hA symm).2.1)
        (convK hq hA symm) ((convFB hA
          symm F).magnitude kk) * (convFB hA symm F).phase 0 a kk ^ d := by
    rw [(convFB hA symm F).sum_colours]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(convFB hA symm F).copiesAt_eq (convFB_pos hA symm F) hq ((convB_purification hA symm).2.1)
      (convK hq hA symm)
        x]
  rw [step, sum_weight_eq_profile]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show phaseProfile (convFB hA symm F).phase (convFB hA symm F).magnitude 0 a d = _ from
    (convFC F).phaseProfile_pos (T := convT hA symm) 0 a d]

theorem posProfile_zero_fun (d : ℕ) :
    (convFC F).posProfile (T := convT hA symm) d (0 : ℂ → ℂ) = 0 := by
  classical
  funext v
  unfold NormalForm.posProfile
  split_ifs <;> simp


open Classical in
/-- Multiplicities on `F`, read at the magnitudes of the complex image. -/
def multAt (n : Fin F.twins → ℕ) (v : ℂ) : ℂ :=
  if h : ∃ k, (convFC F).magnitude k = v then (n h.choose : ℂ) else 0

theorem multAt_eq {n : Fin F.twins → ℕ} (hn : F.Admissible n) (k : Fin F.twins) :
    multAt F n ((convFC F).magnitude k) = n k := by
  classical
  have h : ∃ k', (convFC F).magnitude k' = (convFC F).magnitude k := ⟨k, rfl⟩
  unfold multAt
  rw [dite_eq_left h]
  have e : F.magnitude h.choose = F.magnitude k := qbarι.injective h.choose_spec
  rw [hn.2.1 _ _ e]

/-- The power sums of the Hadamard part of `F`, read in `ℂ`, through the profiles. -/
theorem convTarget_eq {n : Fin F.twins → ℕ} (hn : F.Admissible n) (a : Fin F.order) (d : ℕ) :
    qbarι (∑ k, (n k : Qbar) * F.phase 0 a k ^ d) =
      ∑ v ∈ Finset.univ.image (convFC F).magnitude,
        multAt F n v * phaseProfile (convFC F).phase (convFC F).magnitude 0 a d v := by
  rw [map_sum, ← sum_weight_eq_profile]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_natCast, map_pow, multAt_eq F hn]

theorem phaseProfile_convFC (a : Fin F.order) (d : ℕ) :
    phaseProfile (convFC F).phase (convFC F).magnitude 0 a d =
      onImage qbarι (phaseProfile F.phase F.magnitude 0 a d) :=
  phaseProfile_map_eq qbarι qbarι.injective F.phase F.magnitude 0 a d

/-- At a class that does not vanish, the power sum of the Hadamard part is not
zero. -/
theorem convTarget_ne_zero {n : Fin F.twins → ℕ} (hn : F.Admissible n) (a : Fin F.order) (d : ℕ)
    (hact : phaseProfile (convFC F).phase (convFC F).magnitude 0 a d ≠ 0) :
    qbarι (∑ k, (n k : Qbar) * F.phase 0 a k ^ d) ≠ 0 := by
  refine (map_ne_zero _).mpr (hn.2.2 a d fun h0 => hact ?_)
  rw [phaseProfile_convFC, h0]
  classical
  funext v
  unfold onImage
  split_ifs <;> simp

/-- A nonzero profile is nonzero at a magnitude. -/
theorem exists_magnitude_of_profile_ne_zero {a : Fin F.order} {d : ℕ}
    (hact : phaseProfile (convFC F).phase (convFC F).magnitude 0 a d ≠ 0) :
    ∃ k, phaseProfile (convFC F).phase (convFC F).magnitude 0 a d ((convFC F).magnitude k) ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hact
  by_contra hno
  simp only [not_exists, not_not] at hno
  apply hw
  unfold phaseProfile
  refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => ?_
  exfalso
  apply hw
  rw [← hk]
  exact hno k

/-- At a class that does not vanish, the moment of the presentation of the lift
at its label of word zero is not zero: the residue is active and the power `k`
is admissible. -/
theorem convLabelMoment_ne_zero (a : Fin F.order) (d : ℕ)
    (hact : phaseProfile (convFC F).phase (convFC F).magnitude 0 a d ≠ 0) :
    labelMoment (convG hq hA symm F).leftCore (convG hq hA symm F).leftWord
      (convG hq hA symm F).leftPhase a (fun _ => false) d ≠ 0 := by
  classical
  have hpos := convFB_pos hA symm F
  have live := (convB_purification hA symm).1
  obtain ⟨k₁, hk₁⟩ := exists_magnitude_of_profile_ne_zero F hact
  have ho : (convFB hA symm F).colour ((convFB hA symm F).colour.symm (0, a, k₁)) = (0, a, k₁) :=
    Equiv.apply_symm_apply
      _ _
  -- the profile of `B` at the class of `o` does not vanish at the magnitude of `k₁`
  have hB : phaseProfile (convFB hA symm F).phase (convFB hA symm F).magnitude 0 a d
    ((convFB hA symm F).magnitude k₁) ≠
      0 := by
    rw [show phaseProfile (convFB hA symm F).phase (convFB hA symm F).magnitude 0 a d
      = _ from (convFC
        F).phaseProfile_pos (T := convT hA symm) 0 a d]
    unfold NormalForm.posProfile
    have h : ∃ k', (convFC F).posMagnitude (T := convT hA symm) k' =
      (convFB hA symm F).magnitude k₁ := ⟨k₁, rfl⟩
    rw [dite_eq_left h]
    have e : (convFC F).magnitude h.choose = (convFC F).magnitude k₁ :=
      ((convFC F).posMagnitude_eq_iff (T := convT hA symm) _ _).mp h.choose_spec
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_finOrder
      ((convFC F).posRoot_torsion (T := convT hA symm) _))) hk₁
  -- hence the residue is active at `o`
  have hact' : RowActive (convB hA symm) ((convFB hA symm F).colour.symm (0, a, k₁)) d := by
    intro h0
    have hm := (convFB hA symm F).rowProfile_mul hpos hq ((convB_purification hA symm).2.1)
      (convK hq hA symm)
        (convK_power hq hA symm) live ((convFB hA symm F).colour.symm (0, a, k₁)) d
          (rowLevel (convB hA symm) ((convFB
        hA symm F).colour.symm (0, a, k₁)))
    rw [h0, Pi.zero_apply, zero_mul] at hm
    have hz : ∃ z, rowLevel (convB hA symm) z =
      rowLevel (convB hA symm) ((convFB hA symm F).colour.symm (0, a, k₁)) :=
        ⟨((convFB hA symm F).colour.symm (0, a, k₁)), rfl⟩
    rw [dite_eq_left hz] at hm
    have e : (convFB hA symm F).magnitude ((convFB hA symm F).colour hz.choose).2.2 =
      (convFB hA symm F).magnitude k₁ :=
        by
      have := ((convFB hA symm F).rowLevel_eq_iff hpos hz.choose
        ((convFB hA symm F).colour.symm (0, a, k₁))).mp
          hz.choose_spec
      rw [this, ho]
    rw [e, ho] at hm
    exact hB hm.symm
  have hval := (convK_power hq hA symm).2.1 ((convFB hA symm F).colour.symm (0, a, k₁)) d hact'
  have mom := labelMoment_eq_profileValue (convB hA symm) (convL hq hA symm).E (convL hq hA symm).E
    (fun x => ((convL hq
      hA symm).t x : ℂ))
    (fun x => ((convL hq hA symm).t x : ℂ)) (convG hq hA symm F) hq
      (Fin.pos (Function.surjInv (convL hq hA symm).onto
        ((convFB hA symm F).colour.symm (0, a, k₁)))) live (convL hq hA symm).onto
          (convL hq hA symm).onto (convL hq hA
        symm).t
    (convL hq hA symm).t_pos (fun _ => rfl) (convL hq hA symm).k (convL hq hA symm).c
      (convL hq hA symm).mult d ((convFB
        hA symm F).colour.symm (0, a, k₁))
  have hc : (convG hq hA symm F).leftCore (Function.surjInv (convL hq hA symm).onto
    ((convFB hA symm F).colour.symm (0,
      a, k₁))) = a := by
    change ((convFB hA symm F).colour ((convL hq hA symm).E
      (Function.surjInv (convL hq hA symm).onto ((convFB hA symm
        F).colour.symm (0, a, k₁))))).2.1 = a
    rw [Function.surjInv_eq (convL hq hA symm).onto ((convFB hA symm F).colour.symm (0, a, k₁)), ho]
  have hw : (convG hq hA symm F).leftWord (Function.surjInv (convL hq hA symm).onto
    ((convFB hA symm F).colour.symm (0,
      a, k₁))) = fun _ => false := by
    funext j
    change decide (((convFB hA symm F).colour
      ((convL hq hA symm).E (Function.surjInv (convL hq hA symm).onto ((convFB
        hA symm F).colour.symm (0, a, k₁))))).1 j = 1) = false
    rw [Function.surjInv_eq (convL hq hA symm).onto ((convFB hA symm F).colour.symm (0, a, k₁)), ho]
    rfl
  rw [hc, hw] at mom
  rw [mom]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _
    (ne_zero_of_finOrder ((convG hq hA symm F).leftPhase_torsion _)))
    (pow_ne_zero _ (by exact_mod_cast (convL hq hA symm).c_pos.ne'))) hval

/-- **The power sums of the zero sheet are proportional to those of the
Hadamard part of `F`**, degree by degree, with one nonzero constant for all
indices. -/
theorem conv_moments {n : Fin F.twins → ℕ} (hn : F.Admissible n) (d : ℕ) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a, (convExpansion hq hA symm F).powerSum a d =
      κ * qbarι (∑ k, (n k : Qbar) * F.phase 0 a k ^ d) := by
  classical
  by_cases hall : ∀ a, phaseProfile (convFC F).phase (convFC F).magnitude 0 a d = 0
  · refine ⟨1, one_ne_zero, fun a => ?_⟩
    rw [convExpansion_powerSum_eq, convLabelMoment_eq, convTarget_eq F hn, hall a,
      posProfile_zero_fun]
    simp
  simp only [not_forall] at hall
  obtain ⟨a₀, ha₀⟩ := hall
  obtain ⟨π, hπ⟩ := (convFC F).profileLaw d
  obtain ⟨X, hXd⟩ : ∃ X : ℂ, X = ∑ v ∈ Finset.univ.image (convFB hA symm F).magnitude,
      (convFB hA symm F).copiesAt hq (convB_purification hA symm).2.1 (convK hq hA symm) v *
        (convFC F).posProfile (T := convT hA symm) d π v := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℂ, Y = ∑ v ∈ Finset.univ.image (convFC F).magnitude, multAt F n v * π v :=
    ⟨_, rfl⟩
  have hX : ∀ a ε, phaseProfile (convFC F).phase (convFC F).magnitude 0 a d = ε • π →
      (convExpansion hq hA symm F).powerSum a d = ε * X := by
    intro a ε h
    rw [convExpansion_powerSum_eq, convLabelMoment_eq, h, (convFC F).posProfile_smul, hXd,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have hY : ∀ a ε, phaseProfile (convFC F).phase (convFC F).magnitude 0 a d = ε • π →
      qbarι (∑ k, (n k : Qbar) * F.phase 0 a k ^ d) = ε * Y := by
    intro a ε h
    rw [convTarget_eq F hn, h, hYd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨ε₀, -, h₀⟩ := hπ a₀
  have hXne : X ≠ 0 := by
    intro h0
    apply convLabelMoment_ne_zero hq hA symm F a₀ d ha₀
    rw [← convExpansion_powerSum_eq, hX a₀ ε₀ h₀, h0, mul_zero]
  have hYne : Y ≠ 0 := by
    intro h0
    apply convTarget_ne_zero F hn a₀ d ha₀
    rw [hY a₀ ε₀ h₀, h0, mul_zero]
  refine ⟨X / Y, div_ne_zero hXne hYne, fun a => ?_⟩
  obtain ⟨ε, -, h⟩ := hπ a
  rw [hX a ε h, hY a ε h]
  field_simp

/-- **A normal form has a run witness** (in the proof of Theorem 40.1): for a zero-free
symmetric matrix of algebraic numbers on at least one colour, every normal form
comes from a passing run of the structural reduction on the complex image, with
a reduced ordinary presentation whose zero sheet is a twinned expansion of the
Hadamard factor with power sums proportional to those of the Hadamard part. -/
def runWitnessOfNormalForm : F.RunWitness qbarι where
  run := convRun hq hA symm
  pass := convRun_pass hq hA symm F
  presentation := convG hq hA symm F
  ordinary := (convFB hA symm F).liftPresentation_isOrdinary (convFB_pos hA symm F) hq
    (convB_purification hA symm).2.1 (convK hq hA symm) (convK_power hq hA symm)
  reduced := (convFB hA symm F).liftPresentation_reduced (convFB_pos hA symm F) hq
    (convB_purification hA symm).2.1 (convK hq hA symm) (convK_power hq hA symm)
  word := fun _ => false
  mult := F.exists_admissible.choose
  admissible := F.exists_admissible.choose_spec
  expansion := convExpansion hq hA symm F
  moments := conv_moments hq hA symm F F.exists_admissible.choose_spec

end Converse

/-- **Every normal form of a block has a run witness.** -/
theorem nonempty_runWitness {q : ℕ} {A : Fin q → Fin q → Qbar} (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y
    = A y x)
    (F : NormalForm A) : Nonempty (F.RunWitness qbarι) :=
  ⟨runWitnessOfNormalForm hq hA symm F⟩

/-- **The structural tests pass exactly at a block with a normal form**
(Sections 20 and 40): for a zero-free symmetric matrix of algebraic numbers
on at least one colour and any run of the structural reduction on its complex
image (any purification, any admissible power, any lift), the run passes — its
purification passes the class tests and its lift has a reduced ordinary
presentation — if and only if the matrix has a normal form. -/
theorem passes_iff_hasNormalForm {q : ℕ} {A : Fin q → Fin q → Qbar} (hq : 0 < q)
    (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) (R : OrdinaryRun fun x y => qbarι (A x y)) :
    R.Passes ↔ HasNormalForm A := by
  constructor
  · rintro ⟨pass, G, ord, red⟩
    exact ⟨ordinaryRunForm (image_ne_zero hA) R pass.2 hq G ord red⟩
  · rintro ⟨F⟩
    have h : (convRun hq hA symm).Passes :=
      ⟨convRun_pass hq hA symm F, convG hq hA symm F,
        (convFB hA symm F).liftPresentation_isOrdinary (convFB_pos hA symm F) hq
          (convB_purification hA symm).2.1 (convK hq hA symm) (convK_power hq hA symm),
        (convFB hA symm F).liftPresentation_reduced (convFB_pos hA symm F) hq
          (convB_purification hA symm).2.1 (convK hq hA symm) (convK_power hq hA symm)⟩
    exact (OrdinaryRun.passes_iff (image_ne_zero hA) (fun x y => by rw [symm x y]) hq _ R).mp h


namespace NormalForm

variable {K : Type} [Field K] {q : ℕ} {A : Fin q → Fin q → K}

/-- A block in normal form is symmetric. -/
theorem entry_symm (F : NormalForm A) (x y : Fin q) : A x y = A y x := by
  rw [F.entry_apply, F.entry_apply, F.hadamard_symm]
  have hg : gridFactor F.coupling (F.colour x).1 (F.colour y).1 =
      gridFactor F.coupling (F.colour y).1 (F.colour x).1 := by
    unfold gridFactor
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eq_comm]
  rw [hg]
  ring

/-- A block in normal form has at least one colour. -/
theorem card_pos (F : NormalForm A) : 0 < q :=
  Fin.pos (F.colour.symm (0, ⟨0, F.order_pos⟩, ⟨0, F.twins_pos⟩))

end NormalForm

/-- **A normal form passes the class tests at every purification** (Theorem 20.2):
if `A` has a normal form, every purification of its complex image, under any
embedding, passes the class tests. -/
theorem NormalForm.m1Pass_of_purification {q : ℕ} {A : Fin q → Fin q → Qbar} (F : NormalForm A)
    (ι : Qbar →+* ℂ) {B : Fin q → Fin q → ℂ} (h : IsPurification (fun x y => ι (A x y)) B) :
    M1Pass B := by
  have hA' : ∀ x y, ι (A x y) ≠ 0 := fun x y => (map_ne_zero _).mpr (F.entry_ne_zero x y)
  have hq := F.card_pos
  let T := h.backTransport hA'
  let FB := (F.map ι ι.injective).positiveForm (T := T)
  have hpos : ∀ k, ∃ r : ℚ, 0 < r ∧ FB.magnitude k = r := fun _ => ⟨_, T.positive _, rfl⟩
  have symmB : ∀ x y, B x y = B y x := fun x y =>
    congrFun (congrFun (transposeTable_eq_of_purification hA'
      (fun x y => by rw [F.entry_symm x y]) h) y) x
  obtain ⟨k, power⟩ := exists_liftPower B hq hq h.1 h.2.1
  exact FB.m1Pass hpos hq h.2.1 k power h.1 symmB

end SymPlGH.Paper
