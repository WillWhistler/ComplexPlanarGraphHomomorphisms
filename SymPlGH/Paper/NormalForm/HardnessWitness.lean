module

public import SymPlGH.Paper.NormalForm.HardnessOrdinary
public import SymPlGH.Paper.NormalForm.HardnessShoreMult
public import SymPlGH.Paper.NormalForm.TypesSheet

/-!
# The normal form of a passing ordinary run, and its run witness

Theorem 4.1 in ordinary mode, over the algebraic numbers. For a
zero-free symmetric table `A` of algebraic numbers, an embedding `ι` into `ℂ`
and a run on its complex image that passes, with a reduced ordinary
presentation `G` of its lift, the normal form over `ℂ` of `ordinaryComplexForm`
pulled back along `ι` is a normal form of `A` (`ordinaryRunForm`). Its Hadamard
factor is the core of `G` and its phases are the gauges of `G`, so the zero
sheet of `G` is a twinned expansion of its Hadamard factor. The power sum of
the zero sheet at the index `a` is the moment of `G` at the label `(a, 0)`,
which is `∑_k n_k θ_{(0,a,k)}^d` with `n_k` the number of copies of a colour
of twin number `k` in the lift. These multiplicities are admissible: at a
degree where the profile of `(0, a)` is not zero the residue is active, and
the moment is `θ_o^d ∑_{x' ~ o} ξ_{x'}^d M(l_{x'}) ≠ 0` since the multiplicities `M` of the
lift are admissible. So the run is a run witness of the form (`ordinaryRunWitness`), with the
constant `1`.

The same holds for every reduced ordinary presentation of a lift of a purification by
admissible multiplicities (`OrdinaryCopyLift`): `ordinaryRunFormWith` is its normal form, of
which `ordinaryRunForm` is the instance for the lift of a run, and
`ordinaryRunFormWithoutMagnitudes` the instance for the block without magnitudes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula
  SymPlGH.Paper.Choices
open scoped BigOperators

/-- A sum over the colours of a subtype, with a condition, as a sum over all
colours. -/
theorem sum_subtype_ite {X : Type} [Fintype X] (P Q : X → Prop) [DecidablePred P]
    [DecidablePred Q] (g : X → ℂ) :
    (∑ x : {x // P x}, if Q x.1 then g x.1 else 0) = ∑ x, if Q x ∧ P x then g x else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) (fun x => if Q x then g x else 0),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

section WitnessWith

variable {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  {B : Fin q → Fin q → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B)
  (L : OrdinaryCopyLift B) (hq : 0 < q) (G : GridPresentation L.table) (ord : G.IsOrdinary)
  (red : G.Reduced)

/-- One side of a normal form on the rows of a lift by admissible multiplicities. -/
def ordinaryShoreWith :
    ShoreForm (ordinaryShoreRunWith hA hP pass L hq G).word (ordinaryShoreRunWith hA hP pass L hq G).index
      (ordinaryShoreRunWith hA hP pass L hq G).μ (ordinaryShoreRunWith hA hP pass L hq G).θ :=
  Classical.choice (ordinaryShoreRunWith hA hP pass L hq G).nonempty_shoreForm

/-- The normal form over the algebraic numbers of a reduced ordinary presentation of a lift by
admissible multiplicities, for a given numbering `SF` of the rows as one side. -/
def ordinaryRunFormOf
    (SF : ShoreForm (ordinaryShoreRunWith hA hP pass L hq G).word
      (ordinaryShoreRunWith hA hP pass L hq G).index
      (ordinaryShoreRunWith hA hP pass L hq G).μ (ordinaryShoreRunWith hA hP pass L hq G).θ) :
    NormalForm A :=
  (ordinaryComplexFormWith hA hP pass L hq G ord red SF).pull
    (exists_preimage_of_isOfFinOrder ι) ι.injective

/-- **The normal form of a reduced ordinary presentation of a lift by admissible
multiplicities** (Lemma 25.6(i)), over the algebraic numbers, for every admissible copy map. -/
def ordinaryRunFormWith : NormalForm A :=
  ordinaryRunFormOf hA hP pass L hq G ord red (ordinaryShoreWith hA hP pass L hq G)

/-- One side of a normal form on the rows of a lift by admissible multiplicities, numbered with
the magnitude of the row `x₀` first. -/
def ordinaryShoreAt (x₀ : Fin q) :
    ShoreForm (ordinaryShoreRunWith hA hP pass L hq G).word
      (ordinaryShoreRunWith hA hP pass L hq G).index
      (ordinaryShoreRunWith hA hP pass L hq G).μ (ordinaryShoreRunWith hA hP pass L hq G).θ :=
  (ordinaryShoreRunWith hA hP pass L hq G).shoreFormAt x₀

/-- **The normal form of a reduced ordinary presentation of a lift by admissible
multiplicities with the magnitude of the row `x₀` first** (Lemma 25.6(i)); for a row of least
level its magnitudes are the images of the magnitudes of `B`
(`ordinaryRunFormAt_magnitude`). -/
def ordinaryRunFormAt (x₀ : Fin q) : NormalForm A :=
  ordinaryRunFormOf hA hP pass L hq G ord red (ordinaryShoreAt hA hP pass L hq G x₀)

/-- The number of copies in the lift of the colour of twin number `k`. -/
def ordinaryRunMultWith (k : Fin (ordinaryShoreWith hA hP pass L hq G).twins) : ℕ :=
  (ordinaryShoreRunWith hA hP pass L hq G).shoreMult (ordinaryShoreWith hA hP pass L hq G) k

/-- The lift multiplicities are admissible for the normal form of the run. -/
theorem ordinaryRunMult_admissibleWith :
    (ordinaryRunFormWith hA hP pass L hq G ord red).Admissible (ordinaryRunMultWith hA hP pass L hq G) := by
  have hroots := exists_preimage_of_isOfFinOrder ι
  have hc := (ordinaryShoreWith hA hP pass L hq G).magnitude_reduced.1
    (ordinaryComplexFormWith hA hP pass L hq G ord red (ordinaryShoreWith hA hP pass L hq G)).firstTwin
  refine ⟨(ordinaryShoreRunWith hA hP pass L hq G).shoreMult_pos (ordinaryShoreWith hA hP pass L hq G),
    fun k k' h => ?_, fun a d hprof => ?_⟩
  · apply (ordinaryShoreRunWith hA hP pass L hq G).shoreMult_eq (ordinaryShoreWith hA hP pass L hq G)
    have h' := congrArg ι h
    have e1 := (ordinaryComplexFormWith hA hP pass L hq G ord red
      (ordinaryShoreWith hA hP pass L hq G)).map_pullMagnitude
      hroots k
    have e2 := (ordinaryComplexFormWith hA hP pass L hq G ord red
      (ordinaryShoreWith hA hP pass L hq G)).map_pullMagnitude
      hroots k'
    have h'' : (ordinaryShoreWith hA hP pass L hq G).magnitude k /
          (ordinaryShoreWith hA hP pass L hq G).magnitude
            (ordinaryComplexFormWith hA hP pass L hq G ord red (ordinaryShoreWith hA hP pass L hq G)).firstTwin =
        (ordinaryShoreWith hA hP pass L hq G).magnitude k' /
          (ordinaryShoreWith hA hP pass L hq G).magnitude
            (ordinaryComplexFormWith hA hP pass L hq G ord red
              (ordinaryShoreWith hA hP pass L hq G)).firstTwin := by
      exact e1.symm.trans (h'.trans e2)
    exact hc.isUnit.div_left_inj.mp h''
  · intro hsum
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hprof
    have hr' := (ordinaryComplexFormWith hA hP pass L hq G ord red
      (ordinaryShoreWith hA hP pass L hq G)).map_pullProfile
      hroots ι.injective 0 a d r
    have hne : phaseProfile (ordinaryShoreWith hA hP pass L hq G).phase
      (ordinaryShoreWith hA hP pass L hq G).magnitude
        0 a d ≠ 0 := by
      intro h0
      apply hr
      apply ι.injective
      refine hr'.trans ((congrFun h0 _).trans ?_)
      simp
    apply (ordinaryShoreRunWith hA hP pass L hq G).sum_shoreMult_ne_zero
      (ordinaryShoreWith hA hP pass L hq G) a d hne
    have hsum' := congrArg ι hsum
    rw [map_zero, map_sum] at hsum'
    rw [← hsum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_natCast, map_pow]
    exact congrArg (fun z => (ordinaryRunMultWith hA hP pass L hq G k : ℂ) * z ^ d)
      ((ordinaryComplexFormWith hA hP pass L hq G ord red (ordinaryShoreWith hA hP pass L hq G)).map_pull_phase
        hroots ι.injective 0 a k).symm

/-- The zero sheet of the presentation as a twinned expansion of the Hadamard
factor of the normal form of the run. -/
def ordinaryZeroExpansionWith :
    TwinnedExpansion ((ordinaryRunFormWith hA hP pass L hq G ord red).hadamard.map ι)
      (G.ordinarySheet fun _ => false) where
  index i := (ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore i.1)
  index_surjective a := by
    obtain ⟨i, hc, hw⟩ := G.left_onto ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm a) fun _ => false
    refine ⟨⟨i, hw⟩, ?_⟩
    show (ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore i) = a
    rw [hc]
    exact Equiv.apply_symm_apply _ _
  scale := G.scale
  scale_ne_zero := G.scale_ne_zero
  phase i := G.leftPhase i.1
  phase_finOrder i := G.leftPhase_torsion i.1
  entry i j := by
    have hroots := exists_preimage_of_isOfFinOrder ι
    have hc := ord.1
    have hw := ord.2.1
    have hp := ord.2.2.1
    change L.table i.1 j.1 = _
    rw [G.entry, show G.rightCore j.1 = G.leftCore j.1 from congrFun hc _,
      show G.rightWord j.1 = G.leftWord j.1 from congrFun hw _,
      show G.rightPhase j.1 = G.leftPhase j.1 from congrFun hp _, i.2, j.2,
        wordFactor_self, mul_one]
    have e : (ordinaryRunFormWith hA hP pass L hq G ord red).hadamard.map ι
        ((ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore i.1))
        ((ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore j.1)) =
          G.core (G.leftCore i.1) (G.leftCore j.1) := by
      refine ((ordinaryComplexFormWith hA hP pass L hq G ord red
        (ordinaryShoreWith hA hP pass L hq G)).map_pull_hadamard
        hroots ι.injective ((ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore i.1))
        ((ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore j.1))).trans ?_
      exact congrArg₂ (ordinaryShoreRunWith hA hP pass L hq G).G.core
        ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm_apply_apply (G.leftCore i.1))
        ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm_apply_apply (G.leftCore j.1))
    rw [e]

/-- The power sums of the zero sheet are the weighted power sums of the twins
with the lift multiplicities. -/
theorem ordinaryZeroExpansion_powerSumWith (a) (d : ℕ) :
    (ordinaryZeroExpansionWith hA hP pass L hq G ord red).powerSum a d =
      1 * ι (∑ k, (ordinaryRunMultWith hA hP pass L hq G k : Qbar) *
        (ordinaryRunFormWith hA hP pass L hq G ord red).phase 0 a k ^ d) := by
  have hroots := exists_preimage_of_isOfFinOrder ι
  rw [one_mul, map_sum]
  have e : ∑ k, ι ((ordinaryRunMultWith hA hP pass L hq G k : Qbar) *
      (ordinaryRunFormWith hA hP pass L hq G ord red).phase 0 a k ^ d) =
      ∑ k, (ordinaryRunMultWith hA hP pass L hq G k : ℂ) *
        (ordinaryShoreWith hA hP pass L hq G).phase 0 a k ^ d := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_natCast, map_pow]
    exact congrArg (fun z => (ordinaryRunMultWith hA hP pass L hq G k : ℂ) * z ^ d)
      (NormalForm.map_pull_phase _ hroots ι.injective 0 a k)
  rw [e]
  have hs := (ordinaryShoreRunWith hA hP pass L hq G).sum_shoreMult (ordinaryShoreWith hA hP pass L hq G) a d
  change _ = ∑ k, ((ordinaryShoreRunWith hA hP pass L hq G).shoreMult
    (ordinaryShoreWith hA hP pass L hq G) k : ℂ) *
    (ordinaryShoreWith hA hP pass L hq G).phase 0 a k ^ d
  rw [hs]
  change _ = labelMoment G.leftCore G.leftWord G.leftPhase
    ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm a) (fun _ => false) d
  unfold TwinnedExpansion.powerSum labelMoment
  rw [Finset.sum_filter]
  classical
  have key := sum_subtype_ite (fun i => G.leftWord i = fun _ => false)
    (fun i => (ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore i) = a) (fun i => G.leftPhase i ^ d)
  refine Eq.trans ?_ (key.trans ?_)
  · convert rfl <;> rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  have this : ((ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore i) = a) ↔
      G.leftCore i = (ordinaryShoreRunWith hA hP pass L hq G).eC.symm a := (Equiv.eq_symm_apply _).symm
  by_cases hQ : (ordinaryShoreRunWith hA hP pass L hq G).eC (G.leftCore i) = a <;>
    by_cases hP : G.leftWord i = fun _ => false
  · rw [ite_eq_left ⟨hQ, hP⟩, ite_eq_left ⟨this.mp hQ, hP⟩]
  · rw [ite_eq_right (fun h => hP h.2), ite_eq_right (fun h => hP h.2)]
  · rw [ite_eq_right (fun h => hQ h.1), ite_eq_right (fun h => hQ (this.mpr h.1))]
  · rw [ite_eq_right (fun h => hQ h.1), ite_eq_right (fun h => hQ (this.mpr h.1))]

end WitnessWith

section Witness

variable {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  (R : OrdinaryRun fun x y => ι (A x y)) (pass : ProfileLaws R.B) (hq : 0 < q)
  (G : GridPresentation R.lift.table) (ord : G.IsOrdinary) (red : G.Reduced)

/-- One side of a normal form on the rows of a passing ordinary run. -/
def ordinaryShore :
    ShoreForm (ordinaryShoreRun hA R pass hq G).word (ordinaryShoreRun hA R pass hq G).index
      (ordinaryShoreRun hA R pass hq G).μ (ordinaryShoreRun hA R pass hq G).θ :=
  ordinaryShoreWith hA R.purification pass R.lift.toCopyLift hq G

/-- **The normal form of a passing ordinary run**, over the algebraic numbers. -/
def ordinaryRunForm : NormalForm A :=
  ordinaryRunFormWith hA R.purification pass R.lift.toCopyLift hq G ord red

/-- The number of copies in the lift of the colour of twin number `k`. -/
def ordinaryRunMult (k : Fin (ordinaryShore hA R pass hq G).twins) : ℕ :=
  ordinaryRunMultWith hA R.purification pass R.lift.toCopyLift hq G k

/-- The lift multiplicities are admissible for the normal form of the run. -/
theorem ordinaryRunMult_admissible :
    (ordinaryRunForm hA R pass hq G ord red).Admissible (ordinaryRunMult hA R pass hq G) :=
  ordinaryRunMult_admissibleWith hA R.purification pass R.lift.toCopyLift hq G ord red

/-- The zero sheet of the presentation as a twinned expansion of the Hadamard
factor of the normal form of the run. -/
def ordinaryZeroExpansion :
    TwinnedExpansion ((ordinaryRunForm hA R pass hq G ord red).hadamard.map ι)
      (G.ordinarySheet fun _ => false) :=
  ordinaryZeroExpansionWith hA R.purification pass R.lift.toCopyLift hq G ord red

/-- The power sums of the zero sheet are the weighted power sums of the twins
with the lift multiplicities. -/
theorem ordinaryZeroExpansion_powerSum (a) (d : ℕ) :
    (ordinaryZeroExpansion hA R pass hq G ord red).powerSum a d =
      1 * ι (∑ k, (ordinaryRunMult hA R pass hq G k : Qbar) *
        (ordinaryRunForm hA R pass hq G ord red).phase 0 a k ^ d) :=
  ordinaryZeroExpansion_powerSumWith hA R.purification pass R.lift.toCopyLift hq G ord red a d

end Witness

/-- **The normal form of a reduced ordinary presentation of the block without magnitudes**
(Lemma 25.6(i)): for admissible multiplicities `n_ρ` of a purification `B` satisfying the
profile laws, a reduced ordinary presentation of `symmetricWithoutMagnitudes B n` gives a normal
form of `A` with its data, its first twin a row of least level, so that its magnitudes and
scalar are the images of those of `B` and of the presentation
(`ordinaryRunFormWithoutMagnitudes_correspondence`). -/
def ordinaryRunFormWithoutMagnitudes {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ}
    (hA : ∀ x y, ι (A x y) ≠ 0) {B : Fin q → Fin q → ℂ}
    (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B) (hq : 0 < q)
    (ν : ℝ → ℕ) (adm : Magnitudes.Admissible B ν)
    (G : GridPresentation (Magnitudes.symmetricWithoutMagnitudes B ν)) (ord : G.IsOrdinary)
    (red : G.Reduced) : NormalForm A :=
  ordinaryRunFormAt hA hP pass (OrdinaryCopyLift.withoutMagnitudes hq hP.1 ν adm) hq
    (presentationOfEq (OrdinaryCopyLift.withoutMagnitudes_table hq hP.1 ν adm).symm G)
    (presentationOfEq_isOrdinary _ ord) (presentationOfEq_reduced _ red) (minRow B hq)

/-- **A passing ordinary run is a run witness of its normal form.** -/
def ordinaryRunWitness {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ}
    (hA : ∀ x y, ι (A x y) ≠ 0) (R : OrdinaryRun fun x y => ι (A x y)) (pass : M1Pass R.B)
    (hq : 0 < q) (G : GridPresentation R.lift.table) (ord : G.IsOrdinary) (red : G.Reduced) :
    (ordinaryRunForm hA R pass.2 hq G ord red).RunWitness ι where
  run := R
  pass := pass
  presentation := G
  ordinary := ord
  reduced := red
  word := fun _ => false
  mult := ordinaryRunMult hA R pass.2 hq G
  admissible := ordinaryRunMult_admissible hA R pass.2 hq G ord red
  expansion := ordinaryZeroExpansion hA R pass.2 hq G ord red
  moments d := ⟨1, one_ne_zero, fun a => ordinaryZeroExpansion_powerSum hA R pass.2 hq G ord red a d⟩

end SymPlGH.Paper
