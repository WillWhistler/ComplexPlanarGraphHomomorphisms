module

public import SymPlGH.Problem.Odd.OddDerivativeCubeMixedQuadratic
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseOdd

/-!
# The discarded word on the whole odd character group
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.Core
open SymPlGH.TwoSorted.TwoPrimaryMarkLift
open scoped Classical BigOperators

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R} {O : TwoPrimaryOriginalBlock D}

set_option backward.isDefEq.respectTransparency false in
/-- The original word supplies the discarded odd phase in a single
tied cube. Its support is tested on the original retained section. -/
theorem easyMark_of_dephasedWholeOddWord {A L : Type*} [AddCommGroup A] [Fintype A] [Fintype L]
    (F : WholeWordOddFields O) (embed : P.field.K →+* ℂ)
    (wide : 1 < D.period.oddPart) (odd : Odd D.period.oddPart)
    (cardPrimes : ∀ p, p.Prime → p ∣ Nat.card A → p ∣ D.period.oddPart)
    (entryRoots : ∀ i j, P.block i j ^ D.period.fullPeriod = 1)
    (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod)
    (gauge : ∀ side i, O.gauge side i = 1)
    (left : Fin q ≃ AddChar A ℂ × L) (chart : Fin m ≃ A)
    (entry : ∀ i j, embed (P.block i j ^ D.period.twoPeriod) = (left i).1 (chart (D.discarded true j)))
    (word : List (Fin P.rightFields.length))
    (oddRoot : ∀ degree a, F.weight true word degree a = 0 ∨
      F.weight true word degree a ^ D.period.oddPart = 1)
    (coset : ∀ x : Fin n,
      let read (a : A) := embed (gradedProductTable P.rightFields word
        ((D.powered.onShore true).rowNumber.symm (chart.symm a,x)))
      (∀ a, read a = 0) ∨ ∃ shift : A, ∃ K : AddSubgroup A, ∀ a, read a ≠ 0 ↔ a-shift ∈ K)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite) :
    GroupCopyEasyMark (fun a : A => embed (F.weight true word (word.map R.right_grade).sum (chart.symm a))) := by
  let e := (D.powered.onShore true).rowNumber
  let d := (word.map R.right_grade).sum
  let f (a : A) := embed (F.weight true word d (chart.symm a))
  let v (x : Fin n) := D.projectedWordValue true word x
  change GroupCopyEasyMark f
  by_cases live : ∃ a, f a ≠ 0
  · obtain ⟨a₀,nonzero⟩ := live
    have hasWord : ¬ ∀ i, sourceWordValue P true word i = 0 := by
      intro empty
      exact nonzero (by simp only [f,F.weight_zero true word d empty,map_zero])
    have existsRetained : ∃ x, v x ≠ 0 := by
      by_contra! empty
      exact hasWord ((D.sourceWordTable_zero_iff true word).mpr (.inr empty))
    obtain ⟨first,firstLive⟩ := existsRetained
    have phaseOne (x : Fin n) : D.phase true x = 1 := by
      let i := e.symm (D.reference true,x)
      have read := O.gauge_projection true i
      rw [gauge,one_pow] at read
      exact read.symm
    have literal (i : Fin q) : gradedProductTable P.rightFields word i =
        F.weight true word d (D.discarded true i) * v (D.retained true i) := by
      have step := F.datum_eq true word d i (Nat.ModEq.refl d)
      rw [← shoreWordValue_right]
      have source_read : shoreWordValue P true word ⟨.inr i,rfl⟩ = sourceWordValue P true word i := rfl
      rw [source_read]
      rw [fullDatum,gauge,one_pow,mul_one,phaseOne,one_pow,mul_one] at step
      exact step
    have sectionRead (a : A) : embed (gradedProductTable P.rightFields word (e.symm (chart.symm a,first))) =
        f a * embed (v first) := by
      have moved := congrArg embed (literal (e.symm (chart.symm a,first)))
      simpa only [discarded,retained,e,Equiv.apply_symm_apply,map_mul,f] using moved
    have firstImage : embed (v first) ≠ 0 := (map_ne_zero embed).mpr firstLive
    obtain ⟨shift,K,support⟩ : ∃ shift : A, ∃ K : AddSubgroup A, ∀ a, f a ≠ 0 ↔ a-shift ∈ K := by
      rcases coset first with empty | ⟨shift,K,read⟩
      · exact False.elim (mul_ne_zero nonzero firstImage ((sectionRead a₀).symm.trans (empty a₀)))
      · refine ⟨shift,K,fun a => ?_⟩
        have atA := read a
        change embed (gradedProductTable P.rightFields word (e.symm (chart.symm a,first))) ≠ 0 ↔ _ at atA
        rw [sectionRead,mul_ne_zero_iff] at atA
        exact ((and_iff_left firstImage).symm.trans atA)
    have rootAt (a : A) (ha : f a ≠ 0) : f a ^ D.period.oddPart = 1 := by
      change embed (F.weight true word d (chart.symm a)) ^ D.period.oddPart = 1
      rw [← map_pow,(oddRoot d (chart.symm a)).resolve_left (fun z => ha (by simp only [f,z,map_zero])),map_one]
    have scalar : f shift ≠ 0 := (support shift).mpr (by rw [sub_self]; exact K.zero_mem)
    have off (a : A) (outside : a-shift ∉ K) : f a = 0 :=
      not_ne_iff.mp (fun nz => outside ((support a).mp nz))
    have normalized (a : K) : ‖f (shift+a.val) / f shift‖ = 1 := by
      have point : f (shift+a.val) ≠ 0 := (support _).mpr (by
        simpa only [add_sub_cancel_left] using a.property)
      rw [norm_div,Complex.norm_eq_one_of_pow_eq_one (rootAt _ point) (by omega),
        Complex.norm_eq_one_of_pow_eq_one (rootAt _ scalar) (by omega),div_one]
    obtain ⟨exponent,positive,_,kill,keep⟩ := D.period.exists_positive_oddPower
    obtain ⟨multiplier,exponentRead⟩ := kill
    let S : Finset (Fin n) := Finset.univ.filter (fun x => v x ≠ 0)
    let g (x : Fin n) : ℂ := if x ∈ S then 1 else 0
    have atOdd (a : Fin m) : embed (F.weight true word d a) ^ exponent = embed (F.weight true word d a) := by
      rcases oddRoot d a with zero | root
      · simp only [zero,map_zero,zero_pow positive.ne']
      · rw [← map_pow,pow_eq_pow_of_modEq keep root,pow_one]
    have atEven (x : Fin n) : embed (v x) ^ exponent = g x := by
      have rootOrZero (tail : List (Fin P.rightFields.length)) :
          D.projectedWordValue true tail x = 0 ∨ D.projectedWordValue true tail x ^ D.period.twoPeriod = 1 := by
        induction tail with
        | nil => exact Or.inr (one_pow _)
        | cons mark tail ih =>
          exact rootOrZeroValues_mul _ (D.projectedField_rootOrZero roots true mark x) ih
      have rootsV : v x = 0 ∨ v x ^ D.period.twoPeriod = 1 := rootOrZero word
      rcases rootsV with zero | root
      · rw [show g x = 0 from ite_eq_right (by simp [S,zero]),zero,map_zero,zero_pow positive.ne']
      · have nz : v x ≠ 0 := by
          intro z
          rw [z,zero_pow D.period.twoPeriod_pos.ne'] at root
          exact zero_ne_one root
        have mem : x ∈ S := by simp [S,nz]
        rw [show g x = 1 from ite_eq_left mem,← map_pow,exponentRead,pow_mul,root,one_pow,map_one]
    obtain ⟨units,bound,total⟩ := exists_oddUnitTriple D.period.oddPart odd wide (multiplier * d)
    have automorphism (i : StarCube.Axis) : (Nat.card A).Coprime (units i) := by
      by_contra fails
      obtain ⟨p,prime,inCard,inUnit⟩ := Nat.Prime.not_coprime_iff_dvd.mp fails
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,inUnit,cardPrimes p prime inCard⟩) (bound i).2.2
    let chartWithUnit : Fin m ≃ A × Unit := chart.trans (Equiv.prodPUnit A).symm
    have sourceRoots (mark : Fin P.rightFields.length) (j : Fin q) :
        P.rightFields.get mark j = 0 ∨ P.rightFields.get mark j ^ D.period.fullPeriod = 1 :=
      roots true mark ⟨.inr j,rfl⟩
    have datum (j : Fin q) :
        (embed (gradedProductTable P.rightFields word j) * (1 : ℂ)^d) ^ (D.period.twoPeriod*multiplier) =
          (f (chartWithUnit (D.discarded true j)).1 * (1 : ℂ)) * g (D.retained true j) := by
      rw [literal,map_mul,one_pow,mul_one,← exponentRead,mul_pow,atOdd,atEven,mul_one]
      simp only [f,chartWithUnit,Equiv.trans_apply,Equiv.prodPUnit_symm_apply,Equiv.symm_apply_apply]
    exact Or.inr (quadraticOnCoset_of_oddUnitBundles D wide D.period.twoPeriod_pos rfl
      embed entryRoots sourceRoots left chartWithUnit (fun _ => 1) (fun _ => 1)
      (fun _ => one_pow _) (fun _ => one_pow _)
      (by
        intro i j
        simpa only [one_pow,one_mul,chartWithUnit,Equiv.trans_apply,Equiv.prodPUnit_symm_apply] using entry i j)
      word multiplier d (Nat.ModEq.refl d)
      units (fun i => (bound i).2.1) automorphism total
      f (fun _ => 1) g S (fun x hx => by simp only [g,ite_eq_left hx,norm_one])
      (fun x hx => ite_eq_right hx) ⟨first,by simp [S,firstLive]⟩
      (by simp) datum K shift scalar off normalized finite)
  · exact Or.inl (funext fun a => not_ne_iff.mp (fun nz => live ⟨a,nz⟩))

end SymPlGH.TwoSorted.DerivativeCube.Tied
