module

public import SymPlGH.Problem.Paid.PaidDressedGridPhaseRoster
public import SymPlGH.Problem.Paid.PaidGridMomentReadouts

/-!
# The paid dressed-graph moment family

The complete component phase, native twin mask, and grid
equality join the same costed roster. The two moment labels
retain the original physical Gram for a subsequent probe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d e : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- S8.4 on the physical shore at a positive degree, with the
degree-specific character coefficients supplied by the moment law. -/
theorem exists_paidDressedGridMoments
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N C : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (gridRelations : D.RespectsActualCrossRelations C)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (left : Dom 0 → Cube e) (right : Dom 1 → Cube e)
    (leftOnto : Function.Surjective left) (rightOnto : Function.Surjective right)
    (κ : Fin e → ℂ) (regular : ∀ j, κ j ^ 2 ≠ 1) (scale : ℂ) (live : scale ≠ 0)
    (gridRead : ∀ x y, qbarComplexEmbedding (C (x,y) : Qbar) =
      scale * cubeCoordinateProduct κ (left x) (right y))
    (side : Bool) {A : Type} [Fintype A] {width : ℕ}
    (coord : Dom (crossCapRoot side) ≃ A × (Fin width × Cube e))
    (widthPositive : 0 < width) (readSite : ∀ x, (coord x).2.2 = gridShoreSite left right side x)
    (twinSites : ∀ x y, D.NativeTwins (crossCapRoot side) x y ↔
      (coord x).1 = (coord y).1 ∧ (coord x).2.2 = (coord y).2.2)
    (ω : Dom (crossCapRoot side) → ℂ) (unitPhase : ∀ x, ω x * star (ω x) = 1)
    (phase : ∀ x y, qbarComplexEmbedding (qbarComplexPhase (D.dressedGramOn N side x y)) =
      if (coord x).1 = (coord y).1 then ω x * star (ω y) else 0)
    (n : ℕ) (positive : 0 < n) (coef : A → ℂ) (h : A → Cube e)
    (law : ∀ a s, gridComponentMoment coord ω n a s = coef a * (character (h a) s : ℂ)) :
    let tag := crossCapRoot side
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) (b : ℕ) (L : ℝ)
      (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (U : Fin 2 → Fin (l+r) → E.K)
      (B : Fin b → Fin 2 → Fin 2 → Prop) (P : Fin 2 → Fin 2 → Prop)
      (base gram equal moment grid : Fin b),
      (∀ z, E.intoQbar (lift z) = F.intoQbar z) ∧
      M base = Matrix.of (fun x y => lift (D.nativeTable x y)) ∧ B base 0 1 ∧
      B gram tag tag ∧ B equal tag tag ∧ B moment tag tag ∧ B grid tag tag ∧
      0 < L ∧ (∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = L) ∧
      (∀ (x y : Dom tag), E.intoQbar (M gram x.val y.val) = D.dressedGramOn N side x y) ∧
      (∀ (x y : Dom tag), M equal x.val y.val = if (coord x).2.2 = (coord y).2.2 then 1 else 0) ∧
      (∀ x y : Dom tag, E.complexEmbedding (M moment x.val y.val) =
        if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
          (character (h (coord x).1) (coord x).2.2 : ℂ) * (character (h (coord x).1) (coord y).2.2 : ℂ) else 0) ∧
      (∀ x y : Dom tag, E.complexEmbedding (M grid x.val y.val) =
        (width : ℂ)^2 * (L : ℂ) * ∑ a ∈ Finset.univ.filter (fun a => coef a ≠ 0),
          (character (h a) (coord x).2.2 : ℂ) * (character (h a) (coord y).2.2 : ℂ)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B P
        SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  let tag := crossCapRoot side
  obtain ⟨E,lift,b,M,B,base,gram,powered,twin,equal,fieldRead,orig,baseTag,gramTag,poweredTag,twinTag,
      equalTag,gramRead,poweredRead,twinRead,equalRead,⟨paid⟩⟩ := D.exists_paidDressedGridPhaseRoster
    N C relations gridRelations reduced zeroFree left right leftOnto rightOnto κ regular scale live gridRead side n positive
  have readE (x y : Dom tag) : M equal x.val y.val = if (coord x).2.2 = (coord y).2.2 then 1 else 0 := by
    rw [equalRead,readSite,readSite]
  have readQ (x y : Dom tag) : E.complexEmbedding (M powered x.val y.val) =
      if (coord x).1 = (coord y).1 then (ω x * star (ω y)) ^ n else 0 := by
    change qbarComplexEmbedding (E.intoQbar (M powered x.val y.val)) = _
    rw [poweredRead,map_pow,phase]
    split_ifs <;> simp [zero_pow positive.ne']
  have readT (x y : Dom tag) : E.complexEmbedding (M twin x.val y.val) =
      if (coord x).1 = (coord y).1 ∧ (coord x).2.2 = (coord y).2.2 then (ω x * star (ω y)) ^ n else 0 := by
    change qbarComplexEmbedding (E.intoQbar (M twin x.val y.val)) = _
    rw [twinRead]
    by_cases same : (coord x).1 = (coord y).1 ∧ (coord x).2.2 = (coord y).2.2
    · rw [ite_eq_left same,ite_eq_left ((twinSites x y).mpr same),map_pow,phase,ite_eq_left same.1]
    · rw [ite_eq_right same,ite_eq_right (fun h => same ((twinSites x y).mp h)),map_zero]
  obtain ⟨M',U',B',P',L,liveL,mass,keep,_,hasMoment,hasGrid,momentRead,gridRead',⟨paid'⟩⟩ :=
    D.exists_paidGridMomentReadouts reduced zeroFree notHard E lift.toRingHom fieldRead M
      (fun i : Fin 0 => i.elim0) B emptyPolicies base twin powered equal tag orig baseTag
      twinTag poweredTag equalTag paid coord widthPositive ω n unitPhase
      (fun x y same => ((twinSites x y).mp same).1) readT readQ readE coef h law
  refine ⟨E,lift,_,L,M',U',B',P',base.castAdd 7,gram.castAdd 7,equal.castAdd 7,
    (Fin.last (b+4)).castAdd 2, Fin.last (b+6),fieldRead,(keep base).1.trans orig,?_,?_,?_,
    hasMoment,hasGrid,liveL,mass,?_,?_,momentRead,gridRead',⟨paid'⟩⟩
  · rwa [(keep base).2]
  · rwa [(keep gram).2]
  · rwa [(keep equal).2]
  · intro x y
    rw [(keep gram).1,gramRead]
  · intro x y
    rw [(keep equal).1,readE]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
