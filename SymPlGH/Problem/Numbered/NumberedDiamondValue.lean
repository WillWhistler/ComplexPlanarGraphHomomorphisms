module

public import SymPlGH.Problem.Numbered.NumberedDiamondTyping
public import PlanarHom.TypedGadgetAppendColoredReduction
public import PlanarHom.FixedGadgetNetworkSemantics

/-!
# Exact contraction of the numbered opposite-diamond code

The two new private colours are summed against the four arm
products and the two newly written shore labels. All old edge
and mark factors are read at the original colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open scoped BigOperators

variable {C K : Type} [CommSemiring K] {m : ℕ}

private def halfTemplate (period : ℕ) (shore : Fin 2) (p : ℕ)
    (es : List (ℕ × ℕ × ℕ)) (us : List (ℕ × ℕ)) : Template :=
  ⟨2,2+p,numberedDiamondArms period ++ es.map shiftDiamondEdge,
    [(2,m+shore.val),(3,m+shore.val)] ++ us.map shiftDiamondMark⟩

/-- The product of the four arm weights at fixed centre colours. -/
def numberedDiamondArmWeight (period : ℕ) (A : Matrix C C K) (x y a b : C) : K :=
  A a x * A b x ^ (period-1) * A a y ^ (period-1) * A b y

private theorem half_factor {b : ℕ} (period : ℕ) (shore : Fin 2) (p : ℕ)
    (es : List (ℕ × ℕ × ℕ)) (us : List (ℕ × ℕ))
    (valid : (Template.mk 2 p es us).code.Valid (b+1) (m+2))
    (M : Fin (b+1) → Matrix C C K) (U : Fin (m+2) → C → K)
    (τ σ : Fin 2 → C) (η : Fin p → C) :
    factor (halfTemplate (m := m) period shore p es us).code M U
      (mergeColor τ (mergeColor σ η)) =
    (numberedDiamondArmWeight period (M 0) (τ 0) (τ 1) (σ 0) (σ 1) *
      U (Fin.natAdd m shore) (σ 0) * U (Fin.natAdd m shore) (σ 1)) *
      factor (Template.mk 2 p es us).code M U (mergeColor σ η) := by
  let old := mergeColor σ η
  let new := mergeColor τ old
  have shifted (v : Fin (2+p)) (h : v.val+2 < 2+(2+p)) : new ⟨v.val+2,h⟩ = old v := by
    rw [show (⟨v.val+2,h⟩ : Fin (2+(2+p))) = Fin.natAdd 2 v from Fin.ext (Nat.add_comm _ _)]
    exact mergeColor_right τ old v
  have arms (a c : Fin 2) : binaryValue (2+(2+p)) (b+1) M new (a.val+2,c.val,0) = M 0 (σ a) (τ c) := by
    have ha : a.val+2 < 2+(2+p) := by have := a.isLt; omega
    have hb : c.val < 2+(2+p) := by have := c.isLt; omega
    rw [binaryValue,dite_eq_left ⟨ha,hb,Nat.zero_lt_succ b⟩]
    exact congrArg₂ (M 0) ((shifted (Fin.castAdd p a) ha).trans (mergeColor_left σ η a))
      (mergeColor_left τ old c)
  have newMark (a : Fin 2) : unaryValue (2+(2+p)) (m+2) U new (a.val+2,m+shore.val) =
      U (Fin.natAdd m shore) (σ a) := by
    have ha : a.val+2 < 2+(2+p) := by have := a.isLt; omega
    have label : m+shore.val < m+2 := Nat.add_lt_add_left shore.isLt m
    rw [unaryValue,dite_eq_left ⟨ha,label⟩]
    exact congrArg (U (Fin.natAdd m shore))
      ((shifted (Fin.castAdd p a) ha).trans (mergeColor_left σ η a))
  have oldEdges : (es.map shiftDiamondEdge).map (binaryValue (2+(2+p)) (b+1) M new) =
      es.map (binaryValue (2+p) (b+1) M old) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e mem
    obtain ⟨ha,hb,hl⟩ := valid.1 e mem
    have ha' : e.1+2 < 2+(2+p) := by change e.1 < 2+p at ha; omega
    have hb' : e.2.1+2 < 2+(2+p) := by change e.2.1 < 2+p at hb; omega
    change binaryValue _ _ M new (e.1+2,e.2.1+2,e.2.2) = binaryValue _ _ M old e
    rw [binaryValue,dite_eq_left ⟨ha',hb',hl⟩,binaryValue,dite_eq_left ⟨ha,hb,hl⟩]
    exact congrArg₂ (M ⟨e.2.2,hl⟩) (shifted ⟨e.1,ha⟩ ha') (shifted ⟨e.2.1,hb⟩ hb')
  have oldMarks : (us.map shiftDiamondMark).map (unaryValue (2+(2+p)) (m+2) U new) =
      us.map (unaryValue (2+p) (m+2) U old) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u mem
    obtain ⟨ha,hl⟩ := valid.2 u mem
    have ha' : u.1+2 < 2+(2+p) := by change u.1 < 2+p at ha; omega
    change unaryValue _ _ U new (u.1+2,u.2) = unaryValue _ _ U old u
    rw [unaryValue,dite_eq_left ⟨ha',hl⟩,unaryValue,dite_eq_left ⟨ha,hl⟩]
    exact congrArg (U ⟨u.2,hl⟩) (shifted ⟨u.1,ha⟩ ha')
  have readArms : ((numberedDiamondArms period).map (binaryValue (2+(2+p)) (b+1) M new)).prod =
      numberedDiamondArmWeight period (M 0) (τ 0) (τ 1) (σ 0) (σ 1) := by
    have a₀₀ : binaryValue (2+(2+p)) (b+1) M new (2,0,0) = M 0 (σ 0) (τ 0) := arms 0 0
    have a₁₀ : binaryValue (2+(2+p)) (b+1) M new (3,0,0) = M 0 (σ 1) (τ 0) := arms 1 0
    have a₀₁ : binaryValue (2+(2+p)) (b+1) M new (2,1,0) = M 0 (σ 0) (τ 1) := arms 0 1
    have a₁₁ : binaryValue (2+(2+p)) (b+1) M new (3,1,0) = M 0 (σ 1) (τ 1) := arms 1 1
    simp only [numberedDiamondArms,List.map_append,List.map_cons,List.map_nil,List.map_replicate,
      List.prod_append,List.prod_cons,List.prod_nil,List.prod_replicate,a₀₀,a₁₀,a₀₁,a₁₁,mul_one,numberedDiamondArmWeight]
  have readMarks : ([(2,m+shore.val),(3,m+shore.val)].map (unaryValue (2+(2+p)) (m+2) U new)).prod =
      U (Fin.natAdd m shore) (σ 0) * U (Fin.natAdd m shore) (σ 1) := by
    have a₀ : unaryValue (2+(2+p)) (m+2) U new (2,m+shore.val) = U (Fin.natAdd m shore) (σ 0) := newMark 0
    have a₁ : unaryValue (2+(2+p)) (m+2) U new (3,m+shore.val) = U (Fin.natAdd m shore) (σ 1) := newMark 1
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,a₀,a₁,mul_one]
  change (((numberedDiamondArms period ++ es.map shiftDiamondEdge).map (binaryValue (2+(2+p)) (b+1) M new)).prod) *
      ((([(2,m+shore.val),(3,m+shore.val)] ++ us.map shiftDiamondMark).map
        (unaryValue (2+(2+p)) (m+2) U new)).prod) = _
  simp only [List.map_append,List.prod_append,readArms,readMarks,oldEdges,oldMarks]
  change _ = _ * ((es.map (binaryValue (2+p) (b+1) M old)).prod * (us.map (unaryValue (2+p) (m+2) U old)).prod)
  ac_rfl

/-- The emitted numeric word evaluates as the original chord
contracted against the four arm weights and two domain labels. -/
theorem numberedOppositeDiamond_interaction_palette [Fintype C] {b : ℕ}
    (period : ℕ) (shore : Fin 2) (t : Template) (boundary : t.boundary = 2)
    (valid : t.code.Valid (b+1) (m+2)) (M : Fin (b+1) → Matrix C C K) (U : Fin (m+2) → C → K) (x y : C) :
    templateInteraction (twoPortTemplate (numberedOppositeDiamond period m shore t.code))
      M U x y =
    ∑ a : C, ∑ b : C, numberedDiamondArmWeight period (M 0) x y a b * U (Fin.natAdd m shore) a * U (Fin.natAdd m shore) b *
      templateInteraction t M U a b := by
  obtain ⟨k,p,es,us⟩ := t
  change k = 2 at boundary
  subst k
  let t : Template := ⟨2,p,es,us⟩
  let u := halfTemplate (m := m) period shore p es us
  have shape : twoPortTemplate (numberedOppositeDiamond period m shore t.code) = u := by
    change Template.mk 2 ((2+p)+2-2) _ _ = Template.mk 2 (2+p) _ _
    rw [Nat.add_sub_cancel]
    rfl
  rw [shape]
  unfold templateInteraction templateSignature
  let τ : Fin 2 → C := fun i => if i.val = 0 then x else y
  change (∑ η : Fin (2+p) → C, factor u.code M U (mergeColor τ η)) = _
  rw [sum_mergeColor]
  change (∑ σ : Fin 2 → C, ∑ η : Fin p → C,
    factor (halfTemplate (m := m) period shore p es us).code
      M U (mergeColor τ (mergeColor σ η))) = _
  simp only [half_factor period shore p es us valid,← Finset.mul_sum]
  rw [← Fintype.sum_equiv (finTwoArrowEquiv C).symm _ _ (fun _ => rfl),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have pins : (finTwoArrowEquiv C).symm (a,b) = (fun i : Fin 2 => if i.val = 0 then a else b) := by
    funext i
    fin_cases i <;> rfl
  rw [pins]
  rfl

end SymPlGH.TwoSorted
