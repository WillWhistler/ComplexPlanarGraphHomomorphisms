module

public import SymPlGH.Problem.Paid.PaidAdjointLabel
public import SymPlGH.Problem.Actual.ActualCrossAdjoint
public import SymPlGH.Problem.Source.SourceDomainProductWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# Joint payment of a dressed table and its adjoint

The original binary and one saturated multiplier give the
dressed interaction by a fixed parallel word. Its conjugate
and adjoint are adjoined in one further fixed extension. The
original oracle and its exact answer encoding stay the same.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation PlanarHom.ProductCompatibility
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- For a dressed cross table respecting the actual cross relations, there is an extension of the
    field and a matrix family containing the native table, the dressed cross table, its conjugate
    and its exact cross adjoint, with the corresponding shore policies, that still has a domain
    product query for the symmetric block presentation. -/
theorem exists_paidDressedCrossAdjoint
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N) :
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) (b : ℕ)
      (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (B : Fin b → Fin 2 → Fin 2 → Prop) (base forward conjugate reverse : Fin b),
      (∀ x, E.intoQbar (lift x) = F.intoQbar x) ∧
      M base = Matrix.of (fun x y => lift (D.nativeTable x y)) ∧ B base 0 1 ∧
      B forward 0 1 ∧ B conjugate 0 1 ∧ B reverse 1 0 ∧
      (∀ (x : Dom 0) (y : Dom 1), E.intoQbar (M forward x.val y.val) = D.dressedCrossTable N x y) ∧
      (∀ (x : Dom 0) (y : Dom 1), E.intoQbar (M conjugate x.val y.val) =
        SymPlGH.Statement.qbarConj (D.dressedCrossTable N x y)) ∧
      (∀ (x : Dom 0) (y : Dom 1), E.intoQbar (M reverse y.val x.val) =
        exactCrossAdjoint (D.dressedCrossTable N) y x) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
        B emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨a,roster,E,into,multiplier,embedRead,multiplierRead,⟨access⟩⟩ :=
    D.exists_actualCrossTorusPointQuery N relations
  let ForwardPolicy (s t : Fin 2) := s = 0 ∧ t = 1
  let M := appendOne (appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => into (D.nativeTable x y)))
    (fun i => Matrix.of (fun x y => into (D.actualBinaryValue (roster i).val x y)))) multiplier
  let B := appendOne (appendFamily sidePolicies (fun (_ : Fin a) => ForwardPolicy)) ForwardPolicy
  let m := 1+a+1
  let original : Fin m := ((0 : Fin 1).castAdd a).castAdd 1
  let multiply : Fin m := Fin.last (1+a)
  have rightRead : M multiply = multiplier := appendOne_aux _ _
  have leftRead : M original = Matrix.of (fun x y => into (D.nativeTable x y)) :=
    (appendOne_old _ _ _).trans (appendFamily_old _ _ _)
  have oldBase (s t : Fin 2) (h : ForwardPolicy s t) : B original s t := by
    obtain ⟨rfl,rfl⟩ := h
    change appendOne (appendFamily sidePolicies _) ForwardPolicy
      (((0 : Fin 1).castAdd a).castAdd 1) 0 1
    rw [appendOne_old, appendFamily_old]
    simp [sidePolicies, PlanarHom.TypedBipartiteContext.crossPolicy]
  have oldMult (s t : Fin 2) (h : ForwardPolicy s t) : B multiply s t := by
    change appendOne _ ForwardPolicy (Fin.last (1+a)) s t
    rw [appendOne_aux]
    exact h
  let word : Fin 2 → Fin m := ![original,multiply]
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  have legal (i : Fin 2) (s t : Fin 2) (h : ForwardPolicy s t) : B (word i) s t := by
    fin_cases i
    · exact oldBase s t h
    · exact oldMult s t h
  let payDressed := domainAppendSpecializedProductStructuredFiniteQuery E.planarHomBasis M U (fun _ => 1) Dom
    B emptyPolicies (fun i => M (word i)) word ForwardPolicy legal
    (fun _ _ _ => id) (by
      intro i
      apply hasProductMaps_of_compatible
      intro xs ys length nonzeroX nonzeroY equal
      exact equal) access
  let dressed : Matrix (Fin (l+r)) (Fin (l+r)) E.K := fun x y => ∏ i, M (word i) x y
  let M₁ := appendOne M dressed
  let B₁ := appendOne B ForwardPolicy
  let n := m+1
  let dressedLabel : Fin n := Fin.last m
  have dressedRead (x : Dom 0) (y : Dom 1) :
      E.intoQbar (dressed x.val y.val) = D.dressedCrossTable N x y := by
    change E.intoQbar (∏ i : Fin 2, M (word i) x.val y.val) =
      F.intoQbar (D.nativeTable x.val y.val) * (N (x,y) : Qbar)
    rw [Fin.prod_univ_two]
    change E.intoQbar (M original x.val y.val * M multiply x.val y.val) = _
    rw [map_mul,leftRead,rightRead,Matrix.of_apply,embedRead,multiplierRead]
  obtain ⟨G,lift,C,liftRead,conjRead,⟨accessG⟩⟩ :=
    exists_fixedFieldAdjointLabelQuery E M₁ U Dom B₁ emptyPolicies dressedLabel 0 payDressed
  let φ : F.K →ₐ[ℚ] G.K := lift.comp into
  let M₂ := appendOne (appendOne (fun i x y => lift (M₁ i x y)) C) Cᵀ
  let B₂ := appendOne (appendOne B₁ (B₁ dressedLabel)) (fun x y => B₁ dressedLabel y x)
  let keep (i : Fin n) : Fin (n+1+1) := (i.castAdd 1).castAdd 1
  let base := keep (original.castAdd 1)
  let fwd := keep dressedLabel
  let bar : Fin (n+1+1) := (Fin.last n).castAdd 1
  let adj : Fin (n+1+1) := Fin.last (n+1)
  have empty : (fun (i : Fin 0) x => lift (U i x)) = fun i : Fin 0 => i.elim0 := by
    funext i
    exact i.elim0
  have earlier (i : Fin n) : M₂ (keep i) = Matrix.of (fun x y => lift (M₁ i x y)) := by
    simp only [M₂,keep,appendOne_old]
    rfl
  have policyEarlier (i : Fin n) : B₂ (keep i) = B₁ i := by
    simp only [B₂,keep,appendOne_old]
  have onDressed : B₁ dressedLabel = ForwardPolicy := appendOne_aux _ _
  have forwardPlaced : B₁ dressedLabel 0 1 := by
    rw [onDressed]
    exact ⟨rfl,rfl⟩
  have onConjugate : B₂ bar = B₁ dressedLabel :=
    (appendOne_old _ _ _).trans (appendOne_aux _ _)
  have onAdjoint : B₂ adj = fun x y => B₁ dressedLabel y x := appendOne_aux _ _
  have barRead : M₂ bar = C := (appendOne_old _ _ _).trans (appendOne_aux _ _)
  have adjRead : M₂ adj = Cᵀ := appendOne_aux _ _
  have conjugated (x : Dom 0) (y : Dom 1) :
      G.intoQbar (C x.val y.val) = SymPlGH.Statement.qbarConj (D.dressedCrossTable N x y) := by
    rw [conjRead, show M₁ dressedLabel = dressed from appendOne_aux _ _, dressedRead]
  refine ⟨G,φ,_,M₂,B₂,base,fwd,bar,adj,fun x => (liftRead _).trans (embedRead x), ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show base = keep (original.castAdd 1) from rfl, earlier, show M₁ (original.castAdd 1) = M original
      from appendOne_old _ _ _, leftRead]
    rfl
  · rw [show base = keep (original.castAdd 1) from rfl,policyEarlier]
    exact oldBase 0 1 ⟨rfl,rfl⟩
  · rw [show fwd = keep dressedLabel from rfl,policyEarlier]
    exact forwardPlaced
  · rw [onConjugate]
    exact forwardPlaced
  · rw [onAdjoint]
    exact forwardPlaced
  · intro x y
    rw [show fwd = keep dressedLabel from rfl,earlier,Matrix.of_apply,liftRead,
      show M₁ dressedLabel = dressed from appendOne_aux _ _,dressedRead]
  · intro x y
    exact (congrArg (fun T : Matrix (Fin (l+r)) (Fin (l+r)) G.K => G.intoQbar (T x.val y.val))
      barRead).trans (conjugated x y)
  · intro x y
    rw [adjRead,Matrix.transpose_apply,conjugated]
    rfl
  · rw [empty] at accessG
    exact ⟨accessG⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
