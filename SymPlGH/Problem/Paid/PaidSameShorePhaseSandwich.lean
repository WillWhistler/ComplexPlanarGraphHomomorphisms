module

public import SymPlGH.Problem.TypedCrossCapValue
public import SymPlGH.Problem.Source.SourceTypedEntryProducts

@[expose] public section

attribute [local simp] Function.swap

/-!
# A paid same-shore phase sandwich

Two independently oriented pendant caps append two unary tables.
Using each cap as an exposed table on its own endpoint and
placing the supplied interaction between them gives the sandwich.
The complete original typed palette stays available.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.TypedPendant
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K] {q b u dt : ℕ}

private theorem same_shore_cap_value
    (M : Fin b → Matrix (Fin q) (Fin q) K) (D : Fin dt → Set (Fin q))
    (selected : Fin b) (tag : Fin dt) (incoming : Bool) (x : Fin q) :
    rootedDomainUnary (crossCapGraph incoming) (fun _ => selected) (fun _ => tag) M D x =
      ∑ y : D tag, cond incoming (M selected y.val x) (M selected x y.val) := by
  let table (y : Fin q) := cond incoming (M selected y x) (M selected x y)
  calc
    _ = ∑ y : Fin q, indicator (D tag) y * table y := by
      unfold rootedDomainUnary
      apply Finset.sum_equiv (Equiv.funUnique (Fin 1) (Fin q))
      · simp
      · intro η _
        cases incoming <;> simp [crossCapGraph, RootedGraph.singlePendant, MultiGraph.reverse, table]
    _ = _ := by rw [sum_indicator_domain]

variable [Algebra ℚ K] {dimension : ℕ} {Q W : Type}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

private def sameShoreCapPayment
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (P : Fin u → Fin dt → Prop)
    (selected : Fin b) (tag : Fin dt) [Nonempty (D tag)] (placed : B selected tag tag)
    (paid : DomainProductQuery basis M U (fun _ => 1) D B P qbits wbits oracle)
    (incoming : Bool) :
    let cap (x : Fin q) := ∑ y : D tag, cond incoming (M selected y.val x) (M selected x y.val)
    DomainProductQuery basis (appendOne M (fun x _ => cap x)) (appendOne U cap)
      (fun _ => 1) D (appendOne B (fun x y => x = tag ∧ y = tag)) (appendOne P (· = tag))
      qbits wbits oracle := by
  have endpoint (v : Unit ⊕ Fin 1) : Sum.elim (fun _ => tag) (fun _ => tag) v = tag := by
    cases v <;> rfl
  have cost := rootedDomainUnaryAppendStructuredFiniteQuery basis
    (crossCapGraph incoming) (fun _ => selected) (fun _ => tag) (crossCapGraph_planar incoming)
    M U D B P tag (fun edge => by (first | rw [endpoint,endpoint] | (rw [endpoint]; dsimp only; rw [endpoint])); exact placed) paid
  have read : rootedDomainUnary (crossCapGraph incoming) (fun _ => selected) (fun _ => tag) M D =
      fun x => ∑ y : D tag, cond incoming (M selected y.val x) (M selected x y.val) :=
    funext (same_shore_cap_value M D selected tag incoming)
  rw [read] at cost
  exact cost

set_option backward.isDefEq.respectTransparency false in
/-- With the twin and component phase powers paid on the same
shore, append both phase caps and the supported sandwich on that
shore using fixed typed planar substitutions. -/
theorem exists_paidSameShorePhaseSandwich
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (P : Fin u → Fin dt → Prop)
    (twin component : Fin b) (tag : Fin dt) [Nonempty (D tag)]
    (twinPlaced : B twin tag tag) (componentPlaced : B component tag tag)
    (paid : DomainProductQuery basis M U (fun _ => 1) D B P qbits wbits oracle) :
    ∃ (M' : Fin (b+5) → Matrix (Fin q) (Fin q) K) (U' : Fin (u+2) → Fin q → K)
      (B' : Fin (b+5) → Fin dt → Fin dt → Prop) (P' : Fin (u+2) → Fin dt → Prop),
      (∀ i : Fin b, M' (i.castAdd 5) = M i ∧ B' (i.castAdd 5) = B i) ∧
      (∀ i : Fin u, U' (i.castAdd 2) = U i ∧ P' (i.castAdd 2) = P i) ∧
      P' ((Fin.last u).castAdd 1) tag ∧ P' (Fin.last (u+1)) tag ∧ B' (Fin.last (b+4)) tag tag ∧
      (∀ x, U' ((Fin.last u).castAdd 1) x = ∑ y : D tag, M twin y.val x) ∧
      (∀ x, U' (Fin.last (u+1)) x = ∑ y : D tag, M twin x y.val) ∧
      (∀ x y, M' (Fin.last (b+4)) x y =
        (∑ z : D tag, M twin z.val x) * M component x y * (∑ z : D tag, M twin y z.val)) ∧
      Nonempty (DomainProductQuery basis M' U' (fun _ => 1) D B' P' qbits wbits oracle) := by
  let S (x y : Fin dt) := x = tag ∧ y = tag
  let L (x : Fin q) := ∑ y : D tag, M twin y.val x
  let R (x : Fin q) := ∑ y : D tag, M twin x y.val
  let LC : Matrix (Fin q) (Fin q) K := fun x _ => L x
  let RC : Matrix (Fin q) (Fin q) K := fun x _ => R x
  let M₁ := appendOne M LC
  let B₁ := appendOne B S
  let U₁ := appendOne U L
  let P₁ := appendOne P (· = tag)
  let payL := sameShoreCapPayment basis M U D B P twin tag twinPlaced paid true
  have twinOld : M₁ (twin.castAdd 1) = M twin := appendOne_old _ _ _
  have allowed : B₁ (twin.castAdd 1) tag tag := by
    simpa only [B₁,appendOne_old] using twinPlaced
  let payR := sameShoreCapPayment basis M₁ U₁ D B₁ P₁ (twin.castAdd 1) tag allowed payL false
  have readR : (fun x : Fin q => ∑ y : D tag, cond false
      (M₁ (twin.castAdd 1) y.val x) (M₁ (twin.castAdd 1) x y.val)) = R := by
    funext x
    simp only [Bool.cond_false,twinOld,R]
  rw [readR] at payR
  let M₂ := appendOne M₁ RC
  let B₂ := appendOne B₁ S
  let U₂ := appendOne U₁ R
  let P₂ := appendOne P₁ (· = tag)
  let r := Fin.last (b+1)
  let rT := Fin.last (b+2)
  let M₃ := appendOne M₂ RCᵀ
  let B₃ := appendOne B₂ S
  have rev := transposeAppendStructuredFiniteQuery basis M₂ U₂ D B₂ P₂ r tag
  have rRead : M₂ r = RC := appendOne_aux _ _
  have rTag : B₂ r = S := appendOne_aux _ _
  rw [rRead, rTag, show (fun x y => S y x) = S from funext (fun x => funext (fun y => propext and_comm))] at rev
  let payT := payR.comp rev
  let left := (((Fin.last b).castAdd 1).castAdd 1 : Fin (b+3))
  let center := (((component.castAdd 1).castAdd 1).castAdd 1 : Fin (b+3))
  have leftRead : M₃ left = LC := by simp only [M₃,M₂,M₁,left,appendOne_aux,appendOne_old]
  have middleRead : M₃ center = M component := by
    simp only [M₃,M₂,M₁,center,appendOne_old]
  have leftPos : B₃ left tag tag := by simp [B₃,B₂,B₁,left,S,appendOne_aux,appendOne_old]
  have middlePos : B₃ center tag tag := by
    simpa only [B₃,B₂,B₁,center,appendOne_old] using componentPlaced
  let mid : Matrix (Fin q) (Fin q) K := fun x y => L x * M component x y
  let next := Fin.last (b+3)
  let M₄ := appendOne M₃ mid
  let B₄ := appendOne B₃ S
  have pair := SymPlGH.TypedIncidence.appendParallelProductStructuredFiniteQuery
    basis M₃ U₂ D B₃ P₂ S left center (by rintro x y ⟨rfl,rfl⟩; exact ⟨leftPos,middlePos⟩)
  rw [leftRead,middleRead] at pair
  let payMid := payT.comp pair
  have midRead : M₄ next = mid := appendOne_aux _ _
  have rightRead : M₄ (rT.castAdd 1) = RCᵀ := by simp only [M₄,M₃,rT,appendOne_aux,appendOne_old]
  have midPos : B₄ next tag tag := by simp [B₄,next,S,appendOne_aux]
  have rightPos : B₄ (rT.castAdd 1) tag tag := by simp [B₄,B₃,rT,S,appendOne_aux,appendOne_old]
  let final : Matrix (Fin q) (Fin q) K := fun x y => mid x y * R y
  let M₅ := appendOne M₄ final
  let B₅ := appendOne B₄ S
  have last := SymPlGH.TypedIncidence.appendParallelProductStructuredFiniteQuery
    basis M₄ U₂ D B₄ P₂ S next (rT.castAdd 1) (by rintro x y ⟨rfl,rfl⟩; exact ⟨midPos,rightPos⟩)
  rw [midRead,rightRead] at last
  refine ⟨M₅,U₂,B₅,P₂,?_,?_,?_,?_,?_,?_,?_,?_,⟨payMid.comp last⟩⟩
  · intro i
    have cast : i.castAdd 5 = ((((i.castAdd 1).castAdd 1).castAdd 1).castAdd 1).castAdd 1 := rfl
    simp only [cast,M₅,M₄,M₃,M₂,M₁,B₅,B₄,B₃,B₂,B₁,appendOne_old,and_self]
  · intro i
    have cast : i.castAdd 2 = (i.castAdd 1).castAdd 1 := rfl
    simp only [cast,U₂,U₁,P₂,P₁,appendOne_old,and_self]
  · simp [P₂,P₁,appendOne_aux,appendOne_old]
  · simp [P₂,appendOne_aux]
  · simp [B₅,S,appendOne_aux]
  · intro x
    simp only [U₂,U₁,appendOne_old,appendOne_aux,L]
  · intro x
    simp only [U₂,appendOne_aux,R]
  · intro x y
    simp only [M₅,appendOne_aux,final,mid,L,R]

end SymPlGH.TwoSorted
