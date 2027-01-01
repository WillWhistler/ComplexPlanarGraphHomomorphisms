module

public import SymPlGH.Problem.Actual.ActualGridMomentSandwich
public import SymPlGH.Problem.Paid.PaidCommonPositiveGridChart
public import SymPlGH.Problem.Tied.TiedGridScalar

/-!
# The tied forms needed for the grid moments

A positive series sandwich reads the original moment mixture in
the modulus probe's cube chart. Membership in the actual graph
closure fixes the tie groups. Undoing the sandwich preserves those
ties, and the occupied groups absorb the known scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (IsTuringHard publicInputBits value)
open PlanarHom.Boolean (Cube tensor tensor_pos tensor_symm tensor_diag)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH
open scoped Classical BigOperators Matrix

variable {d q b u dt n hostSize : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The physical moment mixture and its strict modulus probe share
a tied cube chart. Every positive parameter vector constant on
those ties is in the actual grid closure. -/
theorem exists_actualGridTiedForms_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostSize) (notHard : ¬ IsTuringHard host)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (projection : D tag → Cube d) (width : ℕ) (positiveWidth : 0 < width)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (Y : Fin n → Matrix (Cube d) (Cube d) F.K)
    (read : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (projection x) (projection y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding (value host))
    (Pr S : Matrix (Cube d) (Cube d) F.K)
    (actualPr : PlanarBinaryGraphValue (Set.range Y) Pr) (actualS : PlanarBinaryGraphValue (Set.range Y) S)
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (scale : ℝ) (scalePositive : 0 < scale)
    (probeRead : ∀ x y, F.complexEmbedding (Pr x y) = (scale * tensor ρ x y : ℝ))
    {A : Type} (active : Finset A) (nonempty : active.Nonempty)
    (mass : A → ℝ) (massPositive : ∀ i ∈ active, 0 < mass i) (h : A → Cube d)
    (momentRead : ∀ x y, F.complexEmbedding (S x y) = (realGridCharacterMixture active mass h x y : ℂ))
    (coordinate : Fin d) :
    ∃ (a : ℕ) (group : Fin d → Fin a) (r : Fin a → ℝ) (sa sb : Fin a → ℂ),
      ρ = r ∘ group ∧
      (∀ x y, F.complexEmbedding (S x y) = tiedGridMatrix group sa sb x y) ∧
      ∀ v : Fin d → ℝ, (∀ i, 0 < v i) → (∀ i j, group i = group j → v i = v j) →
        (fun p : Cube d × Cube d => (tensor v p.1 p.2 : ℂ)) ∈
          polynomialClosure (embeddedGridActualCoordinates F Y) := by
  obtain ⟨R,Z,m,diag,actualR,actualZ,readR,_,diagPositive,constant,positive,readZ⟩ :=
    exists_actualGridMomentSeriesSandwich F Y Pr S actualPr actualS ρ strict scale scalePositive
      probeRead active nonempty mass massPositive h momentRead
  let X : Matrix (Cube d) (Cube d) ℝ := fun x y =>
    gridMomentSeriesSandwich ρ active mass h m x y / diag
  obtain ⟨τ,τPos,xRead⟩ := exists_commonPositiveGridTensor_of_notHard host notHard F M U
    D B T labels tag placed projection width positiveWidth fibres Y read paid R Z actualR actualZ ρ strict readR
    X readZ
    (fun x y => by simp only [X,gridMomentSeriesSandwich_symmetric ρ active mass h m x y])
    (fun x y => div_pos (positive x y) diagPositive)
    (fun x => by simp only [X,constant,div_self diagPositive.ne'])
  obtain ⟨a,group,tieρ,probeSpace⟩ := exists_ties_for_strictActualGridProbe F Y Pr actualPr scale
    scalePositive ρ strict probeRead
  have belongsτ : (fun p : Cube d × Cube d => (tensor τ p.1 p.2 : ℂ)) ∈
      polynomialClosure (embeddedGridActualCoordinates F Y) := by
    apply subset_polynomialClosure
    refine ⟨fun p => Z p.1 p.2,⟨⟨Z,actualZ⟩,rfl⟩,?_⟩
    funext p
    exact (readZ p.1 p.2).trans (congrArg Complex.ofReal (xRead p.1 p.2))
  have tieτ := (probeSpace τ τPos).mp belongsτ
  obtain ⟨r,formR⟩ := (Function.factorsThrough_iff ρ).mp (fun {i j} eq => tieρ i j eq)
  obtain ⟨t,formT⟩ := (Function.factorsThrough_iff τ).mp (fun {i j} eq => tieτ i j eq)
  have reading : let R' := tiedGridMatrix group 1 r
      R' ^ m * (realGridCharacterMixture active mass h ⊙ R') * R' ^ m =
        diag • tiedGridMatrix group 1 t := by
    dsimp
    rw [tiedGridMatrix_eq_tensor,← formR,tiedGridMatrix_eq_tensor,← formT]
    change gridMomentSeriesSandwich ρ active mass h m = _
    ext x y
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,mul_comm]
    exact (div_eq_iff diagPositive.ne').mp (xRead x y)
  obtain ⟨lo,hi,mixture⟩ := exists_scaledTiedMatrix_of_positiveSeriesSandwich group r t
    (fun j => by rw [← show ρ j = r (group j) from congrFun formR j]; exact strict j)
    (realGridCharacterMixture active mass h) m diag reading
  obtain ⟨sa,sb,absorb⟩ := exists_tiedGridMatrix_eq_smul group coordinate
    (fun g => (lo g : ℂ)) (fun g => (hi g : ℂ)) (diag : ℂ)
  refine ⟨a,group,r,sa,sb,formR,fun x y => ?_,fun v pv ties => (probeSpace v pv).mpr ties⟩
  rw [momentRead,mixture,absorb]
  simp only [Matrix.smul_apply,smul_eq_mul,tiedGridMatrix,Complex.ofReal_mul,Complex.ofReal_prod]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases equal : x j = y j <;> simp only [equal,ite_true,ite_false]

end SymPlGH.TwoSorted
