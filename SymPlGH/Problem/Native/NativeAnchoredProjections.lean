module

public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Core.CommonAnchoredProjection
public import SymPlGH.Core.Finite.FiniteAnchoredChannelReturns
public import SymPlGH.Core.KrausChannelComposition

/-!
# The common native anchored return

All placed channels use one ordered neutral cut. Whole finite type
on that cut forces serial returns to be projections. Two projected
anchored channels can therefore be composed in either order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r n : ℕ} {P : Presentation l r} {I : Type}
  [Fintype I] [DecidableEq I]

/-- An anchored Kraus channel backed by one native marked
placement. The normalizing multiplier belongs to the fixed
exact coefficient field. -/
structure NativeAnchoredChannel (R : ResiduePalette P) (word : Fin n → Bool)
    (pins : (I × I) ↪ (Fin n → Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)
    (A : Matrix (I × I) (I × I) ℂ) : Prop where
  placement : ∃ G : MarkedRectangularOperator R word word (fun _ => 0) (fun _ => 0),
    ∃ scalar : P.field.K, scalar ≠ 0 ∧ (G.table.submatrix pins pins).map embed = embed scalar • A
  kraus : ∃ (J : Type) (_ : Fintype J) (U : Matrix (I × I) J ℂ) (mass : ℕ),
    0 < mass ∧ A = normalizedGramChannel U mass
  identity : A *ᵥ entries (1 : Matrix I I ℂ) = entries 1
  traceIdentity : Aᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1
  uniform : A *ᵥ (fun _ => 1) = (fun _ => 1)

namespace NativeAnchoredChannel

variable {R : ResiduePalette P} {word : Fin n → Bool}
  {pins : (I × I) ↪ (Fin n → Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (complete : ∀ a, (∀ j, shoreSide (a j) = word j) → a ∈ Set.range pins)
  {A B : Matrix (I × I) (I × I) ℂ}

include complete in
/-- Series preserves the literal word, its field multiplier, and
both channel anchors. -/
theorem series (a : NativeAnchoredChannel R word pins embed A)
    (b : NativeAnchoredChannel R word pins embed B) :
    NativeAnchoredChannel R word pins embed (B*A) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨G,s,sLive,g⟩ := a.placement
    obtain ⟨H,t,tLive,h⟩ := b.placement
    refine ⟨G.series H,t*s,mul_ne_zero tLive sLive,?_⟩
    rw [MarkedRectangularOperator.table_series_submatrix _ _ _ _ _ complete,
      Matrix.map_mul,g,h,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_mul]
  · obtain ⟨J,_,U,m,mp,ha⟩ := a.kraus
    obtain ⟨K,_,V,k,kp,hb⟩ := b.kraus
    exact ⟨K × J,inferInstance,composeKrausFactors V U,m*k,Nat.mul_pos mp kp,
      by rw [ha,hb,normalizedGramChannel_compose]⟩
  · rw [← Matrix.mulVec_mulVec,a.identity,b.identity]
  · rw [Matrix.conjTranspose_mul,← Matrix.mulVec_mulVec,b.traceIdentity,a.traceIdentity]
  · rw [← Matrix.mulVec_mulVec,a.uniform,b.uniform]

include complete in
/-- A native compatible adjoint and finite type on their common
word force both return projections. -/
theorem returns (a : NativeAnchoredChannel R word pins embed A)
    (adjoint : NativeAnchoredChannel R word pins embed Aᴴ)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    IsIdempotentElem (Aᴴ*A) ∧ IsIdempotentElem (A*Aᴴ) := by
  obtain ⟨H,s,sLive,read⟩ := (series complete a adjoint).placement
  let eta : I × I → ℂ := fun _ => 1
  have live : eta ≠ 0 := by
    obtain ⟨i⟩ := inhabited
    intro zero
    exact one_ne_zero (congrFun zero (i,i))
  exact channel_returns_of_finite_fixed_powerRays A eta eta live a.uniform adjoint.uniform
    (H.finite_serialPowerRays_of_typedRead pins complete embed _ _
      ((map_ne_zero embed).mpr sLive) read finite)

variable
  (inhabited : Nonempty I)
  (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)

include complete inhabited finite in
/-- The product of two native anchored expectations is the native
projection onto their common fixed algebra. -/
theorem projection_product (a : NativeAnchoredChannel R word pins embed A)
    (ha : A.IsHermitian) (pa : IsIdempotentElem A)
    (b : NativeAnchoredChannel R word pins embed B)
    (hb : B.IsHermitian) (pb : IsIdempotentElem B) :
    NativeAnchoredChannel R word pins embed (A*B) ∧ (A*B).IsHermitian ∧
      IsIdempotentElem (A*B) := by
  have product := series complete b a
  have mate : (A*B)ᴴ = B*A := by rw [Matrix.conjTranspose_mul,show Aᴴ = A from ha,show Bᴴ = B from hb]
  have actualMate : NativeAnchoredChannel R word pins embed (A*B)ᴴ := by
    rw [mate]
    exact series complete a b
  have P := (product.returns complete actualMate inhabited finite).1
  have sandwich : IsIdempotentElem (B*A*B) := by
    have h : (A*B)ᴴ * (A*B) = B*A*B := by
      rw [mate,Matrix.mul_assoc B A,← Matrix.mul_assoc A A,pa.eq,← Matrix.mul_assoc B A B]
    rwa [h] at P
  have commute := commute_of_idempotentSandwich A B ha hb pa pb sandwich
  refine ⟨product,mate.trans commute.eq.symm,?_⟩
  change (A*B) * (A*B) = A*B
  rw [← sq,commute.mul_pow,pow_two A,pow_two B,pa.eq,pb.eq]

/-- The exact native anchored expectations on one physical cut. -/
def expectationFamily (R : ResiduePalette P) (word : Fin n → Bool)
    (pins : (I × I) ↪ (Fin n → Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ) :
    Set (Matrix (I × I) (I × I) ℂ) :=
  {E | NativeAnchoredChannel R word pins embed E ∧ E.IsHermitian ∧ IsIdempotentElem E}

include complete inhabited finite in
/-- A single native anchored expectation has fixed algebra
contained in every other such expectation's fixed algebra. -/
theorem exists_commonExpectation
    (nonempty : (expectationFamily R word pins embed).Nonempty) :
    ∃ E ∈ expectationFamily R word pins embed, ∀ F ∈ expectationFamily R word pins embed,
      E*F = E ∧ F*E = E := by
  apply exists_commonProjection_of_productClosed _ nonempty (fun _ h => by exact h.2)
  intro E hE F hF
  exact projection_product complete inhabited finite hE.1 hE.2.1 hE.2.2 hF.1 hF.2.1 hF.2.2

end NativeAnchoredChannel

end SymPlGH.TwoSorted
