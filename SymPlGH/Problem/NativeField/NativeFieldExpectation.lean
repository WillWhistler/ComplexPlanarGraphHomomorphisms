module

public import SymPlGH.Problem.Placed.PlacedFieldChannelReturns
public import SymPlGH.Problem.Native.NativeAnchoredProjections
public import SymPlGH.Core.KrausChannelFixedPoints

/-!
# Native expectation from a charged field reader

The neutral field channel and its native mate anchor the common
expectation family. This uses the original marked reader and its
genuine charged dual before turning the four-port cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} {I : Type} [Fintype I] [DecidableEq I]
  {pins : (I×I) ↪ (Fin n → Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {A : Matrix (I×I) (I×I) ℂ}

namespace NativeAnchoredChannel

/-- On the native cut, complementary bundles and conjugate
labels realize the Hilbert–Schmidt adjoint with its exact
conjugate field multiplier. -/
theorem mate (a : NativeAnchoredChannel R word pins embed A)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (M.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    NativeAnchoredChannel R word pins embed Aᴴ := by
  refine ⟨?_,?_,a.traceIdentity,by simpa only [Matrix.conjTranspose_conjTranspose] using a.identity,?_⟩
  · obtain ⟨G,s,live,read⟩ := a.placement
    have cut : ((G.adjoint M).table.submatrix pins pins).map embed =
        ((G.table.submatrix pins pins).map embed)ᴴ := by
      have full := G.table_map_adjoint M embed edge left right
      ext i j
      exact congrArg (fun Z => Z (pins i) (pins j)) full
    refine ⟨G.adjoint M,conj s,(map_ne_zero conj).mpr live,?_⟩
    rw [cut,read,Matrix.conjTranspose_smul,compatible]
  · obtain ⟨J,inst,U,m,positive,read⟩ := a.kraus
    exact ⟨J,inst,adjointAdjacentFactor U,m,positive,by rw [read,normalizedGramChannel_adjoint]⟩
  · obtain ⟨J,_,U,m,positive,read⟩ := a.kraus
    let unit : Matrix I I ℂ := Matrix.of fun _ _ => 1
    have fixed : normalizedGramChannel U m *ᵥ entries unit = entries unit := read ▸ a.uniform
    have uni : normalizedGramChannel U m *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := read ▸ a.identity
    have tr : (normalizedGramChannel U m)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := read ▸ a.traceIdentity
    have data := (normalizedGramChannel_fixed_iff_commutes_of_identities U positive uni tr unit).mp fixed
    rw [read,normalizedGramChannel_adjoint]
    have tr' : normalizedGramChannel (adjointAdjacentFactor U) m *ᵥ entries (1 : Matrix I I ℂ) = entries 1 :=
      (normalizedGramChannel_adjoint U m) ▸ tr
    have uni' : (normalizedGramChannel (adjointAdjacentFactor U) m)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
      rw [← normalizedGramChannel_adjoint,Matrix.conjTranspose_conjTranspose,uni]
    exact (normalizedGramChannel_fixed_iff_commutes_of_identities (adjointAdjacentFactor U)
      positive tr' uni' unit).mpr (fun z => by
        rw [adjacentKraus_adjointAdjacentFactor,Matrix.conjTranspose_conjTranspose]
        exact (data z).symm)

/-- From both anchored directions of a native channel, positive
serial powers at the four-port word give a member of its exact
expectation family. -/
theorem initial_expectation
    (complete : ∀ p, (∀ i, shoreSide (p i) = word i) → p ∈ Set.range pins)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (a : NativeAnchoredChannel R word pins embed A) (mate : NativeAnchoredChannel R word pins embed Aᴴ) :
    Aᴴ * A ∈ expectationFamily R word pins embed :=
  ⟨series complete a mate,Matrix.isHermitian_conjTranspose_mul_self _,(returns complete a mate inhabited finite).1⟩

end NativeAnchoredChannel

namespace FieldReaderCycle

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p (fun _ => 0))
  (M : MarkedMirrorPlacement R)
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))

include compatible edge left right in
/-- The actual conjugated field channel belongs to the anchored
native channel family on the ordinary left host. -/
theorem placedFieldChannel_native
    (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K) (scale : P.field.K)
    (fieldRead : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) =
      scale * fieldCurrentHost conj A B f y x)
    (scaleLive : scale ≠ 0) (order : 0 < q) {mass : ℕ} (positive : 0 < mass)
    (leftHadamard : (A.map embed).IsHadamard) (rightHadamard : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ)) :
    NativeAnchoredChannel R (MarkedRectangularOperator.neutralChannelWord false) (fieldChannelNumbering q q) embed
      (normalizedGramChannel (fieldChannelFactor embed (fieldCurrentHost conj A B f)) mass) := by
  obtain ⟨hI,hT,hη,_⟩ :=
    normalizedFieldChannel_anchors embed conj compatible A B f order positive leftHadamard rightHadamard norm
  refine ⟨?_,⟨Fin q,inferInstance,_,mass,positive,rfl⟩,hI,hT,hη⟩
  refine ⟨placedConjugateFieldChannel F M,conj scale * scale * (mass : P.field.K),?_,?_⟩
  · have live : (mass : P.field.K) ≠ 0 := by
      apply (map_ne_zero embed).mp
      rw [map_natCast,Nat.cast_ne_zero]
      exact positive.ne'
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero conj).mpr scaleLive) scaleLive) live
  · exact placedConjugateFieldChannel_normalizedTable F M embed conj compatible edge left right
      _ scale fieldRead positive

end FieldReaderCycle

end SymPlGH.TwoSorted
