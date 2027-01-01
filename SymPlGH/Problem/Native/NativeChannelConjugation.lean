module

public import SymPlGH.Problem.Native.NativeExpectationTranspose
public import SymPlGH.Problem.NativeField.NativeFieldExpectation

/-!
# Coefficient conjugation of a native anchored channel

A native mate followed by an unweighted turn conjugates the
coefficients in the original physical cut. The two identity
anchors and the uniform rank-one anchor are real.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.NativeAnchoredChannel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
  {pins : I×I ↪ (Fin n → Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

/-- Conjugation is realized with the conjugate exact multiplier
on the same neutral word. -/
theorem conjugate_coefficients {T : Matrix (I×I) (I×I) ℂ}
    (native : NativeAnchoredChannel R word pins embed T)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (M.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    NativeAnchoredChannel R word pins embed (T.map (starRingEnd ℂ)) := by
  have hermitianMap : (T.map (starRingEnd ℂ))ᴴ = Tᴴ.map (starRingEnd ℂ) :=
    (Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)).symm
  have entry : ∀ i : I × I, star (entries (1 : Matrix I I ℂ) i) = entries (1 : Matrix I I ℂ) i := by
    rintro ⟨x,y⟩
    simp [entries,Matrix.one_apply]
  refine ⟨?_,?_,mapStar_fixed _ entry native.identity,?_,
    mapStar_fixed _ (fun _ => star_one ℂ) native.uniform⟩
  · obtain ⟨G,s,live,table⟩ := (native.mate M conj compatible edge left right).placement
    refine ⟨G.transposeNeutral,s,live,?_⟩
    rw [G.table_transposeNeutral]
    ext i j
    exact congrArg (fun A : Matrix (I×I) (I×I) ℂ => A j i) table
  · obtain ⟨J,hasFinite,U,m,positive,read⟩ := native.kraus
    exact ⟨J,hasFinite,U.map (starRingEnd ℂ),m,positive,by rw [read,normalizedGramChannel_mapStar]⟩
  · rw [hermitianMap]
    exact mapStar_fixed _ entry native.traceIdentity

end SymPlGH.TwoSorted.NativeAnchoredChannel
