module

public import SymPlGH.Problem.TypedBoundaryPadding
public import SymPlGH.Problem.Binary.BinaryFiniteType

/-!
# Torsion ratios and sort-forcing interactions

A nonzero edge product chooses the sort of every incident vertex.
Nonzero entries of the same boundary tensor therefore have the
same incident sorts. Isolated exposed vertices can use the same
pin in both entries, and the private isolate factor cancels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom
open SymPlGH.GHStatement
open scoped Classical

variable {I V E C S F : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype C]
  [Field F] [CharZero F]

omit [Fintype I] [CharZero F] in
private theorem exists_liveColouring_of_boundaryGraphValue_ne_zero
    (G : MultiGraph (I ⊕ V) E) (W : E → Matrix C C F) (x : I → C)
    (live : boundaryGraphValue G W (fun _ => 1) x ≠ 0) :
    ∃ f : V → C, ∀ e, W e (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e)) ≠ 0 := by
  by_contra! no
  apply live
  unfold boundaryGraphValue
  apply Finset.sum_eq_zero
  intro f _
  obtain ⟨e,zero⟩ := no f
  rw [Finset.prod_eq_zero (Finset.mem_univ e) zero,mul_zero]

omit [Fintype I] [CharZero F] in
private theorem boundaryGraphValue_eq_of_incidentPins
    (G : MultiGraph (I ⊕ V) E) (W : E → Matrix C C F) (x y : I → C)
    (agree : ∀ i, (∃ e : E, G.src e = .inl i ∨ G.dst e = .inl i) → x i = y i) :
    boundaryGraphValue G W (fun _ => 1) x = boundaryGraphValue G W (fun _ => 1) y := by
  have value (f : V → C) (w : I ⊕ V) (hit : ∃ e : E, G.src e = w ∨ G.dst e = w) :
      Sum.elim x f w = Sum.elim y f w := by
    rcases w with i | v
    · exact agree i hit
    · rfl
  unfold boundaryGraphValue
  apply Finset.sum_congr rfl
  intro f _
  simp only [value f (G.src _) ⟨_,Or.inl rfl⟩, value f (G.dst _) ⟨_,Or.inr rfl⟩]

/-- If each occurrence permits one ordered sort pair, every nonzero
ambient entry ratio is a ratio of entries of one typed graph. -/
theorem boundaryGraphValue_hasTorsionRatios_of_typed
    (G : MultiGraph (I ⊕ V) E) (W : E → Matrix C C F)
    (tag : C → S) (srcSort dstSort : E → S)
    (supports : ∀ e x y, W e x y ≠ 0 → tag x = srcSort e ∧ tag y = dstSort e)
    (ambient : 0 < Fintype.card C)
    (inhabited : ∀ s : S, Nonempty {c // tag c = s})
    (torsion : ∀ sort : I ⊕ V → S,
      (∀ e, sort (G.src e) = srcSort e ∧ sort (G.dst e) = dstSort e) →
      HasTorsionRatios (typedBoundaryGraphValue G W tag sort)) :
    HasTorsionRatios (boundaryGraphValue G W (fun _ => 1)) := by
  intro x y hx hy
  obtain ⟨f,nonzero⟩ := exists_liveColouring_of_boundaryGraphValue_ne_zero G W x hx
  let sort := tag ∘ Sum.elim x f
  have edges (e : E) : sort (G.src e) = srcSort e ∧ sort (G.dst e) = dstSort e :=
    supports e _ _ (nonzero e)
  have respects : RespectsVertexSorts G W tag sort := by
    intro e a b live
    exact ⟨(supports e a b live).1.trans (edges e).1.symm,
      (supports e a b live).2.trans (edges e).2.symm⟩
  have xFits (i : I) : tag (x i) = sort (.inl i) := rfl
  obtain ⟨g,yNonzero⟩ := exists_liveColouring_of_boundaryGraphValue_ne_zero G W y hy
  let incident (i : I) := ∃ e : E, G.src e = .inl i ∨ G.dst e = .inl i
  let new (i : I) := if incident i then y i else x i
  have yFits (i : I) (hi : incident i) : tag (y i) = sort (.inl i) := by
    obtain ⟨e,he | he⟩ := hi
    · have h := (respects e _ _ (yNonzero e)).1
      rwa [he] at h
    · have h := (respects e _ _ (yNonzero e)).2
      rwa [he] at h
  have newFits (i : I) : tag (new i) = sort (.inl i) := by
    by_cases hi : incident i
    · simpa only [new,ite_eq_left hi] using yFits i hi
    · simpa only [new,ite_eq_right hi] using xFits i
  have same : boundaryGraphValue G W (fun _ => 1) new =
      boundaryGraphValue G W (fun _ => 1) y :=
    boundaryGraphValue_eq_of_incidentPins G W new y (fun i hi => ite_eq_left hi)
  have ray := typedBoundaryGraphValue_ray_eq_restriction G W tag sort respects ambient
    (fun v => Fintype.card_pos_iff.mpr (inhabited (sort (.inr v))))
  obtain ⟨c,scales⟩ := (SymPlGH.projectiveRay_eq_iff F _ _).mp ray
  have value (z : I → C) (fits : ∀ i, tag (z i) = sort (.inl i)) :
      (c : F) * typedBoundaryGraphValue G W tag sort z =
        boundaryGraphValue G W (fun _ => 1) z := by
    simpa only [Units.smul_def,Pi.smul_apply,smul_eq_mul,boundarySortRestriction_apply,
      Function.comp_apply,ite_eq_left fits] using congrFun scales z
  have xEq := value x xFits
  have yEq := (value new newFits).trans same
  have tx : typedBoundaryGraphValue G W tag sort x ≠ 0 := by
    intro hz
    exact hx (xEq.symm.trans (by simp only [hz,mul_zero]))
  have ty : typedBoundaryGraphValue G W tag sort new ≠ 0 := by
    intro hz
    exact hy (yEq.symm.trans (by simp only [hz,mul_zero]))
  rw [← xEq,← yEq,mul_div_mul_left _ _ c.ne_zero]
  exact torsion sort edges x new tx ty

end SymPlGH
