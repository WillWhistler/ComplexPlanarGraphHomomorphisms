module

public import SymPlGH.Problem.Ordered.OrderedRedexDiskGluing
public import SymPlGH.Problem.RoundRimTraversal

/-!
# Based perimeter reads of an original body

The traversal records the literal points of its ports in order. A
subarc takes the indicated subinterval of the same traversal.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

/-- The full perimeter keeps its marked starting point and visits the
exact indicated ports in increasing traversal order. -/
structure BasedRimWord {A : Type*} (point : A → Plane) (common rim : Set Plane)
    (base : Plane) (word : List A) where
  path : Path base base
  simple : InjOn path {t : I | t < 1}
  boundary : range path = rim
  time : Fin word.length → I
  order : StrictMono time
  inside : ∀ i, Inside (time i)
  read : ∀ i, path (time i) = point (word.get i)
  exactPorts : rim ∩ common = point '' {a | a ∈ word}

namespace BasedRimWord

variable {A : Type*} {point : A → Plane} {common rim : Set Plane} {base : Plane} {word : List A}
variable (W : BasedRimWord point common rim base word)

/-- Only the two copies of the starting point can repeat. -/
theorem time_eq_or_endpoints {s t : I} (equal : W.path s = W.path t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : s < 1
  · by_cases ht : t < 1
    · exact Or.inl (W.simple hs ht equal)
    · have topT : t = 1 := le_antisymm le_top (le_of_not_gt ht)
      rw [topT,W.path.target] at equal
      exact Or.inr (Or.inl ⟨W.simple (x₁ := s) (x₂ := 0) hs (show (0 : I) < 1 from zero_lt_one) (equal.trans W.path.source.symm),topT⟩)
  · have topS : s = 1 := le_antisymm le_top (le_of_not_gt hs)
    by_cases ht : t < 1
    · rw [topS,W.path.target] at equal
      exact Or.inr (Or.inr ⟨topS,(W.simple (x₁ := 0) (x₂ := t) (show (0 : I) < 1 from zero_lt_one) ht (W.path.source.trans equal)).symm⟩)
    · exact Or.inl (topS.trans (le_antisymm le_top (le_of_not_gt ht)).symm)

/-- An original named point is encountered only at its saved time. -/
theorem eq_time_of_port {t : I} (i : Fin word.length)
    (equal : W.path t = point (word.get i)) : t = W.time i := by
  rcases W.time_eq_or_endpoints (equal.trans (W.read i).symm) with same | ⟨_,top⟩ | ⟨_,bot⟩
  · exact same
  · exact ((show W.time i < 1 from (W.inside i).2).ne top).elim
  · exact ((show 0 < W.time i from (W.inside i).1).ne' bot).elim

include W in
/-- The perimeter word of a body has no repeated entries. -/
theorem nodup : word.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j same
  exact W.order.injective (W.eq_time_of_port j ((W.read i).trans (congrArg point same)))

theorem convexComb_eq_middleParameter (a b t : I) (hle : a ≤ b) :
    Icc.convexComb a b t = middleParameter a b hle t := by
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  change (1-(t : ℝ))*(a : ℝ)+(t : ℝ)*(b : ℝ) =
    (a : ℝ) + ((b : ℝ)-(a : ℝ))*(t : ℝ)
  ring

/-- The initial or terminal piece of a based rim is a simple arc
whenever it does not contain both copies of the starting point. -/
theorem subpath_injective {a b : I} (earlier : a < b)
    (notWhole : b < 1 ∨ 0 < a) : Function.Injective (W.path.subpath a b) := by
  let z := middleParameter a b earlier.le
  intro x y equal
  have read : W.path (z x) = W.path (z y) := by
    change W.path (Icc.convexComb a b x) = W.path (Icc.convexComb a b y) at equal
    simpa only [z,convexComb_eq_middleParameter a b _ earlier.le] using equal
  have impossible (low : a ≤ 0) (high : 1 ≤ b) : False :=
    notWhole.elim (fun short => (not_le_of_gt short) high) (fun highA => (not_le_of_gt highA) low)
  rcases W.time_eq_or_endpoints read with same | ⟨atZero,atOne⟩ | ⟨atOne,atZero⟩
  · exact (middleParameter_strictMono a b earlier).injective same
  · exact (impossible (atZero ▸ (middleParameter_bounds a b earlier.le x).1)
      (atOne ▸ (middleParameter_bounds a b earlier.le y).2)).elim
  · exact (impossible (atZero ▸ (middleParameter_bounds a b earlier.le y).1)
      (atOne ▸ (middleParameter_bounds a b earlier.le x).2)).elim

/-- Restrict the saved measurements to one proper subinterval of the
same rim. Its order follows from the original measurements. -/
def subarc {m : ℕ} {a b : I} (earlier : a < b)
    (notWhole : b < 1 ∨ 0 < a) (index : Fin m → Fin word.length)
    (indexed : StrictMono index)
    (located : ∀ i, W.time (index i) ∈ Ioo a b)
    (complete : ∀ i, W.time i ∈ Icc a b → i ∈ range index) :
    OrderedRedexBoundaryArc common (fun i => point (word.get (index i))) (W.path a) (W.path b) := by
  let h := middleParameter a b earlier.le
  have image (i : Fin m) : ∃ t, h t = W.time (index i) :=
    middleParameter_surjective_Icc a b earlier (located i).1.le (located i).2.le
  let time (i : Fin m) : I := (image i).choose
  have atTime (i : Fin m) : h (time i) = W.time (index i) := (image i).choose_spec
  have hMono := middleParameter_strictMono a b earlier
  refine ⟨W.path.subpath a b,W.subpath_injective earlier notWhole,time,?_,?_,?_,?_⟩
  · intro i
    have hZero : h 0 = a := middleParameter_zero a b earlier.le
    have hOne : h 1 = b := middleParameter_one a b earlier.le
    constructor
    · change (0 : I) < time i
      apply hMono.lt_iff_lt.mp
      rw [hZero,atTime]
      exact (located i).1
    · change time i < (1 : I)
      apply hMono.lt_iff_lt.mp
      rw [hOne,atTime]
      exact (located i).2
  · intro i j prior
    apply hMono.lt_iff_lt.mp
    rw [atTime,atTime]
    exact W.order (indexed prior)
  · intro i
    change W.path (Icc.convexComb a b (time i)) = _
    rw [convexComb_eq_middleParameter a b _ earlier.le]
    change W.path (h (time i)) = _
    rw [atTime,W.read]
  · rw [W.path.range_subpath_of_le a b earlier.le]
    ext z
    constructor
    · rintro ⟨⟨t,bounds,rfl⟩,commonPort⟩
      have previously : W.path t ∈ rim ∩ common :=
        ⟨W.boundary.subset (mem_range_self t),commonPort⟩
      obtain ⟨label,member,read⟩ := W.exactPorts ▸ previously
      obtain ⟨i,name⟩ := List.mem_iff_get.mp member
      have same : t = W.time i := W.eq_time_of_port i (read.symm.trans (congrArg point name.symm))
      obtain ⟨j,rfl⟩ := complete i (same ▸ bounds)
      exact ⟨j,(W.read _).symm.trans (congrArg W.path same.symm)⟩
    · rintro ⟨i,rfl⟩
      refine ⟨⟨_,⟨(located i).1.le,(located i).2.le⟩,W.read _⟩,?_⟩
      have here : point (word.get (index i)) ∈ rim ∩ common :=
        W.exactPorts.symm ▸ ⟨_,List.get_mem _ _,rfl⟩
      exact here.2

end BasedRimWord
end PlanarHom.MultiGraph
