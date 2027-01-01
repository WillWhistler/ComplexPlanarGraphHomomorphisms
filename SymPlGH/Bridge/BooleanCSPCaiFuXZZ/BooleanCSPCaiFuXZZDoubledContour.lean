module

public import SymPlGH.Bridge.RotationContourPolygonPlanar
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygon

/-!
# The XZZ contour after edge doubling

Select only copy zero of each selected old edge. Along an old contour
step, the doubled contour visits one, two, or three darts before the
first copy of the next old dart. This construction uses the computed
order of the XZZ host itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open PlanarHom.ParallelSource

variable {V E : Type} {G : MultiGraph V E}

def firstEdgeCopy : E ↪ E × Fin 2 where
  toFun e := (e,0)
  inj' _ _ h := congrArg Prod.fst h

/-- The first copies of the selected edges. -/
def doubleSelected (S : Finset E) : Finset (E × Fin 2) := S.map firstEdgeCopy

/-- Doubling a selection keeps its size. -/
@[simp] theorem doubleSelected_card (S : Finset E) :
    (doubleSelected S).card = S.card := Finset.card_map _

@[simp] theorem mem_doubleSelected (S : Finset E) (e : E) (i : Fin 2) :
    (e,i) ∈ doubleSelected S ↔ e ∈ S ∧ i = 0 := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := Finset.mem_map.mp h
    change (a, (0 : Fin 2)) = (e,i) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨ha, rfl⟩
  · rintro ⟨he,rfl⟩
    exact Finset.mem_map.mpr ⟨e,he,rfl⟩

variable [DecidableEq (Dart E)]

private theorem rotation_zero (R : RotationRows G) (a : Dart E) :
    (rows R 2).rotation (copyDart a (0 : Fin 2)) = copyDart a 1 := by
  simpa using rotation_inner R a (0 : Fin 2) (by decide)

private theorem rotation_one (R : RotationRows G) (a : Dart E) :
    (rows R 2).rotation (copyDart a (1 : Fin 2)) = copyDart (R.rotation a) 0 := by
  simpa using rotation_last R 1 a

/-- In the double polygon, copy zero of a dart ends at copy one of the same dart. -/
theorem doubledPolygon_dst_copy_zero (R : RotationRows G) (a : Dart E) :
    (caiFuXZZDoublePolygon R).dst (.inr (copyDart a 0)) = copyDart a 1 :=
  rotation_zero R a

/-- In the double polygon, copy one of a dart ends at copy zero of its rotation. -/
theorem doubledPolygon_dst_copy_one (R : RotationRows G) (a : Dart E) :
    (caiFuXZZDoublePolygon R).dst (.inr (copyDart a 1)) =
      copyDart (R.rotation a) 0 :=
  rotation_one R a

def doubleContour (R : RotationRows G) (S : Finset E) :
    Equiv.Perm (Dart (E × Fin 2)) :=
  flipped (rows R 2).rotation (doubleSelected S)

private theorem doubleContour_next_forward (R : RotationRows G)
    (S : Finset E) (e : E) (he : e ∈ S) :
    doubleContour R S (copyDart (e,true) 0) =
      copyDart (flipped R.rotation S (e,true)) 0 := by
  have hmem : (copyDart (e,true) (0 : Fin 2)).1 ∈ doubleSelected S := by
    simp [copyDart, orientedIndex, he]
  have hrev : reversePerm (E × Fin 2) (copyDart (e,true) 0) = copyDart (e,false) 1 := rfl
  rw [doubleContour, flipped_apply, ite_eq_left hmem, hrev, rotation_one, flipped_apply]
  simp [he, reversePerm]

private theorem doubleContour_next_backward (R : RotationRows G)
    (S : Finset E) (e : E) (he : e ∈ S) :
    doubleContour R S (copyDart (e,false) 0) = copyDart (e,false) 1 ∧
      doubleContour R S (copyDart (e,false) 1) = copyDart (e,true) 1 ∧
      doubleContour R S (copyDart (e,true) 1) =
        copyDart (flipped R.rotation S (e,false)) 0 := by
  have h₀ : (copyDart (e,false) (0 : Fin 2)).1 ∉ doubleSelected S := by
    simp [copyDart, orientedIndex]
  have h₁ : (copyDart (e,false) (1 : Fin 2)).1 ∈ doubleSelected S := by
    simp [copyDart, orientedIndex, he]
  have h₂ : (copyDart (e,true) (1 : Fin 2)).1 ∉ doubleSelected S := by
    simp [copyDart, orientedIndex]
  have hrev : reversePerm (E × Fin 2) (copyDart (e,false) 1) = copyDart (e,true) 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [doubleContour, flipped_apply, ite_eq_right h₀, rotation_zero]
  · rw [doubleContour, flipped_apply, ite_eq_left h₁, hrev, rotation_zero]
  · rw [doubleContour, flipped_apply, ite_eq_right h₂, rotation_one, flipped_apply]
    simp [he, reversePerm]

private theorem doubleContour_next_unselected (R : RotationRows G)
    (S : Finset E) (a : Dart E) (ha : a.1 ∉ S) :
    doubleContour R S (copyDart a 0) = copyDart a 1 ∧
      doubleContour R S (copyDart a 1) = copyDart (flipped R.rotation S a) 0 := by
  have hmem (i : Fin 2) : (copyDart a i).1 ∉ doubleSelected S := by
    simp [copyDart, ha]
  refine ⟨?_, ?_⟩
  · rw [doubleContour, flipped_apply, ite_eq_right (hmem 0), rotation_zero]
  · rw [doubleContour, flipped_apply, ite_eq_right (hmem 1), rotation_one, flipped_apply,
      ite_eq_right ha]

private theorem cycle_of_step {D : Type} (P : Equiv.Perm D) {a b : D}
    (h : P a = b) : P.SameCycle a b := by
  rw [← h]
  exact Equiv.Perm.SameCycle.rfl.apply_right

private theorem doubleContour_base_step (R : RotationRows G) (S : Finset E)
    (a : Dart E) :
    (doubleContour R S).SameCycle (copyDart a 0) (copyDart (flipped R.rotation S a) 0) := by
  by_cases ha : a.1 ∈ S
  · rcases a with ⟨e,b⟩
    cases b
    · obtain ⟨h₀,h₁,h₂⟩ := doubleContour_next_backward R S e ha
      exact (cycle_of_step _ h₀).trans ((cycle_of_step _ h₁).trans (cycle_of_step _ h₂))
    · exact cycle_of_step _ (doubleContour_next_forward R S e ha)
  · obtain ⟨h₀,h₁⟩ := doubleContour_next_unselected R S a ha
    exact (cycle_of_step _ h₀).trans (cycle_of_step _ h₁)

private theorem doubleContour_base_reach [Finite E] (R : RotationRows G) (S : Finset E)
    (a b : Dart E) (hab : (flipped R.rotation S).SameCycle a b) :
    (doubleContour R S).SameCycle (copyDart a 0) (copyDart b 0) := by
  obtain ⟨k, hk⟩ := hab.exists_nat_pow_eq
  let C := flipped R.rotation S
  have hi (k : ℕ) :
      (doubleContour R S).SameCycle (copyDart a 0) (copyDart (C^[k] a) 0) := by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (doubleContour_base_step R S _)
  simpa only [Equiv.Perm.iterate_eq_pow, C, hk] using hi k

private theorem doubleContour_reaches_one (R : RotationRows G) (S : Finset E)
    (a : Dart E) :
    ∃ b : Dart E, (doubleContour R S).SameCycle (copyDart b 0) (copyDart a 1) := by
  by_cases ha : a.1 ∈ S
  · rcases a with ⟨e,b⟩
    obtain ⟨h₀,h₁,_⟩ := doubleContour_next_backward R S e ha
    cases b
    · exact ⟨(e,false), cycle_of_step _ h₀⟩
    · exact ⟨(e,false), (cycle_of_step _ h₀).trans (cycle_of_step _ h₁)⟩
  · exact ⟨a, cycle_of_step _ (doubleContour_next_unselected R S a ha).1⟩

/-- The doubled contour is a single cycle. -/
theorem doubleContour_singleCycle [Finite E] (R : RotationRows G) (S : Finset E) (a : Dart E)
    (hsingle : ∀ b, (flipped R.rotation S).SameCycle a b)
    (b : Dart (E × Fin 2)) :
    (doubleContour R S).SameCycle (copyDart a 0) b := by
  rw [← caiFuXZZ_copy_base b]
  let i := caiFuXZZLocalPairIndex b
  have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  change (doubleContour R S).SameCycle (copyDart a 0) (copyDart (baseDart b) i)
  rcases hi i with h | h
  · rw [h]
    exact doubleContour_base_reach R S a (baseDart b) (hsingle _)
  · rw [h]
    obtain ⟨old, hlast⟩ := doubleContour_reaches_one R S (baseDart b)
    exact (doubleContour_base_reach R S a old (hsingle old)).trans hlast

omit [DecidableEq (Dart E)] in
private theorem componentCount_double_connected [Fintype V] [Fintype E]
    (a : Dart E) (h : ∀ u v, G.componentSetoid Finset.univ u v) :
    (G.thicken 2).componentCount Finset.univ = 1 := by
  rw [thicken_componentCount 1]
  let e : G.Components Finset.univ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Quotient.mk _ (G.dartPair a).1
      left_inv := by
        intro c
        induction c using Quotient.inductionOn with
        | h v => exact Quotient.sound (h _ _)
      right_inv := fun _ => Subsingleton.elim _ _ }
  simpa [MultiGraph.componentCount] using Fintype.card_congr e

/-- The doubled polygon uses the literal inherited parallel rows.
No geometric choice of rotation enters this result. -/
theorem caiFuXZZDoublePolygon_planar_of_componentContour
    [Fintype V] [Fintype E] (R : RotationRows G) (S : Finset E) (a : Dart E)
    (hsingle : ∀ b, (flipped R.rotation S).SameCycle a b)
    (hconnected : ∀ u v, G.componentSetoid Finset.univ u v)
    (hincident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v)
    (htree : Fintype.card V = 1 + S.card)
    (heuler : Fintype.card V + count R.facePerm = Fintype.card E + 2) :
    (caiFuXZZDoublePolygon R).Planar := by
  let R₂ := rows R 2
  let S₂ := doubleSelected S
  have hv := Fisher.rotation_count_of_incident R₂ (parallel_incident 2 (by decide) hincident)
  have hc := componentCount_double_connected (G := G) a hconnected
  have hc₀ : G.componentCount Finset.univ = 1 := (thicken_componentCount 1).symm.trans hc
  have hE : Fintype.card V + count (R.rotation * reversePerm E) =
      Fintype.card E + 2 * G.componentCount Finset.univ := by
    rw [hc₀]
    exact heuler
  have hE₂ := parallel_euler R 2 (by decide) hE
  rw [hc] at hE₂
  have hcf : count R₂.facePerm + S₂.card = 1 + Fintype.card (E × Fin 2) := by
    simp only [S₂, doubleSelected_card]
    change Fintype.card V + count R₂.facePerm = Fintype.card (E × Fin 2) + 2 * 1 at hE₂
    omega
  change (Fisher.polygonGraph R₂).Planar
  exact polygonGraph_planar_of_contour R₂ S₂ (copyDart a 0)
    (doubleContour_singleCycle R S a hsingle)
    (by simpa only [S₂, doubleSelected_card, hv] using htree)
    hcf (fun b hb => caiFuXZZDoublePolygonSide_rotation R b
      (congrArg caiFuXZZDoublePolygonSide hb))

end SymPlGH.Bridge.RotationContour
