module

public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideCycles

/-!
# The records of the subdivided state

After subdividing the edge of a white dart `a`: the rotation, the pairing and the face walk on the old darts and on
the new ones (`Subdivide.face_*`); the listed vertices, black faces, inner white faces and outer faces keep the
record invariant (`OState.subdivide_records`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Inserting after an element -/

namespace Subdivide

variable {α : Type} [DecidableEq α]

theorem insAfter_of_not_mem {x : α} {ys : List α} : ∀ {l : List α}, x ∉ l → insAfter x ys l = l
  | [], _ => rfl
  | z :: l, h => by
    have hz : z ≠ x := fun e => h (e ▸ List.mem_cons_self)
    have ih := insAfter_of_not_mem (ys := ys) (l := l) (fun hl => h (List.mem_cons_of_mem _ hl))
    show (z :: l).flatMap _ = _
    simp only [List.flatMap_cons, hz, ite_false]
    exact congrArg (z :: ·) ih

theorem insAfter_append (x : α) (ys : List α) (l₁ l₂ : List α) :
    insAfter x ys (l₁ ++ l₂) = insAfter x ys l₁ ++ insAfter x ys l₂ := List.flatMap_append

theorem insAfter_flatten (x : α) (ys : List α) :
    ∀ Ls : List (List α), insAfter x ys Ls.flatten = (Ls.map (insAfter x ys)).flatten
  | [] => rfl
  | L :: Ls => by
    rw [List.flatten_cons, insAfter_append, insAfter_flatten x ys Ls]; rfl

theorem mem_insAfter {x : α} {ys : List α} {l : List α} {z : α} :
    z ∈ insAfter x ys l ↔ z ∈ l ∨ (x ∈ l ∧ z ∈ ys) := by
  simp only [insAfter, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, hz⟩
    split at hz
    · rename_i e
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inl hw
      · exact .inr ⟨e ▸ hw, hz⟩
    · exact .inl (List.mem_singleton.mp hz ▸ hw)
  · rintro (h | ⟨hx, hz⟩)
    · refine ⟨z, h, ?_⟩
      split <;> simp
    · exact ⟨x, hx, by simp [hz]⟩

theorem nodup_insAfter {x : α} {ys : List α} (hys : ys.Nodup) :
    ∀ {l : List α}, l.Nodup → (∀ y ∈ ys, y ∉ l) → (insAfter x ys l).Nodup
  | [], _, _ => List.nodup_nil
  | z :: l, hl, hf => by
    have hzl := (List.nodup_cons.mp hl).1
    have hl' := (List.nodup_cons.mp hl).2
    have hf' : ∀ y ∈ ys, y ∉ l := fun y hy h => hf y hy (List.mem_cons_of_mem _ h)
    by_cases hz : z = x
    · subst hz
      have e : insAfter z ys (z :: l) = z :: ys ++ l := by
        simp only [insAfter, List.flatMap_cons, ite_true]
        rw [show List.flatMap (fun w => if w = z then w :: ys else [w]) l = insAfter z ys l from rfl,
          insAfter_of_not_mem hzl]
      rw [e, List.cons_append, List.nodup_cons, List.nodup_append]
      refine ⟨?_, hys, hl', fun a ha b hb e => hf' a ha (e ▸ hb)⟩
      simp only [List.mem_append, not_or]
      exact ⟨fun h => hf z h List.mem_cons_self, hzl⟩
    · have e : insAfter x ys (z :: l) = z :: insAfter x ys l := by
        simp only [insAfter, List.flatMap_cons, hz, ite_false]; rfl
      rw [e, List.nodup_cons]
      refine ⟨fun h => ?_, nodup_insAfter hys hl' hf'⟩
      rcases mem_insAfter.mp h with h | ⟨-, h⟩
      · exact hzl h
      · exact hf z h List.mem_cons_self

end Subdivide

/-! ## The map on the darts -/

namespace Subdivide

variable {S : PermutationSystem D} (C : S.CheckerboardColouring) (a : D)

theorem left_inl (x : D) : (map C a).left (.inl x) = .inl (S.left x) := rfl
theorem left_inv_inl (x : D) : (map C a).left⁻¹ (.inl x) = .inl (S.left⁻¹ x) := rfl
theorem left_inv_inr (i : Fin 4) : (map C a).left⁻¹ (.inr i) = .inr (newLeftFun i) := by
  fin_cases i <;> rfl

theorem right_a : (map C a).right (.inl a) = .inr 0 := by
  show rightFun S a (.inl a) = _; simp [rightFun]
theorem right_b : (map C a).right (.inl (S.right a)) = .inr 3 := by
  show rightFun S a (.inl (S.right a)) = _; simp [rightFun, right_ne_self C a]
theorem right_inl {x : D} (h₁ : x ≠ a) (h₂ : x ≠ S.right a) : (map C a).right (.inl x) = .inl (S.right x) := by
  show rightFun S a (.inl x) = _; simp [rightFun, h₁, h₂]

theorem face_inl {x : D} (h₁ : x ≠ a) (h₂ : x ≠ S.right a) :
    facePerm (map C a) (.inl x) = .inl (facePerm S x) := by
  show (map C a).left ((map C a).right (.inl x)) = _
  rw [right_inl C a h₁ h₂]; rfl
theorem face_a : facePerm (map C a) (.inl a) = .inr 1 := by
  show (map C a).left ((map C a).right (.inl a)) = _
  rw [right_a]; rfl
theorem face_b : facePerm (map C a) (.inl (S.right a)) = .inr 2 := by
  show (map C a).left ((map C a).right (.inl (S.right a))) = _
  rw [right_b]; rfl
theorem face_inr0 : facePerm (map C a) (.inr 0) = .inl (facePerm S (S.right a)) := by
  show (map C a).left (rightFun S a (.inr 0)) = _
  simp only [rightFun, ite_true]
  show Sum.inl (S.left a) = _
  rw [show facePerm S (S.right a) = S.left (S.right (S.right a)) from rfl, C.pairInvolutive a]
theorem face_inr1 : facePerm (map C a) (.inr 1) = .inr 3 := by
  show (map C a).left (rightFun S a (.inr 1)) = _; simp [rightFun]; rfl
theorem face_inr2 : facePerm (map C a) (.inr 2) = .inr 0 := by
  show (map C a).left (rightFun S a (.inr 2)) = _; simp [rightFun]; rfl
theorem face_inr3 : facePerm (map C a) (.inr 3) = .inl (facePerm S a) := by
  show (map C a).left (rightFun S a (.inr 3)) = _; simp [rightFun]; rfl

end Subdivide

/-! ## The record invariant -/

namespace Subdivide

variable {S : PermutationSystem D} {C : S.CheckerboardColouring} {a : D}

theorem colour_inl (x : D) : (colouring C a).faceColour (.inl x) = C.faceColour x := rfl

theorem inl_injective : Function.Injective (Sum.inl : D → D ⊕ Fin 4) := Sum.inl_injective

theorem isCycleList_pair {p : Equiv.Perm (D ⊕ Fin 4)} {u v : D ⊕ Fin 4} (huv : u ≠ v) (h₁ : p u = v) (h₂ : p v = u) :
    IsCycleList p [u, v] := by
  rw [isCycleList_iff_isChain]
  refine ⟨by simp, by simp [huv], ?_, ?_⟩
  · simp [List.isChain_cons_cons, h₁]
  · simp [h₂]

/-- **The record invariant after the subdivision of the edge of a white dart.** -/
theorem recInv {verts : List (D × List D)} {blacks whites outers : List (List D)}
    (R : RecInv S C verts blacks whites outers) (hwa : C.faceColour a = false) :
    RecInv (map C a) (colouring C a)
      (verts.map (fun v => (Sum.inl v.1, v.2.map Sum.inl)) ++ [(.inr 1, [.inr 0]), (.inr 3, [.inr 2])])
      (blacks.map fun L => insAfter (.inl (S.right a)) [.inr 2, .inr 0] (L.map Sum.inl))
      (whites.map fun L => insAfter (.inl a) [.inr 1, .inr 3] (L.map Sum.inl))
      (outers.map fun L => insAfter (.inl a) [.inr 1, .inr 3] (L.map Sum.inl)) := by
  have hcb : C.faceColour (S.right a) = true := by rw [C.colourAcrossEdge, hwa]; rfl
  -- a cycle of the face walk through the white dart `a`, or through none
  have hwhite : ∀ L : List D, IsCycleList (facePerm S) L → (∀ d ∈ L, C.faceColour d = false) →
      IsCycleList (facePerm (map C a)) (insAfter (.inl a) [.inr 1, .inr 3] (L.map Sum.inl)) := by
    intro L hL hc
    have hb : ∀ z ∈ L, z ≠ S.right a := fun z hz e => by
      have := hc z hz; rw [e, hcb] at this; cases this
    by_cases ha : a ∈ L
    · refine hL.insAfter Sum.inl inl_injective ha (by simp) (fun _ => Sum.inl_ne_inr) (fun _ => Sum.inl_ne_inr)
        (fun z hz hza => face_inl C a hza (hb z hz)) (face_a C a) (face_inr1 C a) (face_inr3 C a)
    · rw [insAfter_of_not_mem (by simpa using ha)]
      exact hL.map_on Sum.inl inl_injective fun z hz => face_inl C a (fun e => ha (e ▸ hz)) (hb z hz)
  have hwc : ∀ L : List D, (∀ d ∈ L, C.faceColour d = false) →
      ∀ d ∈ insAfter (.inl a) [.inr 1, .inr 3] (L.map Sum.inl), (colouring C a).faceColour d = false := by
    intro L hc d hd
    rcases mem_insAfter.mp hd with hd | ⟨-, hd⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd; exact hc z hz
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simpa [colouring, colour] using hwa
  -- the flattened faces
  have hflat : ∀ (x : D) (ys : List (D ⊕ Fin 4)) (Ls : List (List D)),
      (Ls.map fun L => insAfter (.inl x) ys (L.map Sum.inl)).flatten = insAfter (.inl x) ys (Ls.flatten.map Sum.inl) := by
    intro x ys Ls
    induction Ls with
    | nil => rfl
    | cons L Ls ih => simp only [List.map_cons, List.flatten_cons, List.map_append, insAfter_append, ih]
  set F := (blacks ++ whites ++ outers).flatten with hF
  have hF' : List.flatten ((blacks.map fun L => insAfter (Sum.inl (S.right a) : D ⊕ Fin 4)
        [(Sum.inr 2 : D ⊕ Fin 4), Sum.inr 0] (L.map Sum.inl)) ++
        (whites.map fun L => insAfter (Sum.inl a : D ⊕ Fin 4) [(Sum.inr 1 : D ⊕ Fin 4), Sum.inr 3] (L.map Sum.inl)) ++
        (outers.map fun L => insAfter (Sum.inl a : D ⊕ Fin 4) [(Sum.inr 1 : D ⊕ Fin 4), Sum.inr 3] (L.map Sum.inl))) =
      insAfter (Sum.inl a : D ⊕ Fin 4) [Sum.inr 1, Sum.inr 3]
        (insAfter (Sum.inl (S.right a) : D ⊕ Fin 4) [Sum.inr 2, Sum.inr 0] (F.map Sum.inl)) := by
    have hBa : a ∉ blacks.flatten := fun h => by
      obtain ⟨L, hL, haL⟩ := List.mem_flatten.mp h
      rw [(R.blackCycle L hL).2 a haL] at hwa; cases hwa
    have hWb : S.right a ∉ (whites ++ outers).flatten := fun h => by
      obtain ⟨L, hL, hbL⟩ := List.mem_flatten.mp h
      rcases List.mem_append.mp hL with hL | hL
      · rw [(R.whiteCycle L hL).2 _ hbL] at hcb; cases hcb
      · rw [(R.outerCycle L hL).2 _ hbL] at hcb; cases hcb
    rw [List.flatten_append, List.flatten_append, hflat, hflat, hflat, hF, List.flatten_append,
      List.flatten_append, List.map_append, List.map_append, insAfter_append, insAfter_append,
      insAfter_append, insAfter_append]
    rw [List.flatten_append] at hWb
    rw [insAfter_of_not_mem (x := Sum.inl (S.right a)) (l := whites.flatten.map Sum.inl)
        (by simpa using fun h => hWb (List.mem_append_left _ h)),
      insAfter_of_not_mem (x := Sum.inl (S.right a)) (l := outers.flatten.map Sum.inl)
        (by simpa using fun h => hWb (List.mem_append_right _ h))]
    rw [insAfter_of_not_mem (x := Sum.inl a)
      (l := insAfter (Sum.inl (S.right a)) [Sum.inr 2, Sum.inr 0] (blacks.flatten.map Sum.inl)) (by
        intro h
        rcases mem_insAfter.mp h with h | ⟨-, h⟩
        · exact hBa (by simpa using h)
        · simp at h)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the vertices
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have := (R.vertCycle w hw).map_on Sum.inl inl_injective fun z _ => left_inv_inl C a z
      simpa using this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact isCycleList_pair (by simp) (left_inv_inr C a 1) (left_inv_inr C a 0)
      · exact isCycleList_pair (by simp) (left_inv_inr C a 3) (left_inv_inr C a 2)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact R.rootBlack w hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simpa [colouring, colour, map, left, newLeft, newLeftFun] using hwa
  · -- the black faces
    intro L' hL'
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
    obtain ⟨hcyc, hc⟩ := R.blackCycle L hL
    have ha : ∀ z ∈ L, z ≠ a := fun z hz e => by
      have := hc z hz; rw [e, hwa] at this; cases this
    refine ⟨?_, fun d hd => ?_⟩
    · by_cases hb : S.right a ∈ L
      · exact hcyc.insAfter Sum.inl inl_injective hb (by simp) (fun _ => Sum.inl_ne_inr) (fun _ => Sum.inl_ne_inr)
          (fun z hz hzb => face_inl C a (ha z hz) hzb) (face_b C a) (face_inr2 C a) (face_inr0 C a)
      · rw [insAfter_of_not_mem (by simpa using hb)]
        exact hcyc.map_on Sum.inl inl_injective fun z hz => face_inl C a (ha z hz) (fun e => hb (e ▸ hz))
    · rcases mem_insAfter.mp hd with hd | ⟨-, hd⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd; exact hc z hz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simpa [colouring, colour] using hwa
  · intro L' hL'
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
    exact ⟨hwhite L (R.whiteCycle L hL).1 (R.whiteCycle L hL).2, hwc L (R.whiteCycle L hL).2⟩
  · intro L' hL'
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
    exact ⟨hwhite L (R.outerCycle L hL).1 (R.outerCycle L hL).2, hwc L (R.outerCycle L hL).2⟩
  · -- the vertices cover once
    have e : List.flatMap (fun v : (D ⊕ Fin 4) × List (D ⊕ Fin 4) => v.1 :: v.2)
        (verts.map (fun v => ((Sum.inl v.1 : D ⊕ Fin 4), v.2.map Sum.inl)) ++
          [((Sum.inr 1 : D ⊕ Fin 4), [Sum.inr 0]), (Sum.inr 3, [Sum.inr 2])]) =
        (verts.flatMap fun v => v.1 :: v.2).map Sum.inl ++ [(Sum.inr 1 : D ⊕ Fin 4), Sum.inr 0, Sum.inr 3, Sum.inr 2] := by
      simp only [List.flatMap_append, List.map_flatMap, List.map_cons, List.flatMap_map]
      rfl
    rw [e, List.nodup_append]
    refine ⟨R.vertNodup.map inl_injective, by simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> cases hxy
  · intro d
    rcases d with x | i
    · have := R.vertCover x
      simp only [List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map]
      left
      obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp this
      refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
      simp only [List.mem_cons, List.mem_map] at hx ⊢
      rcases hx with rfl | hx
      · exact .inl rfl
      · exact .inr ⟨x, hx, rfl⟩
    · fin_cases i <;> simp
  · -- the faces cover once
    rw [hF']
    refine nodup_insAfter (by simp) (nodup_insAfter (by simp) (R.faceNodup.map inl_injective) ?_) ?_
    · intro y hy h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      obtain ⟨z, -, e⟩ := List.mem_map.mp h
      rcases hy with rfl | rfl <;> cases e
    · intro y hy h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases mem_insAfter.mp h with h | ⟨-, h⟩
      · obtain ⟨z, -, e⟩ := List.mem_map.mp h
        rcases hy with rfl | rfl <;> cases e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases hy with rfl | rfl <;> rcases h with h | h <;> cases h
  · intro d
    rw [hF']
    have hbF : (Sum.inl (S.right a) : D ⊕ Fin 4) ∈ F.map Sum.inl := List.mem_map_of_mem (R.face_cover _)
    have haF : (Sum.inl a : D ⊕ Fin 4) ∈ insAfter (.inl (S.right a)) [.inr 2, .inr 0] (F.map Sum.inl) :=
      mem_insAfter.mpr (.inl (List.mem_map_of_mem (R.face_cover a)))
    rcases d with x | i
    · exact mem_insAfter.mpr (.inl (mem_insAfter.mpr (.inl (List.mem_map_of_mem (R.face_cover x)))))
    · fin_cases i
      · exact mem_insAfter.mpr (.inl (mem_insAfter.mpr (.inr ⟨hbF, by simp⟩)))
      · exact mem_insAfter.mpr (.inr ⟨haF, by simp⟩)
      · exact mem_insAfter.mpr (.inl (mem_insAfter.mpr (.inr ⟨hbF, by simp⟩)))
      · exact mem_insAfter.mpr (.inr ⟨haF, by simp⟩)

end Subdivide

end SymPlGH.Decision.Even.Open
