module

public import SymPlGH.Even.Direct.White.WhiteBigonCut
public import SymPlGH.Even.Direct.White.WhiteBigonShape
public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Even.Direct.WellFormedStep
public import SymPlGH.Even.Direct.DrawingStep
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove
public import SymPlGH.Even.Direct.ShapeCounts
public import SymPlGH.Even.Direct.RegionPlanar

/-!
# The move on a bare white bigon keeps the drawing plane

See Theorem 14.10 and Lemma 14.23. When the legs of every COPY node follow the
rotation at its vertex (`copy_rot`), the legs of the two deleted corners of a bare white bigon follow the legs of the
surviving corners at their vertices. The region of the bigon, its two COPY nodes and four corners, then contracts to
one row, and the merged face is its split into two consecutive blocks (`Macro.isPlanar_of_regionSplit`,
`RowsPlanar.split`): `tag3WriteBare_isPlanar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- In a list without repetitions, an entry followed by another starts a rotation of the list, and the list without
the first entry is a rotation starting at the second. -/
theorem rot_erase_of_formPerm {α : Type} [DecidableEq α] {l : List α} {x y : α} (nd : l.Nodup) (hx : x ∈ l)
    (hxy : l.formPerm x = y) (ne : x ≠ y) :
    ∃ rest, l.IsRotated (x :: y :: rest) ∧ (l.erase x).IsRotated (y :: rest) := by
  obtain ⟨P, S, rfl⟩ := List.append_of_mem hx
  have xP : x ∉ P := fun h => by
    have := (List.nodup_append.mp nd).2.2 x h x List.mem_cons_self
    exact this rfl
  have er : (P ++ x :: S).erase x = P ++ S := by
    rw [List.erase_append_right _ xP, List.erase_cons_head]
  have rot : (P ++ x :: S).IsRotated (x :: (S ++ P)) := by
    have := List.isRotated_append (l := P) (l' := x :: S)
    simpa using this
  have nd' : (x :: (S ++ P)).Nodup := rot.nodup_iff.mp nd
  have fp : (x :: (S ++ P)).formPerm x = y := by
    rw [← List.formPerm_eq_of_isRotated nd rot]; exact hxy
  cases hSP : S ++ P with
  | nil =>
      rw [hSP] at fp
      simp at fp
      exact absurd fp ne
  | cons s rest =>
      rw [hSP] at fp nd'
      rw [List.formPerm_apply_head _ _ _ nd'] at fp
      subst fp
      refine ⟨rest, by rw [← hSP]; exact rot, ?_⟩
      rw [er]
      cases S with
      | nil =>
          simp only [List.nil_append] at hSP
          rw [List.append_nil, hSP]
      | cons s' S' =>
          simp only [List.cons_append, List.cons.injEq] at hSP
          obtain ⟨rfl, hr⟩ := hSP
          rw [← hr]
          have := List.isRotated_append (l := P) (l' := s' :: S')
          simpa using this

namespace LiveMap

variable {M : LiveMap}

/-- **The corners of a white bigon at one vertex follow each other** (Theorem 14.10): two rotation
steps lead from the deleted
corner of each shore to the surviving corner of the other shore at the same vertex. -/
theorem WhiteBigonAt.rot_rot (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d) :
    M.rot (M.rot (M.bigonP d)) = M.face (M.bigonQ d) ∧ M.rot (M.rot (M.bigonQ d)) = M.face (M.bigonP d) := by
  obtain ⟨-, -, fe, -, -, -, -, -, -, -, -, fp₁, fp₂⟩ := b.facts col
  have r₁ : M.rot (M.pair (M.face d)) = d := fe
  unfold bigonP bigonQ
  split_ifs
  · refine ⟨?_, ?_⟩
    · rw [r₁, fp₁]
    · show M.rot (M.face d) = M.face (M.pair (M.face d))
      rw [fp₂]
  · refine ⟨?_, ?_⟩
    · show M.rot (M.face d) = M.face (M.pair (M.face d))
      rw [fp₂]
    · rw [r₁, fp₁]

end LiveMap

/-- Erasing an image is mapping the erased list when only `a` maps to `f a`. -/
theorem erase_map_of_injOn {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (a : α) :
    ∀ l : List α, (∀ x ∈ l, f x = f a → x = a) → (l.map f).erase (f a) = (l.erase a).map f
  | [], _ => rfl
  | x :: l, h => by
      by_cases e : x = a
      · subst e; simp
      · have fe : f x ≠ f a := fun h' => e (h x List.mem_cons_self h')
        rw [List.map_cons, List.erase_cons_tail (by simpa using fe), List.erase_cons_tail (by simpa using e),
          List.map_cons, erase_map_of_injOn f a l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The legs of a COPY node read from the root of a dart, when they follow the rotation: the root of the dart two
rotation steps on comes next. -/
theorem legs_adjacent (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (rinj : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, root i = root j → i = j)
    (copy_rot : ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Nodup ∧ bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
      legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i))
    (a c : ℕ) (ha : a ∈ M.blackDarts) (hc : M.rot (M.rot a) = c) (hac : a ≠ c) (hv : M.vertex a ∈ M.vertexReps) :
    (legs (M.vertex a)).Nodup ∧ ∃ rest, (legs (M.vertex a)).IsRotated (root a :: root c :: rest) ∧
      ((legs (M.vertex a)).erase (root a)).IsRotated (root c :: rest) := by
  obtain ⟨bs, ndb, pb, hl, fol⟩ := copy_rot _ hv
  have abs : a ∈ bs := pb.symm.subset (List.mem_filter.mpr ⟨ha, by simp⟩)
  have bsB : ∀ i ∈ bs, i ∈ M.blackDarts := fun i hi => (List.mem_filter.mp (pb.subset hi)).1
  obtain ⟨rest, r₁, r₂⟩ := rot_erase_of_formPerm ndb abs (by rw [fol a abs, hc]) hac
  have injOn : ∀ i ∈ bs, ∀ j ∈ bs, root i = root j → i = j := fun i hi j hj => rinj i (bsB i hi) j (bsB j hj)
  refine ⟨by rw [hl]; exact List.Nodup.map_on injOn ndb, rest.map root, ?_, ?_⟩
  · rw [hl]; simpa using r₁.map root
  · rw [hl, erase_map_of_injOn root a bs fun x hx e => injOn x hx a abs e]
    simpa using r₂.map root

end SymPlGH.Record.Direct
