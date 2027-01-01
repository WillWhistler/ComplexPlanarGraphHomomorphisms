module

public import SymPlGH.Paper.Section14RecordSeedMap

/-!
# The records of the seed map of an instance (Lemma 14.21)

The records of the seed map of an instance are those of a state (`instSeedMap_records`): the darts of every site are
one cycle of the inverse rotation from its root, whose corner is shaded; the faces are listed once each along the face
walk, each of one colour. Every unshaded face is listed from a dart of the left shore (`instSeedMap_ugood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open SymPlGH.Source.Rows
open scoped BigOperators

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (x : Input D)

attribute [local irreducible] rotP pairP halfDegree

theorem instSeedMap_half : (instSeedMap x).half = halfDegree x := rfl

theorem instSeedMap_shore (v : PublicExteriorSite (seedGraph x)) : (instSeedMap x).shore v = shoreSide v := rfl

/-- **The numbering of the darts of the seed map of an instance.** -/
def sdart : (instSeedMap x).D ≃ IDart x := instDart x

theorem host_sdart (d : (instSeedMap x).D) : ihost x (sdart x d) = d.1 := host_instDart x d

theorem sdart_root (v : PublicExteriorSite (seedGraph x)) : sdart x ((instSeedMap x).root v) = iroot x v :=
  (instDart_apply x _).trans ((dartAt_eq x _).trans rfl)

theorem sdart_left (d : (instSeedMap x).D) :
    sdart x ((instSeedMap x).S.left d) = rotP x (sdart x d) := instDart_seedLeft x d

theorem sdart_left_inv (d : (instSeedMap x).D) :
    sdart x ((instSeedMap x).S.left⁻¹ d) = (rotP x)⁻¹ (sdart x d) := instDart_seedLeft_inv x d

theorem sdart_right (d : (instSeedMap x).D) :
    sdart x ((instSeedMap x).S.right d) = pairP x (sdart x d) := instDart_right x d

theorem colour_instSeedMap (d : (instSeedMap x).D) : (instSeedMap x).C.faceColour d = icol x (sdart x d) := rfl

/-- A face listed along the walk from a dart, at the darts of the seed map. -/
def faceList' (d : IDart x) : List (instSeedMap x).D := (faceWalk x d).map (sdart x).symm

theorem blacks_eq : (instSeedMap x).blacks = (blackStarts x).map (faceList' x) := rfl

theorem whites_eq : (instSeedMap x).whites = (faceStarts x).tail.map (faceList' x) := rfl

/-- The outer face at the darts of the seed map. -/
def outerList' : List (IDart x) → List (instSeedMap x).D
  | [] => []
  | d :: _ => faceList' x d

theorem outer_eq' : (instSeedMap x).outer = outerList' x (faceStarts x) := rfl

theorem outer_eq {d : IDart x} {ds : List (IDart x)} (h : faceStarts x = d :: ds) :
    (instSeedMap x).outer = faceList' x d := by
  rw [outer_eq', h]
  rfl

theorem sdart_facePerm (d : (instSeedMap x).D) :
    sdart x (_root_.SymPlGH.Decision.Even.Open.facePerm (instSeedMap x).S d) = facePerm x (sdart x d) := by
  rw [_root_.SymPlGH.Decision.Even.Open.facePerm, Equiv.Perm.mul_apply, sdart_left, sdart_right, facePerm_eq,
    Equiv.Perm.mul_apply]

theorem isCycleList_faceList (d : IDart x) : IsCycleList (_root_.SymPlGH.Decision.Even.Open.facePerm (instSeedMap x).S) (faceList' x d) := by
  refine (isCycleList_orbitList (facePerm x) d).map _ (sdart x).symm.injective fun a => ?_
  apply (sdart x).injective
  rw [sdart_facePerm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem mem_faceList (d : IDart x) (d' : (instSeedMap x).D) :
    d' ∈ faceList' x d ↔ (facePerm x).SameCycle d (sdart x d') := by
  change d' ∈ (orbitList (facePerm x) d).map (sdart x).symm ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact (mem_orbitList _ _ _).mp hz
  · intro h
    exact ⟨sdart x d', (mem_orbitList _ _ _).mpr h, Equiv.symm_apply_apply _ _⟩

theorem colour_faceList {d : IDart x} {d' : (instSeedMap x).D} (h : d' ∈ faceList' x d) :
    (instSeedMap x).C.faceColour d' = icol x d := by
  rw [colour_instSeedMap, icol_of_sameCycle x ((mem_faceList x d d').mp h)]

theorem faceList_cons (d : IDart x) : ∃ t, faceList' x d = (sdart x).symm d :: t := by
  obtain ⟨t, ht⟩ := SeedData.orbitList_cons (facePerm x) d
  refine ⟨t.map (sdart x).symm, ?_⟩
  change (orbitList (facePerm x) d).map (sdart x).symm = _
  rw [ht, List.map_cons]

/-- An unshaded dart: the pairing of a shaded one. -/
theorem exists_white : ∃ y : IDart x, icol x y = false := by
  refine ⟨pairP x (firstBlack x (aSite x)), ?_⟩
  rw [icol_pair, firstBlack_col]
  rfl

theorem faceStarts_cons : ∃ d ds, faceStarts x = d :: ds := by
  obtain ⟨y, hy⟩ := exists_white x
  obtain ⟨d, hd, -⟩ := exists_start x y
  rw [hy] at hd
  have hm : d ∈ faceStarts x := by rw [faceStarts_eq, mem_starts]; exact hd
  cases h : faceStarts x with
  | nil => rw [h] at hm; simp at hm
  | cons a l => exact ⟨a, l, rfl⟩

theorem isStart_of_mem_starts {c : Bool} {d : IDart x} (h : d ∈ starts x c) : IsStart x c d := (mem_starts x c d).mp h

theorem starts_disjoint : List.Disjoint (blackStarts x) (faceStarts x) := by
  rw [List.disjoint_iff_ne]
  rintro a ha b hb rfl
  have h1 := (isStart_of_mem_starts x ha).1
  have h2 := (isStart_of_mem_starts x (by rw [← faceStarts_eq]; exact hb)).1
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- **The records of the seed map of an instance are those of a state.** -/
theorem instSeedMap_records : RecInv (instSeedMap x).S (instSeedMap x).C
    ((Finset.univ.toList : List (PublicExteriorSite (seedGraph x))).map fun v =>
      ((instSeedMap x).root v, (instSeedMap x).rest v)) (instSeedMap x).blacks (instSeedMap x).whites
    [(instSeedMap x).outer] := by
  obtain ⟨d₀, ds, hds⟩ := faceStarts_cons x
  have hout : (instSeedMap x).outer = faceList' x d₀ := outer_eq x hds
  have hwh : (instSeedMap x).whites = ds.map (faceList' x) := by rw [whites_eq, hds]; rfl
  have hbl : (instSeedMap x).blacks = (blackStarts x).map (faceList' x) := blacks_eq x
  have hw : ∀ d ∈ d₀ :: ds, IsStart x false d := fun d hd => by
    rw [← hds, faceStarts_eq] at hd; exact isStart_of_mem_starts x hd
  have hb : ∀ d ∈ blackStarts x, IsStart x true d := fun d hd => isStart_of_mem_starts x hd
  have hS : (blackStarts x ++ ds ++ [d₀]).Nodup := by
    have h1 : (blackStarts x ++ faceStarts x).Nodup :=
      List.nodup_append.mpr ⟨starts_nodup x true, starts_nodup x false, fun a ha b hb' => List.disjoint_iff_ne.mp
        (starts_disjoint x) a ha b hb'⟩
    rw [hds] at h1
    refine (List.Perm.nodup_iff ?_).mp h1
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_singleton _ _).symm
  have hfaces : (instSeedMap x).blacks ++ (instSeedMap x).whites ++ [(instSeedMap x).outer] =
      (blackStarts x ++ ds ++ [d₀]).map (faceList' x) := by
    rw [hbl, hwh, hout, List.map_append, List.map_append, List.map_singleton]
  have hflat : ((blackStarts x ++ ds ++ [d₀]).map (faceList' x)).flatten =
      ((blackStarts x ++ ds ++ [d₀]).flatMap (faceWalk x)).map (sdart x).symm := by
    rw [List.map_flatMap]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact (instSeedMap x).isCycleList_vert w
  · intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    rw [colour_instSeedMap, sdart_left, sdart_root]
    exact iroot_col x w
  · intro L hL
    rw [hbl] at hL
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hL
    exact ⟨isCycleList_faceList x d, fun e he => by rw [colour_faceList x he]; exact (hb d hd).1⟩
  · intro L hL
    rw [hwh] at hL
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hL
    exact ⟨isCycleList_faceList x d, fun e he => by
      rw [colour_faceList x he]; exact (hw d (List.mem_cons_of_mem _ hd)).1⟩
  · intro L hL
    rw [List.mem_singleton.mp hL, hout]
    exact ⟨isCycleList_faceList x d₀, fun e he => by rw [colour_faceList x he]; exact (hw d₀ List.mem_cons_self).1⟩
  · rw [List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨fun v _ => ((instSeedMap x).isCycleList_vert v).nodup,
      (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hvw d hd₁ hd₂ => hvw ?_⟩
    exact ((instSeedMap x).fst_of_mem_root_cons_rest hd₁).symm.trans
      ((instSeedMap x).fst_of_mem_root_cons_rest hd₂)
  · intro d
    rw [List.flatMap_map]
    exact List.mem_flatMap.mpr ⟨d.1, Finset.mem_toList.mpr (Finset.mem_univ _),
      (instSeedMap x).mem_root_cons_rest d⟩
  · rw [hfaces, hflat]
    refine List.Nodup.map (sdart x).symm.injective (nodup_flatMap_walks x _ hS fun d hd => ?_)
    rcases List.mem_append.mp hd with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨true, hb d h⟩
      · exact ⟨false, hw d (List.mem_cons_of_mem _ h)⟩
    · exact ⟨false, hw d (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)⟩
  · intro d'
    rw [hfaces]
    obtain ⟨d, hd, hdy⟩ := exists_start x (sdart x d')
    have hmem : d' ∈ faceList' x d := (mem_faceList x d d').mpr hdy
    refine List.mem_flatten.mpr ⟨faceList' x d, List.mem_map_of_mem ?_, hmem⟩
    cases hc : icol x (sdart x d')
    · rw [hc] at hd
      have : d ∈ d₀ :: ds := by rw [← hds, faceStarts_eq, mem_starts]; exact hd
      rcases List.mem_cons.mp this with h | h
      · exact List.mem_append_right _ (List.mem_singleton.mpr h)
      · exact List.mem_append_left _ (List.mem_append_right _ h)
    · rw [hc] at hd
      exact List.mem_append_left _ (List.mem_append_left _ ((mem_starts x true d).mpr hd))

theorem shore_symm_start {d : IDart x} {c : Bool} (h : IsStart x c d) :
    (instSeedMap x).shore ((sdart x).symm d).1 = false := by
  rw [instSeedMap_shore, ← host_sdart x ((sdart x).symm d), Equiv.apply_symm_apply]
  exact (atLeft_iff x d).mp h.2.1

/-- **The seed map of an instance has the laws of a seed map without marks.** -/
theorem instSeedMap_ugood : (instSeedMap x).UGood := by
  obtain ⟨d₀, ds, hds⟩ := faceStarts_cons x
  have hw : ∀ d ∈ d₀ :: ds, IsStart x false d := fun d hd => by
    rw [← hds, faceStarts_eq] at hd; exact isStart_of_mem_starts x hd
  refine ⟨instSeedMap_records x, fun L hL => ?_, ?_⟩
  · rw [whites_eq, hds] at hL
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hL
    obtain ⟨t, ht⟩ := faceList_cons x d
    exact ⟨_, t, ht, shore_symm_start x (hw d (List.mem_cons_of_mem _ hd))⟩
  · have hout : (instSeedMap x).outer = faceList' x d₀ := outer_eq x hds
    obtain ⟨t, ht⟩ := faceList_cons x d₀
    exact ⟨_, t, hout.trans ht, shore_symm_start x (hw d₀ List.mem_cons_self)⟩

end Instance

end SymPlGH.Paper.Section14Record
