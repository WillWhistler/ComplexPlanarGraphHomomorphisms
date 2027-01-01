module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleTables
public import SymPlGH.Bridge.Numeric.NumericMapFaceParentDartCorrect

/-!
# The faces of a plane component and the order of the dual tree

The faces of the combinatorial map of a component are named by their least
dart; two darts have the same name exactly when they lie on the same face of
the rotation system. The scheduled faces are the faces other than the root,
each once, ordered by their distance from the root in the dual graph. Every
scheduled face comes with a parent dart: its reverse lies on the face, and the
dart itself lies on the root or on an earlier scheduled face.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization
open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Bridge

/-! ### Lists sorted by a rank -/

section Sorted

variable (reps : List ℕ) (rank : ℕ → ℕ) (B : ℕ)

/-- The nonzero entries of `reps` by increasing rank below `B`, ties in the order of `reps`. -/
def rankSorted : List ℕ :=
  (List.range B).flatMap fun r => reps.filter fun f => decide (f ≠ 0 ∧ rank f = r)

theorem mem_rankSorted (f : ℕ) : f ∈ rankSorted reps rank B ↔ f ∈ reps ∧ f ≠ 0 ∧ rank f < B := by
  simp only [rankSorted, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, hf, hf0, rfl⟩
    exact ⟨hf, hf0, hr⟩
  · rintro ⟨hf, hf0, hr⟩
    exact ⟨_, hr, hf, hf0, rfl⟩

theorem rankSorted_nodup (h : reps.Nodup) : (rankSorted reps rank B).Nodup := by
  unfold rankSorted
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => h.filter _, ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun r _ s _ hrs => ?_
  intro x hx hx'
  simp only [List.mem_filter, decide_eq_true_eq] at hx hx'
  exact hrs (hx.2.2.symm.trans hx'.2.2)

theorem rankSorted_pairwise : (rankSorted reps rank B).Pairwise fun f g => rank f ≤ rank g := by
  unfold rankSorted
  rw [List.pairwise_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · refine List.pairwise_of_forall_mem_list fun x hx y hy => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    rw [hx.2.2, hy.2.2]
  · refine (List.pairwise_lt_range).imp fun {r s} hrs x hx y hy => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    rw [hx.2.2, hy.2.2]
    exact hrs.le

theorem lt_of_rank_lt {i j : ℕ} (hi : i < (rankSorted reps rank B).length)
    (hj : j < (rankSorted reps rank B).length)
    (h : rank (rankSorted reps rank B)[j] < rank (rankSorted reps rank B)[i]) : j < i := by
  by_contra hji
  rcases Nat.lt_or_ge i j with hij | hij
  · have := List.pairwise_iff_getElem.mp (rankSorted_pairwise reps rank B) i j hi hj hij
    omega
  · have : i = j := by omega
    subst this
    omega

end Sorted

/-! ### Faces and their names -/

theorem filterMap_getElem?_of_isSome {α β : Type*} (h : α → Option β) (l : List α)
    (hs : ∀ x ∈ l, (h x).isSome) (i : ℕ) : (l.filterMap h)[i]? = (l[i]?).bind h := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs a (by simp))
    rw [List.filterMap_cons, hb]
    simp only
    cases i with
    | zero => simp [hb]
    | succ i => simpa using ih (fun x hx => hs x (by simp [hx])) i

theorem filterMap_length_of_isSome {α β : Type*} (h : α → Option β) (l : List α)
    (hs : ∀ x ∈ l, (h x).isSome) : (l.filterMap h).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs a (by simp))
    rw [List.filterMap_cons, hb]
    simp [ih (fun x hx => hs x (by simp [hx]))]

variable (c : PlaneComponent)

/-- The name of the face of a dart: the least dart number on its face. -/
def faceName (a : Dart (Fin c.graph.edges.length)) : ℕ :=
  (mapFaceId (componentMap c) (dartEquiv _ a)).val

/-- The face permutation on dart numbers. -/
def facePermNum : Equiv.Perm (Fin (2 * c.graph.edges.length)) :=
  (dartEquiv _).symm.trans (c.rotation.facePerm.trans (dartEquiv _))

theorem faceRotation_eq : (componentMap c).faceRotation = ⇑(facePermNum c) := by
  funext d
  obtain ⟨a, rfl⟩ := (dartEquiv _).surjective d
  rw [componentMap_faceRotation]
  simp only [facePermNum, Equiv.trans_apply, Equiv.symm_apply_apply]; exact rfl

theorem mapFaceId_eq_iff (d d' : Fin (2 * c.graph.edges.length)) :
    mapFaceId (componentMap c) d = mapFaceId (componentMap c) d' ↔
        (facePermNum c).SameCycle d d' := by
  unfold mapFaceId
  rw [faceRotation_eq]
  exact permutationOrbitId_eq_iff_sameCycle _ _ _

/-- **Names of faces**: two darts have the same face name exactly when they lie
on the same face. -/
theorem faceName_eq_iff (a b : Dart (Fin c.graph.edges.length)) :
    faceName c a = faceName c b ↔ c.rotation.faceOf a = c.rotation.faceOf b := by
  rw [faceOf_eq_iff, sameCycle_iff_of_intertwine c.rotation.facePerm (facePermNum c) (dartEquiv _)
    (fun a => by simp only [facePermNum, Equiv.trans_apply, Equiv.symm_apply_apply]),
    ← mapFaceId_eq_iff]
  exact Fin.val_inj

theorem faceIds_eq : faceIds c.raw =
    List.ofFn fun d : Fin (2 * c.graph.edges.length) => (mapFaceId (componentMap c) d).val := by
  rw [faceIds, mapTables_eq]
  exact numericMapAllFaceIdentifiersProgram_mapCode _

theorem faceIds_getD (a : Dart (Fin c.graph.edges.length)) :
    (faceIds c.raw).getD (dartEquiv _ a).val 0 = faceName c a := by
  rw [faceIds_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [faceName]

theorem faceName_reverse (a : Dart (Fin c.graph.edges.length)) :
    faceName c (reversePerm _ a) = (mapFaceId (componentMap c)
        ((componentMap c).pairing (dartEquiv _ a))).val := by
  rw [componentMap_pairing]
  rfl

/-- The root: the face of dart `0`, named `0`. -/
def rootFace (hm : 0 < c.graph.edges.length) : NumericFace (componentMap c) :=
  ⟨⟨0, by change 0 < 2 * _; omega⟩, by
    apply Fin.ext
    have := permutationOrbitId_le (componentMap c).faceRotation ⟨0, by change 0 < 2 * _; omega⟩
    exact Nat.le_zero.mp (Fin.le_def.mp this)⟩

/-- The dart numbered `0`. -/
def rootDart (hm : 0 < c.graph.edges.length) : Dart (Fin c.graph.edges.length) :=
  (dartEquiv _).symm ⟨0, by omega⟩

theorem faceName_rootDart (hm : 0 < c.graph.edges.length) : faceName c (rootDart c hm) = 0 := by
  have := (rootFace c hm).property
  simp only [faceName, rootDart, Equiv.apply_symm_apply]
  exact congrArg Fin.val this

theorem faceName_eq_zero_iff (hm : 0 < c.graph.edges.length) (a : Dart (Fin c.graph.edges.length)) :
    faceName c a = 0 ↔ c.rotation.faceOf a = c.rotation.faceOf (rootDart c hm) := by
  rw [← faceName_eq_iff, faceName_rootDart]

/-! ### The representatives and ranks -/

theorem reps_eq : numericMapFaceRepresentatives (mapTables c.raw) =
    ((List.finRange (2 * c.graph.edges.length)).filter
      fun d => decide (d.val = (mapFaceId (componentMap c) d).val)).map Fin.val := by
  rw [mapTables_eq, ← numericMapFaceRepresentativeProgram_run]
  exact numericMapFaceRepresentativeProgram_mapCode_eq_finRange _

theorem reps_nodup : (numericMapFaceRepresentatives (mapTables c.raw)).Nodup := by
  rw [reps_eq]
  exact ((List.nodup_finRange _).filter _).map Fin.val_injective

theorem mem_reps (f : ℕ) : f ∈ numericMapFaceRepresentatives (mapTables c.raw) ↔
    ∃ d : Fin (2 * c.graph.edges.length), d.val = f ∧ mapFaceId (componentMap c) d = d := by
  rw [mapTables_eq, ← numericMapFaceRepresentativeProgram_run]
  exact mem_numericMapFaceRepresentativeProgram_mapCode _ f

theorem faceName_mem_reps (a : Dart (Fin c.graph.edges.length)) :
    faceName c a ∈ numericMapFaceRepresentatives (mapTables c.raw) := by
  rw [mem_reps]
  refine ⟨mapFaceId (componentMap c) (dartEquiv _ a), rfl, ?_⟩
  exact (numericFaceOfDart (componentMap c) (componentMap_wellFormed c) (dartEquiv _ a)).property

theorem reps_faceName {f : ℕ} (hf : f ∈ numericMapFaceRepresentatives (mapTables c.raw)) :
    ∃ a, faceName c a = f := by
  obtain ⟨d, rfl, hd⟩ := (mem_reps c f).mp hf
  exact ⟨(dartEquiv _).symm d, by simp [faceName, hd]⟩

/-- The numeric face of a representative. -/
def repFace {f : ℕ} (hf : f ∈ numericMapFaceRepresentatives (mapTables c.raw)) :
    NumericFace (componentMap c) :=
  ⟨⟨f, by obtain ⟨d, hd, -⟩ := (mem_reps c f).mp hf; exact hd ▸ d.isLt⟩, by
    obtain ⟨d, hd, hdd⟩ := (mem_reps c f).mp hf
    subst hd
    exact hdd⟩

theorem faceRank_eq (hm : 0 < c.graph.edges.length) {f : ℕ}
    (hf : f ∈ numericMapFaceRepresentatives (mapTables c.raw)) :
    faceRank c.raw f = numericMapFaceFirstArrival (componentMap c) (componentMap_wellFormed c)
      (rootFace c hm) (repFace c hf) := by
  rw [faceRank, mapTables_eq]
  exact numericMapFaceFirstArrivalProgram_mapCode _ _ (rootFace c hm) (repFace c hf)

theorem faceRank_lt (hm : 0 < c.graph.edges.length) {f : ℕ}
    (hf : f ∈ numericMapFaceRepresentatives (mapTables c.raw)) :
    faceRank c.raw f < 2 * c.graph.edges.length + 2 := by
  rw [faceRank_eq c hm hf, numericMapFaceFirstArrival, numericDirectedFirstArrival]
  split
  · rename_i h
    have := numericDirectedFirstArrival_le_count _ _ _ h
    unfold numericDirectedFirstArrival at this
    rw [dite_eq_left h] at this
    change _ ≤ 2 * _ at this
    omega
  · change 2 * _ + 1 < _
    omega

/-! ### The scheduled faces -/

theorem scheduleFaces_eq : scheduleFaces c.raw =
    rankSorted (numericMapFaceRepresentatives (mapTables c.raw)) (faceRank c.raw)
      (2 * c.graph.edges.length + 2) := rfl

theorem scheduleFaces_nodup : (scheduleFaces c.raw).Nodup := by
  rw [scheduleFaces_eq]
  exact rankSorted_nodup _ _ _ (reps_nodup c)

theorem scheduleFaces_eq_nil (hm : c.graph.edges.length = 0) : scheduleFaces c.raw = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro f hf
  rw [scheduleFaces_eq, mem_rankSorted] at hf
  obtain ⟨d, -, -⟩ := (mem_reps c f).mp hf.1
  have := d.isLt
  change _ < 2 * _ at this
  omega

/-- **Every face other than the root is scheduled.** -/
theorem faceName_mem_scheduleFaces (hm : 0 < c.graph.edges.length)
    (a : Dart (Fin c.graph.edges.length)) :
    faceName c a ∈ scheduleFaces c.raw ↔ faceName c a ≠ 0 := by
  rw [scheduleFaces_eq, mem_rankSorted]
  exact ⟨fun h => h.2.1, fun h => ⟨faceName_mem_reps c a, h, faceRank_lt c hm
      (faceName_mem_reps c a)⟩⟩

theorem scheduleFaces_faceName {f : ℕ} (hf : f ∈ scheduleFaces c.raw) : (∃ a, faceName c a = f) ∧
    f ≠ 0 := by
  rw [scheduleFaces_eq, mem_rankSorted] at hf
  exact ⟨reps_faceName c hf.1, hf.2.1⟩

/-- The parent selection of a scheduled face. -/
theorem parent_isSome (hm : 0 < c.graph.edges.length) {f : ℕ} (hf : f ∈ scheduleFaces c.raw) :
    ∃ p : Dart (Fin c.graph.edges.length),
      numericMapFaceParentDartProgram.run ((mapTables c.raw, 0), f) =
        some ((dartEquiv _ p).val, (faceName c p, f)) ∧
      faceName c (reversePerm _ p) = f ∧ faceRank c.raw (faceName c p) < faceRank c.raw f := by
  have hf' := hf
  rw [scheduleFaces_eq, mem_rankSorted] at hf'
  have hne : repFace c hf'.1 ≠ rootFace c hm := by
    intro h
    exact hf'.2.1 (congrArg (fun x : NumericFace (componentMap c) => x.val.val) h)
  obtain ⟨dart, hrun, hafter, hrank⟩ := numericMapFaceParentDartProgram_nonroot (componentMap c)
    (componentMap_wellFormed c) (componentMap_connected c hm) (rootFace c hm) (repFace c hf'.1) hne
  let d : Fin (2 * c.graph.edges.length) := dart
  have hd : dartEquiv _ ((dartEquiv _).symm d) = d := Equiv.apply_symm_apply _ _
  refine ⟨(dartEquiv _).symm d, ?_, ?_, ?_⟩
  · rw [mapTables_eq]
    refine hrun.trans ?_
    unfold faceName
    rw [hd]
    rfl
  · rw [faceName_reverse, hd]
    exact congrArg (fun x : NumericFace (componentMap c) => x.val.val) hafter
  · have hb := faceName_mem_reps c ((dartEquiv _).symm d)
    rw [faceRank_eq c hm hb, faceRank_eq c hm hf'.1]
    have hbe : repFace c hb = numericFaceBefore (componentMap c)
        (componentMap_wellFormed c) dart := by
      apply Subtype.ext
      apply Fin.ext
      change faceName c _ = _
      unfold faceName
      rw [hd]
      rfl
    rw [hbe]
    exact hrank

/-- **The parent darts** (Section 48): the `i`-th scheduled dart has
its reverse on the `i`-th scheduled face, and lies itself on the root face or
on an earlier scheduled face. -/
theorem scheduleDarts_spec (hm : 0 < c.graph.edges.length) :
    (scheduleDarts c.raw).length = (scheduleFaces c.raw).length ∧
      ∀ i (hi : i < (scheduleFaces c.raw).length), ∃ p : Dart (Fin c.graph.edges.length),
        (scheduleDarts c.raw)[i]? = some (dartEquiv _ p).val ∧
        faceName c (reversePerm _ p) = (scheduleFaces c.raw)[i] ∧
        faceName c p ∈ 0 :: (scheduleFaces c.raw).take i := by
  have hs : ∀ f ∈ scheduleFaces c.raw,
      ((numericMapFaceParentDartProgram.run ((mapTables c.raw, 0), f)).map Prod.fst).isSome := by
    intro f hf
    obtain ⟨p, hp, -⟩ := parent_isSome c hm hf
    simp [hp]
  refine ⟨filterMap_length_of_isSome _ _ hs, fun i hi => ?_⟩
  obtain ⟨p, hp, hrev, hrank⟩ := parent_isSome c hm (List.getElem_mem hi)
  refine ⟨p, ?_, hrev, ?_⟩
  · rw [scheduleDarts, filterMap_getElem?_of_isSome _ _ hs, List.getElem?_eq_getElem hi]
    rw [Option.bind_some, hp]
    rfl
  · by_cases h0 : faceName c p = 0
    · rw [h0]; exact List.mem_cons_self
    refine List.mem_cons_of_mem _ ?_
    have hmem := (faceName_mem_scheduleFaces c hm p).mpr h0
    obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hmem
    have hji : j < i := by
      have h' : faceRank c.raw (scheduleFaces c.raw)[j] < faceRank c.raw
          (scheduleFaces c.raw)[i] := by
        rw [hjp]; exact hrank
      exact lt_of_rank_lt _ _ _ hi hj h'
    rw [← hjp]
    exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩

end SymPlGH.Paper.Witnesses
