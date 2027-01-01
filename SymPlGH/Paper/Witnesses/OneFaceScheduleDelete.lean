module

public import SymPlGH.Paper.Witnesses.MapSurgery

/-!
# Deleting a set of edges, and relabelling edges

A bijection of edge sets that keeps the endpoints of every edge and maps the
rotation rows to each other carries faces to faces, the number of faces and
the connectivity. Deleting a set of edges keeps the cyclic order of the other
darts at each vertex. Deleting one more edge from the result is, up to such a
relabelling, deleting the larger set.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization

theorem filterMap_eq_map_of {α β : Type*} {f : α → Option β} {g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = some (g a)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, h a (by simp), List.map_cons, ih (fun x hx => h x (by simp [hx]))]

/-! ### Relabelling edges -/

section Iso

variable {V E E' : Type} [Fintype V] [Fintype E] [Fintype E'] [DecidableEq E] [DecidableEq E']
  {G : PlanarHom.MultiGraph V E} {G' : PlanarHom.MultiGraph V E'}

/-- **A relabelling of edges** between two rotation systems on the same
vertices: a bijection of the edges keeping both endpoints and mapping every
rotation row to the other. -/
structure RowsIso (R : RotationRows G) (R' : RotationRows G') where
  φ : E ≃ E'
  src : ∀ e, G'.src (φ e) = G.src e
  dst : ∀ e, G'.dst (φ e) = G.dst e
  row : ∀ v, R'.row v = (R.row v).map fun a => (φ a.1, a.2)

namespace RowsIso

variable {R : RotationRows G} {R' : RotationRows G'} (I : RowsIso R R')

/-- The relabelling on darts. -/
def dartMap : Dart E ≃ Dart E' := Equiv.prodCongr I.φ (Equiv.refl Bool)

omit [Fintype V] [Fintype E] [Fintype E'] in
@[simp] theorem dartMap_apply (a : Dart E) : I.dartMap a = (I.φ a.1, a.2) := rfl

omit [Fintype V] [Fintype E] [Fintype E'] in
theorem dartPair_dartMap (a : Dart E) : G'.dartPair (I.dartMap a) = G.dartPair a := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [MultiGraph.dartPair, I.src, I.dst]

omit [Fintype V] [Fintype E] [Fintype E'] in
theorem rotation_dartMap (a : Dart E) : R'.rotation (I.dartMap a) = I.dartMap (R.rotation a) := by
  rw [RotationRows.rotation_apply, RotationRows.rotation_apply, I.dartPair_dartMap, I.row]
  exact formPerm_map_apply (fun a : Dart E => (I.φ a.1, a.2)) I.dartMap.injective _ _

omit [Fintype V] [Fintype E] [Fintype E'] in
theorem facePerm_dartMap (a : Dart E) : R'.facePerm (I.dartMap a) = I.dartMap (R.facePerm a) := by
  rw [facePerm_apply, facePerm_apply, ← I.rotation_dartMap]
  rfl

omit [Fintype V] [Fintype E'] in
theorem faceOf_dartMap_iff (a b : Dart E) :
    R'.faceOf (I.dartMap a) = R'.faceOf (I.dartMap b) ↔ R.faceOf a = R.faceOf b := by
  rw [faceOf_eq_iff, faceOf_eq_iff,
    sameCycle_iff_of_intertwine R.facePerm R'.facePerm I.dartMap
        (fun a => (I.facePerm_dartMap a).symm)]

/-- The faces correspond. -/
noncomputable def faceEquiv : R.Face ≃ R'.Face :=
  Quotient.congr I.dartMap fun a b => by
    change R.facePerm.SameCycle a b ↔ R'.facePerm.SameCycle (I.dartMap a) (I.dartMap b)
    rw [← faceOf_eq_iff, ← faceOf_eq_iff, I.faceOf_dartMap_iff]

include I in
omit [Fintype V] in
theorem card_face : Fintype.card R'.Face = Fintype.card R.Face :=
  (Fintype.card_congr I.faceEquiv).symm

include I in
omit [Fintype V] in
theorem componentSetoid_iff (u v : V) :
    G'.componentSetoid Finset.univ u v ↔ G.componentSetoid Finset.univ u v := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨e, -, rfl, rfl⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨I.φ.symm e,
          Finset.mem_univ _, by rw [← I.src, apply_symm_apply],
        by rw [← I.dst, apply_symm_apply]⟩
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨e, -, rfl, rfl⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨I.φ e, Finset.mem_univ _, I.src e, I.dst e⟩
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

include I in
omit [Fintype V] in
theorem card_edges : Fintype.card E' = Fintype.card E := (Fintype.card_congr I.φ).symm

end RowsIso

end Iso

/-! ### Deleting a set of edges -/

section Delete

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : PlanarHom.MultiGraph V E)

/-- The multigraph without the edges of `S`. -/
def deleteEdges (S : Finset E) : PlanarHom.MultiGraph V {f : E // f ∉ S} where
  src f := G.src f.1
  dst f := G.dst f.1

variable {G}

/-- A dart off `S`, read in the original graph. -/
def liftSet {S : Finset E} (a : Dart {f : E // f ∉ S}) : Dart E := (a.1.1, a.2)

omit [Fintype E] [DecidableEq E] in
theorem liftSet_injective {S : Finset E} : Function.Injective (liftSet (S := S)) := by
  rintro ⟨⟨f, hf⟩, b⟩ ⟨⟨g, hg⟩, c⟩ h
  simp only [liftSet, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- A dart of the original graph off `S`, as a dart of the deleted graph. -/
def restrictSet (S : Finset E) (a : Dart E) : Option (Dart {f : E // f ∉ S}) :=
  if h : a.1 ∈ S then none else some (⟨a.1, h⟩, a.2)

omit [Fintype E] in
theorem restrictSet_eq_some {S : Finset E} {a : Dart E} {a' : Dart {f : E // f ∉ S}} :
    restrictSet S a = some a' ↔ liftSet a' = a := by
  rcases a with ⟨f, b⟩
  rcases a' with ⟨⟨g, hg⟩, c⟩
  unfold restrictSet liftSet
  by_cases h : f ∈ S
  · simp only [h, dite_true, reduceCtorEq, false_iff, Prod.mk.injEq, not_and]
    intro hgf
    exact absurd (hgf ▸ h) hg
  · simp only [h, dite_false, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem dartPair_deleteEdges {S : Finset E} (a : Dart {f : E // f ∉ S}) :
    (deleteEdges G S).dartPair a = G.dartPair (liftSet a) := by
  unfold MultiGraph.dartPair liftSet deleteEdges
  rfl

/-- **The rotation system after deleting `S`**: each vertex keeps the cyclic
order of its other darts. -/
def deleteRows (R : RotationRows G) (S : Finset E) : RotationRows (deleteEdges G S) where
  row v := (R.row v).filterMap (restrictSet S)
  nodup v := by
    refine (R.nodup v).filterMap ?_
    intro a a' b ha ha'
    rw [Option.mem_def, restrictSet_eq_some] at ha ha'
    rw [← ha, ← ha']
  mem v a := by
    rw [List.mem_filterMap, dartPair_deleteEdges]
    constructor
    · rintro ⟨x, hx, hxa⟩
      rw [restrictSet_eq_some] at hxa
      subst hxa
      exact (R.mem v _).mp hx
    · intro h
      exact ⟨liftSet a, (R.mem v _).mpr h, restrictSet_eq_some.mpr rfl⟩

/-- Deleting nothing is a relabelling. -/
def deleteRowsEmpty (R : RotationRows G) : RowsIso R (deleteRows R ∅) where
  φ := (Equiv.subtypeUnivEquiv (fun _ => Finset.notMem_empty _)).symm
  src _ := rfl
  dst _ := rfl
  row v := by
    refine filterMap_eq_map_of fun a _ => ?_
    simp [restrictSet]

omit [Fintype V] [Fintype E] in
theorem deleteRowsEmpty_lift (R : RotationRows G) (a : Dart E) :
    liftSet ((deleteRowsEmpty R).dartMap a) = a := rfl

/-- The edges off `insert e S`, as edges off `S` other than `e`. -/
def insertEquiv (S : Finset E) {e : E} (he : e ∉ S) :
    {f : {f : E // f ∉ S} // f ≠ ⟨e, he⟩} ≃ {f : E // f ∉ insert e S} where
  toFun f := ⟨f.1.1, by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h => f.2 (Subtype.ext h), f.1.2⟩⟩
  invFun g := ⟨⟨g.1, fun h => g.2 (Finset.mem_insert_of_mem h)⟩, fun h =>
    g.2 (by rw [Finset.mem_insert]; exact Or.inl (congrArg Subtype.val h))⟩
  left_inv f := rfl
  right_inv g := rfl

/-- **Deleting one more edge** is deleting the larger set, up to relabelling. -/
def deleteRowsInsert (R : RotationRows G) (S : Finset E) {e : E} (he : e ∉ S) :
    RowsIso (deleteRotation (deleteRows R S) ⟨e, he⟩) (deleteRows R (insert e S)) where
  φ := insertEquiv S he
  src _ := rfl
  dst _ := rfl
  row v := by
    change (R.row v).filterMap (restrictSet (insert e S)) =
      (((R.row v).filterMap (restrictSet S)).filterMap (restrictDart ⟨e, he⟩)).map _
    rw [List.filterMap_filterMap, List.map_filterMap]
    refine List.filterMap_congr rfl fun a _ => ?_
    rcases a with ⟨f, b⟩
    by_cases hfS : f ∈ S
    · have : f ∈ insert e S := Finset.mem_insert_of_mem hfS
      simp [restrictSet, hfS, this]
    · by_cases hfe : f = e
      · subst hfe
        simp [restrictSet, hfS, restrictDart]
      · have : f ∉ insert e S := by rw [Finset.mem_insert, not_or]; exact ⟨hfe, hfS⟩
        simp [restrictSet, hfS, this, restrictDart, hfe, insertEquiv]

omit [Fintype V] [Fintype E] in
theorem deleteRowsInsert_lift (R : RotationRows G) (S : Finset E) {e : E} (he : e ∉ S)
    (a : Dart {f : {f : E // f ∉ S} // f ≠ ⟨e, he⟩}) :
    liftSet ((deleteRowsInsert R S he).dartMap a) = liftSet (liftDart a) := rfl

end Delete

end SymPlGH.Paper.Witnesses
