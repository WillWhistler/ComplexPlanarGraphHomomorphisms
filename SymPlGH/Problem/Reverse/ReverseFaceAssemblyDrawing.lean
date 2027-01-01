module

public import SymPlGH.Problem.CornerEqualitySleeveDrawing
public import SymPlGH.Problem.Reverse.ReverseFaceFanDrawing
public import SymPlGH.Problem.Ordered.OrderedLoopPlacement
public import PlanarHom.IncidenceEmbedding

/-!
# The drawing formed by the face disks and their actual radial sleeves

Each radial sleeve stays outside the interiors of all disks. It ends
only at the corresponding physical rim vertex. The graph keeps the
original row sites, one rim site per visit and all distinct arm names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarHom PlanarHom.MultiGraph Set unitInterval

variable {O V : Type} (tail : O → ℕ)

/-- Rim sites carry their original face and ordered occurrence. -/
abbrev ReverseFaceVisit := Σ o : O, Fin (tail o+1)
/-- The radial sleeve columns of the face disks. -/
abbrev ReverseFaceColumn := Σ o : O, ReverseFanColumn (tail o)
/-- The vertices of the assembly: the original vertices, the face visits, and the sleeve vertices. -/
abbrev ReverseFaceVertex := (V ⊕ ReverseFaceVisit tail) ⊕ (ReverseFaceVisit tail ⊕ ReverseFaceColumn tail)
/-- The edges of the assembly: two per face visit and three per sleeve column. -/
abbrev ReverseFaceEdge := (ReverseFaceVisit tail × Bool) ⊕ (ReverseFaceColumn tail × Fin 3)

variable (arrive : ReverseFaceVisit tail → V)

/-- The full reference fan and the two equality arms at each visit. -/
def reverseFaceAssemblyGraph : MultiGraph (ReverseFaceVertex (V := V) tail) (ReverseFaceEdge tail) where
  src
    | .inl (a,false) => .inl (.inl (arrive a))
    | .inl (a,true) => .inl (.inr a)
    | .inr (⟨o,c⟩,leg) => .inl (.inr ⟨o,c.corner leg⟩)
  dst
    | .inl (a,_) => .inr (.inl a)
    | .inr (c,_) => .inr (.inr c)

private def reverseFaceAssemblyOuter :
    (V ⊕ ReverseFaceVisit tail) ⊕ ReverseFaceVisit tail ↪ ReverseFaceVertex (V := V) tail where
  toFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  inj' := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl (Sum.inl.inj same)
    · cases same
    · cases same
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj same))

variable {k : ℕ}

/-- Mount all ports at the stipulated times on the actual boundary. -/
theorem exists_reverseFaceFanDrawing_atLoop (H : Plane ≃ₜ Plane) (f : ℝ → Plane)
    (continuous : ContinuousOn f unitInterval) (closed : f 0 = f 1)
    (simple : InjOn f (Ico 0 1)) (rim : f '' unitInterval = frontier (homeomorphicClosedDisk H))
    (time : Fin (k+1) → ℝ) (ordered : StrictMono time) (inside : ∀ i, time i ∈ Ioo 0 1) :
    ∃ D : PlaneDrawing (reverseFaceFanGraph k),
      (∀ i, D.point (.inl i) = f (time i)) ∧
      (∀ v, D.point v ∈ homeomorphicClosedDisk H) ∧
      (∀ c, D.point (.inr c) ∈ interior (homeomorphicClosedDisk H)) ∧
      ∀ e t, Inside t → D.curve e t ∈ interior (homeomorphicClosedDisk H) := by
  let D := reverseFaceFanOrderedDrawing k
  let portDraw : OrderedPortDrawing (reverseFaceFanGraph k) Function.Embedding.inl :=
    ⟨D.drawing,(fun v => Sum.rec (fun i => (D.boundaryAxis i).symm.le)
      (fun c => (D.privateVertices c).le) v),D.privateCurves,D.boundaryAxis,D.boundaryOrder⟩
  obtain ⟨draw,read,within,privateIn,curves,_⟩ :=
    portDraw.exists_placed_at_orderedLoopTimes H f continuous closed simple rim time ordered inside
  exact ⟨draw,read,within,fun c => privateIn (.inr c) (by rintro ⟨i,eq⟩; cases eq),curves⟩

variable (old : V ↪ Plane) (rim : ReverseFaceVisit tail → Plane)
    (lead : ∀ a, Path (old (arrive a)) (rim a))

/-- Assemble the one drawn graph along every exact shared rim point.
The old points and both halves of every radial sleeve retain the
chosen chart and each actual fan arm retains its parameter. -/
theorem exists_reverseFaceAssemblyDrawing
    (offOld : ∀ a (t : I), 0 < (t : ℝ) → lead a t ∉ range old)
    (simple : ∀ a, Function.Injective (lead a))
    (apart : Pairwise fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1))
    (H : O → Plane ≃ₜ Plane) (disks : Pairwise fun o p =>
      Disjoint (homeomorphicClosedDisk (H o)) (homeomorphicClosedDisk (H p)))
    (rimOn : ∀ a, rim a ∈ frontier (homeomorphicClosedDisk (H a.1)))
    (oldOff : ∀ o, Disjoint (range old) (homeomorphicClosedDisk (H o)))
    (leadOff : ∀ a (t : I), t < 1 → ∀ o, lead a t ∉ homeomorphicClosedDisk (H o))
    (fan : ∀ o, PlaneDrawing (reverseFaceFanGraph (tail o)))
    (marks : ∀ o i, (fan o).point (.inl i) = rim ⟨o,i⟩)
    (privateIn : ∀ o c, (fan o).point (.inr c) ∈ interior (homeomorphicClosedDisk (H o)))
    (curvesIn : ∀ o e t, Inside t → (fan o).curve e t ∈ interior (homeomorphicClosedDisk (H o))) :
    ∃ D : PlaneDrawing (reverseFaceAssemblyGraph tail arrive),
      (∀ v, D.point (.inl (.inl v)) = old v) ∧
      (∀ a, D.point (.inl (.inr a)) = rim a) ∧
      (∀ a, D.point (.inr (.inl a)) = lead a PlaneDrawing.half) ∧
      (∀ a b, range (D.curve (.inl (a,b))) ⊆ range (lead a)) ∧
      (∀ o c, D.point (.inr (.inr ⟨o,c⟩)) = (fan o).point (.inr c)) ∧
      ∀ o c j, D.curve (.inr (⟨o,c⟩,j)) = (fan o).curve (c,j) := by
  obtain ⟨S,atOld,atRim,atMiddle,rangeSleeve⟩ :=
    exists_cornerEqualitySleeveDrawing arrive old rim lead offOld simple apart
  let disk (o : O) := homeomorphicClosedDisk (H o)
  have rimIn (a : ReverseFaceVisit tail) : rim a ∈ disk a.1 :=
    (frontier_subset_closure.trans (homeomorphicClosedDisk_isCompact (H a.1)).isClosed.closure_eq.subset)
      (rimOn a)
  have outside (v : (V ⊕ ReverseFaceVisit tail) ⊕ ReverseFaceVisit tail) (o : O) :
      S.point v ∉ interior (disk o) := by
    rintro hit
    rcases v with (v | a) | a
    · rw [atOld] at hit
      exact Set.disjoint_left.mp (oldOff o) (mem_range_self _) (interior_subset hit)
    · rw [atRim] at hit
      by_cases same : a.1 = o
      · subst o
        exact (rimOn a).2 hit
      · exact Set.disjoint_left.mp (disks same) (rimIn a) (interior_subset hit)
    · rw [atMiddle] at hit
      exact leadOff a _ PlaneDrawing.half_inside.2 o (interior_subset hit)
  have sleeveOff (a : ReverseFaceVisit tail) (b : Bool) (t : I) (live : Inside t) (o : O) :
      S.curve (a,b) t ∉ disk o := by
    obtain ⟨u,read⟩ := rangeSleeve a b (mem_range_self t)
    have early : u < 1 := by
      refine lt_of_le_of_ne le_top ?_
      rintro rfl
      exact S.interior_avoids (a,b) t live (.inl (.inr a)) (read.symm.trans ((lead a).target.trans (atRim a).symm))
    exact fun hit => leadOff a u early o (read.symm ▸ hit)
  let outer := reverseFaceAssemblyOuter (V := V) tail
  let point : ReverseFaceVertex (V := V) tail → Plane
    | .inl a => S.point (.inl a)
    | .inr (.inl a) => S.point (.inr a)
    | .inr (.inr ⟨o,c⟩) => (fan o).point (.inr c)
  let curve : ReverseFaceEdge tail → C(I,Plane)
    | .inl e => S.curve e
    | .inr (⟨o,c⟩,i) => (fan o).curve (c,i)
  have outerPoint (v : (V ⊕ ReverseFaceVisit tail) ⊕ ReverseFaceVisit tail) :
      point (outer v) = S.point v := by cases v <;> rfl
  have points : Function.Injective point := by
    let p : ((V ⊕ ReverseFaceVisit tail) ⊕ ReverseFaceVisit tail) ⊕ ReverseFaceColumn tail ≃
        ReverseFaceVertex (V := V) tail := Equiv.sumAssoc _ _ _
    suffices inj : Function.Injective (point ∘ p) by
      intro u v same
      apply p.symm.injective
      apply inj
      change point (p (p.symm u)) = point (p (p.symm v))
      simpa only [Equiv.apply_symm_apply] using same
    rintro (u | ⟨o,c⟩) (v | ⟨r,d⟩) same
    · exact congrArg Sum.inl (S.point_injective ((outerPoint u).symm.trans (same.trans (outerPoint v))))
    · change point (outer u) = (fan r).point (.inr d) at same
      exact (outside u r ((same.symm.trans (outerPoint u)) ▸ privateIn r d)).elim
    · change (fan o).point (.inr c) = point (outer v) at same
      exact (outside v o ((same.trans (outerPoint v)) ▸ privateIn o c)).elim
    · change (fan o).point (.inr c) = (fan r).point (.inr d) at same
      by_cases sameDisk : o = r
      · subst r
        exact congrArg Sum.inr (congrArg (Sigma.mk o) (Sum.inr.inj ((fan o).point_injective same)))
      · exact (Set.disjoint_left.mp (disks sameDisk) (interior_subset (privateIn o c))
          (same.symm ▸ interior_subset (privateIn r d))).elim
  let D : PlaneDrawing (reverseFaceAssemblyGraph tail arrive) := {
    point := point
    curve := curve
    point_injective := points
    curve_zero := by
      rintro (⟨a,b⟩ | ⟨⟨o,c⟩,i⟩)
      · cases b <;> exact S.curve_zero _
      · change (fan o).curve (c,i) 0 = S.point (.inl (.inr ⟨o,c.corner i⟩))
        rw [(fan o).curve_zero]
        exact (marks o (c.corner i)).trans (atRim _).symm
    curve_one := by
      rintro (⟨a,b⟩ | ⟨⟨o,c⟩,i⟩)
      · cases b <;> exact S.curve_one _
      · exact (fan o).curve_one _
    interior_injective := by
      rintro (a | ⟨⟨o,c⟩,i⟩) (b | ⟨⟨r,d⟩,j⟩) s t hs ht same
      · obtain ⟨equal,time⟩ := S.interior_injective a b s t hs ht same
        exact ⟨congrArg Sum.inl equal,time⟩
      · exact (sleeveOff a.1 a.2 s hs r (same.symm ▸ interior_subset (curvesIn r (d,j) t ht))).elim
      · exact (sleeveOff b.1 b.2 t ht o (same ▸ interior_subset (curvesIn o (c,i) s hs))).elim
      · change (fan o).curve (c,i) s = (fan r).curve (d,j) t at same
        by_cases sameDisk : o = r
        · subst r
          obtain ⟨equal,time⟩ := (fan o).interior_injective (c,i) (d,j) s t hs ht same
          exact ⟨congrArg (fun a : ReverseFanColumn (tail o) × Fin 3 => (Sum.inr (⟨o,a.1⟩,a.2) : ReverseFaceEdge tail)) equal,time⟩
        · exact (Set.disjoint_left.mp (disks sameDisk) (interior_subset (curvesIn o (c,i) s hs))
            (same.symm ▸ interior_subset (curvesIn r (d,j) t ht))).elim
    interior_avoids := by
      rintro (a | ⟨⟨o,c⟩,i⟩) t live (v | a' | ⟨r,d⟩) same
      · exact S.interior_avoids a t live (.inl v) same
      · exact S.interior_avoids a t live (.inr a') same
      · exact sleeveOff a.1 a.2 t live r (same.symm ▸ interior_subset (privateIn r d))
      · change (fan o).curve (c,i) t = S.point (.inl v) at same
        exact outside (.inl v) o (same ▸ curvesIn o (c,i) t live)
      · change (fan o).curve (c,i) t = S.point (.inr a') at same
        exact outside (.inr a') o (same ▸ curvesIn o (c,i) t live)
      · change (fan o).curve (c,i) t = (fan r).point (.inr d) at same
        by_cases sameDisk : o = r
        · subst r
          exact (fan o).interior_avoids (c,i) t live (.inr d) same
        · exact Set.disjoint_left.mp (disks sameDisk) (interior_subset (curvesIn o (c,i) t live))
            (same.symm ▸ interior_subset (privateIn r d)) }
  exact ⟨D,atOld,atRim,atMiddle,rangeSleeve,fun _ _ => rfl,fun _ _ _ => rfl⟩

end SymPlGH.ProjectingSpider
