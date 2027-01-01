module

public import SymPlGH.Even.Direct.Seed.SeedLiveZero

/-!
# The nodes of the seed drawing sorted as in `Shape`

Lemmas 14.3 and 14.23: the nodes of the seed drawing are the skeleton corners (one
per black dart), the COPY nodes (one per vertex), the physical material (the fringe leaf of the
first black dart of every vertex: its decoder and its corner; one strip on the stem of every
further black dart) and the old nodes (the vertex state, the junctions and the edge coupons)
(`SeedPlan.nodes_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The junctions of the tail after the dart `d`. -/
def tailJns (s : Bool) : ℕ → ℕ → List ℕ → List MacroVertex
  | _, _, [] => []
  | g, d, e :: rest => junctionNode (E.jn s g) (nm 0 d) (nm 1 d) (nm 2 e) :: tailJns s (predGrade E.N g) e rest

/-- The strip on the stem of a further black dart. -/
def seedStrip (s : Bool) (e : ℕ) : MacroVertex := stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e)

/-- The tail nodes are a permutation of the tail junctions followed by the strips. -/
theorem tailNodes_perm (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ),
    (tailNodes T E s nm g d ds).Perm (tailJns T E nm s g d ds ++ ds.map (seedStrip T nm s))
  | _, _, [] => List.Perm.refl _
  | g, d, e :: rest => by
      simp only [tailNodes,tailJns,List.map_cons,List.cons_append]
      refine List.Perm.cons _ ?_
      exact ((tailNodes_perm s _ e rest).cons _).trans List.perm_middle.symm

/-- The old nodes of the seed: the vertex state and the junctions of every vertex, and the edge
coupons. -/
def SeedPlan.oldNodes (S : SeedPlan) : List MacroVertex :=
  S.verts.flatMap (fun v => vstateNode (E.vnode v.shore v.state) (nm 0 v.first) (nm 6 v.first) ::
    tailJns T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest) ++ S.edgeNodes T E nm

/-- The COPY node of a vertex. -/
def seedCopy (v : SeedVertex) : MacroVertex := copyNode T.L (nm 4 v.first :: v.rest.map (nm 3))

/-- **The nodes of the seed sorted as in `Shape`**: corners, COPY nodes, physical material and old
nodes, for any reading of the corner and the physical material of a black dart that agrees with
the gadgets. -/
theorem SeedPlan.nodes_perm (S : SeedPlan) (cornerOf : ℕ → MacroVertex)
    (hc : ∀ v ∈ S.verts, cornerOf v.first = cornerNode (T.L.corner v.shore) (nm 4 v.first) (S.hin v.first) (nm 8 v.first) ∧
      ∀ e ∈ v.rest, cornerOf e = S.otherCorner T nm v.shore e)
    (phys : ℕ → List MacroVertex)
    (hp : ∀ v ∈ S.verts, phys v.first = [decoderNode (E.dec v.shore v.state) (nm 6 v.first) (nm 5 v.first),
        cornerNode (T.L.corner v.shore) (nm 5 v.first) (nm 8 v.first) (nm 7 v.first)] ∧
      ∀ e ∈ v.rest, phys e = [seedStrip T nm v.shore e]) :
    (S.nodes T E nm).Perm (S.allDarts.map cornerOf ++ S.verts.map (seedCopy T nm) ++ S.allDarts.flatMap phys ++
      S.oldNodes T E nm) := by
  set gad := fun v : SeedVertex => gadgetNodes T E nm v.shore v.state v.first v.rest (S.hin v.first)
  set oth := fun v : SeedVertex => v.rest.map (S.otherCorner T nm v.shore)
  set cor := fun v : SeedVertex => v.darts.map cornerOf
  set phy := fun v : SeedVertex => v.darts.flatMap phys
  set old := fun v : SeedVertex => vstateNode (E.vnode v.shore v.state) (nm 0 v.first) (nm 6 v.first) ::
    tailJns T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest
  have key : ∀ v ∈ S.verts, (↑(gad v ++ oth v) : Multiset MacroVertex) =
      ↑(cor v) + {seedCopy T nm v} + ↑(phy v) + ↑(old v) := by
    intro v hv
    obtain ⟨c1,c2⟩ := hc v hv
    obtain ⟨p1,p2⟩ := hp v hv
    have corEq : cor v = cornerOf v.first :: v.rest.map (S.otherCorner T nm v.shore) := by
      show (v.first :: v.rest).map cornerOf = _
      rw [List.map_cons]
      exact congrArg _ (List.map_congr_left c2)
    have phyEq : phy v = phys v.first ++ v.rest.map (seedStrip T nm v.shore) := by
      show (v.first :: v.rest).flatMap phys = _
      rw [List.flatMap_cons]
      congr 1
      rw [List.flatMap_congr (g := fun e => [seedStrip T nm v.shore e]) p2,List.map_eq_flatMap]
    have tail := Multiset.coe_eq_coe.mpr (tailNodes_perm T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest)
    rw [corEq,phyEq,c1,p1]
    simp only [gad,oth,old,gadgetNodes,seedCopy,List.cons_append,← Multiset.coe_add,
      ← Multiset.cons_coe,← Multiset.singleton_add] at tail ⊢
    rw [tail]
    abel
  have nodesEq : S.nodes T E nm = S.verts.flatMap gad ++ (S.verts.flatMap oth ++ S.edgeNodes T E nm) := rfl
  have allEq : S.allDarts = S.verts.flatMap SeedVertex.darts := rfl
  rw [nodesEq,allEq,← Multiset.coe_eq_coe]
  have m1 : (↑(S.verts.flatMap gad) : Multiset MacroVertex) + ↑(S.verts.flatMap oth) =
      ↑(S.verts.flatMap cor) + ↑(S.verts.map (seedCopy T nm)) + ↑(S.verts.flatMap phy) + ↑(S.verts.flatMap old) := by
    rw [← Multiset.coe_bind,← Multiset.coe_bind,← Multiset.bind_add]
    rw [Multiset.bind_congr (fun v hv => by simpa using key v hv)]
    rw [Multiset.bind_add,Multiset.bind_add,Multiset.bind_add,Multiset.bind_singleton,Multiset.coe_bind,
      Multiset.coe_bind,Multiset.coe_bind,Multiset.map_coe]
  have e1 : (S.verts.flatMap SeedVertex.darts).map cornerOf = S.verts.flatMap cor := by
    simp [cor,List.map_flatMap]
  have e2 : (S.verts.flatMap SeedVertex.darts).flatMap phys = S.verts.flatMap phy := by
    simp [phy,List.flatMap_assoc]
  rw [e1,e2,SeedPlan.oldNodes]
  simp only [← Multiset.coe_add,List.append_assoc]
  rw [← add_assoc (↑(S.verts.flatMap gad) : Multiset MacroVertex),m1]
  abel

end SymPlGH.Record.Direct
