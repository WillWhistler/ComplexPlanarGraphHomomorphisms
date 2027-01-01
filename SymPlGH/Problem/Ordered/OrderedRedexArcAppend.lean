module

public import SymPlGH.Problem.Ordered.OrderedRedexDiskGluing
public import PlanarHom.PolygonalSegmentIncidence

/-!
# Concatenate actual collar gaps and port-free rails

Each ordered port keeps its original point. The affine
subinterval embeddings retain both input orders and put all
left ports before all right ports.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedRedexBoundaryArc

open Set unitInterval

/-- An embedded connector with no common ports supplies the
empty part of the ordered boundary word. -/
def of_disjoint {p q : Plane} {common : Set Plane} (path : Path p q)
    (simple : Function.Injective path) (away : Disjoint (range path) common) :
    OrderedRedexBoundaryArc common (fun i : Fin 0 => i.elim0) p q where
  path := path
  simple := simple
  time i := i.elim0
  inside i := i.elim0
  order := fun i => i.elim0
  atPort i := i.elim0
  exactPorts := (Set.disjoint_iff_inter_eq_empty.mp away).trans (Set.range_eq_empty _).symm

/-- Concatenating two placed boundary arcs with just their
sewn endpoint in common concatenates the literal port words. -/
def append {m n : ℕ} {p q r : Plane} {common : Set Plane}
    {leftPorts : Fin m → Plane} {rightPorts : Fin n → Plane}
    (L : OrderedRedexBoundaryArc common leftPorts p q)
    (R : OrderedRedexBoundaryArc common rightPorts q r)
    (meet : ∀ x ∈ range L.path, x ∈ range R.path → x = q) :
    OrderedRedexBoundaryArc common (Fin.addCases leftPorts rightPorts) p r := by
  let lower := PlaneDrawing.halfParameter false ∘ L.time
  let upper := PlaneDrawing.halfParameter true ∘ R.time
  let time : Fin (m+n) → I := Fin.addCases lower upper
  refine ⟨L.path.trans R.path,Polygonal.path_trans_injective L.path R.path L.simple R.simple meet,
    time,?_,?_,?_,?_⟩
  · intro i
    exact Fin.addCases (motive := fun i => Inside (time i))
      (fun j => by simpa [time,lower] using PlaneDrawing.halfParameter_inside false (L.inside j))
      (fun j => by simpa [time,upper] using PlaneDrawing.halfParameter_inside true (R.inside j)) i
  · intro i j
    refine Fin.addCases (motive := fun i => ∀ j, i < j → time i < time j) ?_ ?_ i j
    · intro a b
      refine Fin.addCases (motive := fun b => Fin.castAdd n a < b → time (Fin.castAdd n a) < time b) ?_ ?_ b
      · intro c earlier
        simpa only [time,Fin.addCases_left,lower,Function.comp_apply] using
          Polygonal.Chain.halfParameter_strictMono false (L.order (show a < c from earlier))
      · intro c _
        simp only [time,Fin.addCases_left,Fin.addCases_right,lower,upper,Function.comp_apply]
        change (L.time a : ℝ) / 2 < (1+(R.time c : ℝ)) / 2
        linarith [(L.inside a).2,(R.inside c).1]
    · intro a b
      refine Fin.addCases (motive := fun b => Fin.natAdd m a < b → time (Fin.natAdd m a) < time b) ?_ ?_ b
      · intro c earlier
        have impossible : m + a.val < c.val := earlier
        exact (Nat.not_lt_of_ge (c.isLt.le.trans (Nat.le_add_right m _)) impossible).elim
      · intro c earlier
        have prior : a < c := by
          have h : m + a.val < m + c.val := earlier
          omega
        simpa only [time,Fin.addCases_right,upper,Function.comp_apply] using
          Polygonal.Chain.halfParameter_strictMono true (R.order prior)
  · intro i
    exact Fin.addCases (motive := fun i => (L.path.trans R.path) (time i) = Fin.addCases leftPorts rightPorts i)
      (fun j => by
        simpa only [time,Fin.addCases_left,lower,Function.comp_apply,Polygonal.trans_left_half] using L.atPort j)
      (fun j => by
        simpa only [time,Fin.addCases_right,upper,Function.comp_apply,Polygonal.trans_right_half] using R.atPort j) i
  · rw [Path.trans_range,union_inter_distrib_right,L.exactPorts,R.exactPorts]
    ext z
    constructor
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Fin.castAdd n i,by simp⟩
      · exact ⟨Fin.natAdd m j,by simp⟩
    · rintro ⟨i,rfl⟩
      exact Fin.addCases (motive := fun i => Fin.addCases leftPorts rightPorts i ∈ range leftPorts ∪ range rightPorts)
        (fun j => Or.inl ⟨j,by simp⟩) (fun j => Or.inr ⟨j,by simp⟩) i

end PlanarHom.MultiGraph.OrderedRedexBoundaryArc
