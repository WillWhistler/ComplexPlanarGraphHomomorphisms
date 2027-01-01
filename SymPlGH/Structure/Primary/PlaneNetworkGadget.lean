module

public import SymPlGH.Structure.Primary.PlaneNetworkDrawing
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead
public import SymPlGH.Problem.WeightedRootedAttachment

/-!
# A legal plane network is the tensor of an actual gadget

See Section 10. The realized graph of a plane network
(`SymPlGH.Structure.Primary.PlaneNetworkDrawing`) is numbered by its two shores
(`ShoreOccurrenceGraph`), with the mark words of the private vertices and no marks at
the ports and at the middle vertices of paths. Its degree at a private vertex is the
weighted degree of the network and at a middle vertex the sum of the two exponents of
its path, so the residue law of the network is the residue law of the realized input.

* `PlaneNetwork.realDegree_private`, `PlaneNetwork.realDegree_site`: the degrees of
  the realized graph.
* `PlaneNetwork.realGadget`: the actual gadget of a legal network from an ordered port
  drawing of its realized graph.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

variable {l r : ℕ}

namespace PlaneNetwork

variable {P : Presentation l r} {n : ℕ} (N : PlaneNetwork P n)

/-- The realized graph numbered by its shores. -/
def occurrence : ShoreOccurrenceGraph N.RVertex (Σ e : N.E ⊕ N.Site, Fin (N.count e)) :=
  ⟨N.realGraph, N.realSide, N.realSide_src, N.realSide_dst⟩

/-- A mark word read as a word of row marks; empty on the column side. -/
def leftWord : (s : Bool) → List (ShoreMark P s) → List (Fin P.leftFields.length)
  | false, w => w
  | true, _ => []

/-- A mark word read as a word of column marks; empty on the row side. -/
def rightWord : (s : Bool) → List (ShoreMark P s) → List (Fin P.rightFields.length)
  | false, _ => []
  | true, w => w

/-- The row marks of a realized vertex. -/
def realLeftWord : N.RVertex → List (Fin P.leftFields.length)
  | .inl (.inr x) => leftWord (N.side (.inr x)) (N.marks x)
  | _ => []

/-- The column marks of a realized vertex. -/
def realRightWord : N.RVertex → List (Fin P.rightFields.length)
  | .inl (.inr x) => rightWord (N.side (.inr x)) (N.marks x)
  | _ => []

/-- On the left shore the grades of the left word sum to the mark grade. -/
theorem leftWord_grade (R : ResiduePalette P) (s : Bool) (w : List (ShoreMark P s)) (h : s = false) :
    ((leftWord s w).map R.left_grade).sum = markGrade R s w := by
  subst h
  rfl

/-- The grade of a shore word is its mark grade. -/
theorem word_grade (R : ResiduePalette P) (s : Bool) (w : List (ShoreMark P s)) :
    (if s then ((rightWord s w).map R.right_grade).sum else ((leftWord s w).map R.left_grade).sum) =
      markGrade R s w := by
  cases s <;> rfl

/-- On the right shore the grades of the right word sum to the mark grade. -/
theorem rightWord_grade (R : ResiduePalette P) (s : Bool) (w : List (ShoreMark P s)) (h : s = true) :
    ((rightWord s w).map R.right_grade).sum = markGrade R s w := by
  subst h
  rfl

/-- The degree of the realized graph: each subdivided edge counted with its copies. -/
theorem real_degree (u : N.RVertex) :
    N.realGraph.degree u = ∑ e : N.E ⊕ N.Site, N.count e *
      ((if N.subGraph.src e = u then 1 else 0) + (if N.subGraph.dst e = u then 1 else 0)) := by
  unfold MultiGraph.degree
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sigma, Fintype.sum_sigma,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [realGraph, MultiGraph.replicateOccurrences, orientedGraph]
  cases N.flip e
  · simp [mul_add]
  · simp [mul_add, add_comm]

/-- The middle vertex of a path edge has degree the sum of its two exponents. -/
theorem realDegree_site (s : N.Site) :
    N.realGraph.degree (.inr s) = (N.kind s.val).ends.1 + (N.kind s.val).ends.2 := by
  rw [real_degree, Fintype.sum_sum_type]
  have first : ∑ e : N.E, N.count (.inl e) *
      ((if N.subGraph.src (.inl e) = .inr s then 1 else 0) +
        (if N.subGraph.dst (.inl e) = .inr s then 1 else 0)) = (N.kind s.val).ends.1 := by
    rw [Finset.sum_eq_single s.val]
    · simp [subGraph_src_inl, subGraph_dst_inl, s.property, count]
    · intro e _ ne
      have : N.subGraph.dst (.inl e) ≠ .inr s := by
        rw [subGraph_dst_inl]
        split_ifs with h
        · intro eq
          exact ne (congrArg Subtype.val (Sum.inr.inj eq))
        · exact Sum.inl_ne_inr
      simp [subGraph_src_inl, this]
    · simp
  have second : ∑ t : N.Site, N.count (.inr t) *
      ((if N.subGraph.src (.inr t) = .inr s then 1 else 0) +
        (if N.subGraph.dst (.inr t) = .inr s then 1 else 0)) = (N.kind s.val).ends.2 := by
    rw [Finset.sum_eq_single s]
    · simp [subGraph_src_inr, subGraph_dst_inr, count]
    · intro t _ ne
      simp [subGraph_src_inr, subGraph_dst_inr, ne]
    · simp
  rw [first, second]

/-- At a private vertex the realized degree is the weighted degree of the network. -/
theorem realDegree_private (x : N.V) :
    N.realGraph.degree (.inl (.inr x)) = N.weightedDegree (.inr x) := by
  rw [real_degree, Fintype.sum_sum_type, weightedDegree]
  let g (e : N.E) : ℕ := if N.dst e = .inr x then (N.kind e).ends.2 else 0
  have site_sum : ∑ t : N.Site, N.count (.inr t) *
      ((if N.subGraph.src (.inr t) = .inl (.inr x) then 1 else 0) +
        (if N.subGraph.dst (.inr t) = .inl (.inr x) then 1 else 0)) =
      ∑ e : N.E, if N.IsPath e then g e else 0 := by
    calc _ = ∑ t : N.Site, g t.val := Finset.sum_congr rfl fun t _ => by
            simp only [subGraph_src_inr, subGraph_dst_inr, count, g, reduceCtorEq, ite_false,
              zero_add, Sum.inl.injEq]
            split_ifs <;> simp
      _ = ∑ e ∈ Finset.univ.filter N.IsPath, g e :=
            (Finset.sum_subtype (Finset.univ.filter N.IsPath) (fun e => by simp) g).symm
      _ = _ := Finset.sum_filter _ _
  rw [site_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases hk : N.kind e with p | ⟨α, β⟩
  · have hp : ¬ N.IsPath e := N.not_isPath_of_kind hk
    rw [subGraph_src_inl, subGraph_dst_inl, dite_eq_right hp]
    simp only [count, hk, EdgeKind.ends, hp, ite_false, add_zero, Sum.inl.injEq]
    by_cases h1 : N.src e = .inr x <;> by_cases h2 : N.dst e = .inr x <;> simp [h1, h2]
    omega
  · have hp : N.IsPath e := N.isPath_of_kind hk
    rw [subGraph_src_inl, subGraph_dst_inl, dite_eq_left hp]
    simp only [count, hk, EdgeKind.ends, hp, ite_true, g, Sum.inl.injEq, reduceCtorEq, ite_false,
      add_zero]
    by_cases h1 : N.src e = .inr x <;> by_cases h2 : N.dst e = .inr x <;> simp [h1, h2]

/-- The fielded input of the realized graph on a drawing. -/
def realInput (D : OrderedPortDrawing N.realGraph N.realPorts) : FieldedInput P :=
  ⟨N.occurrence.planeInput D.drawing,
    fun a => N.realLeftWord (N.occurrence.leftNumber.symm a).val,
    fun b => N.realRightWord (N.occurrence.rightNumber.symm b).val⟩

/-- Left code degrees are the real graph degrees. -/
theorem code_leftDegree (a : Fin (Fintype.card N.occurrence.Left)) :
    N.occurrence.code.leftDegree a = N.realGraph.degree (N.occurrence.leftNumber.symm a).val := by
  have read := N.occurrence.vertexDegree_numbered (N.occurrence.leftNumber.symm a).val
  rw [N.occurrence.vertexNumber_left (N.occurrence.leftNumber.symm a)] at read
  simp only [Equiv.apply_symm_apply] at read
  exact read

/-- Right code degrees are the real graph degrees. -/
theorem code_rightDegree (b : Fin (Fintype.card N.occurrence.Right)) :
    N.occurrence.code.rightDegree b = N.realGraph.degree (N.occurrence.rightNumber.symm b).val := by
  have read := N.occurrence.vertexDegree_numbered (N.occurrence.rightNumber.symm b).val
  rw [N.occurrence.vertexNumber_right (N.occurrence.rightNumber.symm b)] at read
  simp only [Equiv.apply_symm_apply] at read
  exact read

/-- Real ports have the side of their terminals. -/
theorem realSide_port (i : Fin n) : N.realSide (N.realPorts i) = N.side (.inl i) := rfl

/-- Left private vertices are not ports. -/
theorem not_port_of_left (u : N.occurrence.Left) (off : Sum.inl (N.occurrence.leftNumber u) ∉
      Set.range (N.occurrence.portNumber N.realPorts)) (i : Fin n) : u.val ≠ N.realPorts i := by
  intro eq
  apply off
  refine ⟨i, ?_⟩
  change N.occurrence.vertexNumber (N.realPorts i) = _
  rw [← eq]
  exact N.occurrence.vertexNumber_left u

/-- Right private vertices are not ports. -/
theorem not_port_of_right (u : N.occurrence.Right) (off : Sum.inr (N.occurrence.rightNumber u) ∉
      Set.range (N.occurrence.portNumber N.realPorts)) (i : Fin n) : u.val ≠ N.realPorts i := by
  intro eq
  apply off
  refine ⟨i, ?_⟩
  change N.occurrence.vertexNumber (N.realPorts i) = _
  rw [← eq]
  exact N.occurrence.vertexNumber_right u

/-- The residue law at a realized vertex other than a port. -/
theorem real_law (R : ResiduePalette P) (legal : N.Legal R) (u : N.RVertex)
    (offPort : ∀ i, u ≠ N.realPorts i) :
    (if N.realSide u then ((N.realRightWord u).map R.right_grade).sum
      else ((N.realLeftWord u).map R.left_grade).sum) % R.shoreOrder (N.realSide u) =
      N.realGraph.degree u % R.shoreOrder (N.realSide u) := by
  rcases u with (i | x) | t
  · exact absurd rfl (offPort i)
  · rw [realDegree_private]
    change (if N.side (.inr x) then ((rightWord (N.side (.inr x)) (N.marks x)).map R.right_grade).sum
        else ((leftWord (N.side (.inr x)) (N.marks x)).map R.left_grade).sum) %
        R.shoreOrder (N.side (.inr x)) = N.weightedDegree (.inr x) % R.shoreOrder (N.side (.inr x))
    rw [word_grade]
    exact legal.1 x
  · obtain ⟨α, β, hk⟩ := t.property
    rw [realDegree_site, hk]
    have law := legal.2 t.val α β hk
    have empty : (if N.realSide (.inr t) then ((N.realRightWord (.inr t)).map R.right_grade).sum
        else ((N.realLeftWord (.inr t)).map R.left_grade).sum) = 0 := by
      split_ifs <;> rfl
    rw [empty, Nat.zero_mod]
    exact law.symm

/-- **The actual gadget of a legal plane network** on an ordered port drawing of its
realized graph. -/
def realGadget (R : ResiduePalette P) (legal : N.Legal R)
    (D : OrderedPortDrawing N.realGraph N.realPorts) :
    ResidueBoundaryGadget R (fun i => N.side (.inl i)) where
  input := N.realInput D
  ports := N.occurrence.portNumber N.realPorts
  typed i := (N.occurrence.vertexNumber_side (N.realPorts i)).trans (N.realSide_port i)
  ordered := N.occurrence.planeInput_ordered D
  legal := by
    constructor
    · intro v off
      let u := N.occurrence.leftNumber.symm v
      have sideU : N.realSide u.val = false := u.property
      have same : N.occurrence.leftNumber u = v := Equiv.apply_symm_apply _ _
      have law := N.real_law R legal u.val (N.not_port_of_left u (by rw [same]; exact off))
      rw [sideU] at law
      change ((N.realLeftWord u.val).map R.left_grade).sum % R.leftOrder =
        N.occurrence.code.leftDegree v % R.leftOrder
      rw [N.code_leftDegree v]
      exact law
    · intro v off
      let u := N.occurrence.rightNumber.symm v
      have sideU : N.realSide u.val = true := u.property
      have same : N.occurrence.rightNumber u = v := Equiv.apply_symm_apply _ _
      have law := N.real_law R legal u.val (N.not_port_of_right u (by rw [same]; exact off))
      rw [sideU] at law
      change ((N.realRightWord u.val).map R.right_grade).sum % R.rightOrder =
        N.occurrence.code.rightDegree v % R.rightOrder
      rw [N.code_rightDegree v]
      exact law

/-- The real gadget of a legal plane network has unmarked terminals. -/
theorem realGadget_unmarked (R : ResiduePalette P) (legal : N.Legal R)
    (D : OrderedPortDrawing N.realGraph N.realPorts) :
    (N.realGadget R legal D).UnmarkedTerminals := by
  constructor
  · rintro v ⟨i, hi⟩
    let w : Fin (Fintype.card N.occurrence.Left) := v
    change N.realLeftWord (N.occurrence.leftNumber.symm w).val = []
    have h1 := N.occurrence.vertexNumber_left (N.occurrence.leftNumber.symm w)
    rw [Equiv.apply_symm_apply] at h1
    have hi' : N.occurrence.vertexNumber (N.realPorts i) = Sum.inl w := hi
    have eq : (N.occurrence.leftNumber.symm w).val = N.realPorts i :=
      N.occurrence.vertexNumber.injective (h1.trans hi'.symm)
    rw [eq]
    rfl
  · rintro v ⟨i, hi⟩
    let w : Fin (Fintype.card N.occurrence.Right) := v
    change N.realRightWord (N.occurrence.rightNumber.symm w).val = []
    have h1 := N.occurrence.vertexNumber_right (N.occurrence.rightNumber.symm w)
    rw [Equiv.apply_symm_apply] at h1
    have hi' : N.occurrence.vertexNumber (N.realPorts i) = Sum.inr w := hi
    have eq : (N.occurrence.rightNumber.symm w).val = N.realPorts i :=
      N.occurrence.vertexNumber.injective (h1.trans hi'.symm)
    rw [eq]
    rfl

end PlaneNetwork

end SymPlGH.Structure.Primary
