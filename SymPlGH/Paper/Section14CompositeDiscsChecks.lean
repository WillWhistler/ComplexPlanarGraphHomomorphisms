module

public import SymPlGH.Paper.Section14CompositeDiscsExist

/-!
# The checks of the critical nodes (Section 14.10, Lemma 14.43, the proof)

A map applied to a node and a composite of two maps are constructions (C1) whose local tensor in its port is that of
the first node: they have a disc when the first node has a local tensor with a part in its port and the second node
has discs and legs to put into the construction (`nodeDisc_apply`, `nodeDisc_mcomp`). A local tensor, a cup and a cup
placed beside an identity have a local tensor with a part in their port; an identity, a tensor product, a fixed scalar
and every node with a disc have discs and legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-- **A local tensor with a part in its port.** -/
def Record.PortPos (R : Record) (a : ℕ) : Prop :=
  ∃ l, (Record.partsAt Cat leg K R a).port = some l ∧ 0 < l.atoms

/-- **An identity in its port.** -/
def Record.PortId (R : Record) (a : ℕ) : Prop :=
  ∃ w, (Record.partsAt Cat leg K R a).port = some (.ident w)

/-- **Discs and legs to put into a construction (C1).** -/
def Record.Bodied (R : Record) (a : ℕ) : Prop := (Record.partsAt Cat leg K R a).body.isSome

variable {Cat leg K}

/-! ## The composites -/

theorem compParts_of {ws : WordProgram} {na nm : NodeParts P} {l : Term Letter (Piece P)} (hl : na.port = some l)
    (hpos : 0 < l.atoms) {b : Body Letter (Piece P)} (hb : nm.body = some b) :
    compParts Cat ws na nm = discParts (.local (l.src (plusKinds Cat ws)) (some l) b) := by
  simp only [compParts, hl, hb, if_pos hpos]

theorem nodeDisc_of_eq_discParts {R : Record} {j : ℕ} {Δ : Disc Letter (Piece P)}
    (h : Record.partsAt Cat leg K R j = discParts Δ) : Record.NodeDisc Cat leg K R j := by
  unfold Record.NodeDisc; rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **A map applied to a node with a local tensor in its port has a disc.** -/
theorem nodeDisc_apply {R : Record} {j m a : ℕ} (he : R.exprs[j]? = some (.apply m a)) (ha : a < j) (hm : m < j)
    (hP : Record.PortPos Cat leg K R a) (hB : Record.Bodied Cat leg K R m) : Record.NodeDisc Cat leg K R j := by
  obtain ⟨l, hl, hpos⟩ := hP
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hB
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, if_pos ha, if_pos hm] at hpa
  rw [compParts_of hl hpos hb] at hpa
  exact nodeDisc_of_eq_discParts hpa

/-- **A composite of a node with a local tensor in its port and a map with discs and legs has a disc**, whether the
regrouping keeps the disc of the first node or not. -/
theorem nodeDisc_mcomp {R : Record} {j a b : ℕ} (he : R.exprs[j]? = some (.mcomp a b)) (ha : a < j) (hb : b < j)
    (hP : Record.PortPos Cat leg K R a) (hB : Record.Bodied Cat leg K R b) : Record.NodeDisc Cat leg K R j := by
  obtain ⟨l, hl, hpos⟩ := hP
  obtain ⟨bd, hbd⟩ := Option.isSome_iff_exists.mp hB
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, if_pos ha, if_pos hb] at hpa
  have hc := compParts_of (Cat := Cat) (ws := R.program) (na := Record.partsAt Cat leg K R a) (nm := Record.partsAt Cat leg K R b)
    hl hpos hbd
  unfold regroupParts at hpa
  split at hpa
  · split_ifs at hpa
    · exact nodeDisc_of_eq_discParts hpa
    · rw [hc] at hpa; exact nodeDisc_of_eq_discParts hpa
  · rw [hc] at hpa; exact nodeDisc_of_eq_discParts hpa

/-! ## Ports and bodies of the nodes -/

theorem bodied_of_nodeDisc {R : Record} {j : ℕ} (h : Record.NodeDisc Cat leg K R j) (hn : ¬ Record.Loose R j) :
    Record.Bodied Cat leg K R j :=
  h.2 (h.1 hn)

theorem bodied_of_discParts {R : Record} {j : ℕ} {Δ : Disc Letter (Piece P)}
    (h : Record.partsAt Cat leg K R j = discParts Δ) : Record.Bodied Cat leg K R j := by
  unfold Record.Bodied; rw [h]; rfl

/-- **A local tensor has a part in its port**, in a covered record. -/
theorem portPos_fixed {R : Record} (hcov : R.Covered Cat K) {j t : ℕ} {s g : List ℕ}
    (he : R.exprs[j]? = some (.fixed t s g)) : Record.PortPos Cat leg K R j ∧ Record.Bodied Cat leg K R j := by
  have hcv : Cat.NodeCovered R.program K (.fixed t s g) := hcov _ (exprs_mem_of he)
  simp only [PlusCatalogue.NodeCovered] at hcv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (occSelAt_isSome Cat R.program leg j 0 hcv
    (Cat.flatW (legWord R.program s)) (Cat.flatW (legWord R.program g)))
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, hx] at hpa
  exact ⟨⟨_, by rw [hpa]; rfl, by simp [Term.atoms]⟩, by unfold Record.Bodied; rw [hpa]; rfl⟩

/-- **A local tensor of a map has a part in its port**, in a covered record. -/
theorem portPos_fixedMap {R : Record} (hcov : R.Covered Cat K) {j t : ℕ} {s g : List ℕ}
    (he : R.exprs[j]? = some (.fixedMap t s g)) : Record.PortPos Cat leg K R j ∧ Record.Bodied Cat leg K R j := by
  have hcv : Cat.NodeCovered R.program K (.fixedMap t s g) := hcov _ (exprs_mem_of he)
  simp only [PlusCatalogue.NodeCovered] at hcv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (occSelAt_isSome Cat R.program leg j 0 hcv
    (Cat.flatW (legWord R.program s)) (Cat.flatW (legWord R.program g)))
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, hx] at hpa
  exact ⟨⟨_, by rw [hpa]; rfl, by simp [Term.atoms]⟩, by unfold Record.Bodied; rw [hpa]; rfl⟩

/-- **A cup has a part in its port.** -/
theorem portPos_cup {R : Record} {j p : ℕ} (he : R.exprs[j]? = some (.cup p)) :
    Record.PortPos Cat leg K R j ∧ Record.Bodied Cat leg K R j := by
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts] at hpa
  exact ⟨⟨_, by rw [hpa], by simp [Term.atoms]⟩, by unfold Record.Bodied; rw [hpa]; rfl⟩

/-- **An identity has a leg and an identity in its port.** -/
theorem portId_ident {R : Record} {j p : ℕ} (he : R.exprs[j]? = some (.ident p)) :
    Record.PortId Cat leg K R j ∧ Record.Bodied Cat leg K R j := by
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts] at hpa
  exact ⟨⟨_, by rw [hpa]⟩, by unfold Record.Bodied; rw [hpa]; rfl⟩

/-- **A cup placed beside an identity has a part in its port**, where the cut falls between items. -/
theorem portPos_placeCup {R : Record} (hT : R.WellTyped K) {j p a n : ℕ} (he : R.exprs[j]? = some (.placeCup p a n))
    (hI : Record.PortId Cat leg K R a) : Record.PortPos Cat leg K R j := by
  have hj := lt_of_getElem?_some he
  obtain ⟨S, T, hL, -, -, -⟩ := hT j hj
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
  obtain ⟨x, hx, c, hc', -⟩ := hL
  obtain ⟨ha, hxa⟩ := envSome' hx
  obtain ⟨w, hw⟩ := hI
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, if_pos ha, hxa, Option.bind_some, hc', hw] at hpa
  exact ⟨_, by rw [hpa]; rfl, by simp [Term.atoms]⟩

/-- **A tensor product of maps with discs and legs has discs and legs.** -/
theorem bodied_mtensor {R : Record} {j a b : ℕ} (he : R.exprs[j]? = some (.mtensor a b)) (ha : a < j) (hb : b < j)
    (hA : Record.Bodied Cat leg K R a) (hB : Record.Bodied Cat leg K R b) : Record.Bodied Cat leg K R j := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hA
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hB
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, if_pos ha, if_pos hb] at hpa
  unfold Record.Bodied; rw [hpa]; simp [hx, hy]

/-- **A tensor product with a part in the port of one factor and a port in the other has a part in its port.** -/
theorem portPos_mtensor {R : Record} {j a b : ℕ} (he : R.exprs[j]? = some (.mtensor a b)) (ha : a < j) (hb : b < j)
    {la lb : Term Letter (Piece P)} (hA : (Record.partsAt Cat leg K R a).port = some la)
    (hB : (Record.partsAt Cat leg K R b).port = some lb) (hpos : 0 < la.atoms ∨ 0 < lb.atoms) :
    Record.PortPos Cat leg K R j := by
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, if_pos ha, if_pos hb] at hpa
  refine ⟨.tensor la lb, by rw [hpa]; simp [hA, hB], ?_⟩
  simp only [Term.atoms]; omega

/-- **A fixed scalar times a node has its parts.** -/
theorem partsAt_scalar' {R : Record} {j c a : ℕ} (he : R.exprs[j]? = some (.scalar c a)) (ha : a < j) :
    Record.partsAt Cat leg K R j = Record.partsAt Cat leg K R a := by
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simpa only [nodeParts, if_pos ha] using hpa

end SymPlGH.Paper.Section14Composite
