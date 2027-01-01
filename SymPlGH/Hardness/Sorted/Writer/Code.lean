module

public import SymPlGH.Bridge.Challenge.ChallengeVertex
public import PlanarHom.RadialPottsNumericVertices

/-!
# The Holant code of a plane graph over binary labels

Lemma 21.5 and Theorem 28.6: a plane graph over binary
labels is written as a plane Holant code whose left signatures are the
labels and the equality `eq3`, and whose right signature is the identity
binary. The graph is given by a rotation `rot` of its `2 m` darts, the
dart `2e + 1` of the edge `e` at its source and `2e` at its target
(`dartIndexEquiv`), and by the left label `lab e` of every edge.

Every dart `d` carries four Holant edges: `tail d`, `head d`,
`inter d` and `side d`. The left rows are one equality `eq3` on
`tail d, inter d, head (rot⁻¹ d)` per dart, so that the darts around a
vertex form a cycle of equalities in rotation order, and one label row
`lab e` on `side (2e + 1), side (2e)` per edge, its source first. The
right rows are the identities `tail d, head d` and `inter d, side d`.
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement
open PlanarHom.RadialPotts.Assembly

variable {m : ℕ}

/-- The tail edge of a dart. -/
def tailE (d : Fin (2 * m)) : Fin (4 * (2 * m)) := ⟨d.val, by omega⟩
/-- The head edge of a dart. -/
def headE (d : Fin (2 * m)) : Fin (4 * (2 * m)) := ⟨2 * m + d.val, by omega⟩
/-- The interaction edge of a dart. -/
def interE (d : Fin (2 * m)) : Fin (4 * (2 * m)) := ⟨2 * (2 * m) + d.val, by omega⟩
/-- The label edge of a dart. -/
def sideE (d : Fin (2 * m)) : Fin (4 * (2 * m)) := ⟨3 * (2 * m) + d.val, by omega⟩

/-- The dart of the edge `e` at its source. -/
def srcDart (e : Fin m) : Fin (2 * m) := dartIndexEquiv m (e, true)
/-- The dart of the edge `e` at its target. -/
def dstDart (e : Fin m) : Fin (2 * m) := dartIndexEquiv m (e, false)

/-- The source dart of edge `e` is number `2 e + 1`. -/
@[simp] theorem srcDart_val (e : Fin m) : (srcDart e).val = 2 * e.val + 1 := by
  simp [srcDart, dartIndex]

/-- The target dart of edge `e` is number `2 e`. -/
@[simp] theorem dstDart_val (e : Fin m) : (dstDart e).val = 2 * e.val := by
  simp [dstDart, dartIndex]

/-- The equality row of a dart. -/
def eqRow (eqL : ℕ) (rot : Equiv.Perm (Fin (2 * m))) (d : Fin (2 * m)) :
    Row (4 * (2 * m)) :=
  ⟨eqL, [tailE d, interE d, headE (rot.symm d)]⟩

/-- The label row of an edge, its source first. -/
def labRow (lab : Fin m → ℕ) (e : Fin m) : Row (4 * (2 * m)) :=
  ⟨lab e, [sideE (srcDart e), sideE (dstDart e)]⟩

/-- The identity row joining the tail and head of a dart. -/
def rotRow (idL : ℕ) (d : Fin (2 * m)) : Row (4 * (2 * m)) :=
  ⟨idL, [tailE d, headE d]⟩

/-- The identity row joining the interaction and label edges of a dart. -/
def intRow (idL : ℕ) (d : Fin (2 * m)) : Row (4 * (2 * m)) :=
  ⟨idL, [interE d, sideE d]⟩

/-- The Holant code of the graph. -/
def writerCode (eqL idL : ℕ) (rot : Equiv.Perm (Fin (2 * m))) (lab : Fin m → ℕ) : RawCode where
  edgeCount := 4 * (2 * m)
  left := List.ofFn (eqRow eqL rot) ++ List.ofFn (labRow lab)
  right := List.ofFn (rotRow idL) ++ List.ofFn (intRow idL)

/-! ## Every edge once on each side -/

/-- The count of an edge among the side ports of a tuple of rows is the sum of its counts in the
    rows. -/
theorem count_sidePorts_ofFn {E k : ℕ} (f : Fin k → Row E) (x : Fin E) :
    (sidePorts (List.ofFn f)).count x = ∑ i, (f i).ports.count x := by
  unfold sidePorts
  rw [List.count_flatMap, List.map_ofFn, List.sum_ofFn]
  rfl

/-- For an injective map, the number of preimages of `x` is one when `x` is hit and zero otherwise. -/
theorem sum_ite_injective {k E : ℕ} (φ : Fin k → Fin E) (hφ : Function.Injective φ) (x : Fin E) :
    (∑ i, if φ i = x then 1 else 0 : ℕ) = if ∃ i, φ i = x then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hφ.ne hj]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    simp [not_exists.mp h i]

/-- The count of `x` in a pair counts its matches. -/
theorem count_pair {E : ℕ} (a b x : Fin E) :
    [a, b].count x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  simp [List.count_cons, beq_iff_eq]
  omega

/-- The count of `x` in a triple counts its matches. -/
theorem count_triple {E : ℕ} (a b c x : Fin E) :
    [a, b, c].count x =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) + (if c = x then 1 else 0) := by
  simp [List.count_cons, beq_iff_eq]
  omega

/-- The tail edge numbering is injective. -/
theorem tailE_injective : Function.Injective (tailE (m := m)) := fun a b h => by
  simpa [tailE, Fin.ext_iff] using h
/-- The head edge numbering is injective. -/
theorem headE_injective : Function.Injective (headE (m := m)) := fun a b h => by
  simp [headE, Fin.ext_iff] at h; exact Fin.ext h
/-- The inner edge numbering is injective. -/
theorem interE_injective : Function.Injective (interE (m := m)) := fun a b h => by
  simp [interE, Fin.ext_iff] at h; exact Fin.ext h
/-- The side edge numbering is injective. -/
theorem sideE_injective : Function.Injective (sideE (m := m)) := fun a b h => by
  simp [sideE, Fin.ext_iff] at h; exact Fin.ext h
/-- The source dart numbering is injective. -/
theorem srcDart_injective : Function.Injective (srcDart (m := m)) := fun a b h => by
  have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
/-- The target dart numbering is injective. -/
theorem dstDart_injective : Function.Injective (dstDart (m := m)) := fun a b h => by
  have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)

/-- The tail edges are those below `2 m`. -/
theorem ex_tailE (x : Fin (4 * (2 * m))) : (∃ d : Fin (2 * m), tailE d = x) ↔ x.val < 2 * m :=
  ⟨fun ⟨d, h⟩ => by rw [← h]; exact d.isLt, fun h => ⟨⟨x.val, h⟩, Fin.ext rfl⟩⟩
/-- The head edges are those in `[2 m, 4 m)`. -/
theorem ex_headE (x : Fin (4 * (2 * m))) :
    (∃ d : Fin (2 * m), headE d = x) ↔ 2 * m ≤ x.val ∧ x.val < 4 * m :=
  ⟨fun ⟨d, h⟩ => by rw [← h]; simp [headE]; omega,
    fun h => ⟨⟨x.val - 2 * m, by omega⟩, Fin.ext (by simp [headE]; omega)⟩⟩
/-- The inner edges are those in `[4 m, 6 m)`. -/
theorem ex_interE (x : Fin (4 * (2 * m))) :
    (∃ d : Fin (2 * m), interE d = x) ↔ 4 * m ≤ x.val ∧ x.val < 6 * m :=
  ⟨fun ⟨d, h⟩ => by rw [← h]; simp [interE]; omega,
    fun h => ⟨⟨x.val - 4 * m, by omega⟩, Fin.ext (by simp [interE]; omega)⟩⟩
/-- The side edges are those from `6 m` on. -/
theorem ex_sideE (x : Fin (4 * (2 * m))) :
    (∃ d : Fin (2 * m), sideE d = x) ↔ 6 * m ≤ x.val :=
  ⟨fun ⟨d, h⟩ => by rw [← h]; simp [sideE]; omega,
    fun h => ⟨⟨x.val - 6 * m, by omega⟩, Fin.ext (by simp [sideE]; omega)⟩⟩
/-- The head edges at inverse rotations are those in `[2 m, 4 m)`. -/
theorem ex_headE_symm (rot : Equiv.Perm (Fin (2 * m))) (x : Fin (4 * (2 * m))) :
    (∃ d : Fin (2 * m), headE (rot.symm d) = x) ↔ 2 * m ≤ x.val ∧ x.val < 4 * m := by
  rw [← ex_headE]
  exact ⟨fun ⟨d, h⟩ => ⟨_, h⟩, fun ⟨d, h⟩ => ⟨rot d, by simpa using h⟩⟩
/-- The side edges at source darts are the odd ones from `6 m` on. -/
theorem ex_sideE_src (x : Fin (4 * (2 * m))) :
    (∃ e : Fin m, sideE (srcDart e) = x) ↔ 6 * m ≤ x.val ∧ x.val % 2 = 1 := by
  constructor
  · rintro ⟨e, rfl⟩; simp [sideE]; omega
  · intro h
    refine ⟨⟨(x.val - 6 * m) / 2, by omega⟩, Fin.ext ?_⟩
    simp [sideE]; omega
/-- The side edges at target darts are the even ones from `6 m` on. -/
theorem ex_sideE_dst (x : Fin (4 * (2 * m))) :
    (∃ e : Fin m, sideE (dstDart e) = x) ↔ 6 * m ≤ x.val ∧ x.val % 2 = 0 := by
  constructor
  · rintro ⟨e, rfl⟩; simp [sideE]; omega
  · intro h
    refine ⟨⟨(x.val - 6 * m) / 2, by omega⟩, Fin.ext ?_⟩
    simp [sideE]; omega

variable (eqL idL : ℕ) (rot : Equiv.Perm (Fin (2 * m))) (lab : Fin m → ℕ)

/-- Every edge of the written code occurs exactly once among the left ports. -/
theorem writerCode_left_count (x : Fin (writerCode eqL idL rot lab).edgeCount) :
    (sidePorts (writerCode eqL idL rot lab).left).count x = 1 := by
  change Fin (4 * (2 * m)) at x
  change (sidePorts (List.ofFn (eqRow eqL rot) ++ List.ofFn (labRow lab))).count x = 1
  rw [sidePorts, List.flatMap_append, List.count_append, ← sidePorts, ← sidePorts,
    count_sidePorts_ofFn, count_sidePorts_ofFn]
  simp only [eqRow, labRow, count_triple, count_pair, Finset.sum_add_distrib]
  rw [sum_ite_injective _ tailE_injective, sum_ite_injective _ interE_injective,
    sum_ite_injective (fun i => headE (rot.symm i)) (headE_injective.comp rot.symm.injective),
    sum_ite_injective (fun i => sideE (srcDart i)) (sideE_injective.comp srcDart_injective),
    sum_ite_injective (fun i => sideE (dstDart i)) (sideE_injective.comp dstDart_injective)]
  simp only [ex_tailE, ex_interE, ex_headE_symm, ex_sideE_src, ex_sideE_dst]
  have := x.isLt
  split_ifs <;> omega

/-- Every edge of the written code occurs exactly once among the right ports. -/
theorem writerCode_right_count (x : Fin (writerCode eqL idL rot lab).edgeCount) :
    (sidePorts (writerCode eqL idL rot lab).right).count x = 1 := by
  change Fin (4 * (2 * m)) at x
  change (sidePorts (List.ofFn (rotRow (m := m) idL) ++ List.ofFn (intRow idL))).count x = 1
  rw [sidePorts, List.flatMap_append, List.count_append, ← sidePorts, ← sidePorts,
    count_sidePorts_ofFn, count_sidePorts_ofFn]
  simp only [rotRow, intRow, count_pair, Finset.sum_add_distrib]
  rw [sum_ite_injective _ tailE_injective, sum_ite_injective _ headE_injective,
    sum_ite_injective _ interE_injective, sum_ite_injective _ sideE_injective]
  simp only [ex_tailE, ex_interE, ex_headE, ex_sideE]
  have := x.isLt
  split_ifs <;> omega

end SymPlGH.Hardness.Sorted.Writer
