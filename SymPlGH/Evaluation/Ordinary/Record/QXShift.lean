module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEffTables

/-!
# The shifts of the wire bits along the closed paths

A multiplicity of $X$ follows its own path between consecutive carrier ports; at the blocks of type Q, on each
closed $X$ path $c=c'+t$ is substituted, and the two incident occurrences of $t$ cancel at each vertex (Lemma 17.27).

The shift of a closed path (`xShift`) is one on the variables of the wires carrying a sector slot of an occurrence of
the path, and zero for an open path. When no variable is a sector slot at one port and a plain port at another
(`hX`), the shift moves the port bits of an occurrence at its sector slots exactly when the path is that of the
occurrence (`portBits_xShift`), so a twist zero on the open paths moves them by the twist of the path at the marks of
the slots (`hshift_xShift`). When every local row of an occurrence on a closed path vanishes on the marks of its slots
(an even number of sector slots for the parity row), the shifts are homogeneous (`hh_xShift`). With the effective
attachments, no quadratic parts and the kernel condition these give the data of the closed paths (`qXPathDataOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- Two maps agree when they agree along a zip of equal-length lists. -/
theorem map_eq_map_of_zip {α β γ : Type} (g : α → γ) (g' : β → γ) : ∀ (ls : List α) (os : List β),
    ls.length = os.length → (∀ l o, (l, o) ∈ ls.zip os → g l = g' o) → ls.map g = os.map g'
  | [], [], _, _ => rfl
  | l :: ls, o :: os, h, hg => by
    rw [List.map_cons, List.map_cons, hg l o (by simp),
      map_eq_map_of_zip g g' ls os (by simpa using h) fun l' o' hm => hg l' o' (by simp [hm])]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- The dot product with zero variables is zero. -/
theorem listDot_map_zero : ∀ (r : List Bool) (y : List (ZMod 2)), listDot r (y.map fun c => 0 * c) = 0
  | [], _ => by simp [listDot]
  | _ :: _, [] => by simp [listDot]
  | b :: r, c :: y => by
    have ih := listDot_map_zero r y
    rw [List.map_cons, listDot, ih]
    simp

variable {n : ℕ} {nb : Fin n → ℕ} {A : Type} {inp out : A → List (Fin n)} (e : PExpr A inp out [] [])
  (offL : A → List (Option (Fin 2)))

/-- **The marks of the sector slots of an atom**: one at a slot carrying an offset. -/
def slotMarks (a : A) : List (ZMod 2) := (offL a).map fun f => if f.isSome then 1 else 0

variable (closed : XPath nb e offL → Prop)

open Classical in
/-- **The shift of a path**: for a closed path, one on the variables of the wires carrying a sector slot of an
occurrence of the path; zero for an open path. -/
def xShift (p : XPath nb e offL) (b : WireBit nb e) : ZMod 2 :=
  if closed p ∧ ∃ k f, xPathOf nb e offL k = p ∧ (PExpr.wireI nb e 1 (noIds nb) b, some f) ∈ occSlots nb e offL k
  then 1 else 0

variable {e offL closed}

open Classical in
/-- The closed value of a location under the shift along a path. -/
theorem closedVal_xShift (p : XPath nb e offL) (l : Loc nb e) :
    closedVal nb e (xShift e offL closed p) l =
      if closed p ∧ ∃ k f, xPathOf nb e offL k = p ∧ (PExpr.locI nb e 1 (noIds nb) l, some f) ∈ occSlots nb e offL k
      then 1 else 0 := by
  rcases l with b | b | b
  · rfl
  · exact (b : Empty).elim
  · exact (b : Empty).elim

/-- Occurrences sharing a flagged slot variable lie on the same path. -/
theorem xPathOf_eq_of_slots {k k' : POcc e} {v : ℕ} {f f' : Fin 2} (h : (v, some f) ∈ occSlots nb e offL k)
    (h' : (v, some f') ∈ occSlots nb e offL k') : xPathOf nb e offL k = xPathOf nb e offL k' :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨v, f, f', h, h'⟩)

/-- A zipped port location gives an occurrence slot. -/
theorem mem_occSlots_of_zip (k : POcc e) {l : Loc nb e} {o : Option (Fin 2)}
    (h : (l, o) ∈ (portLocs nb e k).zip (offL (PExpr.atomOf e k))) :
    (PExpr.locI nb e 1 (noIds nb) l, o) ∈ occSlots nb e offL k := by
  rw [occSlots, portIds, List.zip_map_left]
  exact List.mem_map.2 ⟨(l, o), h, rfl⟩

open Classical in
/-- **The shift of a path at a port of an occurrence**: its mark times the indicator of the path of the occurrence
being closed and the given one. -/
theorem closedVal_xShift_slot
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (p : XPath nb e offL) (k : POcc e) {l : Loc nb e} {o : Option (Fin 2)}
    (hm : (l, o) ∈ (portLocs nb e k).zip (offL (PExpr.atomOf e k))) :
    closedVal nb e (xShift e offL closed p) l =
      (if closed p ∧ xPathOf nb e offL k = p then 1 else 0) * (if o.isSome then 1 else 0) := by
  have hs := mem_occSlots_of_zip k hm
  rw [closedVal_xShift]
  rcases o with _ | g
  · have : ¬ (closed p ∧ ∃ k' f, xPathOf nb e offL k' = p ∧
        (PExpr.locI nb e 1 (noIds nb) l, some f) ∈ occSlots nb e offL k') :=
      fun ⟨_, k', f, _, h⟩ => hX k k' _ f hs h
    simp only [this, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, mul_zero]
  · have hiff : (closed p ∧ ∃ k' f, xPathOf nb e offL k' = p ∧
        (PExpr.locI nb e 1 (noIds nb) l, some f) ∈ occSlots nb e offL k') ↔
        (closed p ∧ xPathOf nb e offL k = p) := by
      refine and_congr Iff.rfl ⟨fun ⟨k', f, hp, h⟩ => (xPathOf_eq_of_slots hs h).trans hp,
        fun hp => ⟨k, g, hp, hs⟩⟩
    simp only [hiff, Option.isSome_some, ↓reduceIte, mul_one]

open Classical in
/-- **The port bits of an occurrence under the shift of a path**: the marks of its slots when the path is closed and
that of the occurrence, zero otherwise. -/
theorem portBits_xShift
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length) (p : XPath nb e offL) (k : POcc e) :
    (portLocs nb e k).map (closedVal nb e (xShift e offL closed p)) =
      (slotMarks offL (PExpr.atomOf e k)).map fun c => (if closed p ∧ xPathOf nb e offL k = p then 1 else 0) * c := by
  rw [slotMarks, List.map_map]
  exact map_eq_map_of_zip _ _ _ _ (hlen k) fun l o hm => closedVal_xShift_slot hX p k hm

/-- The closed value after the twist shift along the paths. -/
theorem closedVal_twistShift [Fintype (XPath nb e offL)] (h : XPath nb e offL → WireBit nb e → ZMod 2)
    (t : XPath nb e offL → Fin 2) (l : Loc nb e) :
    closedVal nb e (twistShift h t) l = ∑ p, ((t p).val : ZMod 2) * closedVal nb e (h p) l := by
  rcases l with b | b | b
  · simp [closedVal, twistShift, Finset.sum_apply]
  · exact (b : Empty).elim
  · exact (b : Empty).elim

open Classical in
/-- **A twist zero on the open paths moves the port bits of an occurrence by the twist of its path at the marks of its
slots** (`hshift` of `QXPathData`). -/
theorem hshift_xShift
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length) (k : POcc e)
    (t : XPath nb e offL → Fin 2) (ht : AdmTwist closed t) :
    (portLocs nb e k).map (closedVal nb e (twistShift (xShift e offL closed) t)) =
      (slotMarks offL (PExpr.atomOf e k)).map fun c => (((t (xPathOf nb e offL k)).val : ℕ) : ZMod 2) * c := by
  rw [slotMarks, List.map_map]
  refine map_eq_map_of_zip _ _ _ _ (hlen k) fun l o hm => ?_
  simp only [Function.comp, closedVal_twistShift]
  simp only [closedVal_xShift_slot hX _ k hm, ← mul_assoc, ← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hsum : ∑ p, (((t p).val : ℕ) : ZMod 2) * (if closed p ∧ xPathOf nb e offL k = p then 1 else 0) =
      if closed (xPathOf nb e offL k) then (((t (xPathOf nb e offL k)).val : ℕ) : ZMod 2) else 0 := by
    rw [Finset.sum_eq_single (xPathOf nb e offL k)]
    · by_cases hc : closed (xPathOf nb e offL k) <;> simp [hc]
    · intro p _ hp
      simp [Ne.symm hp]
    · simp
  rw [hsum]
  by_cases hc : closed (xPathOf nb e offL k)
  · simp [hc]
  · simp [hc, ht _ hc]

open Classical in
/-- **The shifts of the paths are homogeneous** (`hh` of `QXPathData`): when every local row of an occurrence on a
closed path vanishes on the marks of its slots. -/
theorem hh_xShift (T : QBitTable A)
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length)
    (hrows : ∀ k, closed (xPathOf nb e offL k) → ∀ r ∈ T.rowsT (PExpr.atomOf e k),
      listDot r.1 (slotMarks offL (PExpr.atomOf e k)) = 0) (p : XPath nb e offL) :
    globalMap nb e T (xShift e offL closed p) = 0 := by
  have hg : ∀ g ∈ globalRows nb e T, g.1 (xShift e offL closed p) = 0 := by
    intro g hg
    simp only [globalRows, List.mem_append, List.mem_map, List.mem_flatMap] at hg
    rcases hg with ⟨q, hq, rfl⟩ | ⟨k, -, r, hr, rfl⟩
    · simp only [LinearMap.sub_apply, locProj_apply, closedVal_xShift, locI_idLocs nb e 1 (noIds nb) q hq,
        sub_self]
    · simp only [locForm_apply, portBits_xShift hX hlen p k]
      by_cases hc : closed p ∧ xPathOf nb e offL k = p
      · simp only [hc, and_self, ↓reduceIte, one_mul, List.map_id']
        exact hrows k (hc.2 ▸ hc.1) r hr
      · simp only [hc, ↓reduceIte]
        exact listDot_map_zero _ _
  funext r
  exact hg _ (List.getElem_mem _)

open Classical in
/-- **The data of the closed paths from the slots** (Lemma 17.27, Clifford summands): the shifts `xShift` at the marks
of the slots, from the consistency of the slots, their lengths, the vanishing of the local rows on the marks along the
closed paths, the effective attachments, no quadratic parts and the kernel condition on the closed paths. -/
def qXPathDataOf (T : QBitTable A) (χ : POcc e → List (ZMod 2))
    (hχ : ∀ k, χ k = slotMarks offL (PExpr.atomOf e k))
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length)
    (hrows : ∀ k, closed (xPathOf nb e offL k) → ∀ r ∈ T.rowsT (PExpr.atomOf e k),
      listDot r.1 (slotMarks offL (PExpr.atomOf e k)) = 0)
    (hEff : ∀ k (y : List (ZMod 2)), y.length = (portLocs nb e k).length →
      listDot (attEffRow T (PExpr.atomOf e k)) y =
        listDot (T.attT (PExpr.atomOf e k)) y + oddDot (T.lin (PExpr.atomOf e k)) (χ k) y)
    (hquad : ∀ k, T.quad (PExpr.atomOf e k) = [])
    (hker : ∀ p, closed p → ∀ δ, globalMap nb e T δ = 0 →
      pathAtt (xPathOf nb e offL) (fun k => locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k)) p δ = 0) :
    QXPathData nb e offL T χ where
  closed := closed
  h := xShift e offL closed
  hh := hh_xShift T hX hlen hrows
  hlen k := by rw [hχ, slotMarks, List.length_map, hlen]
  hshift k t ht := by rw [hχ]; exact hshift_xShift hX hlen k t ht
  hEff := hEff
  hquad := hquad
  hker := hker

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
