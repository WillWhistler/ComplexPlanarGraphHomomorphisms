module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QWireBits
public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot

/-!
# The bit system of a closed expression from the bit tables of its atoms

See Lemma 17.27. The local rows and the local attachment term of the local phase
form of an atom are given by a table (`QBitTable`): its rows and its attachment row act on the bits at its ports
(`localBits`) by the dot product (`listDot`). On a closed expression the identities and the rows of the occurrences at
their locations are one linear system on the bits of the wires (`globalRows`, `globalMap`, `globalTarget`), exactly the
system of `bitValue_of_localPhase` (`hsol_of_table`); the attachment term of every occurrence is a linear form of the
bits of the wires (`hm_of_table`), and the local exponents (`polyVal`) sum to the phase of the system
(`qGlobalPhase`, `hQ_of_table`). So the bit value is the phase sum of the system (`bitValue_of_table`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- The dot product of a Boolean row with a list of bits. -/
def listDot : List Bool → List (ZMod 2) → ZMod 2
  | c :: cs, y :: ys => boolToF2 c * y + listDot cs ys
  | _, _ => 0

variable {n : ℕ} {μ : Fin n → ℕ} (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  {A : Type} {inp out : A → List (Fin n)}

/-- **The local exponent from its coefficients**: a constant, a fourth-root coefficient on every bit, and twice the
product of the bits of every listed pair (Lemma 17.27, Clifford summands). -/
def polyVal (c : ZMod 4) (lin : List (Fin 4)) (quad : List (ℕ × ℕ)) (y : List (ZMod 2)) : ZMod 4 :=
  c + (List.zipWith (fun a b => (a.val : ZMod 4) * z4OfF2 b) lin y).sum +
    (quad.map fun p => evenLift (y.getD p.1 0 * y.getD p.2 0)).sum

/-- **The bit table of the atoms**: the local rows, the local attachment row and the coefficients of the local exponent
on the bits at the ports. -/
structure QBitTable (A : Type) where
  rowsT : A → List (List Bool × Bool)
  attT : A → List Bool
  const : A → ZMod 4
  lin : A → List (Fin 4)
  quad : A → List (ℕ × ℕ)

variable (e : PExpr A inp out [] [])

/-- The value of a bit of the wires at a location of a closed expression. -/
def closedVal (y : WireBit nb e → ZMod 2) : Loc nb e → ZMod 2 :=
  Sum.elim y (Sum.elim (fun b => (b : Empty).elim) (fun b => (b : Empty).elim))

/-- The coordinate at a location of a closed expression, as a linear form. -/
def locProj : Loc nb e → (WireBit nb e → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Sum.elim (fun b => LinearMap.proj b) (Sum.elim (fun b => (b : Empty).elim) (fun b => (b : Empty).elim))

/-- The projection to a location is its closed value. -/
theorem locProj_apply (l : Loc nb e) (y : WireBit nb e → ZMod 2) : locProj nb e l y = closedVal nb e y l := by
  rcases l with b | b | b
  · rfl
  · exact (b : Empty).elim
  · exact (b : Empty).elim

/-- **The dot product of a row with the bits at a list of locations**, as a linear form. -/
def locForm : List Bool → List (Loc nb e) → (WireBit nb e → ZMod 2) →ₗ[ZMod 2] ZMod 2
  | c :: cs, l :: ls => boolToF2 c • locProj nb e l + locForm cs ls
  | _, _ => 0

/-- A local form is the dot product of its coefficients with the closed values. -/
theorem locForm_apply : ∀ (c : List Bool) (ls : List (Loc nb e)) (y : WireBit nb e → ZMod 2),
    locForm nb e c ls y = listDot c (ls.map (closedVal nb e y))
  | c :: cs, l :: ls, y => by
    simp only [locForm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, locProj_apply, List.map_cons,
      listDot, locForm_apply cs ls y]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

/-- The local value at a location is its closed value. -/
theorem locVal_closed (x : PWires μ e) : locVal nb bx e x () () = closedVal nb e (bitWireEquiv nb bx e x) := by
  funext l
  rcases l with b | b | b
  · rfl
  · exact (b : Empty).elim
  · exact (b : Empty).elim

variable (T : QBitTable A)

/-- **The rows of the bit system of a closed expression**: the identities, then the rows of every occurrence at its
locations. -/
def globalRows : List (((WireBit nb e → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ZMod 2) :=
  (idLocs nb e).map (fun p => (locProj nb e p.1 - locProj nb e p.2, 0)) ++
    (Finset.univ : Finset (POcc e)).toList.flatMap fun k =>
      (T.rowsT (PExpr.atomOf e k)).map fun r => (locForm nb e r.1 (portLocs nb e k), boolToF2 r.2)

/-- The bit system as one linear map. -/
def globalMap : (WireBit nb e → ZMod 2) →ₗ[ZMod 2] (Fin (globalRows nb e T).length → ZMod 2) :=
  LinearMap.pi fun r => ((globalRows nb e T)[r]).1

/-- The targets of the bit system. -/
def globalTarget : Fin (globalRows nb e T).length → ZMod 2 := fun r => ((globalRows nb e T)[r]).2

/-- An assignment solves the global system iff it satisfies every global row. -/
theorem globalMap_eq_iff (y : WireBit nb e → ZMod 2) :
    globalMap nb e T y = globalTarget nb e T ↔ ∀ g ∈ globalRows nb e T, g.1 y = g.2 := by
  constructor
  · intro h g hg
    obtain ⟨r, rfl⟩ := List.get_of_mem hg
    exact congrFun h r
  · intro h
    funext r
    exact h _ (List.getElem_mem r.isLt)

variable {K : Type} [CommRing K] [Nontrivial K] {ι : K}

/-- **The bit system of the identities and the local rows** (`hsol` of `bitValue_of_localPhase`). -/
theorem hsol_of_table {Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K} (LP : QLocalPhase ι Bt)
    (hrows : ∀ a o i, LP.rows a o i ↔ ∀ r ∈ T.rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2)
    (x : PWires μ e) :
    (PExpr.idInd (K := K) μ e x () () = 1 ∧ ∀ k, PExpr.occVal μ LP.rows e k x () ()) ↔
      globalMap nb e T (bitWireEquiv nb bx e x) = globalTarget nb e T := by
  have hocc : ∀ k, PExpr.occVal μ LP.rows e k x () () ↔ ∀ r ∈ T.rowsT (PExpr.atomOf e k),
      listDot r.1 ((portLocs nb e k).map (closedVal nb e (bitWireEquiv nb bx e x))) = boolToF2 r.2 := by
    intro k
    have hR : LP.rows = fun a o i => ∀ r ∈ T.rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2 := by
      funext a o i
      exact propext (hrows a o i)
    rw [hR]
    refine Iff.of_eq ((occVal_comb (fun a y (_ _ : List (ZMod 2)) => ∀ r ∈ T.rowsT a, listDot r.1 y = boolToF2 r.2)
      (localBits nb bx) (localBits nb bx) (localBits nb bx) e k x () ()).trans ?_)
    rw [occVal_localBits, locVal_closed]
  rw [globalMap_eq_iff, idInd_eq_one_iff, locVal_closed]
  simp only [globalRows, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, hocc]
  constructor
  · rintro ⟨hid, hk⟩ g (⟨p, hp, rfl⟩ | ⟨k, r, hr, rfl⟩)
    · show (locProj nb e p.1 - locProj nb e p.2) _ = 0
      rw [LinearMap.sub_apply, locProj_apply, locProj_apply, hid p hp, sub_self]
    · rw [locForm_apply]
      exact hk k r hr
  · intro h
    refine ⟨fun p hp => ?_, fun k r hr => ?_⟩
    · have : (locProj nb e p.1 - locProj nb e p.2) (bitWireEquiv nb bx e x) = 0 := h _ (Or.inl ⟨p, hp, rfl⟩)
      rw [LinearMap.sub_apply, locProj_apply, locProj_apply] at this
      exact sub_eq_zero.1 this
    · have := h _ (Or.inr ⟨k, r, hr, rfl⟩)
      rwa [locForm_apply] at this

/-- **The attachment term of an occurrence is a linear form of the bits of the wires** (`hm` of
`bitValue_of_localPhase`). -/
theorem hm_of_table {Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K} (LP : QLocalPhase ι Bt)
    (hatt : ∀ a o i, LP.att a o i = listDot (T.attT a) (localBits nb bx a o i)) (x : PWires μ e) (k : POcc e) :
    PExpr.occVal μ LP.att e k x () () =
      locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k) (bitWireEquiv nb bx e x) := by
  have hA : LP.att = fun a o i => listDot (T.attT a) (localBits nb bx a o i) := by
    funext a o i
    exact hatt a o i
  rw [hA]
  refine (occVal_comb (fun a y (_ _ : List (ZMod 2)) => listDot (T.attT a) y) (localBits nb bx) (localBits nb bx)
    (localBits nb bx) e k x () ()).trans ?_
  rw [occVal_localBits, locVal_closed, locForm_apply]

/-- **The phase of the bit system**: the sum over the occurrences of their local exponents at their locations. -/
def qGlobalPhase (y : WireBit nb e → ZMod 2) : ZMod 4 :=
  ∑ k, polyVal (T.const (PExpr.atomOf e k)) (T.lin (PExpr.atomOf e k)) (T.quad (PExpr.atomOf e k))
    ((portLocs nb e k).map (closedVal nb e y))

/-- **The local exponents sum to the phase of the bit system** (`hQ` of `bitValue_of_localPhase`). -/
theorem hQ_of_table {Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K} (LP : QLocalPhase ι Bt)
    (hphase : ∀ a o i, LP.phase a o i = polyVal (T.const a) (T.lin a) (T.quad a) (localBits nb bx a o i))
    (x : PWires μ e) : ∑ k, PExpr.occVal μ LP.phase e k x () () = qGlobalPhase nb e T (bitWireEquiv nb bx e x) := by
  have hP : LP.phase = fun a o i => polyVal (T.const a) (T.lin a) (T.quad a) (localBits nb bx a o i) := by
    funext a o i
    exact hphase a o i
  rw [hP, qGlobalPhase]
  refine Finset.sum_congr rfl fun k _ => (occVal_comb (fun a y (_ _ : List (ZMod 2)) =>
    polyVal (T.const a) (T.lin a) (T.quad a) y) (localBits nb bx) (localBits nb bx) (localBits nb bx) e k x () ()).trans
      ?_
  rw [occVal_localBits, locVal_closed]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
