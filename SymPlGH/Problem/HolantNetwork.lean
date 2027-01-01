module

public import SymPlGH.Problem.Ordered.OrderedGateFamilyHostDrawing
public import SymPlGH.Bridge.Challenge.ChallengeRawIncidenceRotationRows

/-!
# The gate network of a plane Holant code over drawn signatures

A bipartite Holant code becomes a gate network: every Holant edge `e` is the
base vertex `shift + e`, every row is a gate whose ports are the vertices of
its edges in the row's order, a left row with label `i` uses the template `i`
and a right row with label `i` the template `L + i`. The base may carry extra
binary edges (`extra`); the first `shift` base vertices carry no gate port.

Each gate port is one occurrence of a Holant edge on one side, so the slots of
the gates are numbered by the darts of the raw incidence map
(`slotDart`, a bijection for a well-formed code).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.Statement
open scoped Classical

variable {b L Rn : ℕ} (arL : Fin L → ℕ) (arR : Fin Rn → ℕ)
variable (TL : (i : Fin L) → DrawnTemplate b (arL i)) (TR : (i : Fin Rn) → DrawnTemplate b (arR i))

/-- The template family: the left templates first. -/
def family : Fin (L + Rn) → Σ n, DrawnTemplate b n :=
  Fin.addCases (fun i => ⟨arL i, TL i⟩) (fun j => ⟨arR j, TR j⟩)

/-- The gate of a row: its template index and its base vertices. -/
def rowGate (offset shift : ℕ) {e : ℕ} (row : Row e) : Gate :=
  (offset + row.label, row.ports.map fun x => shift + x.val)

/-- **The gate network of a code.** -/
def network (L shift : ℕ) (extra : List (ℕ × ℕ × ℕ)) (code : RawCode) : Network where
  base := ⟨shift + code.edgeCount, extra, []⟩
  gates := code.left.map (rowGate 0 shift) ++ code.right.map (rowGate L shift)

/-- The rows of a code fit the arities of the templates. -/
def Fits (code : RawCode) : Prop :=
  (∀ row ∈ code.left, ∃ h : row.label < L, row.ports.length = arL ⟨row.label, h⟩) ∧
  (∀ row ∈ code.right, ∃ h : row.label < Rn, row.ports.length = arR ⟨row.label, h⟩)

variable {arL arR}

/-- The gate family at a left vertex is its arity and signature. -/
theorem family_left (i : Fin L) : family arL arR TL TR (Fin.castAdd Rn i) = ⟨arL i, TL i⟩ := by
  simp [family]

/-- The gate family at a right vertex is its arity and signature. -/
theorem family_right (j : Fin Rn) : family arL arR TL TR (Fin.natAdd L j) = ⟨arR j, TR j⟩ := by
  simp [family]

/-- The template list of the gate family has at the position of left gate `i` the template of its
    signature. -/
theorem templates_left (i : Fin L) (h : i.val < (templates (family arL arR TL TR)).length) :
    (templates (family arL arR TL TR))[i.val] = (TL i).template := by
  have := List.getElem_ofFn (f := fun k => (family arL arR TL TR k).2.template) (i := i.val)
    (h := by simp only [templates, List.length_ofFn] at h ⊢; omega)
  simp only [templates] at this ⊢
  rw [this]
  have e : (⟨i.val, by omega⟩ : Fin (L + Rn)) = Fin.castAdd Rn i := rfl
  rw [e, family_left]

/-- The template list of the gate family has at position `L + j` the template of the signature of
    right gate `j`. -/
theorem templates_right (j : Fin Rn) (h : L + j.val < (templates (family arL arR TL TR)).length) :
    (templates (family arL arR TL TR))[L + j.val] = (TR j).template := by
  have := List.getElem_ofFn (f := fun k => (family arL arR TL TR k).2.template) (i := L + j.val)
    (h := by simp only [templates, List.length_ofFn] at h ⊢; omega)
  simp only [templates] at this ⊢
  rw [this]
  have e : (⟨L + j.val, by omega⟩ : Fin (L + Rn)) = Fin.natAdd L j := rfl
  rw [e, family_right]

/-- **The gate network of a fitting code is valid.** -/
theorem network_valid (shift : ℕ) (extra : List (ℕ × ℕ × ℕ)) (code : RawCode)
    (fits : Fits arL arR code)
    (extraValid : ∀ x ∈ extra, x.1 < shift + code.edgeCount ∧ x.2.1 < shift + code.edgeCount ∧ x.2.2 < b) :
    (network L shift extra code).Valid (templates (family arL arR TL TR)) b 0 := by
  refine ⟨⟨extraValid, by simp [network]⟩, templates_valid _, ?_⟩
  intro a ha
  have portsBound (row : Row code.edgeCount) : ∀ v ∈ row.ports.map (fun x : Fin code.edgeCount => shift + x.val),
      v < (network L shift extra code).base.vertices := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    change shift + x.val < shift + code.edgeCount
    omega
  rcases List.mem_append.mp ha with hl | hr
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hlab, hlen⟩ := fits.1 row hrow
    have hlt : 0 + row.label < (templates (family arL arR TL TR)).length := by
      simp [templates]; omega
    refine ⟨hlt, ?_, portsBound row⟩
    simp only [gateTemplate, rowGate, List.length_map]
    rw [List.getD_eq_getElem _ _ hlt]
    have := templates_left TL TR ⟨row.label, hlab⟩ (by simpa using hlt)
    simp only [zero_add] at this ⊢
    rw [this, hlen]
    rfl
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlab, hlen⟩ := fits.2 row hrow
    have hlt : L + row.label < (templates (family arL arR TL TR)).length := by
      simp [templates]; omega
    refine ⟨hlt, ?_, portsBound row⟩
    simp only [gateTemplate, rowGate, List.length_map]
    rw [List.getD_eq_getElem _ _ hlt]
    rw [templates_right TL TR ⟨row.label, hlab⟩ hlt, hlen]
    rfl

end SymPlGH.HolantNetwork
