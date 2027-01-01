module

public import SymPlGH.Problem.HolantNetworkHost
public import SymPlGH.Problem.DrawnTemplateValue
public import SymPlGH.Problem.Paid.PaidFixedTemplateNetwork

/-!
# The value of the gate network of a palette of drawn signatures

A signature drawn over binary labels `M` (`BinaryDrawing`) is, at every
assignment, the boundary value of an ordered drawing with its ports at the
colours of the assignment. The left drawings are stemmed by an identity
label, the right drawings are used as they are, and the gate network of a
well-formed code (`network L 0 [] code`) has the Holant value of the code
(`networkValue_eq_holant`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.Statement
open scoped Classical BigOperators Matrix

/-- **A signature drawn over binary labels.** -/
structure BinaryDrawing {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b : ℕ}
    (ι : A →+* K) (M : Fin b → Matrix C C K) (colour : Fin d ≃ C) (σ : Statement.Signature A d) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  graph : MultiGraph (Fin σ.arity ⊕ V) E
  drawing : OrderedBoundaryDrawing graph
  kind : E → Fin b
  value : ∀ x : Fin σ.arity → Fin d,
    ι (σ.table x) = SymPlGH.boundaryGraphValue graph (fun ε => M (kind ε)) (fun _ => 1) (colour ∘ x)

attribute [instance] BinaryDrawing.fintypeV BinaryDrawing.fintypeE

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} (pal : Palette A d)
variable (drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i))
variable (drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i))
variable (tie : Fin b)

/-- The left templates: drawings stemmed by the identity label. -/
def leftTemplate (i : Fin pal.left.length) : DrawnTemplate b (pal.left.get i).arity :=
  DrawnTemplate.stemmed (drawLeft i).graph (drawLeft i).drawing (drawLeft i).kind tie

/-- The right templates: the drawings themselves. -/
def rightTemplate (i : Fin pal.right.length) : DrawnTemplate b (pal.right.get i).arity :=
  DrawnTemplate.ofDrawing (drawRight i).graph (drawRight i).drawing (drawRight i).kind

/-- The template family of the palette. -/
abbrev drawnFamily := family (fun i => (pal.left.get i).arity) (fun i => (pal.right.get i).arity)
  (leftTemplate pal drawLeft tie) (rightTemplate pal drawRight)

omit [CommSemiring A] in
/-- A well-formed code fits its palette. -/
theorem fits_of_wellFormed (code : RawCode) (well : code.WellFormed pal) :
    Fits (fun i : Fin pal.left.length => (pal.left.get i).arity)
      (fun i : Fin pal.right.length => (pal.right.get i).arity) code :=
  ⟨fun row h => well.1 row h, fun row h => well.2.1 row h⟩

/-- A signature with equal templates has equal values at transported pins. -/
theorem templateSignature_congr {R : Type} [CommSemiring R] (t t' : Template) (h : t = t')
    (N : Fin b → Matrix C C R) (τ : Fin t.boundary → C) :
    templateSignature t N Fin.elim0 τ = templateSignature t' N Fin.elim0 (τ ∘ Fin.cast (by rw [h])) := by
  subst h; rfl

/-- The gate factor of a row gate is the signature of its drawn template. -/
theorem gateFactor_row (code : RawCode) (shared : ℕ) (σ : Fin shared → C) (offset : ℕ) (row : Row code.edgeCount)
    (t : Template) (n : ℕ) (D : DrawnTemplate b n) (ht : gateTemplate (templates (drawnFamily pal drawLeft drawRight tie))
      (rowGate offset 0 row) = t) (hD : t = D.template)
    (hv : (rowGate offset 0 row).Valid (templates (drawnFamily pal drawLeft drawRight tie)) shared)
    (hlen : row.ports.length = n) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 shared σ (rowGate offset 0 row) =
      templateSignature D.template M Fin.elim0
        (fun i => σ ⟨(row.ports.get (Fin.cast hlen.symm i)).val, by
          have := hv.2.2 (0 + (row.ports.get (Fin.cast hlen.symm i)).val)
            (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
          simpa using this⟩) := by
  subst hD
  unfold gateFactor
  simp only [hv, ↓reduceDIte]
  refine (templateSignature_congr _ _ ht M _).trans ?_
  congr 1
  funext i
  simp only [Function.comp_apply, portsColor, rowGate]
  congr 1
  apply Fin.ext
  have hi : i.val < row.ports.length := by have := i.isLt; simp at this; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by exact hi)]
  simp only [Option.map_some, Option.getD_some, zero_add, List.get_eq_getElem]
  rfl

omit [Field K] [Fintype C] in
/-- The value of a row at an assignment is the signature at the row's ports. -/
theorem rowValue_eq {e : ℕ} (side : List (Statement.Signature A d)) (a : Fin e → Fin d) (row : Row e)
    (hlab : row.label < side.length) (hlen : row.ports.length = (side.get ⟨row.label, hlab⟩).arity) :
    rowValue side a row = (side.get ⟨row.label, hlab⟩).table (fun j => a (row.ports.get (Fin.cast hlen.symm j))) := by
  unfold rowValue
  simp only [hlab, hlen, ↓reduceDIte]
  rfl

variable {pal drawLeft drawRight tie}

/-- The gate factor of a left row is the left row value at the colours of its ports. -/
theorem left_gateFactor (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1)
    (σ : Fin (0 + code.edgeCount) → C) (row : Row code.edgeCount) (hrow : row ∈ code.left) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 (0 + code.edgeCount) σ
        (rowGate 0 0 row) =
      ι (rowValue pal.left (fun x => colour.symm (σ ⟨0 + x.val, by omega⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.1 row hrow
  let i : Fin pal.left.length := ⟨row.label, hlab⟩
  have hv := (network_valid (leftTemplate pal drawLeft tie) (rightTemplate pal drawRight) 0 [] code
    (fits_of_wellFormed pal code well) (by simp)).2.2 (rowGate 0 0 row)
    (by simp only [network]; exact List.mem_append_left _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))
  have ht : gateTemplate (templates (drawnFamily pal drawLeft drawRight tie)) (rowGate 0 0 row) =
      (leftTemplate pal drawLeft tie i).template := by
    have hlt : row.label < (templates (drawnFamily pal drawLeft drawRight tie)).length := by
      simp [templates]; omega
    simp only [gateTemplate, rowGate, zero_add]
    rw [List.getD_eq_getElem _ _ hlt]
    exact templates_left _ _ i hlt
  rw [gateFactor_row pal drawLeft drawRight tie code _ σ 0 row _ _ _ ht rfl hv hlen]
  refine (DrawnTemplate.templateSignature_stemmed _ _ _ _ M tieId _).trans ?_
  refine Eq.trans ?_ (congrArg ι (rowValue_eq pal.left _ row hlab hlen)).symm
  refine Eq.trans ?_ ((drawLeft i).value _).symm
  congr 1
  funext j
  change _ = colour (colour.symm _)
  rw [Equiv.apply_symm_apply]
  congr 1
  apply Fin.ext
  simp

/-- The gate factor of a right row is the right row value at the colours of its ports. -/
theorem right_gateFactor (code : RawCode) (well : code.WellFormed pal)
    (σ : Fin (0 + code.edgeCount) → C) (row : Row code.edgeCount) (hrow : row ∈ code.right) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 (0 + code.edgeCount) σ
        (rowGate pal.left.length 0 row) =
      ι (rowValue pal.right (fun x => colour.symm (σ ⟨0 + x.val, by omega⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.2.1 row hrow
  let i : Fin pal.right.length := ⟨row.label, hlab⟩
  have hv := (network_valid (leftTemplate pal drawLeft tie) (rightTemplate pal drawRight) 0 [] code
    (fits_of_wellFormed pal code well) (by simp)).2.2 (rowGate pal.left.length 0 row)
    (by simp only [network]; exact List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))
  have ht : gateTemplate (templates (drawnFamily pal drawLeft drawRight tie)) (rowGate pal.left.length 0 row) =
      (rightTemplate pal drawRight i).template := by
    have hlt : pal.left.length + row.label < (templates (drawnFamily pal drawLeft drawRight tie)).length := by
      simp [templates]; omega
    simp only [gateTemplate, rowGate]
    rw [List.getD_eq_getElem _ _ hlt]
    exact templates_right _ _ i hlt
  rw [gateFactor_row pal drawLeft drawRight tie code _ σ _ row _ _ _ ht rfl hv hlen]
  refine (DrawnTemplate.templateSignature_ofDrawing _ _ _ M _).trans ?_
  refine Eq.trans ?_ (congrArg ι (rowValue_eq pal.right _ row hlab hlen)).symm
  refine Eq.trans ?_ ((drawRight i).value _).symm
  congr 1
  funext j
  change _ = colour (colour.symm _)
  rw [Equiv.apply_symm_apply]
  congr 1
  apply Fin.ext
  simp

/-- **The gate network of a well-formed code has its Holant value.** -/
theorem networkValue_eq_holant (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1) :
    fixedTemplateNetworkValue (templates (drawnFamily pal drawLeft drawRight tie)) M
        (network pal.left.length 0 [] code) = ι (holant pal code) := by
  unfold fixedTemplateNetworkValue holant
  rw [map_sum]
  let e : (Fin code.edgeCount → Fin d) ≃ (Fin (0 + code.edgeCount) → C) :=
    (Equiv.arrowCongr (finCongr (zero_add _).symm) colour)
  refine (Fintype.sum_equiv e.symm _ _ ?_)
  intro σ
  have hbase : factor (network pal.left.length 0 [] code).base M Fin.elim0 σ = 1 := by
    simp [factor, network]
  rw [hbase, one_mul]
  simp only [network, List.map_append, List.map_map, List.prod_append, map_mul, map_list_prod]
  have assign : e.symm σ = fun x => colour.symm (σ ⟨0 + x.val, by omega⟩) := by
    funext x; simp [e]; rfl
  rw [assign]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro row hrow
    exact left_gateFactor code well tieId σ row hrow
  · congr 1
    apply List.map_congr_left
    intro row hrow
    exact right_gateFactor code well σ row hrow

end SymPlGH.HolantNetwork
