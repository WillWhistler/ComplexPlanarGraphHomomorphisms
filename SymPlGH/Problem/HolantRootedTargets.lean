module

public import SymPlGH.Problem.HolantRootedCompile

/-!
# The rooted value of a gate network tied to chosen variables

The gate network of a code with the free root `0` tied by `bt` to a chosen
variable `tgt part` of every part (`rootNetworkBy`), with the drawn templates
of a palette, has at the root colour `c₀` the sum over assignments of the
product of the ties `M bt c₀ (colour (a (tgt part)))` and the row values
(`rootedValue_targets`). The block analysis of the ties is separate: when the
row values vanish unless the selected strand of every argument of a row lies
in one block, the ties select the assignments in the block of `c₀`
(`targets_block`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement Fisher
open SymPlGH.IsingAmbient SymPlGH.MixedRootedClass PlanarHom.GraphComponentCode
open scoped Classical BigOperators

variable {A K C : Type} [CommSemiring A] [Field K] [Fintype C] {d b : ℕ}
variable {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ C} {pal : Palette A d}
variable {drawLeft : ∀ i : Fin pal.left.length, BinaryDrawing ι M colour (pal.left.get i)}
variable {drawRight : ∀ i : Fin pal.right.length, BinaryDrawing ι M colour (pal.right.get i)}
variable {tie : Fin b} (bt : Fin b)

/-- The tie of a part to its target. -/
def targetTie (M : Fin b → Matrix C C K) (bt : Fin b) (colour : Fin d ≃ C) (c₀ : C) {e : ℕ}
    (tgt : List ℕ → ℕ) (a : Fin e → Fin d) (part : List ℕ) : K :=
  if h : tgt part < e then M bt c₀ (colour (a ⟨tgt part, h⟩)) else 0

/-- For a row whose label is a left palette label, the template of its gate at offset `0` in the
    drawn family is the left template of that label. -/
theorem drawn_ht_left (code : RawCode) (row : Row code.edgeCount) (hlab : row.label < pal.left.length) :
    gateTemplate (templates (drawnFamily pal drawLeft drawRight tie)) (rowGate 0 1 row) =
      (leftTemplate pal drawLeft tie ⟨row.label, hlab⟩).template := by
  have hlt : row.label < (templates (drawnFamily pal drawLeft drawRight tie)).length := by
    simp [templates]; omega
  simp only [gateTemplate, rowGate, zero_add]
  rw [List.getD_eq_getElem _ _ hlt]
  exact templates_left _ _ ⟨row.label, hlab⟩ hlt

/-- For a row whose label is a right palette label, the template of its gate at offset
    `pal.left.length` in the drawn family is the right template of that label. -/
theorem drawn_ht_right (code : RawCode) (row : Row code.edgeCount) (hlab : row.label < pal.right.length) :
    gateTemplate (templates (drawnFamily pal drawLeft drawRight tie)) (rowGate pal.left.length 1 row) =
      (rightTemplate pal drawRight ⟨row.label, hlab⟩).template := by
  have hlt : pal.left.length + row.label < (templates (drawnFamily pal drawLeft drawRight tie)).length := by
    simp [templates]; omega
  simp only [gateTemplate, rowGate]
  rw [List.getD_eq_getElem _ _ hlt]
  exact templates_right _ _ ⟨row.label, hlab⟩ hlt

/-- With one root, the gate factor of a left row in the drawn network is its left row value. -/
theorem drawn_left_gateFactor (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1)
    (shared : ℕ) (σ : Fin shared → C) (row : Row code.edgeCount) (hrow : row ∈ code.left)
    (hv : (rowGate 0 1 row).Valid (templates (drawnFamily pal drawLeft drawRight tie)) shared)
    (hsh : ∀ x : Fin code.edgeCount, 1 + x.val < shared) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 shared σ (rowGate 0 1 row) =
      ι (rowValue pal.left (fun x => colour.symm (σ ⟨1 + x.val, hsh x⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.1 row hrow
  let i : Fin pal.left.length := ⟨row.label, hlab⟩
  rw [gateFactor_rowGate _ shared σ 0 1 row _ _ (drawn_ht_left code row hlab) hv hlen]
  refine (DrawnTemplate.templateSignature_stemmed _ _ _ _ M tieId _).trans ?_
  refine Eq.trans ?_ (congrArg ι (rowValue_eq pal.left _ row hlab hlen)).symm
  refine Eq.trans ?_ ((drawLeft i).value _).symm
  congr 1
  funext j
  change _ = colour (colour.symm _)
  rw [Equiv.apply_symm_apply]

/-- With one root, the gate factor of a right row in the drawn network is its right row value. -/
theorem drawn_right_gateFactor (code : RawCode) (well : code.WellFormed pal)
    (shared : ℕ) (σ : Fin shared → C) (row : Row code.edgeCount) (hrow : row ∈ code.right)
    (hv : (rowGate pal.left.length 1 row).Valid (templates (drawnFamily pal drawLeft drawRight tie)) shared)
    (hsh : ∀ x : Fin code.edgeCount, 1 + x.val < shared) :
    gateFactor (templates (drawnFamily pal drawLeft drawRight tie)) M Fin.elim0 shared σ
        (rowGate pal.left.length 1 row) =
      ι (rowValue pal.right (fun x => colour.symm (σ ⟨1 + x.val, hsh x⟩)) row) := by
  obtain ⟨hlab, hlen⟩ := well.2.1 row hrow
  let i : Fin pal.right.length := ⟨row.label, hlab⟩
  rw [gateFactor_rowGate _ shared σ _ 1 row _ _ (drawn_ht_right code row hlab) hv hlen]
  refine (DrawnTemplate.templateSignature_ofDrawing _ _ _ M _).trans ?_
  refine Eq.trans ?_ (congrArg ι (rowValue_eq pal.right _ row hlab hlen)).symm
  refine Eq.trans ?_ ((drawRight i).value _).symm
  congr 1
  funext j
  change _ = colour (colour.symm _)
  rw [Equiv.apply_symm_apply]

/-- **The rooted value of the drawn gate network tied to chosen variables.** -/
theorem rootedValue_targets (code : RawCode) (well : code.WellFormed pal) (tieId : M tie = 1)
    {tgt : List ℕ → ℕ} (htgt : TargetIn code tgt) (c₀ : C) :
    rootedClassValue M id c₀ (0, compile (templates (drawnFamily pal drawLeft drawRight tie))
        (rootNetworkBy pal.left.length bt.val tgt code)) =
      ∑ a : Fin code.edgeCount → Fin d, ((parts (variableGraph code)).map (targetTie M bt colour c₀ tgt a)).prod *
        ι ((code.left.map (rowValue pal.left a)).prod * (code.right.map (rowValue pal.right a)).prod) := by
  let T := drawnFamily pal drawLeft drawRight tie
  let w := rootNetworkBy pal.left.length bt.val tgt code
  have valid : w.Valid (templates T) b 0 :=
    network_valid _ _ 1 (rootEdgesBy bt.val tgt code) code (fits_of_wellFormed pal code well)
      (rootEdgesBy_valid code bt.val bt.isLt htgt)
  have htsV : ∀ t ∈ templates T, t.code.Valid b 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    exact ofColoredFinGraph_valid _ _
  have htsU : ∀ t ∈ templates T, t.unaries = [] := by
    intro t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    rfl
  have hV : 0 < (compile (templates T) w).vertices := by
    rw [compile_vertices]
    exact Nat.lt_of_lt_of_le (show 0 < w.base.vertices by show 0 < 1 + code.edgeCount; omega) (Nat.le_add_right _ _)
  unfold rootedClassValue
  rw [dite_eq_left_of_eq_true (eq_true hV)]
  unfold MixedRootedClass.atRoot
  simp only [id]
  rw [sum_pinned_compile (templates T) htsV htsU M w.base w.gates valid.1 valid.2.2 0 (by simp [w, network]) c₀]
  rw [← Finset.sum_filter]
  have hsh : ∀ e : Fin code.edgeCount, 1 + e.val < w.base.vertices := fun e => by
    show 1 + e.val < 1 + code.edgeCount; omega
  let ext : (Fin code.edgeCount → Fin d) → Fin w.base.vertices → C := fun x v =>
    if h : v.val = 0 then c₀ else colour (x ⟨v.val - 1, by have := v.isLt; simp [w, network] at this; omega⟩)
  refine Finset.sum_nbij' (fun σ e => colour.symm (σ ⟨1 + e.val, hsh e⟩)) ext
    (fun _ _ => Finset.mem_univ _) (fun x _ => by simp [ext]) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    funext v
    by_cases hv : v.val = 0
    · simp only [ext, hv, ↓reduceDIte]
      rw [← hσ]; congr 1; exact (Fin.ext hv).symm
    · simp only [ext, hv, ↓reduceDIte, Equiv.apply_symm_apply]
      congr 1; apply Fin.ext; simp; omega
  · intro x _
    funext e
    simp [ext]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have h0 : σ ⟨0, by simp [w, network]⟩ = c₀ := hσ
    congr 1
    · simp only [binaryWeight, w, network, rootEdgesBy, List.map_map]
      congr 1
      apply List.map_congr_left
      intro part hpart
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpart
      have hlt : tgt (parts (variableGraph code))[j] < code.edgeCount := target_lt htgt ⟨j, hj⟩
      simp only [Function.comp_apply, targetTie, MixedCode.binaryValue]
      rw [dite_eq_left_of_eq_true (eq_true hlt),
        dite_eq_left_of_eq_true (eq_true ⟨by show 0 < 1 + code.edgeCount; omega,
          by show 1 + _ < 1 + code.edgeCount; omega, bt.isLt⟩)]
      simp only [Equiv.apply_symm_apply]
      rw [← h0]
    · simp only [w, network, List.map_append, List.map_map, List.prod_append, map_mul, map_list_prod]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro row hrow
        exact drawn_left_gateFactor code well tieId _ σ row hrow
          (valid.2.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh
      · congr 1
        apply List.map_congr_left
        intro row hrow
        exact drawn_right_gateFactor code well _ σ row hrow
          (valid.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))) hsh

end SymPlGH.HolantNetwork
