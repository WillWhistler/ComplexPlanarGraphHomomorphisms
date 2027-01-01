module

public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.EncodingTransport

/-!
# Plane Holant problems on a quotient of the colours

A plane Holant problem whose signatures depend on their arguments only
through a map `κ` with fibres of `w` colours, the left signatures scaled
by `w⁻¹` per argument, has the value of the problem on the image of `κ`
(`holant_pullbackPalette`): every edge has exactly one left end, and each
edge assignment on the image lifts in `w` ways per edge. Hence access of
the problem on the colours gives access on the quotient
(`atomPaletteAccess_of_pullback`).

Used for the outer code (classes of `D(X)`) and the cable code
(`X`-classes × `D(X)`-classes) of Section 32, whose atoms are
drawn on colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Quotient

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped BigOperators Classical

variable {n m : ℕ} {K : Type} [Field K]

/-- The pullback of a signature along `κ`, scaled by `λ` per argument. -/
def pullbackSignature (κ : Fin n → Fin m) (s : K) (σ : SymPlGH.Statement.Signature K m) : SymPlGH.Statement.Signature K n :=
  ⟨σ.arity, fun x => s ^ σ.arity * σ.table (κ ∘ x)⟩

/-- The pullback palette: left signatures scaled by `w⁻¹` per argument. -/
def pullbackPalette (κ : Fin n → Fin m) (w : K) (pal : Palette K m) : Palette K n :=
  ⟨pal.left.map (pullbackSignature κ w⁻¹), pal.right.map (pullbackSignature κ 1)⟩

private theorem rowValue_cons_succ' (σ : SymPlGH.Statement.Signature K m)
    (side : List (SymPlGH.Statement.Signature K m)) {e : ℕ} (a : Fin e → Fin m)
    (label : ℕ) (ports : List (Fin e)) :
    rowValue (σ :: side) a ⟨label + 1, ports⟩ = rowValue side a ⟨label, ports⟩ := by
  simp [rowValue, List.get_eq_getElem, List.getElem_cons_succ]

private theorem rowValue_cons_succ'' (σ : SymPlGH.Statement.Signature K n)
    (side : List (SymPlGH.Statement.Signature K n)) {e : ℕ} (a : Fin e → Fin n)
    (label : ℕ) (ports : List (Fin e)) :
    rowValue (σ :: side) a ⟨label + 1, ports⟩ = rowValue side a ⟨label, ports⟩ := by
  simp [rowValue, List.get_eq_getElem, List.getElem_cons_succ]

/-- A row value over the pullback palette is `s ^ ports` times the row value at the quotient
    colours. -/
theorem rowValue_pullback (κ : Fin n → Fin m) (s : K) (side : List (SymPlGH.Statement.Signature K m)) {e : ℕ}
    (a : Fin e → Fin n) (row : Row e) :
    rowValue (side.map (pullbackSignature κ s)) a row =
      s ^ row.ports.length * rowValue side (κ ∘ a) row := by
  induction side generalizing row with
  | nil => simp [rowValue]
  | cons σ side ih =>
    cases row with
    | mk label ports =>
      cases label with
      | zero =>
        cases σ with
        | mk arity table =>
          by_cases h : ports.length = arity
          · subst h
            simp [rowValue, pullbackSignature, List.get_eq_getElem, List.getElem_cons_zero]
            rfl
          · simp [rowValue, pullbackSignature, h, List.get_eq_getElem, List.getElem_cons_zero]
      | succ label =>
        rw [List.map_cons, rowValue_cons_succ'', rowValue_cons_succ']
        exact ih ⟨label, ports⟩

/-- A product of row values over the pullback palette is `s ^ ports` times the product at the
    quotient colours. -/
theorem prod_rowValue_pullback (κ : Fin n → Fin m) (s : K) (side : List (SymPlGH.Statement.Signature K m)) {e : ℕ}
    (a : Fin e → Fin n) (rows : List (Row e)) :
    (rows.map (rowValue (side.map (pullbackSignature κ s)) a)).prod =
      s ^ (sidePorts rows).length * (rows.map (rowValue side (κ ∘ a))).prod := by
  induction rows with
  | nil => simp [sidePorts]
  | cons row rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, rowValue_pullback, sidePorts,
      List.flatMap_cons, List.length_append, pow_add]
    unfold sidePorts at ih
    ring

/-- If every edge occurs once among the ports, the number of ports is the number of edges. -/
theorem sidePorts_length_of_once {e : ℕ} (rows : List (Row e)) (once : ∀ edge : Fin e, (sidePorts rows).count edge = 1) :
    (sidePorts rows).length = e := by
  have nodup : (sidePorts rows).Nodup := List.nodup_iff_count_le_one.mpr (fun x => (once x).le)
  rw [← List.toFinset_card_of_nodup nodup]
  have : (sidePorts rows).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact List.count_pos_iff.mp (by rw [once x]; exact one_pos)
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- Lifting assignments through `κ`: each assignment on the image lifts in
`w` ways per edge. -/
theorem sum_comp_fibres (κ : Fin n → Fin m) (w : ℕ) (fib : ∀ j, Fintype.card {i // κ i = j} = w)
    {e : ℕ} (G : (Fin e → Fin m) → K) :
    ∑ a : Fin e → Fin n, G (κ ∘ a) = (w : K) ^ e * ∑ b, G b := by
  rw [← Finset.sum_fiberwise Finset.univ (fun a : Fin e → Fin n => κ ∘ a) (fun a => G (κ ∘ a)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have equiv : {a : Fin e → Fin n // κ ∘ a = b} ≃ ((x : Fin e) → {i // κ i = b x}) :=
    { toFun := fun a x => ⟨a.val x, congrFun a.property x⟩
      invFun := fun f => ⟨fun x => (f x).val, funext fun x => (f x).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card : (Finset.univ.filter fun a : Fin e → Fin n => κ ∘ a = b).card = w ^ e := by
    rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_pi]
    simp [fib]
  rw [card]
  push_cast
  rfl

/-- **The quotient value.** For a well-formed code, the pullback palette
has the value of the palette on the image. -/
theorem holant_pullbackPalette (κ : Fin n → Fin m) (w : ℕ) (fib : ∀ j, Fintype.card {i // κ i = j} = w)
    (hw : (w : K) ≠ 0) (pal : Palette K m) (code : RawCode) (wf : code.WellFormed pal) :
    holant (pullbackPalette κ (w : K) pal) code = holant pal code := by
  unfold holant pullbackPalette
  simp only [prod_rowValue_pullback, one_pow, one_mul]
  rw [sidePorts_length_of_once code.left wf.2.2.1]
  have rearr : ∀ a : Fin code.edgeCount → Fin n,
      ((w : K)⁻¹ ^ code.edgeCount * (code.left.map (rowValue pal.left (κ ∘ a))).prod) *
        (code.right.map (rowValue pal.right (κ ∘ a))).prod =
      (w : K)⁻¹ ^ code.edgeCount * ((code.left.map (rowValue pal.left (κ ∘ a))).prod *
        (code.right.map (rowValue pal.right (κ ∘ a))).prod) := fun a => by ring
  simp only [rearr]
  rw [← Finset.mul_sum, sum_comp_fibres κ w fib
    (fun b => (code.left.map (rowValue pal.left b)).prod * (code.right.map (rowValue pal.right b)).prod),
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, one_mul]

end SymPlGH.Hardness.Ordinary.Quotient
