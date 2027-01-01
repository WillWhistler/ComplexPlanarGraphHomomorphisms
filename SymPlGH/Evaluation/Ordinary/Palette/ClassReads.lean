module

public import SymPlGH.Evaluation.Ordinary.Palette.Alphabet

/-!
# The physical palette in class coordinates

Lemma 17.7 and Lemma 17.9 (each trivalent vertex carries the equality
tensor of its three class labels; the edge tensor is `U`; a field `g` is the state `g` at an
incoming end and the costate `conj(g)^*` at an outgoing end), Theorem 17.23. The
compiled roles of the physical palette read, in the class coordinates of their words, as the
class maps of the parity calculus:

* `root`, `copy`, `counit`: the unit, COPY and the counit of `A`;
* `split o`, `cup o`: COPY `e_C ↦ e_C ⊗ e_C` (`read_split`, `read_cup`);
* `edge o`: `U = S/√n` (`read_edge`);
* `cap o`: the pairing `[C = D]` (`read_cap`);
* `evenField r`, `oddField r o`: `1 ⊗ e_C ↦ W_C(r) e_C`; `oddLeaf r o`: `1 ⊗ e_C ↦ W_C(r)`;
* `exch ℓ o`: the flip of the line and the strand.

Each statement is the compression of the host map (`split_compress`, `cup_compress`,
`cupDualPlane_compress`, `edge_compress`, `cap_compress`, `oddField_compress`, …) carried through
the unit factors of the right-nested words (`compress_submatrix`, `retype_eq_submatrix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local notation "Ast" => (Word.letter () : Word Unit)
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

/-! ## Reindexing -/

/-- Compression commutes with reindexing the charts and the map. -/
theorem compress_submatrix {α β γ δ α' β' γ' δ' : Type} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] (A : Matrix α γ ℂ) (H : Matrix α β ℂ) (B : Matrix β δ ℂ) (eα : α' ≃ α)
    (eβ : β' ≃ β) (f : γ' → γ) (g : δ' → δ) :
    compress (A.submatrix eα f) (H.submatrix eα eβ) (B.submatrix eβ g) = (compress A H B).submatrix f g := by
  simp only [compress, conjTranspose_submatrix, submatrix_mul_equiv]

/-- Entrywise formula for the compression `Aᴴ * H * B`. -/
theorem compress_apply {α β γ δ : Type} [Fintype α] [Fintype β] (A : Matrix α γ ℂ) (H : Matrix α β ℂ)
    (B : Matrix β δ ℂ) (y : γ) (x : δ) :
    compress A H B y x = ∑ j, (∑ i, star (A i y) * H i j) * B j x := by
  simp only [compress, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Retyping a matrix between words of the same lengths is a reindexing. -/
theorem retype_eq_submatrix {n : ℕ} {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X)
    (hY : wlen Y' = wlen Y)
    (M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ)
    (eY : Index (fun _ : Unit => n) Y' → Index (fun _ : Unit => n) Y)
    (eX : Index (fun _ : Unit => n) X' → Index (fun _ : Unit => n) X)
    (heY : ∀ y, flat n Y (eY y) = flat n Y' y ∘ Fin.cast hY.symm)
    (heX : ∀ x, flat n X (eX x) = flat n X' x ∘ Fin.cast hX.symm) :
    retype hX hY M = M.submatrix eY eX := by
  ext y x
  simp only [retype, rectOf, submatrix_apply, ← heY, ← heX, Equiv.symm_apply_apply]

/-- The Kronecker product with the `Unit` identity is a reindexing. -/
theorem kron_unit {α β : Type} (A : Matrix α β ℂ) :
    A ⊗ₖ (1 : Matrix Unit Unit ℂ) = A.submatrix (Equiv.prodUnique α Unit) (Equiv.prodUnique β Unit) := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp [kroneckerMap_apply]

/-- The reindexing `(x, (y, ())) ↦ (x, y)`. -/
abbrev pu (α β : Type) : α × (β × Unit) ≃ α × β :=
  Equiv.prodCongr (Equiv.refl α) (Equiv.prodUnique β Unit)

/-- The Kronecker product with `B ⊗ₖ 1` on `Unit` is a reindexing of `A ⊗ₖ B`. -/
theorem kron_kron_unit {α β γ δ : Type} [DecidableEq γ] (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    A ⊗ₖ (B ⊗ₖ (1 : Matrix Unit Unit ℂ)) = (A ⊗ₖ B).submatrix (pu α γ) (pu β δ) := by
  ext ⟨a, c, u⟩ ⟨b, d, v⟩
  simp [kroneckerMap_apply]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))


/-- The chart of an odd letter. -/
def oddChartOf : Bool → Matrix (Fin L.order × Fin L.order) (Fin L.order) ℂ
  | true => oddIso P.tri P.φ₀
  | false => oddDualIso P.tri P.φ₀

/-- The odd chart of either orientation is an isometry. -/
theorem oddChartOf_iso (o : Bool) : (oddChartOf P o)ᴴ * oddChartOf P o = 1 := by
  cases o
  · exact oddDualIso_isometry P.tri P.φ₀_norm
  · exact oddIso_isometry P.tri P.φ₀_norm

/-- The palette reading of a role generator is its class host map, compressed by the charts. -/
theorem read_role (k : CompiledRole L.period W) (hk : RoleParity k) :
    (palette P words).read (PalGen.role k hk) =
      compress ((letterRealization P).chart (roleWord (CompiledRole.output words k)))
        (roleHost P words k) ((letterRealization P).chart (roleWord k.input)) := rfl

/-! ## The charts of the role words -/

/-- The chart of the empty role word is the identity. -/
theorem chart_nil : (letterRealization P).chart (roleWord ([] : List (CompiledLetter L.period))) =
    (1 : Matrix Unit Unit ℂ) := rfl

/-- The chart of the strand letter is the identity, tensored with the identity on `Unit`. -/
theorem chart_even : (letterRealization P).chart (roleWord [CompiledLetter.even (N := L.period)]) =
    (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ) := rfl

/-- The chart of two strand letters. -/
theorem chart_even_even :
    (letterRealization P).chart (roleWord [CompiledLetter.even (N := L.period), CompiledLetter.even]) =
      (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := rfl

/-- The chart of an odd letter is its odd chart. -/
theorem chart_odd (o : Bool) :
    (letterRealization P).chart (roleWord [CompiledLetter.odd (N := L.period) o]) =
      oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  cases o <;> rfl

/-- The chart of an odd letter followed by the strand. -/
theorem chart_odd_even (o : Bool) :
    (letterRealization P).chart (roleWord [CompiledLetter.odd (N := L.period) o, CompiledLetter.even]) =
      oddChartOf P o ⊗ₖ ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  cases o <;> rfl

/-- The chart of two odd letters. -/
theorem chart_odd_odd (o : Bool) :
    (letterRealization P).chart (roleWord [CompiledLetter.odd (N := L.period) o, CompiledLetter.odd (!o)]) =
      oddChartOf P o ⊗ₖ (oddChartOf P (!o) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  cases o <;> rfl

/-! ## The roles -/

/-- The palette reading of the root role is the unit, retyped. -/
theorem read_root (hk : RoleParity (CompiledRole.root : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role .root hk) =
      (unitMatrix (n := L.order)).submatrix (Equiv.prodUnique (Fin L.order) Unit) id := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output, roleHost]
  rw [chart_nil, chart_even]
  erw [retype_eq_submatrix _ _ _ (Equiv.prodUnique (Fin L.order) Unit) (Equiv.refl Unit)
    (fun y => by funext i; fin_cases i; rfl) (fun x => by funext i; exact i.elim0), kron_unit,
    show (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl Unit) id from rfl,
    compress_submatrix]
  simp [compress]
  rfl

/-- The palette reading of the copy role is the copy matrix, retyped. -/
theorem read_copy (hk : RoleParity (CompiledRole.copy : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role .copy hk) =
      (copyMatrix (Fin L.order)).submatrix (pu (Fin L.order) (Fin L.order))
        (Equiv.prodUnique (Fin L.order) Unit) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output, roleHost]
  rw [chart_even, chart_even_even]
  erw [retype_eq_submatrix _ _ _ (pu (Fin L.order) (Fin L.order))
    (Equiv.prodUnique (Fin L.order) Unit)
    (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i; rfl),
    kron_kron_unit, kron_unit, compress_submatrix]
  simp [compress]
  rfl

/-- The palette reading of the counit role is the adjoint unit, retyped. -/
theorem read_counit (hk : RoleParity (CompiledRole.counit : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role .counit hk) =
      (unitMatrix (n := L.order))ᴴ.submatrix id (Equiv.prodUnique (Fin L.order) Unit) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output, roleHost]
  rw [chart_nil, chart_even]
  erw [retype_eq_submatrix _ _ _ (Equiv.refl Unit) (Equiv.prodUnique (Fin L.order) Unit)
    (fun y => by funext i; exact i.elim0) (fun x => by funext i; fin_cases i; rfl), kron_unit,
    show (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl Unit) id from rfl,
    compress_submatrix]
  simp [compress]
  rfl

/-- **The split reads as COPY** `e_C ↦ e_C ⊗ e_C` on both orientations. -/
theorem read_split (o : Bool) (hk : RoleParity (CompiledRole.split o : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.split o) hk) =
      (classCopy (n := L.order)).submatrix (pu (Fin L.order) (Fin L.order))
        (Equiv.prodUnique (Fin L.order) Unit) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output]
  rw [chart_odd, chart_odd_even]
  cases o
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (pu (Fin L.order × Fin L.order) (Fin L.order))
      (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i <;> rfl),
      kron_kron_unit, kron_unit, compress_submatrix, compress]
    rw [show oddChartOf P false = oddDualIso P.tri P.φ₀ from rfl, splitDual_compress P.tri P.φ₀_norm]
    rfl
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (pu (Fin L.order × Fin L.order) (Fin L.order))
      (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i <;> rfl),
      kron_kron_unit, kron_unit, compress_submatrix, compress]
    rw [show oddChartOf P true = oddIso P.tri P.φ₀ from rfl, split_compress P.tri P.φ₀_norm]
    rfl

/-- **The cup reads as COPY** `e_C ↦ e_C ⊗ e_C` on both orientations. -/
theorem read_cup (o : Bool) (hk : RoleParity (CompiledRole.cup o : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.cup o) hk) =
      (classCopy (n := L.order)).submatrix (pu (Fin L.order) (Fin L.order))
        (Equiv.prodUnique (Fin L.order) Unit) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output]
  rw [chart_even, chart_odd_odd]
  cases o
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (pu (Fin L.order × Fin L.order) (Fin L.order × Fin L.order))
      (Equiv.prodUnique (Fin L.order) Unit)
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i; rfl),
      kron_kron_unit, kron_unit, compress_submatrix, compress, Matrix.mul_one, cupDualM_eq]
    exact congrArg (fun m => m.submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit))
      (cupDualPlane_compress P.tri P.φ₀_norm)
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (pu (Fin L.order × Fin L.order) (Fin L.order × Fin L.order))
      (Equiv.prodUnique (Fin L.order) Unit)
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i; rfl),
      kron_kron_unit, kron_unit, compress_submatrix, compress, Matrix.mul_one]
    exact congrArg (fun m => m.submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit))
      (cup_compress P.tri P.φ₀_norm)

/-- **The edge reads as `U = S/√n`** on both orientations. -/
theorem read_edge (o : Bool) (hk : RoleParity (CompiledRole.edge o : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.edge o) hk) =
      ((P.tri.scale)⁻¹ • P.tri.H).submatrix (Equiv.prodUnique (Fin L.order) Unit)
        (Equiv.prodUnique (Fin L.order) Unit) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output]
  rw [chart_odd]
  cases o
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
      (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i <;> rfl),
      kron_unit, compress_submatrix, compress]
    rw [show oddChartOf P false = oddDualIso P.tri P.φ₀ from rfl, edgeDual_compress P.tri P.φ₀_norm]
    rfl
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
      (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i <;> rfl),
      kron_unit, compress_submatrix, compress]
    rw [show oddChartOf P true = oddIso P.tri P.φ₀ from rfl, edge_compress P.tri P.φ₀_norm]
    rfl

/-- **The cap reads as the pairing** `e_C ⊗ e_D ↦ [C = D]` on both orientations. -/
theorem read_cap (o : Bool) (hk : RoleParity (CompiledRole.cap o : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.cap o) hk) =
      (classCap (n := L.order)).submatrix id (pu (Fin L.order) (Fin L.order)) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output]
  rw [chart_nil, chart_odd_odd]
  cases o
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.refl Unit) (pu (Fin L.order × Fin L.order) (Fin L.order × Fin L.order))
      (fun y => by funext i; exact i.elim0) (fun x => by funext i; fin_cases i <;> rfl),
      kron_kron_unit,
      show (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl Unit) id from rfl,
      compress_submatrix, compress, Matrix.conjTranspose_one, Matrix.one_mul]
    exact congrArg (fun m => m.submatrix id (pu (Fin L.order) (Fin L.order))) (capDual_compress P.tri P.φ₀_norm)
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.refl Unit) (pu (Fin L.order × Fin L.order) (Fin L.order × Fin L.order))
      (fun y => by funext i; exact i.elim0) (fun x => by funext i; fin_cases i <;> rfl),
      kron_kron_unit,
      show (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl Unit) id from rfl,
      compress_submatrix, compress, Matrix.conjTranspose_one, Matrix.one_mul]
    exact congrArg (fun m => m.submatrix id (pu (Fin L.order) (Fin L.order))) (cap_compress P.tri P.φ₀_norm)

/-! ## The field roles and the exchanges -/

/-- The chart of a line. -/
def lineChart : Matrix Unit (Fin 1) ℂ := fun _ _ => 1

/-- The chart of a line letter followed by the strand. -/
theorem chart_line_even (r : Fin L.period) (d : Bool) :
    (letterRealization P).chart (roleWord [CompiledLetter.line r d, CompiledLetter.even]) =
      lineChart ⊗ₖ ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := rfl

/-- The chart of a line letter followed by an odd letter. -/
theorem chart_line_odd (r : Fin L.period) (d o : Bool) :
    (letterRealization P).chart (roleWord [CompiledLetter.line r d, CompiledLetter.odd o]) =
      lineChart ⊗ₖ (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  cases o <;> rfl

/-- The chart of an odd letter followed by a line letter. -/
theorem chart_odd_line (r : Fin L.period) (d o : Bool) :
    (letterRealization P).chart (roleWord [CompiledLetter.odd o, CompiledLetter.line r d]) =
      oddChartOf P o ⊗ₖ (lineChart ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  cases o <;> rfl

/-- The class index of a line followed by a strand. -/
abbrev lineIdx {α : Type} (p : Fin 1 × (α × Unit)) : Unit × α := ((), p.2.1)

/-- The line chart tensored with a matrix, reindexed. -/
theorem lineChart_kron {α β : Type} [DecidableEq α] (A : Matrix α β ℂ) :
    lineChart ⊗ₖ (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ A).submatrix (pu Unit α) (lineIdx (α := β)) := by
  ext ⟨u, a, u'⟩ ⟨i, b, v⟩
  simp [kroneckerMap_apply, lineChart]

/-- **The even weight reads as `1 ⊗ e_C ↦ W_C(r) e_C`.** -/
theorem read_evenField (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.evenField r) hk) =
      (diagW (wt (L := L) r)).submatrix (Equiv.prodUnique (Fin L.order) Unit) (fun p => p.2.1) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output, roleHost]
  rw [chart_line_even, chart_even, lineChart_kron]
  erw [retype_eq_submatrix _ _ _ (Equiv.prodUnique (Fin L.order) Unit)
    ((pu Unit (Fin L.order)).trans (Equiv.uniqueProd (Fin L.order) Unit))
    (fun y => by funext i; fin_cases i; rfl) (fun x => by funext i; fin_cases i; rfl), kron_unit]
  have e : ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)).submatrix
      (pu Unit (Fin L.order)) (lineIdx (α := Fin L.order)) =
      (1 : Matrix (Fin L.order) (Fin L.order) ℂ).submatrix
        ((pu Unit (Fin L.order)).trans (Equiv.uniqueProd (Fin L.order) Unit)) (fun p => p.2.1) := by
    ext ⟨u, a, u'⟩ ⟨i, b, v⟩
    simp [kroneckerMap_apply, Matrix.one_apply, lineIdx]
  rw [e]
  erw [compress_submatrix]
  simp [compress]
  rfl

/-- **The odd weight reads as `1 ⊗ e_C ↦ W_C(r) e_C`** on both orientations. -/
theorem read_oddField (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.oddField r o) hk) =
      (classField (wt (L := L) r)).submatrix (Equiv.prodUnique (Fin L.order) Unit) (lineIdx (α := Fin L.order)) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output]
  rw [chart_line_even, chart_odd, lineChart_kron, kron_unit]
  cases o
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.prodUnique (Fin L.order × Fin L.order) Unit) (pu Unit (Fin L.order))
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i; rfl),
      compress_submatrix, compress, Matrix.one_kronecker_one, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [show oddChartOf P false = oddDualIso P.tri P.φ₀ from rfl, oddFieldDual_compress P.tri P.φ₀_norm]
    rfl
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.prodUnique (Fin L.order × Fin L.order) Unit) (pu Unit (Fin L.order))
      (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i; rfl),
      compress_submatrix, compress, Matrix.one_kronecker_one, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [show oddChartOf P true = oddIso P.tri P.φ₀ from rfl, oddField_compress P.tri P.φ₀_norm]
    rfl

/-- **The odd leaf reads as `1 ⊗ e_C ↦ W_C(r)`** on both orientations. -/
theorem read_oddLeaf (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.oddLeaf r o) hk) =
      (classLeaf (wt (L := L) r)).submatrix id (lineIdx (α := Fin L.order)) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output]
  rw [chart_nil, chart_line_odd, lineChart_kron,
    show (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl Unit) id from rfl]
  cases o
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.refl Unit) (pu Unit (Fin L.order × Fin L.order))
      (fun y => by funext i; exact i.elim0) (fun x => by funext i; fin_cases i <;> rfl),
      compress_submatrix, compress, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [show oddChartOf P false = oddDualIso P.tri P.φ₀ from rfl, oddLeafDual_compress P.tri P.φ₀_norm]
    rfl
  · simp only [roleHost]
    erw [retype_eq_submatrix _ _ _ (Equiv.refl Unit) (pu Unit (Fin L.order × Fin L.order))
      (fun y => by funext i; exact i.elim0) (fun x => by funext i; fin_cases i <;> rfl),
      compress_submatrix, compress, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [show oddChartOf P true = oddIso P.tri P.φ₀ from rfl, oddLeaf_compress P.tri P.φ₀_norm]
    rfl

/-- **The state exchange reads as the flip** of the line and the strand. -/
theorem read_exch (ℓ : LineLetter L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.exch ℓ o : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.exch ℓ o) hk) =
      (1 : Matrix (Fin L.order) (Fin L.order) ℂ).submatrix (fun p => p.1) (fun p => p.2.1) := by
  rw [read_role]
  simp only [CompiledRole.input, CompiledRole.output, roleHost, CompiledLetter.ofLine]
  rw [chart_line_odd, chart_odd_line]
  have e₁ : oddChartOf P o ⊗ₖ (lineChart ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      (oddChartOf P o).submatrix
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique Unit Unit)).trans
          (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)) (fun p => p.1) := by
    ext ⟨a, u, u'⟩ ⟨x, i, v⟩
    simp [kroneckerMap_apply, lineChart]
  have e₂ : lineChart ⊗ₖ (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      (oddChartOf P o).submatrix
        ((pu Unit (Fin L.order × Fin L.order)).trans (Equiv.uniqueProd (Fin L.order × Fin L.order) Unit))
        (fun p => p.2.1) := by
    ext ⟨u, a, u'⟩ ⟨i, x, v⟩
    simp [kroneckerMap_apply, lineChart]
  rw [e₁, e₂]
  erw [retype_eq_submatrix _ _ _
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique Unit Unit)).trans
      (Equiv.prodUnique (Fin L.order × Fin L.order) Unit))
    ((pu Unit (Fin L.order × Fin L.order)).trans (Equiv.uniqueProd (Fin L.order × Fin L.order) Unit))
    (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i <;> rfl),
    compress_submatrix, compress, Matrix.mul_one, oddChartOf_iso]
  rfl

/-! ## The reader of the grade on `A` -/

/-! ## The collected neutral block -/

/-- The coordinate of `A` in the word of a collected neutral block. -/
def blockAP : ∀ l : List (LineLetter L.period),
    Index (pdim P) (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])) → Fin L.order
  | [], y => y.1
  | _ :: l, y => blockAP l y.2

/-- The chart of a block of lines followed by the strand, summed over classes. -/
theorem block_sum : ∀ (l : List (LineLetter L.period))
    (yP : Index (pdim P) (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))) (c : Fin L.order),
    ∑ y', star ((letterRealization P).chart (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))
      y' yP) * (if blockA P l y' = c then (1 : ℂ) else 0) =
      if blockAP P l yP = c then 1 else 0
  | [], yP, c => by
    obtain ⟨a, u⟩ := yP
    show ∑ y' : Fin L.order × Unit, star (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ
      (1 : Matrix Unit Unit ℂ)) y' ((show Fin L.order from a), u)) * (if y'.1 = c then (1 : ℂ) else 0) =
        if (show Fin L.order from a) = c then 1 else 0
    have hu : (PUnit.unit = u) = True := eq_true rfl
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, kroneckerMap_apply]
    rw [Finset.sum_eq_single (show Fin L.order from a)]
    · simp [Matrix.one_apply, hu]
    · intro b _ hb
      simp [Matrix.one_apply, hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | x :: l, yP, c => by
    obtain ⟨i, yP'⟩ := yP
    show ∑ y' : Unit × Index (fun _ : Unit => L.order)
        (rw P (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))),
      star ((lineChart ⊗ₖ (letterRealization P).chart (roleWord (l.map CompiledLetter.ofLine ++
        [CompiledLetter.even]))) y' (i, yP')) * (if blockA P l y'.2 = c then (1 : ℂ) else 0) =
        if blockAP P l yP' = c then 1 else 0
    rw [← block_sum l yP' c, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun y' _ => ?_
    change star (lineChart () i * _) * _ = _
    rw [show lineChart () i = 1 from rfl, one_mul]

/-- **The collected neutral block reads as the identity of `A` beside the line coordinates**
(Lemma 17.16: the isomorphism of a neutral word of lines with the unit, a scalar in line
coordinates). -/
theorem read_block (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    (palette P words).read (PalGen.role (.block w) hk) =
      Matrix.of fun y (x : Fin L.order × Unit) => if blockAP P (words w) y = x.1 then (1 : ℂ) else 0 := by
  rw [read_role]
  ext y ⟨c, v⟩
  change compress ((letterRealization P).chart (roleWord ((words w).map CompiledLetter.ofLine ++
      [CompiledLetter.even]))) (blockHost P (words w))
    ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) y (c, v) = _
  refine (compress_apply _ _ _ _ _).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_eq_single (show Fin L.order from c)]
  · have h1 : (1 : Matrix Unit Unit ℂ) ((show Fin L.order from c), (default : Unit)).2 (c, v).2 = 1 :=
      Matrix.one_apply_eq _
    simp only [kroneckerMap_apply, Matrix.one_apply_eq, h1, mul_one, blockHost, Matrix.of_apply]
    exact block_sum P (words w) y c
  · intro b _ hb
    simp [Matrix.one_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

end SymPlGH.Evaluation.Ordinary.Palette
