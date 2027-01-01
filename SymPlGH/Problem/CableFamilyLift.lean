module

public import SymPlGH.Hardness.Ordinary.PaletteMatching

/-!
# Lifted palettes of a family of palettes indexed by blocks

A signature family has one arity and one table on `m` colours for every
block (`SigFamily`); a list of families on each side is a family of palettes
(`FamilyPalette`, its palette at a block `FamilyPalette.at`). Lifted to `D`
colours through `κ' : Fin D → Fin m`, each family becomes one signature that
reads the table of the block of its arguments and vanishes unless all its
arguments share a block (`familyLiftedPalette`). Restricted to the colours of
the block `β₀`, the lifted palette is the pullback of the palette at `β₀`
(`restrictPresentation_familyLifted`), and every lifted signature is tied to
blocks (`familyLifted_blockLocal`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open SymPlGH.Statement SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Quotient
open scoped Classical

variable {D d' m : ℕ} {C B : Type} {K : Type} [Field K]

/-- A signature for every block, all of one arity. -/
structure SigFamily (K B : Type) (m : ℕ) where
  arity : ℕ
  table : B → (Fin arity → Fin m) → K

/-- The signature of a family at one block. -/
def SigFamily.at (φ : SigFamily K B m) (β : B) : SymPlGH.Statement.Signature K m :=
  ⟨φ.arity, φ.table β⟩

/-- A family of palettes indexed by blocks. -/
structure FamilyPalette (K B : Type) (m : ℕ) where
  left : List (SigFamily K B m)
  right : List (SigFamily K B m)

/-- The palette of a family at one block. -/
def FamilyPalette.at (fam : FamilyPalette K B m) (β : B) : Palette K m :=
  ⟨fam.left.map (·.at β), fam.right.map (·.at β)⟩

/-- The block of the arguments of a lifted signature: the block of its first
argument, and `β₀` without arguments. -/
def argBlock (blockOf : C → B) (colour : Fin D → C) (β₀ : B) {n : ℕ} (x : Fin n → Fin D) : B :=
  if h : 0 < n then blockOf (colour (x ⟨0, h⟩)) else β₀

/-- **The lifted signature of a family**: the pullback through `κ'` of the
table of the block of its arguments, scaled by `s` per argument, tied to
blocks. -/
def familyLiftedSignature (κ' : Fin D → Fin m) (s : K) (blockOf : C → B) (colour : Fin D → C) (β₀ : B)
    (φ : SigFamily K B m) : SymPlGH.Statement.Signature K D :=
  ⟨φ.arity, fun x => if ∀ p q, blockOf (colour (x p)) = blockOf (colour (x q)) then
    s ^ φ.arity * φ.table (argBlock blockOf colour β₀ x) (κ' ∘ x) else 0⟩

/-- **The lifted palette of a family**: left signatures scaled by `w⁻¹` per
argument. -/
def familyLiftedPalette (κ' : Fin D → Fin m) (w : K) (blockOf : C → B) (colour : Fin D → C) (β₀ : B)
    (fam : FamilyPalette K B m) : Palette K D :=
  ⟨fam.left.map (familyLiftedSignature κ' w⁻¹ blockOf colour β₀),
    fam.right.map (familyLiftedSignature κ' 1 blockOf colour β₀)⟩

/-- The presentation of the lifted palette of a family, over the field of `P`. -/
def familyLiftedPresentation (P : SymPlGH.Statement.Presentation m) (fam : FamilyPalette P.K B m)
    (κ' : Fin D → Fin m) (w : ℕ) (blockOf : C → B) (colour : Fin D → C) (β₀ : B) :
    SymPlGH.Statement.Presentation D where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := familyLiftedPalette κ' (w : P.K) blockOf colour β₀ fam

/-- Restricting a family-lifted signature to one block is the pullback of the corresponding block
    signature. -/
theorem restrictDomain_familyLifted (blockOf : C → B) (colour : Fin D → C) (β₀ : B)
    (e : Fin d' ≃ {x : Fin D // blockOf (colour x) = β₀}) (κ' : Fin D → Fin m) (s : K)
    (φ : SigFamily K B m) :
    restrictDomainSignature (fun y => (e y).val) (familyLiftedSignature κ' s blockOf colour β₀ φ) =
      pullbackSignature (fun y => κ' (e y).val) s (φ.at β₀) := by
  simp only [restrictDomainSignature, familyLiftedSignature, pullbackSignature, SigFamily.at,
    SymPlGH.Statement.Signature.mk.injEq, heq_eq_eq, true_and]
  funext y
  have tie : ∀ p q, blockOf (colour ((e (y p)).val)) = blockOf (colour ((e (y q)).val)) :=
    fun p q => by rw [(e (y p)).property, (e (y q)).property]
  have hblock : argBlock blockOf colour β₀ ((fun y => (e y).val) ∘ y) = β₀ := by
    unfold argBlock
    split
    · exact (e (y _)).property
    · rfl
  have tie' : ∀ p q, blockOf (colour (((fun y => (e y).val) ∘ y) p)) =
      blockOf (colour (((fun y => (e y).val) ∘ y) q)) := tie
  rw [ite_eq_left_of_eq_true _ _ (eq_true tie'), hblock]
  rfl

/-- **The block `β₀` of the lifted palette of a family is the pullback of the
palette at `β₀`.** -/
theorem restrictPresentation_familyLifted {β₀ : B} (P : SymPlGH.Statement.Presentation m)
    (fam : FamilyPalette P.K B m) (hP : P.palette = fam.at β₀)
    (κ' : Fin D → Fin m) (w : ℕ) (blockOf : C → B) (colour : Fin D → C)
    (e : Fin d' ≃ {x : Fin D // blockOf (colour x) = β₀}) :
    restrictPresentation (familyLiftedPresentation P fam κ' w blockOf colour β₀) blockOf colour β₀ e =
      pullbackPresentation P (fun y => κ' (e y).val) w := by
  simp only [restrictPresentation, familyLiftedPresentation, pullbackPresentation, restrictDomainPalette,
    familyLiftedPalette, pullbackPalette, List.map_map, hP, FamilyPalette.at]
  congr 2
  · exact List.map_congr_left fun φ _ => restrictDomain_familyLifted blockOf colour β₀ e κ' _ φ
  · exact List.map_congr_left fun φ _ => restrictDomain_familyLifted blockOf colour β₀ e κ' _ φ

/-- Every lifted signature of a family is tied to the blocks of the base strand. -/
theorem familyLifted_blockLocal (P : SymPlGH.Statement.Presentation m) (fam : FamilyPalette P.K B m)
    (κ' : Fin D → Fin m) (w : ℕ) (colour : Fin D ≃ (Fin 2 → C)) (blockOf : C → B) (β₀ : B) :
    ∀ σ ∈ (familyLiftedPresentation P fam κ' w blockOf (fun x => colour x 0) β₀).palette.left ++
        (familyLiftedPresentation P fam κ' w blockOf (fun x => colour x 0) β₀).palette.right,
      ∀ x : Fin σ.arity → Fin D, (∃ p p', blockOf (colour (x p) 0) ≠ blockOf (colour (x p') 0)) →
        σ.table x = 0 := by
  intro σ hσ x ⟨p, p', hne⟩
  rcases List.mem_append.mp hσ with h | h <;> obtain ⟨φ, _, rfl⟩ := List.mem_map.mp h <;>
    exact ite_eq_right_iff.mpr (fun hall => absurd (hall p p') hne)

end SymPlGH.Cable
