module

public import SymPlGH.Core.MixedMatrixWord
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Typed generated maps on words

Section 43. Letters of a finite alphabet carry
finite coordinate dimensions. A word is a bracketed product of letters; its
coordinates are the product of the letter coordinates. A specified map
between two words is a matrix. Generated maps are given by a typed inductive
syntax (`Diagram`) with identities, the coherence maps, composition, tensor
product and adjoint, and the linear span is taken at the end (`homSpan`).

`homSpan_le` proves the equivalence with the linear closure: `homSpan` is the
least family of subspaces containing the specified maps and the coherence
maps and closed under composition, Kronecker product and conjugate
transpose; `comp_mem`, `tensor_mem` and `adjoint_mem` show it is such a
family.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces

open scoped Matrix Kronecker
open OrderedCoordinateMatrix

/-- Bracketed words in a letter type. -/
inductive Word (L : Type) where
  | empty
  | letter (a : L)
  | tensor (left right : Word L)
  deriving DecidableEq

namespace Word

variable {L : Type} (dim : L → ℕ)

/-- The coordinates of a word. -/
@[reducible] def Index : Word L → Type
  | .empty => Unit
  | .letter a => Fin (dim a)
  | .tensor X Y => Index X × Index Y

/-- The index set of every word is finite. -/
instance indexFintype : (W : Word L) → Fintype (Index dim W)
  | .empty => inferInstanceAs (Fintype Unit)
  | .letter a => inferInstanceAs (Fintype (Fin (dim a)))
  | .tensor X Y => by
    letI := indexFintype X
    letI := indexFintype Y
    exact inferInstanceAs (Fintype (Index dim X × Index dim Y))

/-- The index set of every word has decidable equality. -/
instance indexDecidableEq : (W : Word L) → DecidableEq (Index dim W)
  | .empty => inferInstanceAs (DecidableEq Unit)
  | .letter a => inferInstanceAs (DecidableEq (Fin (dim a)))
  | .tensor X Y => by
    letI := indexDecidableEq X
    letI := indexDecidableEq Y
    exact inferInstanceAs (DecidableEq (Index dim X × Index dim Y))

/-- Matrices from the input word to the output word. -/
abbrev Mat (X Y : Word L) := Matrix (Index dim Y) (Index dim X) ℂ

end Word

open Word

/-- A finite problem's data: letter dimensions and specified maps. -/
structure Alphabet (L : Type) where
  dim : L → ℕ
  Gen : Word L → Word L → Type
  read : {X Y : Word L} → Gen X Y → Mat dim X Y

/-- Typed diagrams over the specified maps. -/
inductive Diagram {L : Type} (G : Word L → Word L → Type) : Word L → Word L → Type
  | gen {X Y} : G X Y → Diagram G X Y
  | id (X) : Diagram G X X
  | assoc (X Y Z) : Diagram G (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | unitL (X) : Diagram G (.tensor .empty X) X
  | unitR (X) : Diagram G (.tensor X .empty) X
  | comp {X Y Z} : Diagram G X Y → Diagram G Y Z → Diagram G X Z
  | tensor {X Y Z W} : Diagram G X Y → Diagram G Z W → Diagram G (.tensor X Z) (.tensor Y W)
  | adjoint {X Y} : Diagram G X Y → Diagram G Y X

namespace Alphabet

variable {L : Type} (F : Alphabet L)

local notation "M[" X "," Y "]" => Mat F.dim X Y
local notation "I[" X "]" => Index F.dim X

/-- The matrix of a diagram. -/
def read' : {X Y : Word L} → Diagram F.Gen X Y → M[X,Y]
  | _, _, .gen g => F.read g
  | _, _, .id _ => 1
  | _, _, .assoc X Y Z => ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])
  | _, _, .unitL X => ofEquiv (Equiv.uniqueProd I[X] Unit)
  | _, _, .unitR X => ofEquiv (Equiv.prodUnique I[X] Unit)
  | _, _, .comp g h => read' h * read' g
  | _, _, .tensor g h => read' g ⊗ₖ read' h
  | _, _, .adjoint g => (read' g)ᴴ

/-- The generated space of maps between two words. -/
def homSpan (X Y : Word L) : Submodule ℂ M[X,Y] :=
  Submodule.span ℂ (Set.range (F.read' : Diagram F.Gen X Y → M[X,Y]))

/-- The reading of every diagram lies in the span of the generated maps. -/
theorem read_mem {X Y : Word L} (D : Diagram F.Gen X Y) : F.read' D ∈ F.homSpan X Y :=
  Submodule.subset_span ⟨D, rfl⟩

/-- The span of generated maps is closed under composition. -/
theorem comp_mem {X Y Z : Word L} {g : M[X,Y]} {h : M[Y,Z]}
    (gm : g ∈ F.homSpan X Y) (hm : h ∈ F.homSpan Y Z) : h * g ∈ F.homSpan X Z := by
  refine Submodule.span_induction₂ (p := fun G H _ _ => H * G ∈ F.homSpan X Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ gm hm
  · rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩
    exact F.read_mem (.comp D E)
  · intro _ _; rw [Matrix.mul_zero]; exact (F.homSpan X Z).zero_mem
  · intro _ _; rw [Matrix.zero_mul]; exact (F.homSpan X Z).zero_mem
  · intro _ _ _ _ _ _ x y; rw [Matrix.mul_add]; exact (F.homSpan X Z).add_mem x y
  · intro _ _ _ _ _ _ x y; rw [Matrix.add_mul]; exact (F.homSpan X Z).add_mem x y
  · intro r _ _ _ _ m; rw [Matrix.mul_smul]; exact (F.homSpan X Z).smul_mem r m
  · intro r _ _ _ _ m; rw [Matrix.smul_mul]; exact (F.homSpan X Z).smul_mem r m

/-- The span of generated maps is closed under Kronecker products. -/
theorem tensor_mem {X Y Z W : Word L} {g : M[X,Y]} {h : M[Z,W]}
    (gm : g ∈ F.homSpan X Y) (hm : h ∈ F.homSpan Z W) :
    (g ⊗ₖ h : M[.tensor X Z, .tensor Y W]) ∈ F.homSpan (.tensor X Z) (.tensor Y W) := by
  let S := F.homSpan (.tensor X Z) (.tensor Y W)
  change (g ⊗ₖ h : M[.tensor X Z, .tensor Y W]) ∈ S
  refine Submodule.span_induction₂ (p := fun G H _ _ => (G ⊗ₖ H : M[.tensor X Z, .tensor Y W]) ∈ S)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ gm hm
  · rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩
    exact F.read_mem (.tensor D E)
  · intro _ _; rw [Matrix.zero_kronecker]; exact S.zero_mem
  · intro _ _; rw [Matrix.kronecker_zero]; exact S.zero_mem
  · intro _ _ _ _ _ _ x y; rw [Matrix.add_kronecker]; exact S.add_mem x y
  · intro _ _ _ _ _ _ x y; rw [Matrix.kronecker_add]; exact S.add_mem x y
  · intro r _ _ _ _ m; rw [Matrix.smul_kronecker]; exact S.smul_mem r m
  · intro r _ _ _ _ m; rw [Matrix.kronecker_smul]; exact S.smul_mem r m

/-- The span of generated maps is closed under conjugate transposes. -/
theorem adjoint_mem {X Y : Word L} {g : M[X,Y]} (m : g ∈ F.homSpan X Y) :
    gᴴ ∈ F.homSpan Y X := by
  refine Submodule.span_induction (p := fun G _ => Gᴴ ∈ F.homSpan Y X) ?_ ?_ ?_ ?_ m
  · rintro _ ⟨D, rfl⟩
    exact F.read_mem (.adjoint D)
  · rw [Matrix.conjTranspose_zero]; exact (F.homSpan Y X).zero_mem
  · intro _ _ _ _ x y; rw [Matrix.conjTranspose_add]; exact (F.homSpan Y X).add_mem x y
  · intro r _ _ x; rw [Matrix.conjTranspose_smul]; exact (F.homSpan Y X).smul_mem (star r) x

/-- The reading of every generator lies in the span of the generated maps. -/
theorem gen_mem {X Y : Word L} (g : F.Gen X Y) : F.read g ∈ F.homSpan X Y := F.read_mem (.gen g)

/-- The identity lies in the span of the generated maps. -/
theorem one_mem (X : Word L) : (1 : M[X,X]) ∈ F.homSpan X X := F.read_mem (.id X)

/-- **Linear closure** (for Lemma 17.16). Any family of subspaces containing the
specified maps and the coherence maps and closed under composition, tensor
product and adjoint contains the generated spaces. -/
theorem homSpan_le (S : ∀ X Y : Word L, Submodule ℂ M[X,Y])
    (gen : ∀ {X Y} (g : F.Gen X Y), F.read g ∈ S X Y)
    (one : ∀ X, (1 : M[X,X]) ∈ S X X)
    (assoc : ∀ X Y Z, ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) ∈
      S (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)))
    (unitL : ∀ X, ofEquiv (Equiv.uniqueProd I[X] Unit) ∈ S (.tensor .empty X) X)
    (unitR : ∀ X, ofEquiv (Equiv.prodUnique I[X] Unit) ∈ S (.tensor X .empty) X)
    (comp : ∀ {X Y Z} {g : M[X,Y]} {h : M[Y,Z]}, g ∈ S X Y → h ∈ S Y Z → h * g ∈ S X Z)
    (tensor : ∀ {X Y Z W} {g : M[X,Y]} {h : M[Z,W]}, g ∈ S X Y → h ∈ S Z W →
      (g ⊗ₖ h : M[.tensor X Z, .tensor Y W]) ∈ S (.tensor X Z) (.tensor Y W))
    (adjoint : ∀ {X Y} {g : M[X,Y]}, g ∈ S X Y → gᴴ ∈ S Y X)
    (X Y : Word L) : F.homSpan X Y ≤ S X Y := by
  have hD : ∀ {X Y : Word L} (D : Diagram F.Gen X Y), F.read' D ∈ S X Y := by
    intro X Y D
    induction D with
    | gen g => exact gen g
    | id X => exact one X
    | assoc X Y Z => exact assoc X Y Z
    | unitL X => exact unitL X
    | unitR X => exact unitR X
    | comp g h ihg ihh => exact comp ihg ihh
    | tensor g h ihg ihh => exact tensor ihg ihh
    | adjoint g ih => exact adjoint ih
  exact Submodule.span_le.2 (Set.range_subset_iff.2 hD)

end Alphabet

end SymPlGH.Decision.Spaces
