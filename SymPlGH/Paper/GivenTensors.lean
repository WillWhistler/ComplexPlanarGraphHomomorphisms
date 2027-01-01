module

public import SymPlGH.Decision.Diagram.WordDecode

/-!
# Lemma 43.3: given tensors

Lemma 43.3 of the paper. Each wire of a finite list is given with a space `X₀` (here `n X`
literal coordinates) and a linear map `J_X : X₀ → X` (here a flat matrix `j X`, boxed to
`n X` columns and fixed by the projection of `X`, so that it maps into `X`). `J` is extended to
strings by juxtaposition: on a string of two parts it is the balanced Kronecker product of the
parts (`wenc`), and on the empty string it is the encoding `η` of the unit. Finitely many pairs
`(f i, t i)` are given, of a map `f i : X → Y` between strings and a literal matrix `t i : X₀ → Y₀`,
with `f J_X = J_Y t` and `f* J_Y = J_X t*`.

An **expression** (`Expr`) is built from the given pairs and the pairs of identities by
compositions, juxtapositions, adjoints and linear combinations; strings being bracketed words
here, the identities include the associators and unitors, whose matrices are identities. One
expression is **applied to the maps** (`Expr.map`) and **to the matrices** (`Expr.mat`).
Lemma 43.3 (`given_tensors`): the two equations hold for every such pair.

The hypothesis `WordEnc` on the encodings says that `J` of every wire and of the empty string maps
into that wire (`boxed_letter`, `fix_letter`, `boxed_unit`, `fix_unit`), and that `J` of the
empty string is a unit for juxtaposition (`lu`, `ru`: juxtaposing with the empty string and
removing it by the unitor gives `J` back). Both are part of "`J` extended to strings by
juxtaposition" once strings are bracketed words.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.GivenTensors

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Diagram

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C}

section Expr

variable {L : Type} {ι : Type} (src tgt : ι → Word L)

/-- **Expressions** in the given pairs `i : ι`, from the string `src i` to the string `tgt i`, and
the identities, by compositions, juxtapositions, adjoints and linear combinations; the identities
include the associators and unitors of bracketed strings. -/
inductive Expr : Word L → Word L → Type
  | given (i : ι) : Expr (src i) (tgt i)
  | id (X : Word L) : Expr X X
  | assoc (X Y Z : Word L) : Expr (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | lunitor (X : Word L) : Expr (.tensor .empty X) X
  | runitor (X : Word L) : Expr (.tensor X .empty) X
  | comp {X Y Z : Word L} : Expr X Y → Expr Y Z → Expr X Z
  | tensor {X Y X' Y' : Word L} : Expr X Y → Expr X' Y' → Expr (.tensor X X') (.tensor Y Y')
  | adjoint {X Y : Word L} : Expr X Y → Expr Y X
  | zero (X Y : Word L) : Expr X Y
  | add {X Y : Word L} : Expr X Y → Expr X Y → Expr X Y
  | smul {X Y : Word L} (c : ℂ) : Expr X Y → Expr X Y

variable {src tgt}

/-- An expression **applied to the maps** `f i`. -/
def Expr.map (Dl : L → C) (f : ∀ i, real Dl (src i) ⟶ real Dl (tgt i)) :
    {X Y : Word L} → Expr src tgt X Y → (real Dl X ⟶ real Dl Y)
  | _, _, .given i => f i
  | _, _, .id X => 𝟙 (real Dl X)
  | _, _, .assoc X Y Z => (α_ (real Dl X) (real Dl Y) (real Dl Z)).hom
  | _, _, .lunitor X => (λ_ (real Dl X)).hom
  | _, _, .runitor X => (ρ_ (real Dl X)).hom
  | _, _, .comp e e' => e.map Dl f ≫ e'.map Dl f
  | _, _, .tensor e e' => e.map Dl f ⊗ₘ e'.map Dl f
  | _, _, .adjoint e => d.adjoint (e.map Dl f)
  | _, _, .zero _ _ => 0
  | _, _, .add e e' => e.map Dl f + e'.map Dl f
  | _, _, .smul c e => c • e.map Dl f

/-- The same expression **applied to the matrices** `t i`, between the literal coordinates of the
strings: products, Kronecker products, conjugate transposes and linear combinations, with
identity matrices for the identities. -/
def Expr.mat (nL : L → ℕ) (t : ι → FM) : {X Y : Word L} → Expr src tgt X Y → FM
  | _, _, .given i => t i
  | _, _, .id X => fid (wsize nL X)
  | _, _, .assoc X Y Z => fid (wsize nL X * (wsize nL Y * wsize nL Z))
  | _, _, .lunitor X => fid (wsize nL X)
  | _, _, .runitor X => fid (wsize nL X)
  | X, Z, @Expr.comp _ _ _ _ _ Y _ e e' =>
      fmul (wsize nL Z) (wsize nL Y) (wsize nL X) (e'.mat nL t) (e.mat nL t)
  | _, _, @Expr.tensor _ _ _ _ X Y X' Y' e e' =>
      fkron (wsize nL Y) (wsize nL X) (wsize nL Y') (wsize nL X') (e.mat nL t) (e'.mat nL t)
  | _, _, @Expr.adjoint _ _ _ _ X Y e => fadj (wsize nL Y) (wsize nL X) (e.mat nL t)
  | _, _, .zero _ _ => 0
  | _, _, .add e e' => e.mat nL t + e'.mat nL t
  | _, _, .smul c e => c • e.mat nL t

end Expr

variable (r : FlatCat d) {L : Type} {Dl : L → C} {nL : L → ℕ} {jL : L → FM} {η : FM}
  {ι : Type} {src tgt : ι → Word L}

/-- The map `J_X` of a string. -/
abbrev J (r : FlatCat d) (Dl : L → C) (nL : L → ℕ) (jL : L → FM) (η : FM) (X : Word L) : FM :=
  wenc r Dl nL jL η X

/-- The two equations `f J_X = J_Y t` and `f* J_Y = J_X t*` for a pair `(f, t)`, with `t` a matrix
from `X₀` to `Y₀`. -/
def TwoEquations (X Y : Word L) (f : real Dl X ⟶ real Dl Y) (t : FM) : Prop :=
  Boxed (wsize nL Y) (wsize nL X) t ∧
    fmul (r.osz (real Dl Y)) (r.osz (real Dl X)) (wsize nL X) (r.read f) (J r Dl nL jL η X) =
      fmul (r.osz (real Dl Y)) (wsize nL Y) (wsize nL X) (J r Dl nL jL η Y) t ∧
    fmul (r.osz (real Dl X)) (r.osz (real Dl Y)) (wsize nL Y) (r.read (d.adjoint f))
        (J r Dl nL jL η Y) =
      fmul (r.osz (real Dl X)) (wsize nL X) (wsize nL Y) (J r Dl nL jL η X)
        (fadj (wsize nL Y) (wsize nL X) t)

theorem twoEquations_iff (X Y : Word L) (f : real Dl X ⟶ real Dl Y) (t : FM) :
    TwoEquations (nL := nL) (jL := jL) (η := η) r X Y f t ↔
      Intw r (wsize nL X) (wsize nL Y) (wenc r Dl nL jL η X) (wenc r Dl nL jL η Y) f t := by
  unfold TwoEquations Intw
  rw [r.read_adjoint]
  rfl

variable {r}

/-- **Lemma 43.3 (given tensors).** If the given pairs `(f i, t i)` satisfy `f J_X = J_Y t` and
`f* J_Y = J_X t*`, then so does every pair obtained from them and the pairs of identities by one
expression in compositions, juxtapositions, adjoints and linear combinations, applied to the maps
and to the matrices. -/
theorem given_tensors (hJ : WordEnc r Dl nL jL η) (f : ∀ i, real Dl (src i) ⟶ real Dl (tgt i))
    (t : ι → FM) (hft : ∀ i, TwoEquations (nL := nL) (jL := jL) (η := η) r (src i) (tgt i) (f i) (t i))
    {X Y : Word L} (e : Expr src tgt X Y) :
    TwoEquations (nL := nL) (jL := jL) (η := η) r X Y (e.map (d := d) Dl f) (e.mat nL t) := by
  rw [twoEquations_iff]
  induction e with
  | given i => exact (twoEquations_iff r _ _ _ _).1 (hft i)
  | id X => exact Intw.idF (hJ.boxed X) (hJ.fix X)
  | assoc X Y Z => exact hJ.assoc X Y Z
  | lunitor X => exact hJ.lunitor X
  | runitor X => exact hJ.runitor X
  | comp _ _ ih ih' => exact ih.comp ih'
  | tensor _ _ ih ih' => exact ih.tensorP ih'
  | adjoint _ ih => exact ih.adjoint
  | zero _ _ => exact Intw.zero
  | add _ _ ih ih' => exact ih.add ih'
  | smul c _ ih => exact ih.smul c

/-- The matrix of an expression is recovered from its map by a left inverse `M` of `J_Y`:
`t = M f J_X` (the remark after Lemma 43.3). -/
theorem given_tensors_decode (hJ : WordEnc r Dl nL jL η)
    (f : ∀ i, real Dl (src i) ⟶ real Dl (tgt i)) (t : ι → FM)
    (hft : ∀ i, TwoEquations (nL := nL) (jL := jL) (η := η) r (src i) (tgt i) (f i) (t i))
    {X Y : Word L} (e : Expr src tgt X Y) {M : FM}
    (hM : fmul (wsize nL Y) (r.osz (real Dl Y)) (wsize nL Y) M (J r Dl nL jL η Y) = fid (wsize nL Y)) :
    fmul (wsize nL Y) (r.osz (real Dl Y)) (wsize nL X) M
        (fmul (r.osz (real Dl Y)) (r.osz (real Dl X)) (wsize nL X) (r.read (e.map (d := d) Dl f))
          (J r Dl nL jL η X)) = e.mat nL t :=
  ((twoEquations_iff r _ _ _ _).1 (given_tensors hJ f t hft e)).decode_left hM

end SymPlGH.Paper.GivenTensors
