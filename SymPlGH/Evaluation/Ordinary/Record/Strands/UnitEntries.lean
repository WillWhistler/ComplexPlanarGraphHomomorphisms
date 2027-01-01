module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledTupleForm

/-!
# The entries of role atoms with matrix-unit letters

See Section 17. The labelled strand matrix of a role
atom at a label is the kernel of its program at that label (`atomMatAt_role`). When its letters at the configuration
of the atom are scalars times matrix units, the entries at real strand coordinates are read off the kernels of
`UnitKernels`: for the copy, the scalar exactly at the coordinates joining the row of the input to the first output,
the column to the second and the inner strands at the cup index (`copy_atomMatAt_single`). The strand coordinates of a
tuple of coordinates of total fibres are the lists of their strands (`toListS_tupCoords_cons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Lists

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)

/-- The grade of a coordinate of the total fibre of a letter. -/
def grT (x : Fin n) (t : Fin (pdim Φ σ x)) : G := gr x _ _ ((totEquiv Φ σ x).symm t).2

/-- The index tuple of a coordinate of the total fibre of a letter. -/
def tupT (x : Fin n) (t : Fin (pdim Φ σ x)) : Fin (s x) → Fin k := tup x _ _ ((totEquiv Φ σ x).symm t).2

/-- **The strand coordinates of a tuple of coordinates on a word with a first letter**: the strands of the first
letter at its grade and tuple, then those of the rest. -/
theorem toListS_tupCoords_cons (x : Fin n) (w : List (Fin n)) (o : WordIdx (pdim Φ σ) (x :: w)) :
    toListS s (x :: w) (tupCoords Φ σ crd s gr tup (x :: w) o) =
      List.ofFn (fun j => crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 j)) ++
        toListS s w (tupCoords Φ σ crd s gr tup w o.2) := by
  show digits s x (tupCoord Φ σ crd s gr tup x o.1) ++ toListS s w (tupCoords Φ σ crd s gr tup w o.2) = _
  rw [tupCoord, digits_trCoord]
  rfl

omit [DecidableEq G] [NeZero sd] in
/-- The strand list of the empty word is empty. -/
theorem toListS_tupCoords_nil (o : WordIdx (pdim Φ σ) ([] : List (Fin n))) :
    toListS s [] (tupCoords Φ σ crd s gr tup [] o) = [] := rfl

/-- A list of a function on two indices. -/
theorem ofFn_of_eq_two {α : Type} {m : ℕ} (hm : m = 2) (f : Fin m → α) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  subst hm
  rfl

end Lists

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The entries of a root atom**: its labelled strand matrix at a label is the entry of its fixed cup letter at the
two strands of its output. -/
theorem root_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (y₀ y₁ : Fin sd) (hy : toListS (sOf ρ) _ y = [y₀, y₁]) (hx : toListS (sOf ρ) _ x = []) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon .root), refs)
        y x = plainML .rootU l y₁ y₀ := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj .root t refs l y x, hy, hx]
  unfold roleProgAt
  rw [progMoves_root]
  exact kern_cup0_apply par _ y₀ y₁

/-- **The entries of a counit atom**: its labelled strand matrix at a label is the entry of its cap letter at the two
strands of its input. -/
theorem counit_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (x₀ x₁ : Fin sd) (hy : toListS (sOf ρ) _ y = []) (hx : toListS (sOf ρ) _ x = [x₀, x₁]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon .counit), refs)
        y x = counitLetter crd tagTr (frAt frL l) (refConfig (List.ofFn t, List.ofFn t) refs) x₁ x₀ := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj .counit t refs l y x, hy, hx]
  unfold roleProgAt
  rw [progMoves_counit]
  exact kern_cap0_apply par _ x₀ x₁

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
