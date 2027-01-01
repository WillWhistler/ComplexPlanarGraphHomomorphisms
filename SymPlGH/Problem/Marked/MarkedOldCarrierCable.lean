module

public import SymPlGH.Problem.Marked.MarkedSupportedMixedProbe
public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Cable the original passage of the whole old carrier

The other rail is the literal turned placement of the same
one-site passage. Both host sites keep their physical numbering
while the dual word and its chart reverse on the turned rail.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {probe : Fin b → Bool}
  (colour : I ↪ (Fin l ⊕ Fin r))

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "K" => physicalPinChart (physicalChannelNumbering colour)

omit [DecidableEq I] [DecidableEq D] in
/-- The same placed one-site passage supplies its reverse
dual chart, with the same field multiplier. No state of the
old carrier is inserted. -/
theorem exists_turnedOldCarrierPassage
    (J : Matrix (Fin b → Colour) D ℂ) (A : Matrix (I × D) (D × I) ℂ)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (embed : P.field.K →+* ℂ) (s : P.field.K)
    (read : G.table.map embed =
      embed s • (orderedProductChart S J * A * (orderedProductChart J S)ᴴ)) :
    ∃ H : MarkedRectangularOperator R
        (Fin.append (probe ∘ Fin.rev) site) (Fin.append site (probe ∘ Fin.rev)) 0 0,
      H.table.map embed =
        embed s • (orderedProductChart S (reverseDualProbeChart J) * oppositeProbePassage A *
          (orderedProductChart (reverseDualProbeChart J) S)ᴴ) := by
  let dual := probe ∘ Fin.rev
  have twice : dual ∘ Fin.rev = probe := by
    funext i
    simp only [dual, Function.comp_apply, Fin.rev_rev]
  let G' : MarkedRectangularOperator R
      (Fin.append (dual ∘ Fin.rev) site) (Fin.append site (dual ∘ Fin.rev)) 0 0 :=
    G.castWordsAndCurrents (by rw [twice]) (by rw [twice]) rfl rfl
  have sameTable : G'.table = G.table := table_castWordsAndCurrents _ _ _ _ _
  obtain ⟨H,turned⟩ := G'.exists_oppositeProbePlacement
  have turnedRead (u x : Fin 1 → Colour) (p q : Fin b → Colour) :
      H.table (Fin.append u q) (Fin.append p x) =
        G.table (Fin.append x (p ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) u) := by
    rw [turned,sameTable]
  let out (y : Fin (1+b) → Colour) : Fin (b+1) → Colour :=
    let a := (Fin.appendEquiv 1 b).symm y
    Fin.append (a.2 ∘ Fin.rev) a.1
  let inp (y : Fin (b+1) → Colour) : Fin (1+b) → Colour :=
    let a := (Fin.appendEquiv b 1).symm y
    Fin.append a.2 (a.1 ∘ Fin.rev)
  let U := orderedProductChart S J
  let V := orderedProductChart J S
  have sReal (x : Fin 1 → Colour) (i : I) : star (S x i) = S x i := by
    by_cases hx : x = singleHostNumbering colour i <;> simp [physicalPinChart, hx]
  have left : Vᴴᵀ.submatrix out (Equiv.prodComm I D) =
      orderedProductChart S (reverseDualProbeChart J) := by
    ext y ⟨i,j⟩
    obtain ⟨⟨u,q⟩,rfl⟩ := (Fin.appendEquiv 1 b).surjective y
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, out,
      Equiv.symm_apply_apply, Equiv.prodComm_apply]
    change star (V (Fin.append (q ∘ Fin.rev) u) (j,i)) =
      orderedProductChart S (reverseDualProbeChart J) (Fin.append u q) (i,j)
    change star ((J ⊗ₖ S) ((Fin.appendEquiv b 1).symm
      ((Fin.appendEquiv b 1) (q ∘ Fin.rev,u))) (j,i)) =
      (S ⊗ₖ reverseDualProbeChart J) ((Fin.appendEquiv 1 b).symm
        ((Fin.appendEquiv 1 b) (u,q))) (i,j)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
    change star (J (q ∘ Fin.rev) j * S u i) = S u i * star (J (q ∘ Fin.rev) j)
    rw [star_mul, sReal, mul_comm]
  have right : Uᵀ.submatrix (Equiv.prodComm D I) inp =
      (orderedProductChart (reverseDualProbeChart J) S)ᴴ := by
    ext ⟨j,i⟩ y
    obtain ⟨⟨p,x⟩,rfl⟩ := (Fin.appendEquiv b 1).surjective y
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, inp,
      Equiv.symm_apply_apply, Equiv.prodComm_apply]
    change U (Fin.append x (p ∘ Fin.rev)) (i,j) =
      star (orderedProductChart (reverseDualProbeChart J) S (Fin.append p x) (j,i))
    change (S ⊗ₖ J) ((Fin.appendEquiv 1 b).symm ((Fin.appendEquiv 1 b) (x,p ∘ Fin.rev))) (i,j) =
      star ((reverseDualProbeChart J ⊗ₖ S) ((Fin.appendEquiv b 1).symm
        ((Fin.appendEquiv b 1) (p,x))) (j,i))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
    change S x i * J (p ∘ Fin.rev) j = star (star (J (p ∘ Fin.rev) j) * S x i)
    rw [star_mul, star_star, sReal, mul_comm]
  have diagram : H.table.map embed = ((G.table.map embed)ᵀ).submatrix out inp := by
    ext y z
    obtain ⟨⟨u,q⟩,rfl⟩ := (Fin.appendEquiv 1 b).surjective y
    obtain ⟨⟨p,x⟩,rfl⟩ := (Fin.appendEquiv b 1).surjective z
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.transpose_apply, out, inp,
      Equiv.symm_apply_apply]
    change embed (H.table (Fin.append u q) (Fin.append p x)) =
      embed (G.table (Fin.append x (p ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) u))
    rw [turnedRead]
  have moved : ((U * A * Vᴴ)ᵀ).submatrix out inp =
      orderedProductChart S (reverseDualProbeChart J) * oppositeProbePassage A *
        (orderedProductChart (reverseDualProbeChart J) S)ᴴ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc,
      ← Matrix.submatrix_mul_equiv _ _ out (Equiv.prodComm D I) inp,
      ← Matrix.submatrix_mul_equiv _ _ out (Equiv.prodComm I D) (Equiv.prodComm D I), left, right]
    rfl
  refine ⟨H, ?_⟩
  rw [diagram, read]
  change embed s • (((U * A * Vᴴ)ᵀ).submatrix out inp) = _
  rw [moved]

/-- Place both rails of the old carrier using its actual
one-site passage and the two straight host wires. -/
theorem exists_placedOldCarrierCable
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (J : Matrix (Fin b → Colour) D ℂ) (jIso : Jᴴ * J = 1)
    (A : Matrix (I × D) (D × I) ℂ)
    (wire : MarkedRectangularOperator R site site 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (embed : P.field.K →+* ℂ) (t s : P.field.K)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0)
    (read : G.table.map embed =
      embed s • (orderedProductChart S J * A * (orderedProductChart J S)ᴴ)) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
      L.table.map embed = embed (t^2 * s * s) •
        (orderedProductChart K J * mixedProbePassage A (oppositeProbePassage A) *
          (orderedProductChart J K)ᴴ) := by
  obtain ⟨H,readH⟩ := exists_turnedOldCarrierPassage colour J A G embed s read
  obtain ⟨wireOut,wireIn⟩ := singleHostIdentity_bothReads colour complete wire t identity
  exact exists_placedMixedProbe colour J complete jIso A (oppositeProbePassage A)
    wire G H embed t s s wireOut wireIn read readH

end SymPlGH.TwoSorted.MarkedRectangularOperator
