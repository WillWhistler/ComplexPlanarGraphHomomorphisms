module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation

/-!
# Conjugate a signed packet on its original cuts

Conjugate the actual marks and source crossings in their original
order. The old cut retains its shore word and both current words
change sign. The two source labels change together with the cube.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (control : CheckerboardEncoderControl R side colour embed)

local notation "χ" => starRingEnd ℂ
local notation "Colour" => Fin l ⊕ Fin r

theorem mapKronecker {A B C D : Type} (J : Matrix A B ℂ) (K : Matrix C D ℂ) :
    (J ⊗ₖ K).map χ = J.map χ ⊗ₖ K.map χ := by
  ext ⟨a,c⟩ ⟨b,d⟩
  change star (J a b * K c d) = star (J a b) * star (K c d)
  exact star_mul' _ _

theorem map_product_chart {A B : Type} (J : Matrix (Fin n → Colour) A ℂ)
    (K : Matrix (Fin m → Colour) B ℂ) :
    (orderedProductChart J K).map χ = orderedProductChart (J.map χ) (K.map χ) := by
  unfold orderedProductChart
  rw [← mapKronecker]
  rfl

theorem map_identity {A : Type} [DecidableEq A] : (1 : Matrix A A ℂ).map χ = 1 :=
  Matrix.map_one χ (map_zero χ) (map_one χ)

theorem mapAdjoint {A B : Type} (M : Matrix A B ℂ) :
    Mᴴ.map χ = (M.map χ)ᴴ := Matrix.conjTranspose_map χ (fun _ => rfl)

theorem preserve_isometry {A B : Type} [Fintype A] [DecidableEq B]
    (M : Matrix A B ℂ) (iso : Mᴴ * M = 1) : (M.map χ)ᴴ * M.map χ = 1 := by
  rw [← mapAdjoint, ← Matrix.map_mul, iso, map_identity]

theorem preserve_coisometry {A B : Type} [Fintype B] [DecidableEq A]
    (M : Matrix A B ℂ) (iso : M * Mᴴ = 1) : M.map χ * (M.map χ)ᴴ = 1 := by
  rw [← mapAdjoint, ← Matrix.map_mul, iso, map_identity]

omit [Fintype I] in
theorem table_map_conjugate {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
    {v : Fin m → Bool} {q : Fin m → R.PortCurrent} (G : MarkedRectangularOperator R u v p q) :
    (G.conjugate control.mirror).table.map embed = (G.table.map embed).map χ := by
  rw [G.table_conjugate _ control.conjugate
    (fun x y => embed.injective ((control.edge x y).trans (control.compatible _).symm))
    (fun j x => embed.injective ((control.left j x).trans (control.compatible _).symm))
    (fun j y => embed.injective ((control.right j y).trans (control.compatible _).symm))]
  ext x y
  exact control.compatible _

omit [Fintype I] in
theorem map_scale (s : P.field.K) {A B : Type} (M : Matrix A B ℂ) :
    (embed s • M).map χ = embed (control.conjugate s) • M.map χ := by
  rw [Matrix.map_smulₛₗ χ χ _ (map_mul χ _), control.compatible]
  rfl

variable {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- Keep the original marked cut and conjugate its measured chart. -/
def NativePacketCut.conjugate (A : NativePacketCut R embed u p X) :
    NativePacketCut R embed u (-p) X where
  chart := A.chart.map χ
  isometry := preserve_isometry A.chart A.isometry
  gauge := Units.map (χ).toMonoidHom A.gauge
  projector := A.projector.conjugate control.mirror
  projectorScale := Units.map control.conjugate.toMonoidHom A.projectorScale
  projectorRead := by
    rw [table_map_conjugate control, A.projectorRead, map_scale control, Matrix.map_mul, mapAdjoint]
    rfl

theorem negate_head (p : Fin n → R.PortCurrent) :
    -Fin.append (0 : Fin 1 → R.PortCurrent) p = Fin.append 0 (-p) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.neg_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, neg_zero]

theorem negate_tail (p : Fin n → R.PortCurrent) :
    -Fin.append p (0 : Fin 1 → R.PortCurrent) = Fin.append (-p) 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.neg_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, neg_zero]

omit [Fintype I] [DecidableEq I] in
theorem map_site_chart (c : I ↪ Colour) :
    (physicalPinChart (singleHostNumbering c)).map χ = physicalPinChart (singleHostNumbering c) := by
  ext x i
  simp only [physicalPinChart, Matrix.map_apply, Matrix.of_apply, starRingEnd_apply, apply_ite,
    star_one, star_zero]
  split <;> simp_all

/-- Conjugate the original placement of one passage without
changing the site order. -/
def NativePacketPassage.conjugate {A : NativePacketCut R embed u p X}
    {b : Bool} {c : I ↪ Colour} (W : NativePacketPassage A b c) : NativePacketPassage (A.conjugate control) b c where
  operator := W.operator.map χ
  blocks := by
    refine checkerboardBlockProjections_of_unitary_blocks _
      (preserve_isometry W.operator W.unitary.1) (preserve_coisometry _ W.unitary.2) ?_ ?_
    · intro j i
      change ((passageBlock W.operator j i).map χ)ᴴ = (passageBlock W.operator j i).map χ
      rw [← mapAdjoint, (W.blocks.hermitian j i).eq]
    · intro j i
      change (passageBlock W.operator j i).map χ * (passageBlock W.operator j i).map χ =
        (passageBlock W.operator j i).map χ
      rw [← Matrix.map_mul, (W.blocks.idempotent j i).eq]
  placed := (W.placed.conjugate control.mirror).castWordsAndCurrents rfl rfl (negate_head p) (negate_tail p)
  scale := Units.map control.conjugate.toMonoidHom W.scale
  read := by
    dsimp only
    rw [table_castWordsAndCurrents, table_map_conjugate control, W.read, map_scale control,
      Matrix.map_mul, Matrix.map_mul, mapAdjoint, map_product_chart, map_product_chart, map_site_chart]
    rfl

theorem map_source_crossing (H : Matrix I I ℂ) :
    (checkerboardSourceCrossing H).map χ = checkerboardSourceCrossing (H.map χ) := by
  ext ⟨x,z⟩ ⟨y,b⟩
  simp only [Matrix.map_apply, starRingEnd_apply, checkerboardSourceCrossing, checkerboardEncoderPhase_apply,
    Matrix.of_apply, star_mul, star_inv₀, star_star, star_natCast]
  ac_rfl

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem NativeSourcePacketConjugate.mapCable (L W : Matrix (X × I) (I × X) ℂ) :
    (successiveCablePassage L W).map χ = successiveCablePassage (L.map χ) (W.map χ) := by
  ext ⟨x,j,k⟩ ⟨⟨i,e⟩,y⟩
  change χ ((passageBlock L j i * passageBlock W k e) x y) = _
  rw [show χ ((passageBlock L j i * passageBlock W k e) x y) =
      ((passageBlock L j i * passageBlock W k e).map χ) x y from rfl, Matrix.map_mul]
  rfl
open NativeSourcePacketConjugate

variable {U : Type} {leftColour rightColour : I ↪ (Fin l ⊕ Fin r)}
  {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed}

/-- The conjugate packet uses the conjugate source crossings at
both ends of the same original signed segment. -/
def NativeMarkedSourcePacket.conjugate {a b a' b' : U} (A : NativeMarkedSourcePacket source a b u p X)
    (first : (source a').matrix = (source a).matrix.map χ)
    (last : (source b').matrix = (source b).matrix.map χ) :
    NativeMarkedSourcePacket source a' b' u (-p) X where
  cut := A.cut.conjugate control
  left := A.left.conjugate control
  right := A.right.conjugate control
  cube := by
    have law : NativeSourceCube (checkerboardSourceCrossing (source a).matrix)
        (checkerboardSourceCrossing (source b).matrix) A.left.operator A.right.operator := A.cube
    unfold NativeSourceCube at law ⊢
    have mapped := congrArg (fun M => M.map χ) law
    simp only [Matrix.map_mul, mapKronecker, map_identity, mapCable, map_source_crossing, ← first, ← last] at mapped
    exact mapped

end SymPlGH.TwoSorted
