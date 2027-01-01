module

public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# Supported maps at the original marked currents

The ordered currents at each cut remain part of the placement.
Sewing uses the chosen isometry at the common cut, and each
operation records its exact scalar in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

local notation "Colour" => Fin l ⊕ Fin r
local notation "read" => P.field.complexEmbedding
local notation "Current" => R.PortCurrent

/-- A supported operator realized at prescribed currents, with a
nonzero scalar in the coefficient field of the marked placement. -/
def currentCodeMapBank (input : Fin a → Bool) (output : Fin b → Bool)
    (p : Fin a → Current) (q : Fin b → Current)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ) :
    Set (Matrix J I ℂ) :=
  {M | ∃ G : MarkedRectangularOperator R input output p q,
    ∃ s : P.field.K, s ≠ 0 ∧ G.table.map read = read s • (B * M * Aᴴ)}

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {E : Matrix (Fin d → Fin l ⊕ Fin r) L ℂ}

/-- The same occupied chart is used on both sides of a series join. -/
theorem currentCodeMapBank_series (iso : Bᴴ * B = 1) {M : Matrix J I ℂ} {N : Matrix K J ℂ}
    (first : M ∈ R.currentCodeMapBank u v p q A B)
    (next : N ∈ R.currentCodeMapBank v w q s B C) :
    N * M ∈ R.currentCodeMapBank u w p s A C := by
  obtain ⟨G,g,gLive,readG⟩ := first
  obtain ⟨H,h,hLive,readH⟩ := next
  exact ⟨G.series H,h*g,mul_ne_zero hLive gLive,
    table_map_series_supported G H read A B C M N g h iso readG readH⟩

/-- The product keeps the order of the two current vectors. -/
theorem currentCodeMapBank_parallel {M : Matrix J I ℂ} {N : Matrix L K ℂ}
    (first : M ∈ R.currentCodeMapBank u v p q A B)
    (second : N ∈ R.currentCodeMapBank w x s t C E) :
    M ⊗ₖ N ∈ R.currentCodeMapBank (Fin.append u w) (Fin.append v x)
      (Fin.append p s) (Fin.append q t) (orderedProductChart A C) (orderedProductChart B E) := by
  obtain ⟨G,g,gLive,readG⟩ := first
  obtain ⟨H,h,hLive,readH⟩ := second
  exact ⟨G.parallel H,g*h,mul_ne_zero gLive hLive,
    table_map_parallel_supported G H read A B C E M N g h readG readH⟩

/-- Take the genuine marked adjoint with the conjugate field scalar. -/
theorem currentCodeMapBank_adjoint (mirror : MarkedMirrorPlacement R)
    (edge : ∀ i j, read (P.block i j ^ (mirror.period-1)) = star (read (P.block i j)))
    (left : ∀ m i, read (P.leftFields.get (mirror.leftLabel m) i) =
      star (read (P.leftFields.get m i)))
    (right : ∀ m j, read (P.rightFields.get (mirror.rightLabel m) j) =
      star (read (P.rightFields.get m j)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    {M : Matrix J I ℂ} (actual : M ∈ R.currentCodeMapBank u v p q A B) :
    Mᴴ ∈ R.currentCodeMapBank v u q p B A := by
  obtain ⟨G,g,live,entry⟩ := actual
  refine ⟨G.adjoint mirror,conj g,(map_ne_zero conj).mpr live,?_⟩
  rw [G.table_map_adjoint mirror read edge left right,entry,compatible]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.TwoSorted.FramedProductData

@[inherit_doc ResiduePalette.currentCodeMapBank]
abbrev currentCodeMapBank {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {I J : Type} [Fintype I] [Fintype J] :=
  @ResiduePalette.currentCodeMapBank l r a b D.presentation D.residuePalette I J _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_series]
abbrev currentCodeMapBank_series {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] :=
  @ResiduePalette.currentCodeMapBank_series l r a b c D.presentation D.residuePalette I J K _ _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_parallel]
abbrev currentCodeMapBank_parallel {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] :=
  @ResiduePalette.currentCodeMapBank_parallel l r a b c d D.presentation D.residuePalette I J K L _ _ _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_adjoint]
abbrev currentCodeMapBank_adjoint {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {I J : Type} [Fintype I] [Fintype J] :=
  @ResiduePalette.currentCodeMapBank_adjoint l r a b D.presentation D.residuePalette I J _ _

end SymPlGH.TwoSorted.FramedProductData
