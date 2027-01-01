module

public import SymPlGH.Problem.Native.NativeBasedCurrentTransport
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder

/-!
# Put the whole current transport on the original physical cut

The actual old-carrier identity and the input current's placed
projector cut down the original whole cable. Its two chart
restrictions read the transport and the genuine adjoint with
their exact field multipliers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}
  {H D U V : Type} [Fintype H] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq H] [DecidableEq D]

local notation "Colour" => Fin l ⊕ Fin r

omit [Fintype H] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq H] [DecidableEq D] in
private theorem orderedProductChart_compose
    {X Y X' Y' : Type*} [Fintype X] [Fintype Y]
    (B : Matrix (Fin a → Colour) X ℂ) (J : Matrix (Fin b → Colour) Y ℂ)
    (S : Matrix X X' ℂ) (T : Matrix Y Y' ℂ) :
    orderedProductChart B J * (S ⊗ₖ T) = orderedProductChart (B * S) (J * T) := by
  unfold orderedProductChart
  change (B ⊗ₖ J).submatrix (Fin.appendEquiv a b).symm (Equiv.refl (X × Y)) *
    (S ⊗ₖ T).submatrix (Equiv.refl (X × Y)) id = _
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

/-- On the whole physical cut, a projected cable has exactly the
given input and output current charts. Only the input support
projection is inserted into the physical gadget. -/
theorem table_nativeSupportedTransport
    (K : Matrix (Fin a → Colour) H ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (C₀ : Matrix H U ℂ) (C₁ : Matrix H V ℂ)
    (W : Matrix (H × D) (D × H) ℂ) (β : Matrix (V × D) (D × U) ℂ)
    (slide : W * ((1 : Matrix D D ℂ) ⊗ₖ C₀) = (C₁ ⊗ₖ (1 : Matrix D D ℂ)) * β)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (Q : MarkedRectangularOperator R host host 0 0)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (embed : P.field.K →+* ℂ) (e q s : P.field.K)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readQ : Q.table.map embed = embed q • ((K * C₀) * (K * C₀)ᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J * W * (orderedProductChart J K)ᴴ)) :
    ((E.neutralParallel Q).series L).table.map embed =
      embed (s * (e * q)) • (orderedProductChart (K * C₁) J * β *
        (orderedProductChart J (K * C₀))ᴴ) := by
  let input := orderedProductChart J (K * C₀)
  let middle := orderedProductChart J K
  let output := orderedProductChart K J
  have projected : (E.neutralParallel Q).table.map embed = embed (e * q) • (input * inputᴴ) := by
    classical
    rw [table_map_neutralParallel, readE, readQ, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.submatrix_smul, Matrix.submatrix_smul, smul_smul, ← map_mul, show input = orderedProductChart J (K * C₀) from rfl]
    have plain := (orderedProductChart_kronecker J J (K * C₀) (K * C₀)
      (1 : Matrix D D ℂ) (1 : Matrix U U ℂ)).symm
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one] at plain
    exact congrArg (embed (e*q) • ·) plain
  have entry : middleᴴ * input = (1 : Matrix D D ℂ) ⊗ₖ C₀ := by
    have inputRead : middle * ((1 : Matrix D D ℂ) ⊗ₖ C₀) = input := by
      simp only [middle, input, orderedProductChart_compose, Matrix.mul_one]
    rw [← inputRead, ← Matrix.mul_assoc, orderedProductChart_isometry J K jIso kIso, Matrix.one_mul]
  have exit : output * (C₁ ⊗ₖ (1 : Matrix D D ℂ)) = orderedProductChart (K * C₁) J := by
    simp only [output, orderedProductChart_compose, Matrix.mul_one]
  rw [table_map_series, readL, projected, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
  congr 1
  change (output * W * middleᴴ) * (input * inputᴴ) = _
  calc
    _ = output * (W * (middleᴴ * input)) * inputᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [entry, slide, ← Matrix.mul_assoc output, exit]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "K" => physicalPinChart (physicalChannelNumbering colour)

/-- Place the exact transport and its genuine inverse on the
old carrier and the two derived occupied atom charts. The
inverse uses the conjugate of the original placed scalar. -/
theorem exists_nativeCurrentTransportPlacement
    (control : CheckerboardEncoderControl R side colour embed)
    (root : Atom) (V W : Matrix I I ℂ)
    (A : Matrix (I × D) (D × I) ℂ) (β : Matrix (Atom × D) (D × Atom) ℂ)
    (slide : mixedProbePassage A (oppositeProbePassage A) *
      ((1 : Matrix D D ℂ) ⊗ₖ C.carriedAtomProbeChart V root) =
      (C.carriedAtomProbeChart W root ⊗ₖ (1 : Matrix D D ℂ)) * β)
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) (jIso : Jᴴ * J = 1)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (Q : MarkedRectangularOperator R host host 0 0)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (e q s : P.field.K) (eLive : e ≠ 0) (qLive : q ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readQ : Q.table.map embed = embed q • (C.physicalCarriedAtomChart V root *
      (C.physicalCarriedAtomChart V root)ᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J *
      mixedProbePassage A (oppositeProbePassage A) * (orderedProductChart J K)ᴴ)) :
    let input := orderedProductChart J (C.physicalCarriedAtomChart V root)
    let output := orderedProductChart (C.physicalCarriedAtomChart W root) J
    let u := s * (e * q)
    u ≠ 0 ∧ control.conjugate u ≠ 0 ∧
      ∃ G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
        G.table.map embed = embed u • (output * β * inputᴴ) ∧
        (G.adjoint control.mirror).table.map embed =
          embed (control.conjugate u) • (input * βᴴ * outputᴴ) := by
  intro input output u
  have uLive : u ≠ 0 := mul_ne_zero sLive (mul_ne_zero eLive qLive)
  let G := (E.neutralParallel Q).series L
  have readG : G.table.map embed = embed u • (output * β * inputᴴ) :=
    table_nativeSupportedTransport K J (physicalPinChart_isometry _) jIso
      (C.carriedAtomProbeChart V root) (C.carriedAtomProbeChart W root)
      (mixedProbePassage A (oppositeProbePassage A)) β slide E Q L embed e q s readE readQ readL
  refine ⟨uLive, (map_ne_zero control.conjugate).mpr uLive, G, readG, ?_⟩
  rw [G.table_map_adjoint control.mirror embed control.edge control.left control.right, readG,
    Matrix.conjTranspose_smul, ← control.compatible]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end SymPlGH.TwoSorted.NativeUniformCodeModel
