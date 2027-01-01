module

public import SymPlGH.Statement.FiniteQbarPresentationExtension

/-!
# One fixed exact field for binary characteristic roots

The transition is fixed with the input palette. Its two characteristic
roots lie in the presentation obtained by adjoining just one square
root of its discriminant.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

noncomputable section

variable {d : ℕ}

/-- A fixed exact field containing both characteristic roots. -/
structure BinaryPowerRootField (P : Presentation d) (M : Matrix (Fin 2) (Fin 2) P.K) where
  extension : Presentation d
  embed : P.K →ₐ[ℚ] extension.K
  first : extension.K
  second : extension.K
  trace : embed M.trace = first + second
  det : embed M.det = first * second

/-- Construct the root field from the original fixed matrix. The
coefficient field is independent of every instance and exponent. -/
def binaryPowerRootField (P : Presentation d) (M : Matrix (Fin 2) (Fin 2) P.K) :
    BinaryPowerRootField P M := by
  classical
  let discriminant := M.trace ^ 2 - 4 * M.det
  let root := Classical.choose
    (IsAlgClosed.exists_pow_nat_eq (P.intoQbar discriminant) (n := 2) (by decide))
  have square : root ^ 2 = P.intoQbar discriminant := Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (P.intoQbar discriminant) (n := 2) (by decide))
  let constants : Finset Qbar := {root}
  let embed := P.intoExtendedQbarField constants
  let delta : P.extendedQbarField constants :=
    ⟨root, P.constant_mem_extendedQbarField constants root (by simp [constants])⟩
  have deltaSquare : delta ^ 2 = (embed M.trace) ^ 2 - 4 * embed M.det := by
    apply Subtype.ext
    change root ^ 2 = (P.intoQbar M.trace) ^ 2 - 4 * P.intoQbar M.det
    simpa only [discriminant, map_sub, map_mul, map_pow, map_ofNat] using square
  let first : P.extendedQbarField constants := (embed M.trace + delta) / 2
  let second : P.extendedQbarField constants := (embed M.trace - delta) / 2
  have trace : embed M.trace = first + second := by
    dsimp [first, second]
    ring
  have det : embed M.det = first * second := by
    calc
      _ = ((embed M.trace) ^ 2 - delta ^ 2) / 4 := by rw [deltaSquare]; ring
      _ = first * second := by dsimp [first, second]; ring
  exact ⟨P.extendFiniteQbarConstants constants (P.palette.map embed.toRingHom),
    embed, first, second, trace, det⟩

end

end SymPlGH.Bridge
