module

public import SymPlGH.Evaluation.Odd.Codes.FrobPointsRight
public import SymPlGH.Evaluation.Frames.CarrierCoupons

/-!
# Readers of a carrier by a COPY code among codes of Section 13

Lemma 13.19 (opened points: a reader which is a natural dagger action of a code splits a strand into
orthogonal bimodule projections `Θ_i` summing to identity), Lemma 15.17 (the action of the points
of the opened comparison code on the pair of a fused letter, whose projections sum to `I`).

For a family of codes of Section 13, a **reader** of a carrier by a code `s` that is a COPY code
(`FrobCodeFamily.Reader`) is a family of orthogonal self-adjoint projections on the carrier indexed by the points of
`s`, summing to the identity, natural for the passage of every code through the carrier and through the line of `s`.
At a resolution of the regular frame it is a reader at the points of `s` in the resolved frame
(`FrobCodeFamily.Reader.toResolved`), natural for the passages of the regular frame through the carrier and through
the line of `s` (`FrobCodeFamily.Reader.resolved_natural`): the input of the right linearity of the opened readers
(`FrameResolution.copyPointsRight`, `pointReadersRight_of_lines`). A reader of a carrier of COPY codes is a reader of
its carrier of codes of Section 13 (`CodeFamily.Reader.toFrob`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record
open SymPlGH.Evaluation.Frames (ResolvedReader)

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A reader of a carrier by a COPY code** (Lemma 13.19, opened points): a natural dagger action of the code
`s`, given by orthogonal self-adjoint projections indexed by its points, summing to the identity, natural for the
passage of every code through the carrier and through the line of `s`. -/
structure Reader (V : F.Carrier Y) (s : σ) where
  /-- The code of the reader is a COPY code. -/
  copy : (F.code s).IsCopy
  /-- The projection of a point of the code. -/
  proj : (F.code s).H → Matrix Y Y ℂ
  herm : ∀ x, (proj x).IsHermitian
  orth : ∀ x x', proj x * proj x' = if x = x' then proj x else 0
  sum : ∑ x, proj x = 1
  /-- Naturality for the passage of every code `t` through the carrier and through the line of `s`. -/
  natural : ∀ t, PassReaderNatural (V.pass t) (F.T t s) proj

namespace Reader

variable {V : F.Carrier Y} {s : σ} (ρ : F.Reader V s) {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

/-- **The reader at the points of the code in the resolved frame** of a resolution of the regular frame. -/
def toResolved : ResolvedReader (R.copyPoints s ρ.copy) Y :=
  R.copyReader s ρ.copy ρ.proj ρ.herm ρ.orth ρ.sum

end Reader

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Frames.CodeFamily

open SymPlGH.Evaluation.Odd.Codes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A reader of a carrier of COPY codes is a reader of its carrier of codes of Section 13.** -/
def Reader.toFrob {V : F.Carrier Y} {s : σ} (ρ : F.Reader V s) : F.toFrob.Reader V.toFrob s where
  copy := FrobCode.copy_isCopy _
  proj := ρ.proj
  herm := ρ.herm
  orth := ρ.orth
  sum := ρ.sum
  natural t := ρ.natural t

end SymPlGH.Evaluation.Frames.CodeFamily
