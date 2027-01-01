module

public import SymPlGH.Evaluation.Frames.CodeFamily

/-!
# Readers, cups and caps of carriers passed by a code family (Lemma 13.19)

See Lemma 13.19: a reader which is a natural dagger action of a code splits a strand into orthogonal
bimodule projections `Θ_i` summing to identity; and for a
coupon `f : Y → V` of the same type, `I ⊗ f` is a bimodule map exactly when
`c_V(I ⊗ f) = (f ⊗ I)c_Y`, applied to the cups and caps of a carrier with its dual
(Lemma 15.16).

* `CodeFamily.Reader P s`: a dagger action of the COPY algebra of the code `s` on the carrier,
  i.e. projections `ρ_x` on `Y`, Hermitian, orthogonal, summing to `1`, natural for the passage of
  every code `t`: passing `t` through the action equals passing `t` through `D_s` and then
  through `Y`, then acting. In blocks,
  `B_t(a, c) ρ_x = ∑_{b, x'} C_{ts}(b, c)[x', x] • ρ_{x'} B_t(a, b)`,
  with `B_t` the blocks of the passage of `t` through `Y` and `C_{ts}` those of the crossing of
  `t` through `s`.
* `CodeFamily.CupNatural P Q cup`: a cup `1 → Y ⊗ V` passes every code: the code passes `Y`
  and then `V`, `∑_b (B^Y_t(b, c) ⊗ B^V_t(a, b)) cup = [a = c] cup`.
* `CodeFamily.CapNatural Q P cap`: a cap `V ⊗ Y → 1` passes every code,
  `∑_b cap (B^V_t(b, c) ⊗ B^Y_t(a, b)) = [a = c] cap`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **A reader of a carrier by the code `s`** (Lemma 13.19, opened points): a natural dagger
action of the COPY algebra of `s` on the carrier, given by its projections. -/
structure Reader {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s : σ) where
  /-- The projection `ρ_x`, the action of the point `x` of the code `s`. -/
  proj : F.X s → Matrix Y Y ℂ
  herm : ∀ x, (proj x).IsHermitian
  orth : ∀ x x', proj x * proj x' = if x = x' then proj x else 0
  sum : ∑ x, proj x = 1
  /-- Naturality for the passage of every code `t`. -/
  natural : ∀ (t : σ) (a c : F.X t) (x : F.X s),
    passageBlock (P.pass t) a c * proj x =
      ∑ b, ∑ x', passageBlock (F.cross t s) b c x' x • (proj x' * passageBlock (P.pass t) a b)

/-- **A cap of two carriers passes every code** (Lemmas 15.16 and 13.19). -/
def CapNatural {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    (Q : F.Carrier V) (P : F.Carrier Y) (cap : V × Y → ℂ) : Prop :=
  ∀ (t : σ) (a c : F.X t),
    cap ᵥ* (∑ b, passageBlock (Q.pass t) b c ⊗ₖ passageBlock (P.pass t) a b) =
      if a = c then cap else 0

end CodeFamily

end SymPlGH.Evaluation.Frames
