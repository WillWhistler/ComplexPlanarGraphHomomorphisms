module

public import SymPlGH.Hardness.Ordinary.Channel.TopLevel
public import SymPlGH.Hardness.Ordinary.Channel.UniversalClass
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed

/-!
# One component (Lemma 33.8)

Lemma 33.8 of the paper at a host whose problem is not `#P`-hard: for every factor `U` of the
Hadamard factor of the top channel level, if some matrix `R` insertable at `U` is symmetric and
positive definite, with a constant diagonal and positive entries, every entry of `Y₂(U)` is `1`
(`Factor.UniversalAt`). The matchgate extraction and the cut binaries are theorems
(`Cycles.Extract.matchgateExtraction`, `Cycles.cut_binaries`).

* `oneComponent`: Lemma 33.8 at the top channel level of the core.
* `triangleClassAt`: the class hypothesis of the triangle tensor at every factor of a channel
  level with level access and the nonnegative class property of its insertable matrices.
* `universalAt`: Lemma 33.8 at such a level.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OneComponent

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel
open SymPlGH.Hardness.Sorted.Cycles

/-- **Lemma 33.8** (one component) at the top channel level of the core: every factor of the
Hadamard factor is universal. -/
theorem oneComponent_core {q : ℕ} (P : Presentation q) (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) :
    ∃ Top : ChannelLevel (Fin L.order), Top.H = L.core ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α), F.UniversalAt :=
  exists_top_universalAt crossedTestsStatement Extract.matchgateExtraction
    (fun _ C => cut_binaries C) P L hdiag nh

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Top : ChannelLevel ι}
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α)

/-- The triangle tensor of every factor of a channel level with level access and the nonnegative
class property of its insertable matrices is in a plane class. -/
theorem triangleClassAt {h : ℕ} (host : Presentation h) (notHard : ¬ IsTuringHard host)
    (levelAccess : LevelAccess host Top.H Top.Av)
    (nonneg : ∀ A, Top.Av A → (∀ i j, A i j = A j i) → (∀ i j, 0 ≤ A i j) →
      PlanarHom.Structures.NonnegativeClass A) :
    F.TriangleClassAt :=
  F.triangleClassAt_of_access host notHard levelAccess nonneg Extract.matchgateExtraction
    (fun _ C => cut_binaries C)

/-- **Lemma 33.8** at every factor of a channel level with level access and the nonnegative class
property of its insertable matrices. -/
theorem universalAt {h : ℕ} (host : Presentation h) (notHard : ¬ IsTuringHard host)
    (levelAccess : LevelAccess host Top.H Top.Av)
    (nonneg : ∀ A, Top.Av A → (∀ i j, A i j = A j i) → (∀ i j, 0 ≤ A i j) →
      PlanarHom.Structures.NonnegativeClass A) :
    F.UniversalAt :=
  F.universalAt_of_triangleClass (triangleClassAt F host notHard levelAccess nonneg)

end SymPlGH.Paper.OneComponent
