module

public import SymPlGH.Decision.Compile.Bal.Univ.Ord
public import SymPlGH.Decision.Compile.Bal.SymChecks

/-!
# Jointly faithful ordinary readings of the symmetric maps of a model

Lemma 43.1, ordinary fibres and their sizes: in `𝒮` the unit's endomorphisms
make up a commutative matrix star algebra over `K`. By naturality with the unit, each of its minimal
projections acts the same way on either side of any object. Restricting to a summand is a monoidal operation,
and the restrictions, of which there are at most `k`, are jointly faithful. ... Each summand is
rigid with simple unit. Theorem 13.32 applies to
each summand. The exchanged cups give ordinary coordinates with standard cups, with dimension
from `0` to `p` by the permutation Gram bound there. Thus there are at most `k` ordinary readings
which jointly detect equality (Theorem 13.32).

For a shape with the two symmetric letters `D` (letter `0`) and `D̄` (letter `1`) and the cups
listed first, the generator list with types (`Shape.ugens`) marks the first two symmetric
generators as the cups `1 → D D̄`, `1 → D̄ D`, the swaps as flips and the other symmetric generators
as given maps. An ordinary reading in dimension `n` reads the given maps by a table `T` and the
cups and flips ordinarily (`otab`). `Model.JointFibres` says that there are at most `k` ordinary
readings, each in a dimension at most `p = dim D`, and linear maps on the symmetric maps of the
model, jointly injective on the generated symmetric maps, carrying the value of every diagram
expression to its ordinary value; the readings of the given maps are flat matrices of the sizes of
their words.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile Univ

namespace Shape

variable (s : Shape)

/-- The type of the symmetric generator `k`: the cups first, then the given maps, the swaps last. -/
def ukind (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 2 else if s.symGens.length ≤ k then 5 else 0

/-- **The symmetric generators with their types.** -/
def ugens : GenL := (List.range s.allSym.length).map fun k =>
  ((s.allSym.getD k ([], [], 0)).1, (s.allSym.getD k ([], [], 0)).2.1, s.ukind k)

/-- The shape has the two symmetric letters `D`, `D̄` of equal dimension, with the cups
`1 → D D̄` and `1 → D̄ D` listed as its first two symmetric generators. -/
structure SymShapeOK : Prop where
  nsym : s.nsym = 2
  two : 2 ≤ s.symGens.length
  dim : s.dim 0 = s.dim 1
  cup0 : wB (decW (s.allSym.getD 0 ([], [], 0)).1) = .empty ∧
    wB (decW (s.allSym.getD 0 ([], [], 0)).2.1) = .tensor (.letter true) (.letter false)
  cup1 : wB (decW (s.allSym.getD 1 ([], [], 0)).1) = .empty ∧
    wB (decW (s.allSym.getD 1 ([], [], 0)).2.1) = .tensor (.letter false) (.letter true)

end Shape

namespace Univ

/-- The ordinary generator table: the given maps from `T`, the ordinary cups and flips. -/
def otab (n : ℕ) (gs : GenL) (T : ℕ → FM) : ℕ → FM := fun k => gval n T (gkind gs k) k

end Univ

namespace Model

variable {s : Shape} {A : ℕ → FM}

/-- The word in `D, D̄` of a symmetric word. -/
def wordB (U : Word s.Sym) : Word Bool := wB (wN U)

/-- **At most `k` jointly faithful ordinary readings** of the symmetric maps of data in a model
(Lemma 43.1). -/
def JointFibres (M : Model s A) (Dt : M.WData) : Prop :=
  ∃ (a : ℕ) (n : Fin a → ℕ) (T : Fin a → ℕ → FM)
    (Φ : Fin a → ∀ U V : Word s.Sym, (real M.D U ⟶ real M.D V) →ₗ[ℂ] FM),
    a ≤ s.kdim ∧ (∀ i, n i ≤ s.dim 0) ∧
    (∀ i, ∀ k < s.ugens.length, gkind s.ugens k = 0 →
      Boxed (sz (n i) (gtgt s.ugens k)) (sz (n i) (gsrc s.ugens k)) (T i k)) ∧
    (∀ U V, ∀ f ∈ Dt.sym.S U V, (∀ i, Φ i U V f = 0) → f = 0) ∧
    ∀ (u : UTm) (U V : Word s.Sym) (f : real M.D U ⟶ real M.D V), M.tv u = some ⟨U, V, f⟩ →
      ∀ i, ov (n i) s.ugens (otab (n i) s.ugens (T i)) u = some (wordB U, wordB V, Φ i U V f)

end Model

end SymPlGH.Decision.Compile.Bal
