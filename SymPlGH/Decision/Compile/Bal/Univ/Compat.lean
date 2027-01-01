module

public import SymPlGH.Decision.Compile.Bal.Univ.Joint

/-!
# Compatible families and spanning prefixes, on flat matrices

Lemma 43.1: the joint calculation and the computation of the list. For a list of ordinary
readings `T i` of the given maps in dimensions `n i`, a family `w i` of flat matrices between two
words is *compatible* when every unitary `u` between two readings of the same
dimension carrying the first reading to the second carries `w i` to `w j` (`FCompat`); the action
of `u` on the coordinates of a word is `u` on `D` and `ū` on `D̄` (`fact`). A list `L` of diagram
token lists is a *spanning prefix* at the words `X → Y` (`PrefixOK p k gs L X Y`) when, for at most
`k` readings in dimensions at most `p`, every compatible family is a combination, with one list of
coefficients, of the families of ordinary values of the listed diagrams (`pv`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile

/-- The value of the diagram with tokens `l` between the words `X`, `Y`, and `0` when it is not a
well-typed diagram between them. -/
def pv (n : ℕ) (gs : GenL) (V : ℕ → FM) (l : List ℕ) (X Y : Word Bool) : FM :=
  match (decT l).bind (ov n gs V) with
  | some (X', Y', F) => if X' = X ∧ Y' = Y then F else 0
  | none => 0

/-- The action of a flat `n × n` matrix `u` on the coordinates of a word: `u` on `D`, `ū` on `D̄`. -/
def fact (n : ℕ) (u : FM) : Word Bool → FM
  | .empty => fid 1
  | .letter true => fbox n n u
  | .letter false => fbox n n fun i j => star (u i j)
  | .tensor X Y => fkron (sz n X) (sz n X) (sz n Y) (sz n Y) (fact n u X) (fact n u Y)

/-- `u` is a unitary `n × n` flat matrix. -/
def FUnitary (n : ℕ) (u : FM) : Prop :=
  Boxed n n u ∧ fmul n n n u (fadj n n u) = fid n ∧ fmul n n n (fadj n n u) u = fid n

/-- The given maps of a reading are flat matrices of the sizes of their words. -/
def TBoxed (n : ℕ) (gs : GenL) (T : ℕ → FM) : Prop :=
  ∀ k < gs.length, gkind gs k = 0 → Boxed (sz n (gtgt gs k)) (sz n (gsrc gs k)) (T k)

/-- `u` carries the reading `T` to the reading `T'` on the given maps. -/
def FCarries (n : ℕ) (gs : GenL) (u : FM) (T T' : ℕ → FM) : Prop :=
  ∀ k < gs.length, gkind gs k = 0 →
    fmul (sz n (gtgt gs k)) (sz n (gtgt gs k)) (sz n (gsrc gs k)) (fact n u (gtgt gs k)) (T k) =
      fmul (sz n (gtgt gs k)) (sz n (gsrc gs k)) (sz n (gsrc gs k)) (T' k) (fact n u (gsrc gs k))

/-- **The compatibility condition** of Lemma 43.1 for a family `w` at the readings `T` in dimensions `ns`. -/
def FCompat {a : ℕ} (ns : Fin a → ℕ) (gs : GenL) (T : Fin a → ℕ → FM) (X Y : Word Bool)
    (w : Fin a → FM) : Prop :=
  ∀ i j, ns i = ns j → ∀ u, FUnitary (ns i) u → FCarries (ns i) gs u (T i) (T j) →
    fmul (sz (ns i) Y) (sz (ns i) Y) (sz (ns i) X) (fact (ns i) u Y) (w i) =
      fmul (sz (ns i) Y) (sz (ns i) X) (sz (ns i) X) (w j) (fact (ns i) u X)

/-- **A spanning prefix** at the words `X → Y`: for at most `k` readings in dimensions at most `p`,
every compatible family is a combination of the families of values of the listed diagrams. -/
def PrefixOK (p k : ℕ) (gs : GenL) (L : List (List ℕ)) (X Y : Word Bool) : Prop :=
  ∀ a ≤ k, ∀ ns : Fin a → ℕ, (∀ i, ns i ≤ p) → ∀ T : Fin a → ℕ → FM, (∀ i, TBoxed (ns i) gs (T i)) →
    ∀ w : Fin a → FM, (∀ i, Boxed (sz (ns i) Y) (sz (ns i) X) (w i)) → FCompat ns gs T X Y w →
      ∃ c : Fin L.length → ℂ, ∀ i,
        w i = ∑ l : Fin L.length, c l • pv (ns i) gs (otab (ns i) gs (T i)) L[l] X Y

end SymPlGH.Decision.Compile.Bal.Univ
