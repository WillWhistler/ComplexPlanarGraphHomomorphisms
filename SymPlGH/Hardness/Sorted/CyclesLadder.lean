module

public import SymPlGH.Hardness.Sorted.CyclesQP

/-!
# (Lemma 27.13): frame drawings as ladders

Lemma 27.13: all other legs can be extended by identities at
each step, so an arbitrary finite sequence is plane in successive collars
of the disc. A sequence of operations (`LOp`), each on the bits of one
group: `D_w(s)` on one leg, or `I + t X_i X_j` on two adjacent legs. Its
Walsh-side action from the vacuum (`ladderFn`) is the tied product of the
one-bit signatures obtained by applying the same operations group by
group (`ladderFn_eq_tiedProd`), and these are realizable
(`ladderSig_realizable`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open scoped Classical symmDiff

variable {e : ℕ} {G : Type} {group : Fin e → G} {n : ℕ}

/-- One operation of a frame drawing on the bits of one group. -/
inductive LOp (n : ℕ) (G : Type)
  | d (w : Fin n) (s : ℂ) (g : G)
  | p (i j : Fin n) (t : ℂ) (g : G)

namespace LOp

/-- The group an operation acts on. -/
def grp : LOp n G → G
  | d _ _ g => g
  | p _ _ _ g => g

/-- The pair operations are on adjacent legs. -/
def Adj : LOp n G → Prop
  | d _ _ _ => True
  | p i j _ _ => i.val + 1 = j.val

/-- The one-bit action. -/
def oneBit : LOp n G → (Finset (Fin n) → ℂ) → Finset (Fin n) → ℂ
  | d w s _ => dOp w s
  | p i j t _ => pOp i j t

/-- The Walsh-side action on functions of `n` labels. -/
def act (group : Fin e → G) : LOp n G → ((Fin n → Cube e) → ℂ) → (Fin n → Cube e) → ℂ
  | d w s g, Φ => fun β => (∏ b, if group b = g ∧ β w b = true then s else 1) * Φ β
  | p i j t g, Φ => fun β => ∑ c : Cube e, tiedWeight group (flipWeight g t) c *
      Φ (fun k => if k = i ∨ k = j then cadd (β k) c else β k)

end LOp

/-- The one-bit signature of each group. -/
def ladderSig (ops : List (LOp n G)) (g : G) : Finset (Fin n) → ℂ :=
  ops.foldl (fun F op => if op.grp = g then op.oneBit F else F) vac

end SymPlGH.Hardness.Sorted.Cycles
