module

public import SymPlGH.Decision.Bounded.Enum

/-!
# The size of a value of a code type is primitive recursive

Theorem 45.2. The size `tyNorm τ` of a value of
a code type is primitive recursive (`tyNorm_primrec`). So the largest size over a computed finite list of values is
computable, as in the size bounds of the branches.
-/

@[expose] public section

namespace SymPlGH.Decision.Bounded

open SymPlGH.Algorithm.Language

/-- The function `Int.natAbs` is primitive recursive. -/
alias intNatAbs_primrec' := SymPlGH.Decision.intNatAbs_primrec

/-- **The size of a value of a code type is primitive recursive.** -/
theorem tyNorm_primrec : ∀ τ : Ty, Primrec (tyNorm τ)
  | .nat => Primrec.id
  | .bool => Primrec.const 0
  | .int => intNatAbs_primrec'
  | .unit => Primrec.const 0
  | .prod a b => Primrec.nat_add.comp ((tyNorm_primrec a).comp Primrec.fst) ((tyNorm_primrec b).comp Primrec.snd)
  | .list a => by
      have h := Primrec.list_foldr (f := fun l : (Ty.list a).denote => l) (g := fun _ => (0 : ℕ))
        (h := fun _ (p : a.denote × ℕ) => tyNorm a p.1 + 1 + p.2) Primrec.id (Primrec.const 0)
        (Primrec.nat_add.comp (Primrec.succ.comp ((tyNorm_primrec a).comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd)).to₂
      refine h.of_eq fun l => ?_
      show l.foldr (fun y s => tyNorm a y + 1 + s) 0 = (l.map fun y => tyNorm a y + 1).sum
      induction l with
      | nil => rfl
      | cons y l ih => simp [ih]
  | .option a => by
      have h := Primrec.option_casesOn (o := fun o : (Ty.option a).denote => o) (f := fun _ => (0 : ℕ))
        (g := fun _ (y : a.denote) => tyNorm a y + 1) Primrec.id (Primrec.const 0)
        (Primrec.succ.comp ((tyNorm_primrec a).comp Primrec.snd)).to₂
      refine h.of_eq fun o => ?_
      cases o <;> rfl

end SymPlGH.Decision.Bounded
