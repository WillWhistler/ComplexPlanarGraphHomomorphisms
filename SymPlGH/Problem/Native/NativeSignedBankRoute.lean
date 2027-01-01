module

public import SymPlGH.Problem.Native.NativeSignedBankActionLaws
public import SymPlGH.Problem.Native.NativeWordBlockRouting

/-!
# The two finite label maps of a signed word

The second map is the action of the stored mate. The backward
read on an unchanged address uses this map between two
applications of the fixed reflected-label lookup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.NativeOwner

variable {l r c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)
  (number : D.Label ≃ Fin c)

/-- Turn the original carrier while retaining its two signed
bank supports. -/
def mateBankAction (f : Equiv.Perm D.Label) : Equiv.Perm D.Label :=
  let reflect := D.adjointLabel_involutive.toPerm D.adjointLabel
  (reflect.trans f.symm).trans reflect

/-- The mate action conjugates the inverse map by the adjoint label. -/
@[simp] theorem mateBankAction_apply (f : Equiv.Perm D.Label) (a : D.Label) :
    D.mateBankAction f a = D.adjointLabel (f.symm (D.adjointLabel a)) := rfl

/-- The inverse mate action conjugates the map by the adjoint label. -/
@[simp] theorem mateBankAction_symm_apply (f : Equiv.Perm D.Label) (a : D.Label) :
    (D.mateBankAction f).symm a = D.adjointLabel (f (D.adjointLabel a)) := rfl

/-- The mate action is an involution. -/
@[simp] theorem mateBankAction_mate (f : Equiv.Perm D.Label) :
    D.mateBankAction (D.mateBankAction f) = f := by
  apply Equiv.ext
  intro x
  change D.adjointLabel (D.adjointLabel (f (D.adjointLabel (D.adjointLabel x)))) = f x
  exact (D.adjointLabel_adjointLabel _).trans (congrArg f (D.adjointLabel_adjointLabel x))

/-- The mate action fixes the identity. -/
@[simp] theorem mateBankAction_refl : D.mateBankAction (Equiv.refl D.Label) = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  exact D.adjointLabel_involutive x

/-- The packed row retains the forward and turned-word label
maps at a fixed bank numbering. -/
def numberedSignedBankRoute (f : Equiv.Perm D.Label) : WordBlockRoute c :=
  (fun i => some (number (f (number.symm i))),
   fun i => some (number (D.mateBankAction f (number.symm i))))

/-- The signed bank route of the identity permutation is the empty route. -/
@[simp] theorem numberedSignedBankRoute_empty :
    D.numberedSignedBankRoute number (Equiv.refl _) = WordBlockRoute.empty := by
  apply Prod.ext <;> funext i <;>
    simp only [numberedSignedBankRoute,mateBankAction_refl,WordBlockRoute.empty,Equiv.refl_apply,Equiv.apply_symm_apply]

/-- The signed bank route of the mate action of a permutation is the swap of its signed bank route. -/
@[simp] theorem numberedSignedBankRoute_mate (f : Equiv.Perm D.Label) :
    D.numberedSignedBankRoute number (D.mateBankAction f) = (D.numberedSignedBankRoute number f).swap := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [numberedSignedBankRoute,Prod.swap,mateBankAction_mate]

end SymPlGH.TwoSorted.NativeBankShoreData
