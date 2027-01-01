module

public import SymPlGH.Evaluation.Frames.CodeFamilySorts
public import SymPlGH.Evaluation.Frames.CarrierCoupons
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids

/-!
# Two families of codes with their mixed crossings as one family (Lemmas 13.19 and 15.17)

See Lemma 13.19 (finitely many codes with unitary self and mixed passages, satisfying the braid relations,
with opposite passages inverse and naturality for the products, units and their adjoints) and Lemma 15.17 (the
bundles have actual half-passages through `V` and `V^v`, with the source identification, and actual mutual
symmetries, including with the old codes: the crossings with the old codes are the old passage and its inverse,
the mixed half-braid with an old code being the old naturality).

For a family `F` of codes on the sorts `σ` (the old codes) and a family `G` on the sorts `τ` (the new codes),
the passage of every old code through every new code (`MixedCrossing F G`: unitary, magic in both orders, both
units flipping, and the six half-braids of three codes from the two families) makes the codes of both one family
on `σ ⊕ τ` (`CodeFamily.sum`): the crossing of a new code through an old code is the inverse of the passage of
the old code through it. Its codes of the old sorts are `F` and those of the new sorts are `G`, definitionally
(`restrictSorts_inl_sum`, `restrictSorts_inr_sum`).

A carrier of `F` and a carrier of `G` with the two mixed half-braids are one carrier of the family
(`Carrier.sum`); a reader of a carrier by an old code natural for the passages of the new codes is a reader of
the family (`Reader.extendNew`). The literal exchange is a mixed crossing (`MixedCrossing.literal`); for it the
mixed half-braids of a carrier are the commutation of the passage blocks (`Carrier.sumLiteral`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped Matrix

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- **The passages of the old codes through the new codes** (Lemma 15.17): `mix s t` is the passage of the old
code `s` through the new code `t`, in the convention of `CodeFamily.cross`; its adjoint is the crossing of `t`
through `s`. -/
structure MixedCrossing (F : CodeFamily σ) (G : CodeFamily τ) where
  mix : ∀ s t, Matrix (G.X t × F.X s) (F.X s × G.X t) ℂ
  unitary : ∀ s t, (mix s t)ᴴ * mix s t = 1 ∧ mix s t * (mix s t)ᴴ = 1
  magic : ∀ s t, CheckerboardBlockProjections (mix s t)
  magic_adj : ∀ s t, CheckerboardBlockProjections (mix s t)ᴴ
  unitFlip : ∀ s t (a b : F.X s), passageBlock (mix s t) a b *ᵥ (fun _ : G.X t => (1 : ℂ)) =
    if a = b then (fun _ : G.X t => (1 : ℂ)) else 0
  unitFlip_adj : ∀ s t (a b : G.X t), passageBlock (mix s t)ᴴ a b *ᵥ (fun _ : F.X s => (1 : ℂ)) =
    if a = b then (fun _ : F.X s => (1 : ℂ)) else 0
  /-- Two old codes and a new one. -/
  braid_oon : ∀ s t u, ProbeHalfBraid (F.cross s t) (mix s u) (mix t u)
  braid_ono : ∀ s t u, ProbeHalfBraid (mix s t) (F.cross s u) (mix u t)ᴴ
  braid_noo : ∀ s t u, ProbeHalfBraid (mix t s)ᴴ (mix u s)ᴴ (F.cross t u)
  /-- One old code and two new ones. -/
  braid_onn : ∀ s t u, ProbeHalfBraid (mix s t) (mix s u) (G.cross t u)
  braid_non : ∀ s t u, ProbeHalfBraid (mix t s)ᴴ (G.cross s u) (mix t u)
  braid_nno : ∀ s t u, ProbeHalfBraid (G.cross s t) (mix u s)ᴴ (mix u t)ᴴ

variable {F : CodeFamily σ} {G : CodeFamily τ}

/-- The physical bases of the codes of both families. -/
abbrev sumX (F : CodeFamily σ) (G : CodeFamily τ) : σ ⊕ τ → Type := Sum.elim F.X G.X

/-- Every word space of the sum family is finite. -/
instance sumX_fintype : ∀ x : σ ⊕ τ, Fintype (sumX F G x)
  | Sum.inl s => F.fintype s
  | Sum.inr t => G.fintype t

/-- Every word space of the sum family has decidable equality. -/
instance sumX_decEq : ∀ x : σ ⊕ τ, DecidableEq (sumX F G x)
  | Sum.inl s => F.decEq s
  | Sum.inr t => G.decEq t

/-- The crossings of the codes of both families. -/
def sumCross (F : CodeFamily σ) (G : CodeFamily τ) (C : MixedCrossing F G) :
    ∀ x y : σ ⊕ τ, Matrix (sumX F G y × sumX F G x) (sumX F G x × sumX F G y) ℂ
  | Sum.inl s, Sum.inl t => F.cross s t
  | Sum.inl s, Sum.inr t => C.mix s t
  | Sum.inr t, Sum.inl s => (C.mix s t)ᴴ
  | Sum.inr s, Sum.inr t => G.cross s t

/-- The adjoint of a unitary matrix is unitary. -/
theorem unitary_adj {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℂ}
    (h : Aᴴ * A = 1 ∧ A * Aᴴ = 1) : Aᴴᴴ * Aᴴ = 1 ∧ Aᴴ * Aᴴᴴ = 1 := by
  rw [conjTranspose_conjTranspose]; exact ⟨h.2, h.1⟩

/-- **The old and the new codes as one family** (Lemmas 13.19 and 15.17). -/
def sum (F : CodeFamily σ) (G : CodeFamily τ) (C : MixedCrossing F G) : CodeFamily (σ ⊕ τ) where
  X := sumX F G
  fintype := sumX_fintype
  decEq := sumX_decEq
  cross := sumCross F G C
  unitary
    | Sum.inl s, Sum.inl t => F.unitary s t
    | Sum.inl s, Sum.inr t => C.unitary s t
    | Sum.inr t, Sum.inl s => unitary_adj (C.unitary s t)
    | Sum.inr s, Sum.inr t => G.unitary s t
  magic
    | Sum.inl s, Sum.inl t => F.magic s t
    | Sum.inl s, Sum.inr t => C.magic s t
    | Sum.inr t, Sum.inl s => C.magic_adj s t
    | Sum.inr s, Sum.inr t => G.magic s t
  unitFlip
    | Sum.inl s, Sum.inl t => F.unitFlip s t
    | Sum.inl s, Sum.inr t => C.unitFlip s t
    | Sum.inr t, Sum.inl s => C.unitFlip_adj s t
    | Sum.inr s, Sum.inr t => G.unitFlip s t
  opposite
    | Sum.inl s, Sum.inl t => F.opposite s t
    | Sum.inl _, Sum.inr _ => rfl
    | Sum.inr _, Sum.inl _ => (conjTranspose_conjTranspose _).symm
    | Sum.inr s, Sum.inr t => G.opposite s t
  braid
    | Sum.inl s, Sum.inl t, Sum.inl u => F.braid s t u
    | Sum.inl s, Sum.inl t, Sum.inr u => C.braid_oon s t u
    | Sum.inl s, Sum.inr t, Sum.inl u => C.braid_ono s t u
    | Sum.inr s, Sum.inl t, Sum.inl u => C.braid_noo s t u
    | Sum.inl s, Sum.inr t, Sum.inr u => C.braid_onn s t u
    | Sum.inr s, Sum.inl t, Sum.inr u => C.braid_non s t u
    | Sum.inr s, Sum.inr t, Sum.inl u => C.braid_nno s t u
    | Sum.inr s, Sum.inr t, Sum.inr u => G.braid s t u
  fixesCopy
    | Sum.inl s => F.fixesCopy s
    | Sum.inr t => G.fixesCopy t

variable (C : MixedCrossing F G)

section Carrier

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The passages of the codes of both families through a carrier. -/
def sumPass (P : F.Carrier Y) (Q : G.Carrier Y) :
    ∀ x : σ ⊕ τ, Matrix (Y × sumX F G x) (sumX F G x × Y) ℂ
  | Sum.inl s => P.pass s
  | Sum.inr t => Q.pass t

/-- **A carrier of both families** (Lemma 13.19): a carrier of the old codes and of the new codes whose
passages braid with the mixed crossings. -/
def Carrier.sum (P : F.Carrier Y) (Q : G.Carrier Y)
    (braid_on : ∀ s t, ProbeHalfBraid (C.mix s t) (P.pass s) (Q.pass t))
    (braid_no : ∀ s t, ProbeHalfBraid (C.mix s t)ᴴ (Q.pass t) (P.pass s)) : (F.sum G C).Carrier Y where
  pass := sumPass P Q
  unitary
    | Sum.inl s => P.unitary s
    | Sum.inr t => Q.unitary t
  magic
    | Sum.inl s => P.magic s
    | Sum.inr t => Q.magic t
  braid
    | Sum.inl s, Sum.inl t => P.braid s t
    | Sum.inl s, Sum.inr t => braid_on s t
    | Sum.inr t, Sum.inl s => braid_no s t
    | Sum.inr s, Sum.inr t => Q.braid s t

variable {C}

/-- **A reader by an old code natural for the passages of the new codes is a reader of both families**
(Lemma 13.19, opened points). -/
def Reader.extendNew {P : F.Carrier Y} {Q : G.Carrier Y}
    {braid_on : ∀ s t, ProbeHalfBraid (C.mix s t) (P.pass s) (Q.pass t)}
    {braid_no : ∀ s t, ProbeHalfBraid (C.mix s t)ᴴ (Q.pass t) (P.pass s)} {s : σ} (r : F.Reader P s)
    (natural_new : ∀ (t : τ) (a c : G.X t) (x : F.X s),
      passageBlock (Q.pass t) a c * r.proj x =
        ∑ b, ∑ x', passageBlock (C.mix s t)ᴴ b c x' x • (r.proj x' * passageBlock (Q.pass t) a b)) :
    (F.sum G C).Reader (Carrier.sum C P Q braid_on braid_no) (Sum.inl s) where
  proj := r.proj
  herm := r.herm
  orth := r.orth
  sum := r.sum
  natural
    | Sum.inl t => r.natural t
    | Sum.inr t => natural_new t

end Carrier

section Literal

variable (F G)

/-- **The literal exchange as the mixed crossing.** -/
def MixedCrossing.literal : MixedCrossing F G where
  mix s t := coordinateCodeExchange (D := F.X s) (X := G.X t)
  unitary _ _ := literal_unitary
  magic _ _ := literal_magic
  magic_adj _ _ := by rw [literal_adjoint]; exact literal_magic
  unitFlip _ _ a b := literal_unitFlip a b
  unitFlip_adj _ _ a b := by rw [literal_adjoint]; exact literal_unitFlip a b
  braid_oon _ _ _ := probeHalfBraid_self_literal_literal _
  braid_ono _ _ _ := by rw [literal_adjoint]; exact probeHalfBraid_literal_self_literal _
  braid_noo _ _ _ := by rw [literal_adjoint, literal_adjoint]; exact probeHalfBraid_literal_literal_self _
  braid_onn _ _ _ := probeHalfBraid_literal_literal_self _
  braid_non _ _ _ := by rw [literal_adjoint]; exact probeHalfBraid_literal_self_literal _
  braid_nno _ _ _ := by rw [literal_adjoint, literal_adjoint]; exact probeHalfBraid_self_literal_literal _

variable {F G} {Y : Type} [Fintype Y] [DecidableEq Y]

end Literal

end SymPlGH.Evaluation.Frames.CodeFamily
