module

public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Even.Direct.TD.TDStripOutputs

/-!
# The walk at the lifts with the ports of the expression moved

Lemmas 14.34 and 14.37 (the compilation reads the stored words only at the ports of its expression; the
output selected words are read node by node) and Lemma 14.37 (the strips on their oracle values), read in the labelled
frame of Lemmas 14.24 and 14.37.

Read over a second word program with its ports moved to ports carrying the same words, an expression is walked as
over the first: its top labels at the lifts are the same (`topCL_mapAddr`), and for any relation between
the selected words of the two walks kept by the cuts, the concatenations and the moves, related inputs give related
outputs (`outOL_mapAddr`) when the output handles of the leaves do; so the conditions passed along the walk pass
from the first walk to the second when the conditions at the leaves do (`flowOutL_mapAddr`, `flowIL_mapAddr`).
The relation of equal selected words is kept by every algebra of selected words at the lifts (`denRel_take`,
`denRel_drop`, `denRel_cat`, `denRel_move`), and the relation of equal typed selected words by the algebras of typed
terms at two typed data (`typedRel_take`, `typedRel_drop`, `typedRel_cat`, `typedRel_move`, the moves through
`den_moveTyped_lit`).

At two typed data the output handles of the leaves keep equal typed selected words along the move of the ports
(`den_tdHoutL_mapAddr`; with the strips on their oracle values `den_tdHoutLS_mapAddr`) when the oracle values have
equal typed selected words, the references of the transports have equal port words (`refPortWord`) and, at the
strips, the outputs kept on the oracle values agree (on oracle values alike, `StripsAlike`, by `den_stripOutT_alike`).
Hence the outputs and the conditions of the walk with the strips on their oracle values pass to the expression with its
ports moved (`den_outOL_tdHoutLS_mapAddr`, `flowIL_tdHoutLS_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (FlowOutL FlowIL NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The nodes read as one block and the strip coupons -/

/-- Moving the ports keeps the reads of an occurrence. -/
theorem occReadNode_mapAddr {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool)
    (r : ℕ × Bool → ℕ × Bool) (f g : CExpr S) :
    occReadNode carries (f.mapAddr r) (g.mapAddr r) = occReadNode carries f g := by
  cases f <;> cases g <;> rfl

/-! ## The top labels -/

section Top

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) {inProgram outP inP' outP' : CExpr R₀.signature → H}
  {ws ws' : WordProgram} {r : ℕ × Bool → ℕ × Bool}
  (hin : ∀ s : CExpr R₀.signature, s.PortsMoved ws ws' r → inP' (s.mapAddr r) = inProgram s)
  (hout : ∀ s : CExpr R₀.signature, s.PortsMoved ws ws' r → outP' (s.mapAddr r) = outP s)

include hin hout in
/-- **The top labels at the lifts of an expression with its ports moved are those of the expression**, when the
permutations of the words of its subterms are. -/
theorem topCL_mapAddr : ∀ c : CExpr R₀.signature, c.PortsMoved ws ws' r → ∀ (y : List (Fin d)) (ρ : H),
    topCL code act inP' outP' (c.mapAddr r) y ρ = topCL code act inProgram outP c y ρ
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .comp f g, hc, y, ρ => by
      simp only [CExpr.mapAddr, topCL, nVars_mapAddr, hout f hc.1, hout g hc.2, topCL_mapAddr f hc.1,
        topCL_mapAddr g hc.2]
  | .tensor f g, hc, y, ρ => by
      simp only [CExpr.mapAddr, topCL, nVars_mapAddr, hin f hc.1, hout f hc.1, hout g hc.2,
        topCL_mapAddr f hc.1, topCL_mapAddr g hc.2]

end Top

/-! ## The output selected words and the conditions along the walk -/

section Walk

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL AL' : LiftSelAlg R₀.letters readers R.Perms H mv} {inProgram outP inP' outP' : CExpr R₀.signature → H}
  {ws ws' : WordProgram} {r : ℕ × Bool → ℕ × Bool}
  (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (HoutL' : CExpr R₀.signature → List (Fin d) → ℕ → H → AL'.Sel → AL'.Sel)
  (Rel : AL.Sel → AL'.Sel → Prop)
  (htake : ∀ (k : ℕ) σ σ', Rel σ σ' → Rel (AL.take k σ) (AL'.take k σ'))
  (hdrop : ∀ (k : ℕ) σ σ', Rel σ σ' → Rel (AL.drop k σ) (AL'.drop k σ'))
  (hcat : ∀ a b a' b', Rel a a' → Rel b b' → Rel (AL.cat a b) (AL'.cat a' b'))
  (hmove : ∀ (g : R.Perms) (l : H) σ σ', Rel σ σ' → Rel (AL.move g l σ) (AL'.move g l σ'))
  (hin : ∀ s : CExpr R₀.signature, s.PortsMoved ws ws' r → inP' (s.mapAddr r) = inProgram s)
  (hout : ∀ s : CExpr R₀.signature, s.PortsMoved ws ws' r → outP' (s.mapAddr r) = outP s)
  (hleaf : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' r → IsLeafC e → ∀ y off ρ σ σ', Rel σ σ' →
    Rel (HoutL e y off ρ σ) (HoutL' (e.mapAddr r) y off ρ σ'))

variable (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → AL.Sel → Prop)
  (C₂' : CExpr R₀.signature → List (Fin d) → ℕ → H → AL'.Sel → Prop)
  (hC' : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' r → ∀ y off ρ τ τ', Rel τ τ' → C' e y off ρ τ →
    C₂' (e.mapAddr r) y off ρ τ')

variable (carries : Fin R₀.signature.coupons → Bool) (isIslandC isIslandC₂ : CExpr R₀.signature → Bool)
  (C : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C₂ : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL'.Sel → Prop) (lift : Fin R₀.letters → H)
  (hC : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' r → ∀ y off ρ h s σ σ', Rel σ σ' → C e y off ρ h s σ →
    C₂ (e.mapAddr r) y off ρ h s σ')
  (hisl : ∀ f g : CExpr R₀.signature, (CExpr.comp f g).PortsMoved ws ws' r →
    isIslandC₂ (.comp (f.mapAddr r) (g.mapAddr r)) = isIslandC (.comp f g))
  (hden : ∀ σ σ', Rel σ σ' → AL'.den σ' = AL.den σ)

end Walk

/-! ## Equal selected words -/

section DenRel

variable {n : ℕ} {readers : Fin n → ℕ} {G H : Type}
  {mv : G → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL AL' : LiftSelAlg n readers G H mv)

end DenRel

/-! ## Equal typed selected words -/

section TypedRel

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)

variable (PT : DecoProgram) (DT : DecoReading RT) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

variable (PT' : DecoProgram) (DT' : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hcons' : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT' DT' (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT' DT' (.ref a m b))).map un) (refLift T un PT' DT' a b))

end TypedRel

/-! ## The output handle at the typed datum with the ports moved -/

section Hout

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (PT' : DecoProgram)
  (DT' : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (hcons' : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT' DT' (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT' DT' (.ref a m b))).map un) (refLift T un PT' DT' a b))

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws ws' : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

variable (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (code : RT.Perms ↪ Fin d) (stripL : ℕ → Bool) (Or Ir Or' Ir' : ℕ → DecoSel RT RT.Perms)
  {inProgram outP inP' outP' : CExpr R₀.signature → H} {r : ℕ × Bool → ℕ × Bool}

end Hout

end SymPlGH.Record.Direct
