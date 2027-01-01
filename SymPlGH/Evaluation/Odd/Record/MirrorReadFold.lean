module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.MirrorDatum
public import SymPlGH.Even.Direct.Compile.CompileCalculus
public import SymPlGH.Even.Direct.CExprMapSig

/-!
# The read gate of a word subdivision in the datum with mirrors

Section 14 (disk messages through strips), Lemma 13.28 (the datum with mirrors).

An expression read in the datum with mirrors keeps its identities, readers, composites and tensor products and moves its
coupons (`Expr.mapSig`), so the readers of a word (`mapSig_readsOn`), the gate of a word subdivision (`mapSig_gateFold`)
and its read gate (`toMirrors_readFold`) read in the datum with mirrors are those of the gates read in the datum with
mirrors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn castTarget castSource mapSig_readsOn)

section Map

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

/-- Relabelling the signature commutes with transporting the target of an expression. -/
theorem mapSig_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.mapSig f hin hout (castTarget h e) = castTarget h (Expr.mapSig f hin hout e) := by
  subst h
  rfl

end Map

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- The outputs of the gates of a word subdivision do not depend on the datum of their letters. -/
theorem stripOut_withMirrors (Y : List (Fin R.letters)) : ∀ W Q : List (Fin R.letters),
    stripOut (R := R) far dualL nextPort W Q Y = stripOut (R := R.withMirrors) far dualL nextPort W Q Y
  | [], _ => rfl
  | a :: W, Q => by
      simp only [stripOut]
      rw [stripOut_withMirrors Y W (nextPort a Q)]
      rfl

/-- Composition with a middle tensor respects heterogeneous equality of the middle factor. -/
theorem heq_comp_tensorMid {n : ℕ} {S : CouponSignature n} {u v w w' : List (Fin n)} {x y : Fin n}
    (g : Expr S u ([x] ++ (v ++ [y]))) (hw : w = w') (e : Expr S v w) (e' : Expr S v w') (he : HEq e e') :
    HEq (Expr.comp g (Expr.tensor (Expr.id [x]) (Expr.tensor e (Expr.id [y]))))
      (Expr.comp g (Expr.tensor (Expr.id [x]) (Expr.tensor e' (Expr.id [y])))) := by
  subst hw
  cases he
  rfl

/-- **The gate of a word subdivision in the datum with mirrors** is the gate of the gates in the datum with mirrors. -/
theorem mapSig_gateFold (W Q : List (Fin R.letters)) :
    HEq (R.toMirrors (gateFold far dualL nextPort gate W Q))
      (gateFold (R := R.withMirrors) far dualL nextPort (fun a Q => R.toMirrors (gate a Q)) W Q) := by
  induction W generalizing Q with
  | nil => rfl
  | cons a W ih =>
      unfold RecordDatum.toMirrors at ih ⊢
      simp only [gateFold, Expr.mapSig]
      exact heq_comp_tensorMid _ (stripOut_withMirrors far dualL nextPort _ W (nextPort a Q)) _ _ (ih (nextPort a Q))

/-- Relabelling the signature of a target-transported expression is heterogeneously equal to
relabelling the expression. -/
theorem mapSig_castTarget_heq {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) {u v v' : List (Fin n)}
    (h : v = v') (e : Expr S u v) : HEq (Expr.mapSig f hin hout (castTarget h e)) (Expr.mapSig f hin hout e) := by
  subst h
  rfl

/-- Transporting the target of an expression is heterogeneously equal to the expression. -/
theorem castTarget_heq {n : ℕ} {S : CouponSignature n} {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    HEq (castTarget h e) e := by
  subst h
  rfl

/-- **The read gate of a word subdivision in the datum with mirrors** is the read gate of the gates in the datum with
mirrors. -/
theorem toMirrors_readFold (W Q : List (Fin R.letters)) :
    R.toMirrors (readFold far dualL nextPort gate W Q) =
      readFold (R := R.withMirrors) far dualL nextPort (fun a Q => R.toMirrors (gate a Q)) W Q := by
  unfold readFold RecordDatum.toMirrors
  simp only [Expr.mapSig]
  congr 1
  · exact eq_of_heq ((mapSig_castTarget_heq _ _ _ _ _).trans ((mapSig_gateFold far dualL nextPort gate W Q).trans
      (castTarget_heq _ _).symm))
  · congr 1
    · exact mapSig_readsOn _ _ _ _
    · congr 1
      exact mapSig_readsOn _ _ _ _

end SymPlGH.Evaluation.Odd.Record
