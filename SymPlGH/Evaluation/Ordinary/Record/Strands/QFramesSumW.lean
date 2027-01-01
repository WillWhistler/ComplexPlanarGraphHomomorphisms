module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFramesSum
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesW
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Labelled frames of the summed atoms of type Q with the signed pure cups

See Lemma 17.27.

The padded sums over the indices of the blocks of type Q of the indexed atoms, with the signed pure cups of type Q at
a weight of the coordinates of the letter leg, have labelled frames with reflections in the graded frames of the whole
fibre (`QTuplesF.capFramesFSumW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Cups

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin T.letters → ι} (LB : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (Q : QTuplesF C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  (wc : ∀ x : CompiledLetter N, Fin (pdim Φ (someL σ') (ρ.letter x)) → P.K)
  (σ : P.K →+* P.K) (hσ : ∀ z, κ (σ z) = star (κ z))

/-- **Labelled frames with reflections of the padded sums of the indexed atoms and the signed pure cups of type Q in
the graded frames of the whole fibre** (Lemma 17.27; the cup of `A` is the coproduct of a unit): `atomFramesFSum`
and the signed pure cups of type Q at the weight `wc` of the coordinates of the letter leg (`pureCupFramesFW`). -/
def capFramesFSumW (hκσ : ∀ x, κ (σ x) = star (κ x))
    (hform : PureCupFormLW ρ Φ σ' LB κ s hsd (qCrd crd) Q.frames (Q.tupWQ ρ crd wc))
    {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))
    {A : Type} {inp out : A → List (Fin T.letters)} {E : A → Type} [∀ a, Fintype (E a)] (S : Set A) (kt : ℕ)
    (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ) (idx_lt : ∀ a ∈ S, ∀ i, idx a i < kt)
    (Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (Gm : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (G_real : ∀ a, RReal (Gm a)) (dec : ∀ a, LegDecomp Cf (Gm a) (G_real a).mem (Ψ a))
    (hlive : ∀ t : Fin kt → Fin d, ∀ a b c j i,
      (¬ AllLive K₀ live (out a) j ∨ ¬ AllLive K₀ live (inp a) i) →
        kronFam Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a b c j i = 0)
    (ΨE : (Fin kt → Fin d) → ∀ (pa : Σ a, E a) (_ _ : J₀),
      Matrix (WordIdx (liveCoords K₀ live).dim (out pa.1)) (WordIdx (liveCoords K₀ live).dim (inp pa.1)) ℂ)
    (Sq : ∀ t : Fin kt → Fin d,
      QSplitK (liveCoords K₀ live) (inp := fun pa : Σ a, E a => inp pa.1) (out := fun pa => out pa.1) (ΨE t) C)
    (hsumE : ∀ t a b c, ∑ ε, ΨE t ⟨a, ε⟩ b c =
      liveFam K₀ live (kronFam Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a)))) a b c)
    (M₀s : (Fin kt → Fin d) → ∀ pa : Σ a, E a, Path J₀ (inp pa.1) → Path J₀ (out pa.1) → Fin 2 →
      Matrix (WordIdx (fun x => sd ^ s x) (out pa.1)) (WordIdx (fun x => sd ^ s x) (inp pa.1)) P.K)
    (Bs : (Fin kt → Fin d) → ∀ pa : Σ a, E a, Path J₀ (inp pa.1) → Path J₀ (out pa.1) → Fin 2 →
      Matrix (WordIdx C.μx (out pa.1)) (WordIdx C.μx (inp pa.1)) P.K)
    (hB : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, (Bs t pa p q τ).map κ = (Sq t).Bt pa (p 0) (p (Fin.last _)) τ)
    (hM₀ : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, (M₀s t pa p q τ).map κ * wordFrame (Q.W₀ crd) (inp pa.1) p =
        wordFrame (Q.W₀ crd) (out pa.1) q * (Sq t).blk₀ pa p q τ)
    (hM₀R : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, ((M₀s t pa p q τ).map κ)ᴴ * wordFrame (Q.W₀ crd) (out pa.1) q =
        wordFrame (Q.W₀ crd) (inp pa.1) p * ((Sq t).blk₀ pa p q τ)ᴴ)
    (hP : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, (M₀s t pa p q τ).map κ * (wordFrame (Q.W₀ crd) (inp pa.1) p * (wordFrame (Q.W₀ crd) (inp pa.1) p)ᴴ) =
        (M₀s t pa p q τ).map κ)
    (hPR : ∀ t, ∀ pa : Σ a, E a, pa.1 ∈ S → ∀ (p : Path J₀ (inp pa.1)) (q : Path J₀ (out pa.1)), EndsAgree p q →
      ∀ τ, wordFrame (Q.W₀ crd) (out pa.1) q * (wordFrame (Q.W₀ crd) (out pa.1) q)ᴴ * (M₀s t pa p q τ).map κ =
        (M₀s t pa p q τ).map κ) :
    AtomFramesL Φ Cf σ' P κ e (sd := sd * 2) s σ
      (inp := Sum.elim inp fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
      (out := Sum.elim out fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) (sumSet S Set.univ) kt
      (fun t => sumMatL (Q.qPadBlkFSum spS (M₀s t) (Bs t))
        (fun x p q => pureCupMatLW ρ s hsd Q.SpF (qCrd crd) (Q.tupWQ ρ crd wc) x (p 0) (q 1)))
      (Q.Wfull crd) :=
  (Q.atomFramesFSum Cf P κ e σ hκσ crd spS S kt legs idx idx_lt Ψ Gm G_real dec hlive ΨE Sq hsumE M₀s Bs hB hM₀ hM₀R
    hP hPR).sum (Q.pureCupFramesFW ρ Cf LB κ e hsd crd wc σ hσ hform kt)

end QTuplesF

end Cups

end SymPlGH.Evaluation.Ordinary.TypedRecord
