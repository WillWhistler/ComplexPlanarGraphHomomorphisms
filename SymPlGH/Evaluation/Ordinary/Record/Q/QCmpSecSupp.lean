module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupIdxValue
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The support of the rotations of a comparison on the sectors read off the cups

See Lemmas 17.27 and 17.26.

The states of the two rotations of the labelled four-copy expression vanish off the coordinates of the letter legs
whose sector at the labels of the walk is the sector read off the cup of the letter (`QCmpSecSupp`); then the
expression has the same value at the indexed codes at the indices read off the codes and at the codes with the signed
relaxed cups (`value_qCmpExpr_idxS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Complexity SymPlGH.Complexity.Structured

section CmpSecSupp

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ}
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (μ : Fin Tb.letters → ℕ) {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd) {K : Type} [Field K]
  (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (hBflag : ∀ t k (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' → Bf t (k, r) = Bf t (k, r'))
  (σ : K →+* K) (hσ : ∀ z, σ (σ z) = z)
  {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  (BE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output pa.1.1))
      (WordIdx dQ ((withReaders Tb.signature).input pa.1.1)) K)
  (hBE : ∀ t (pa : Σ a : RefAtom (withReaders Tb.signature), E a), BE t pa = Bf t pa.1)
  (eC : ∀ (k : Fin (withReaders Tb.signature).coupons) (r : TagRefs), E (k, r))
  (gC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → Fin 2)

open scoped Notation.CupS_CupG_etc

set_option hygiene false in
local notation "ME" => (fun (y : J₀) (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) =>
  qMatUE ρ roleOf tagTr lineR BE (fun x l m g => qRelCupε ρ hsd μ spS crd (K := K) rdS εS x l m g) σ a b y
    ⟨o, qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) y o⟩)

/-- **The states of the rotations of a comparison are supported on the sectors read off the cups**: the states of
the two rotations of the labelled four-copy expression vanish off the coordinates of the letter legs whose sector at
the labels of the walk is the sector read off the cup of the letter. -/
def QCmpSecSupp (a b : Fin kt → Fin D) (y : J₀) (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (r : List (CompiledLetter N))
    (P : RefExprL (withReaders Tb.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter)) : Prop :=
  (∀ z, PExpr.value dQ ((MS) y) (castP rfl
        (by rw [map_qWhichX]; simp : (Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter =
          (qWhichX true Lx).map (fun x => ρ.letter x.1) ++ ((Ux.map Prod.fst).map ρ.letter ++ r.map ρ.letter))
        (qCopyE ρ (fun c => qPrependAtom ((Lx.map Prod.snd).map (whichLabRef false) ++
          bentLabs ((Lx.map Prod.snd).map (whichLabRef true))) (qWhichAtom true c)) (qPrependWhich_fst _ true) P))
        z () ≠ 0 →
      SelI (fun x => ρ.letter x.1) (QSecSel ρ tagTr lineR μ spS εS gC a b y ((Lx.map Prod.snd).map (whichLabRef false))
        (wiresEquiv (Λ := J₀) (tagSteps tagTr) (codeTrOf lineR)
          (((Lx.map Prod.snd).map (whichLabRef false) ++ bentLabs ((Lx.map Prod.snd).map (whichLabRef true))).map
            (refLab (List.ofFn a, List.ofFn b))))
        (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))) (qWhichX true Lx))
        (qWhichX true Lx) ((Ux.map Prod.fst).map ρ.letter ++ r.map ρ.letter) z) ∧
  (∀ z, PExpr.value dQ ((MS) y) (castP rfl
        (by rw [map_qWhichX]; simp : (Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter =
          (qWhichX true (Lx ++ Ux)).map (fun x => ρ.letter x.1) ++ r.map ρ.letter)
        (qCopyE ρ (fun c => qPrependAtom ((Lx.map Prod.snd).map (whichLabRef false) ++
          (Ux.map Prod.snd).map (whichLabRef true) ++
          bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (whichLabRef true))) (qWhichAtom true c))
          (qPrependWhich_fst _ true) P))
        z () ≠ 0 →
      SelI (fun x => ρ.letter x.1) (QSecSel ρ tagTr lineR μ spS εS gC a b y
        ((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true))
        (wiresEquiv (Λ := J₀) (tagSteps tagTr) (codeTrOf lineR)
          (((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true) ++
            bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (whichLabRef true))).map
            (refLab (List.ofFn a, List.ofFn b))))
        (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))) (qWhichX true (Lx ++ Ux)))
        (qWhichX true (Lx ++ Ux)) (r.map ρ.letter) z)

include hBE hBflag hσ in
/-- **The labelled four-copy expression has the same value at the indexed codes at the indices read off the codes
and at the codes with the signed relaxed cups** when the states of its rotations are supported on the sectors read off
the cups (`QCmpSecSupp`). -/
theorem value_qCmpExpr_idxS (a b : Fin kt → Fin D) (y : J₀) (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (r : List (CompiledLetter N))
    (P : RefExprL (withReaders Tb.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter))
    (h : QCmpSecSupp ρ roleOf tagTr lineR hsd μ spS crd εS Bf hsupp σ gC a b y Lx Ux r P) :
    PExpr.value dQ ((ME) y) (qCmpExpr ρ Lx Ux r P) = PExpr.value dQ ((MS) y) (qCmpExpr ρ Lx Ux r P) :=
  value_qCmpExpr_idx ρ roleOf tagTr lineR hsd μ spS crd rdS εS Bf hsupp hBflag σ hσ BE hBE eC gC a b y Lx Ux r P
    h.1 h.2

end CmpSecSupp

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
