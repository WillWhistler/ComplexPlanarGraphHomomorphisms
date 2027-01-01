module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QOffCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCodesGood

/-!
# The local tables of the bit parts of the codes as a finite cell

See Lemma 17.27.

When the bit part of every forgotten atom has the local form of a table read at the configuration of its references
and the outer labels of its path (`hBs`), the law of an atom accepts its input path according to the configuration
(`hacc`) and the bit parts of the cups have the local forms of their tables (`hcupB`), the bit part of every good code
has the local form of a finite cell (`bitCell`) at its labelled configuration: the table of the atom where the law
accepts the path from the label of the left face and the first two inputs, that table with a row without solutions
where it rejects it (`contraLocal`), and the reflected table for a reflected code (`qLocalForm_qBtC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace LabelProp

/-- **A local table without solutions**: a table with one more row that no list of bits satisfies, keeping its
homogeneous rows and its coefficients. -/
def contraLocal (t : QLocal) : QLocal := (([], true) :: t.1, t.2)

/-- The zero matrix has every local form. -/
theorem qLocalForm_zero {n : ℕ} {μ : Fin n → ℕ} (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
    {K : Type} [CommRing K] (ι : K) {u v : List (Fin n)} (t : QLocal) :
    QLocalForm nb bx ι (fun _ => (0 : Matrix (WordIdx μ v) (WordIdx μ u) K)) (contraLocal t) := by
  intro τ o i
  have h : ¬ LocalRowsOK (contraLocal t) (bitWordList nb bx v o ++ bitWordList nb bx u i) := by
    intro hr
    have := hr _ List.mem_cons_self
    cases hl : bitWordList nb bx v o ++ bitWordList nb bx u i <;>
      simp [hl, listDot, SymPlGH.Core.boolToF2] at this
  simp only [h, ↓reduceIte]
  rfl

/-- Local forms are preserved by casting along equal words. -/
theorem qLocalForm_castMatW {n : ℕ} {μ : Fin n → ℕ} (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
    {K : Type} [CommRing K] (ι : K) {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) K} {t : QLocal} (h : QLocalForm nb bx ι B t) :
    QLocalForm nb bx ι (fun τ => castMatW hu hv (B τ)) t := by
  subst hu; subst hv; exact h

end LabelProp

namespace Ribbon

section Cells

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ} {μ : Fin Tb.letters → ℕ} (nb : Fin Tb.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  (ι : L.K)
  (Bs : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output a.1)) (WordIdx μ ((withReaders Tb.signature).input a.1)) L.K)
  (cBs : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) L.K)
  (σ : L.K →+* L.K)
  (fwd : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → QLocal)
  (acc : ∀ k : Fin (withReaders Tb.signature).coupons, Config D → Path J₀ ((withReaders Tb.signature).input k) → Prop)
  (cupT : Fin Tb.letters → QLocal) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

include hcoup in
/-- Every coupon and reader has at most two inputs. -/
theorem coupon_input_le_two (k : Fin (withReaders Tb.signature).coupons) :
    ((withReaders Tb.signature).input k).length ≤ 2 := by
  induction k using Fin.addCases with
  | left c =>
    have e := ρ.input_eq (roleOf c)
    rw [hcoup c] at e
    rw [withReaders_input_coupon, e, List.length_map]
    exact input_length_le_two (roleOf c)
  | right a =>
    rw [withReaders_input_reader]
    simp

open Classical in
/-- **The forward cell of the bit tables**: for a coupon kind, the table of the atom at the configuration and the
outer labels of the path from the label of the left face and the first two inputs where the law accepts it, that
table with a row without solutions elsewhere; for the cup of a letter its table. -/
def bitFwdCell (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) (τ : Config D) (l : J₀)
    (v₀ v₁ : LabVal D (1 + 2 * N)) : QLocal :=
  Fin.addCases (motive := fun _ => QLocal)
    (fun k => if acc k τ (wiresPath (tagSteps tagTr) (codeTrOf lineR) l
        ([v₀, v₁].take ((withReaders Tb.signature).input k).length)) then
      fwd k τ l (endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length l v₀ v₁)
      else contraLocal (fwd k τ l (endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length l v₀ v₁)))
    cupT i

/-- **The cell of the bit tables**: the forward cell, reflected for a reflected code. -/
def bitCell : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal :=
  qCellOf nb (fun i => (qCodeWords ρ (false, i)).1) (fun i => (qCodeWords ρ (false, i)).2)
    (bitFwdCell tagTr lineR fwd acc cupT)

variable (hBs : ∀ t (a : RefAtom (withReaders Tb.signature)) p q,
    QLocalForm nb bx ι (fun τ => Bs t a p q τ) (fwd a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) (p 0)
      (p (Fin.last ((withReaders Tb.signature).input a.1).length))))
  (hacc : ∀ (t : Fin kt → Fin D) k r p,
    (fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (k, r) p).isSome ↔
    acc k (refConfig (List.ofFn t, List.ofFn t) r) p)
  (hcupB : ∀ a' p q, QLocalForm nb bx ι (fun τ => qCupBase ρ (fun x l m => cBs x l m τ) a' p q) (cupT a'))

end Cells

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
