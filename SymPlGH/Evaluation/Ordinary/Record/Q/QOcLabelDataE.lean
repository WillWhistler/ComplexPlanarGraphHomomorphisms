module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpCupsEps

/-!
# The data of an exterior label of an expression over atoms carrying codes at indices of the codes

Lemma 17.27 (Clifford summands: the sector `ε` of the tag of a coordinate of `A` at its labels) and Lemma 17.27
(Clifford summands: the tags and labels, hence the sectors, are fixed before the bits are summed).

An expression over atoms that carry codes, each with an index of its code (`idx`), with the words of every atom those
of its code and its local matrix that of its indexed code (`qMatUE`), has the data of an exterior label at the local
matrix parts and bit parts of the indexed codes (`qLabelDataOcE`: `qM₀CE`, `qBtCE` at the indices), from the same
conditions on these parts as an expression of indexed codes.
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

section DataOcE


variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ} {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  {dQ : Fin Tb.letters → ℕ}
  (BE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output pa.1.1))
      (WordIdx dQ ((withReaders Tb.signature).input pa.1.1)) L.K)
  (cupE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) L.K)
  (σ : L.K →+* L.K)
  {sdT : ℕ} (sc : Fin Tb.letters → ℕ) {μ : Fin Tb.letters → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (strandDim (d := sdT) sc x) × Fin (μ x))
  (M₀E : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output pa.1.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input pa.1.1)) L.K)
  (BsE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output pa.1.1)) (WordIdx μ ((withReaders Tb.signature).input pa.1.1))
      L.K)
  (hBE : ∀ t pa p q, BE t pa p q = ∑ τ, krW spS (M₀E t pa p q τ) (BsE t pa p q τ))
  (cM₀E : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) L.K)
  (cBsE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) L.K)
  (hcupE : ∀ x l m g, cupE x l m g = ∑ τ, krW spS (cM₀E x l m g τ) (cBsE x l m g τ))
  {m R nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m) [NeZero sdT] (par : Fin sdT → ZMod 2)
  (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (tabP : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (nb : Fin Tb.letters → ℕ)
  (atomQ : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) →
    List (RefEntryL m R ((withReaders Tb.signature).coupons + Tb.letters) (1 + 2 * N) × Bool))
  (tq : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → QLocal)
  (offF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → List (Option (Fin 2)))
  (pinF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → Option (Fin 2))
  (χF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → List (ZMod 2)) (ι : L.K)

include hBE hcupE in
open Classical in
/-- **The data of an exterior label of a closed expression over atoms carrying codes at indices of their codes**
(Lemma 17.27 Q): when the words of every atom are those of its code (`hi`, `ho`) and its local matrix is that
of its code at its index (`hm`), the data of the exterior label at the local matrix parts and bit parts of the indexed
codes (`qM₀CE`, `qBtCE`), from the bit coordinates, the sector reads with the sector law, the fixed twists with their
law, the local forms of the bit parts, the data of the closed paths with an occurrence fixing the twist on every open
path, and the ribbon form and homogeneity of the coded atoms. -/
def qLabelDataOcE (a b : Fin kt → Fin D) (x : J₀) (j : Fin nJ) (z : List (Fin D) × List (Fin D)) {A : Type}
    {inp out : A → List (Fin Tb.letters)}
    (ocOf : A → QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (idx : ∀ c, qCodeIdx E (ocOf c))
    (hi : inp = fun c => qInpQ ρ (ocOf c)) (ho : out = fun c => qOutQ ρ (ocOf c))
    (e : PExpr A inp out [] []) (mat : ∀ c, Matrix (WordIdx dQ (out c)) (WordIdx dQ (inp c)) L.K)
    (hm : ∀ c, HEq (mat c) (qMatUE ρ roleOf tagTr lineR BE cupE σ a b x ⟨ocOf c, idx c⟩))
    (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
    (rd : ∀ x, Fin (strandDim (d := sdT) sc x) → Fin (nb x) → Fin 2)
    (offL : AtomsOf e → List (Option (Fin 2)))
    (hoff : ∀ o : AtomsOf e, offF (ocOf o.1) = offL o)
    (hlaw : SecLaw nb rd offL fun o : AtomsOf e =>
      qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨ocOf o.1, idx o.1⟩)
    (hB : ∀ o : AtomsOf e, QLocalForm nb bx ι (qBtCE ρ roleOf tagTr lineR σ BsE cBsE a b x ⟨ocOf o.1, idx o.1⟩)
      (tq (ocOf o.1)))
    (Xd : QXPathData nb (PExpr.liftAtoms e) offL (qBitTableOf tq fun o : AtomsOf e => ocOf o.1)
      (fun k => χF (ocOf (PExpr.atomOf (PExpr.liftAtoms e) k).1)))
    (pinL : AtomsOf e → Option (Fin 2))
    (hpin : ∀ o : AtomsOf e, pinF (ocOf o.1) = pinL o)
    (hpl : PinLaw pinL fun o : AtomsOf e => qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨ocOf o.1, idx o.1⟩)
    (hopen : ∀ p, ¬ Xd.closed p → ∃ k f, xPathOf nb (PExpr.liftAtoms e) offL k = p ∧
      pinL (PExpr.atomOf (PExpr.liftAtoms e) k) = some f)
    (hR : AtomForm par sc
      (fun aw => ∑ τ, qWeight ι aw.2 τ • qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨ocOf aw.1.1, idx aw.1.1⟩ τ)
      (qAtomProg (fun o : AtomsOf e => atomQ (ocOf o.1)) (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter Tab))
    (hH : ∀ o : AtomsOf e, ∀ (c : Fin 4), ∀ tb ∈ atomQ (ocOf o.1),
      MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter [c]
        (tb.1, (tb.2, 0))))) :
    QLabelData nb codeLetter L par Tab tabP sc (fun c => atomQ (ocOf c)) ocOf tq offF pinF χF ι j z e mat := by
  subst hi ho
  exact
    { μ := μ
      bx := bx
      sp := spS
      M₀ := fun o => qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨ocOf o.1, idx o.1⟩
      Bt := fun o => qBtCE ρ roleOf tagTr lineR σ BsE cBsE a b x ⟨ocOf o.1, idx o.1⟩
      hmat := fun o => (eq_of_heq (hm o.1)).trans
        (qMatUE_split ρ roleOf tagTr lineR BE cupE σ sc spS M₀E BsE hBE cM₀E cBsE hcupE a b x ⟨ocOf o.1, idx o.1⟩)
      rd := rd
      offL := offL
      hoff := hoff
      hlaw := hlaw
      hB := hB
      Xd := Xd
      pinL := pinL
      hpin := hpin
      hpl := hpl
      hopen := hopen
      hR := hR
      hH := hH }

end DataOcE

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
