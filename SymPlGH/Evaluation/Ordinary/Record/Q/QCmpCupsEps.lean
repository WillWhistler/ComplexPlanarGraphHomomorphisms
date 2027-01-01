module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpLabelData
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cups at the sector of the letter leg and the local matrices of the indexed codes

Lemma 17.27 (the cup of `A`: the coproduct of a unit), Section 17 (Clifford summands: the sector `ε` of the tag of a
coordinate of `A` at its labels), Lemma 17.27 (on the corners of `A` the sign `(-1)^{σ c}` of the corner twist) and
Lemma 17.27.

The relaxed cup of a letter with the sign `(-1)^{ε c}` of the sector `ε` of the coordinate of its letter leg
(`qRelCupS`, the relaxed cup times `diag((-1)^{ε c})`) is the sum over the sector `g` of the cups at the sector
(`qRelCupε`, `qRelCupS_split`), and each of these is the sum over the twist of the Kronecker products of the matrix
parts at the sector (`qRelM₀ε`) and the bit parts of the cup at the sector (`qRelBtε`). At the sector `0` everywhere it
is the relaxed cup (`qRelCupS_zero`).

The codes carry an index: a coded coupon the index of its forgotten atom, the cup of a letter a sector `g : Fin 2`
(`qCodeIdx`). When the blocks of the atoms are the sums of the blocks of their indexed atoms and the cups the sums of
the cups at the sectors, the local matrix of every code is the sum of the local matrices of its indexed codes
(`qMatUE`, `qMatU_sumE`); these are the sums over the twist of the Kronecker products of their local matrix parts and
bit parts (`qM₀CE`, `qBtCE`, `qMatUE_split`), which gives the data of an exterior label of every closed expression of
indexed codes (`qLabelDataCodesE`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

section CastSum

variable {n : ℕ} {Λ : Type} {dim : Fin n → ℕ} {K : Type} [CommRing K] {ιs : Type} [Fintype ιs]

end CastSum

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Complexity SymPlGH.Complexity.Structured

section CupsEps

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) [NeZero T.letters]
  {J₀ : Type} {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ}
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (μ : Fin T.letters → ℕ) {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd) {K : Type} [Field K]

open Classical in
/-- **The matrix parts of the cup of a letter at the sector `g` over the twist**: the pairing of the strands of the
letter leg with the reversed inverse strands of the dual leg, on the strand coordinates of the letter leg whose sector
`rdS` is the twist and whose sector `εS` at the labels is `g`. -/
def qRelM₀ε (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
    (x : CompiledLetter N) (l m : J₀) (g τ : Fin 2) :
    Matrix (WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters))) K :=
  fun y _ => if rdS (ρ.letter x) y.2.1 = τ ∧ εS (ρ.letter x) m l y.2.1 = g ∧ y.1 = relPartner ρ hsd crd x y.2.1
    then 1 else 0

/-- **The bit parts of the cup of a letter at the sector `g` over the twist**: the equal bits with the sign
`(-1)^{g c}` of the bit, at both twists. -/
def qRelBtε (x : CompiledLetter N) (g : Fin 2) (_ : Fin 2) :
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin T.letters))) K :=
  qCupBitε ρ (μ := μ) (K := K) x g

/-- **The cup of a letter at the sector `g`**: the sum over the twist of the Kronecker products of its matrix parts and
bit parts at the sector. -/
def qRelCupε (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
    (x : CompiledLetter N) (l m : J₀) (g : Fin 2) :
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin T.letters))) K :=
  ∑ τ, krW spS (qRelM₀ε ρ hsd crd (K := K) rdS εS x l m g τ) (qRelBtε ρ μ (K := K) x g τ)

/-- The relaxed cup with signs splits by the bit of the letter leg. -/
theorem qRelCupε_split (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
    (x : CompiledLetter N) (l m : J₀) (g : Fin 2) :
    qRelCupε ρ hsd μ spS crd (K := K) rdS εS x l m g =
      ∑ τ, krW spS (qRelM₀ε ρ hsd crd (K := K) rdS εS x l m g τ) (qRelBtε ρ μ (K := K) x g τ) := rfl

open Classical in
/-- **The signed relaxed cup of a letter** (Lemma 17.27 rule 1): the relaxed cup times `diag((-1)^{ε c})`, with the
sector `ε` (`εS` at the labels) of the strand coordinate of the letter leg and the bit `c` of the letter leg. -/
def qRelCupS (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2) (x : CompiledLetter N) (l m : J₀) :
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin T.letters))) K :=
  fun j _ => if (spS _ j.1).1 = relPartner ρ hsd crd x (spS _ j.2.1).1 ∧ (spS _ j.1).2.val = (spS _ j.2.1).2.val then
    (if εS (ρ.letter x) m l (spS _ j.2.1).1 = 1 ∧ (spS _ j.2.1).2.val = 1 then -1 else 1) else 0

end CupsEps

section IndexedCodes

variable {N : ℕ} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (E : RefAtom (withReaders Tb.signature) → Type)

/-- **The index of a code at its tag references**: a coded coupon carries the index of its forgotten atom, the cup of a
letter a sector. -/
def qIdxE (rs : TagRefsL (1 + 2 * N)) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) : Type :=
  Fin.addCases (motive := fun _ => Type) (fun k => E (k, rs.1)) (fun _ => Fin 2) i

/-- **The index of a code.** -/
abbrev qCodeIdx (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) : Type := qIdxE E o.2.2 o.2.1

/-- The index type of a coupon code is `E (k, rs.1)`. -/
theorem qIdxE_coupon (rs : TagRefsL (1 + 2 * N)) (k : Fin (withReaders Tb.signature).coupons) :
    qIdxE E rs (Fin.castAdd Tb.letters k) = E (k, rs.1) := by
  unfold qIdxE; exact Fin.addCases_left k

/-- The index type of a cup code is `Fin 2`. -/
theorem qIdxE_cup (rs : TagRefsL (1 + 2 * N)) (a' : Fin Tb.letters) :
    qIdxE E rs (Fin.natAdd (withReaders Tb.signature).coupons a') = Fin 2 := by
  unfold qIdxE; exact Fin.addCases_right a'

/-- `qIdxE E rs i` is finite. -/
instance qIdxE.instFintype [∀ a, Fintype (E a)] (rs : TagRefsL (1 + 2 * N))
    (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) : Fintype (qIdxE E rs i) :=
  Fin.addCases (motive := fun i => Fintype (qIdxE E rs i))
    (fun k => Fintype.ofEquiv (E (k, rs.1)) (Equiv.cast (qIdxE_coupon E rs k).symm))
    (fun a' => Fintype.ofEquiv (Fin 2) (Equiv.cast (qIdxE_cup E rs a').symm)) i

/-- Equality on `qIdxE E rs i` is decidable. -/
instance qIdxE.instDecidableEq [∀ a, DecidableEq (E a)] (rs : TagRefsL (1 + 2 * N))
    (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) : DecidableEq (qIdxE E rs i) :=
  Fin.addCases (motive := fun i => DecidableEq (qIdxE E rs i))
    (fun k => (Equiv.cast (qIdxE_coupon E rs k)).decidableEq)
    (fun a' => (Equiv.cast (qIdxE_cup E rs a')).decidableEq) i

end IndexedCodes

section Indexed

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {K : Type} [CommRing K] {kt : ℕ}
  {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]

/-- **The local matrix of an unreflected indexed code** for blocks `Fc` of the indexed forgotten atoms and cups `Fu` of
the letters at the sectors: for a coded coupon the block of its indexed forgotten atom at the label path of its label
references and the path the law propagates it to (zero where the law rejects it), for the cup of a letter its cup at
the sector there. -/
def qLocGenE {dd : Fin Tb.letters → ℕ}
    (Fc : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
      Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
      Matrix (WordIdx dd ((withReaders Tb.signature).output pa.1.1))
        (WordIdx dd ((withReaders Tb.signature).input pa.1.1)) K)
    (Fu : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
      Matrix (WordIdx dd [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dd ([] : List (Fin Tb.letters))) K)
    (a b : Fin kt → Fin D) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) :
    qIdxE E rs i → Matrix (WordIdx dd (qCodeWords ρ (false, i)).2) (WordIdx dd (qCodeWords ρ (false, i)).1) K :=
  Fin.addCases (motive := fun i => qIdxE E rs i →
      Matrix (WordIdx dd (qCodeWords ρ (false, i)).2) (WordIdx dd (qCodeWords ρ (false, i)).1) K)
    (fun k s => castMatW (qWords_coupon_inp ρ k) (qWords_coupon_out ρ k)
      (optBlk (fibreLawP lineR (tagSteps tagTr) ρ roleOf
          (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) (k, rs.1)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))))
        (Fc (cond rs.1.1.1 b a) ⟨(k, rs.1), cast (qIdxE_coupon E rs k) s⟩
            (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
              (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))))))
    (fun a' g => castMatW (qWords_cup_inp ρ a') (qWords_cup_out ρ a')
      (qCupBase ρ (fun x l m => Fu x l m (cast (qIdxE_cup E rs a') g)) a'
        (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))))
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))))) i

variable {dQ : Fin Tb.letters → ℕ}
  (BE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output pa.1.1))
      (WordIdx dQ ((withReaders Tb.signature).input pa.1.1)) K)
  (cupE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)
  (σ : K →+* K)

/-- **The local matrices of the indexed codes** at an exterior label and two tuples: the reflected codes have the
conjugate transposed local matrices. -/
def qMatUE (a b : Fin kt → Fin D) (x : J₀) :
    ∀ p : Σ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), qCodeIdx E o,
      Matrix (WordIdx dQ (qOutQ ρ p.1)) (WordIdx dQ (qInpQ ρ p.1)) K
  | ⟨(false, i, rs), s⟩ => qLocGenE ρ roleOf tagTr lineR BE cupE a b x i rs s
  | ⟨(true, i, rs), s⟩ => (qLocGenE ρ roleOf tagTr lineR BE cupE a b x i rs s)ᵀ.map σ

variable (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)
  (hBf : ∀ t a p q, Bf t a p q = ∑ e, BE t ⟨a, e⟩ p q)
  (hcup : ∀ x l m, cupQ x l m = ∑ g, cupE x l m g)

variable {sdT : ℕ} (sc : Fin Tb.letters → ℕ) {μ : Fin Tb.letters → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (strandDim (d := sdT) sc x) × Fin (μ x))
  (M₀E : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output pa.1.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input pa.1.1)) K)
  (BsE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output pa.1.1)) (WordIdx μ ((withReaders Tb.signature).input pa.1.1))
      K)
  (hBE : ∀ t pa p q, BE t pa p q = ∑ τ, krW spS (M₀E t pa p q τ) (BsE t pa p q τ))
  (cM₀E : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) K)
  (cBsE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) K)
  (hcupE : ∀ x l m g, cupE x l m g = ∑ τ, krW spS (cM₀E x l m g τ) (cBsE x l m g τ))

include hBE hcupE in
/-- The local generator with signs splits by sector. -/
theorem qLocGenE_split (a b : Fin kt → Fin D) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) (s : qIdxE E rs i) :
    qLocGenE ρ roleOf tagTr lineR BE cupE a b x i rs s =
      ∑ τ, krW spS
        (qLocGenE ρ roleOf tagTr lineR (fun t pa p q => M₀E t pa p q τ) (fun x l m g => cM₀E x l m g τ) a b x i rs s)
        (qLocGenE ρ roleOf tagTr lineR (fun t pa p q => BsE t pa p q τ) (fun x l m g => cBsE x l m g τ) a b x i rs s)
        := by
  induction i using Fin.addCases with
  | left k =>
    simp only [qLocGenE, Fin.addCases_left]
    rw [← castMatW_sum_krW]
    congr 1
    unfold optBlk
    split
    · next q _ => exact hBE (cond rs.1.1.1 b a) ⟨(k, rs.1), cast (qIdxE_coupon E rs k) s⟩ _ q
    · exact (sum_krW_zero spS).symm
  | right a' =>
    simp only [qLocGenE, Fin.addCases_right]
    rw [← castMatW_sum_krW]
    congr 1
    exact qCupBase_split ρ (fun x l m => cupE x l m (cast (qIdxE_cup E rs a') s)) sc spS
      (fun x l m => cM₀E x l m (cast (qIdxE_cup E rs a') s)) (fun x l m => cBsE x l m (cast (qIdxE_cup E rs a') s))
      (fun x l m => hcupE x l m _) a' _ _

/-- **The local matrix parts of the indexed codes**: those of the indexed forgotten atoms and of the cups at the
sectors at the label paths of their label references, conjugate transposed for the reflected codes. -/
def qM₀CE (a b : Fin kt → Fin D) (x : J₀) :
    ∀ p : Σ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), qCodeIdx E o, Fin 2 →
      Matrix (WordIdx (strandDim (d := sdT) sc) (qOutQ ρ p.1)) (WordIdx (strandDim (d := sdT) sc) (qInpQ ρ p.1)) K
  | ⟨(false, i, rs), s⟩, τ =>
    qLocGenE ρ roleOf tagTr lineR (fun t pa p q => M₀E t pa p q τ) (fun x l m g => cM₀E x l m g τ) a b x i rs s
  | ⟨(true, i, rs), s⟩, τ =>
    (qLocGenE ρ roleOf tagTr lineR (fun t pa p q => M₀E t pa p q τ) (fun x l m g => cM₀E x l m g τ) a b x i rs s)ᵀ.map
      σ

/-- **The local bit parts of the indexed codes.** -/
def qBtCE (a b : Fin kt → Fin D) (x : J₀) :
    ∀ p : Σ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), qCodeIdx E o, Fin 2 →
      Matrix (WordIdx μ (qOutQ ρ p.1)) (WordIdx μ (qInpQ ρ p.1)) K
  | ⟨(false, i, rs), s⟩, τ =>
    qLocGenE ρ roleOf tagTr lineR (fun t pa p q => BsE t pa p q τ) (fun x l m g => cBsE x l m g τ) a b x i rs s
  | ⟨(true, i, rs), s⟩, τ =>
    (qLocGenE ρ roleOf tagTr lineR (fun t pa p q => BsE t pa p q τ) (fun x l m g => cBsE x l m g τ) a b x i rs s)ᵀ.map
      σ

include hBE hcupE in
/-- **The local matrices of the indexed codes are the sums over the twist of the Kronecker products of their local
matrix parts and bit parts.** -/
theorem qMatUE_split (a b : Fin kt → Fin D) (x : J₀)
    (p : Σ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), qCodeIdx E o) :
    qMatUE ρ roleOf tagTr lineR BE cupE σ a b x p =
      ∑ τ, krW spS (qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x p τ)
        (qBtCE ρ roleOf tagTr lineR σ BsE cBsE a b x p τ) := by
  obtain ⟨⟨_ | _, i, rs⟩, s⟩ := p
  · show qLocGenE ρ roleOf tagTr lineR BE cupE a b x i rs s = _
    rw [qLocGenE_split ρ roleOf tagTr lineR BE cupE sc spS M₀E BsE hBE cM₀E cBsE hcupE]
    rfl
  · show (qLocGenE ρ roleOf tagTr lineR BE cupE a b x i rs s)ᵀ.map σ = _
    rw [qLocGenE_split ρ roleOf tagTr lineR BE cupE sc spS M₀E BsE hBE cM₀E cBsE hcupE]
    rw [Matrix.transpose_sum, matrix_map_sum2]
    simp only [krW_conj]
    rfl

end Indexed

section DataE

end DataE

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
