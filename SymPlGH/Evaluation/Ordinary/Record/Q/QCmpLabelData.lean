module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The data of an exterior label of an expression of codes at the local matrices of the codes

Lemma 17.27 (**Q**).

When the blocks of the forgotten atoms are sums over the twist of Kronecker products of matrix parts and bit parts
(`hBf`), and so are the cups of the letters (`hcupS`), the local matrices of the codes (`qMatU`) are such sums of the
local matrix parts and bit parts of the codes (`qM₀C`, `qBtC`, `qMatU_split`): for a coded coupon those of its forgotten
atom at the label path of its label references, for the cup of a letter those of the cup, conjugate transposed for the
reflected codes. This gives the data of an exterior label of every closed expression of codes at the local matrices of
the codes from the remaining conditions on these parts (`qLabelDataCodes`). The restricted pure cups of type Q are the
Kronecker products of the pure cups of the matrix parts and the equal bits on the two legs (`qCup_supp_iff`,
`qPureCupR_split`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

section CastKr

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} {K : Type} [CommRing K] {Λ : Type}
  (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- Casting along equal words commutes with sums of split Kronecker products. -/
theorem castMatW_sum_krW {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (A : Fin 2 → Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) K) (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) K) :
    castMatW hu hv (∑ τ, krW sp (A τ) (B τ)) = ∑ τ, krW sp (castMatW hu hv (A τ)) (castMatW hu hv (B τ)) := by
  subst hu; subst hv; rfl

/-- Casting blocks commutes with sums of split Kronecker products. -/
theorem castBlkW_sum_krW {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K)
    (Y : Fin 2 → Path Λ u → Path Λ v → Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) K)
    (Z : Fin 2 → Path Λ u → Path Λ v → Matrix (WordIdx μ v) (WordIdx μ u) K)
    (h : ∀ p q, X p q = ∑ τ, krW sp (Y τ p q) (Z τ p q)) (p : Path Λ u') (q : Path Λ v') :
    castBlkW hu hv X p q = ∑ τ, krW sp (castBlkW hu hv (Y τ) p q) (castBlkW hu hv (Z τ) p q) := by
  subst hu; subst hv; exact h p q

/-- A sum of split Kronecker products of zeros is zero. -/
theorem sum_krW_zero {u v : List (Fin n)} :
    (∑ _τ : Fin 2, krW sp (0 : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) K)
      (0 : Matrix (WordIdx μ v) (WordIdx μ u) K)) = 0 := by
  ext i j
  simp [krW_apply]

/-- Conjugate transposition commutes with the split Kronecker product. -/
theorem krW_conj (σ : K →+* K) {u v : List (Fin n)} (A : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) K)
    (B : Matrix (WordIdx μ v) (WordIdx μ u) K) :
    (krW sp A B)ᵀ.map σ = krW sp (Aᵀ.map σ) (Bᵀ.map σ) := by
  ext i j
  simp [krW_apply, map_mul]

/-- Mapping entries commutes with a sum over `Fin 2`. -/
theorem matrix_map_sum2 (σ : K →+* K) {α β : Type} [Fintype α] [Fintype β] (S : Fin 2 → Matrix α β K) :
    (∑ τ, S τ).map σ = ∑ τ, (S τ).map σ := by
  ext i j
  simp [Matrix.sum_apply]

/-- A block at an optional output path: zero where there is none. -/
def optBlk {α β P : Type} (o : Option P) (F : P → Matrix α β K) : Matrix α β K :=
  match o with
  | some q => F q
  | none => 0

end CastKr

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Complexity SymPlGH.Complexity.Structured

section CupSplit

open SymPlGH.Decision.Spaces Word CodeLegs SymPlGH.Evaluation.Ordinary

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (μ : Fin T.letters → ℕ) (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop) {K : Type} [CommRing K]

open Classical in
/-- **The matrix parts of the relaxed cup of a letter over the twist**: the pairing of the strands of the letter leg
with the reversed inverse strands of the dual leg, on the strand coordinates of the letter leg whose sector `rdS` is
the twist. -/
def qRelM₀ (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) (x : CompiledLetter N) (τ : Fin 2) :
    Matrix (WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters))) K :=
  fun y _ => if rdS (ρ.letter x) y.2.1 = τ ∧ y.1 = relPartner ρ hsd crd x y.2.1 then 1 else 0

end CupSplit

section Split

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {K : Type} [CommRing K] {kt : ℕ}

/-- **The local matrix of an unreflected code** for blocks `Fc` of the forgotten atoms and cups `Fu` of the letters:
for a coded coupon the block at the label path of its label references and the path the law propagates it to (zero
where the law rejects it), for the cup of a letter its cup there. -/
def qLocGen {dd : Fin Tb.letters → ℕ}
    (Fc : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
      Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dd ((withReaders Tb.signature).output a.1)) (WordIdx dd ((withReaders Tb.signature).input a.1)) K)
    (Fu : ∀ x : CompiledLetter N, J₀ → J₀ →
      Matrix (WordIdx dd [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dd ([] : List (Fin Tb.letters))) K)
    (a b : Fin kt → Fin D) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) :
    Matrix (WordIdx dd (qCodeWords ρ (false, i)).2) (WordIdx dd (qCodeWords ρ (false, i)).1) K :=
  Fin.addCases
    (motive := fun i => Matrix (WordIdx dd (qCodeWords ρ (false, i)).2) (WordIdx dd (qCodeWords ρ (false, i)).1) K)
    (fun k => castMatW (qWords_coupon_inp ρ k) (qWords_coupon_out ρ k)
      (optBlk (fibreLawP lineR (tagSteps tagTr) ρ roleOf
          (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) (k, rs.1)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))))
        (Fc (cond rs.1.1.1 b a) (k, rs.1)
            (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
              (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))))))
    (fun a' => castMatW (qWords_cup_inp ρ a') (qWords_cup_out ρ a') (qCupBase ρ Fu a'
      (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))))
      (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
        (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))))) i

variable {dQ : Fin Tb.letters → ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)

/-- The local base of a code is its generator at the label. -/
theorem qLocBase_eq_gen (a b : Fin kt → Fin D) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) :
    qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x i rs = qLocGen ρ roleOf tagTr lineR Bf cupQ a b x i rs := by
  induction i using Fin.addCases with
  | left k =>
    simp only [qLocBase, qLocGen, Fin.addCases_left]
    congr 1
    unfold locAtPath optBlk
    simp only [qFibreTablesL, forgetL]
    split
    · next q hq =>
      split_ifs with he
      · split <;> simp_all
      · exact absurd (fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf _ _ _ _ hq) he
    · split <;> simp_all
  | right a' =>
    simp only [qLocBase, qLocGen, Fin.addCases_right]

variable {sdT : ℕ} (sc : Fin Tb.letters → ℕ) {μ : Fin Tb.letters → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (strandDim (d := sdT) sc x) × Fin (μ x))
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input a.1)) K)
  (Bs : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output a.1)) (WordIdx μ ((withReaders Tb.signature).input a.1)) K)
  (hBf : ∀ t a p q, Bf t a p q = ∑ τ, krW spS (M₀s t a p q τ) (Bs t a p q τ))
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) K)
  (cBs : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) K)
  (hcupS : ∀ x l m, cupQ x l m = ∑ τ, krW spS (cM₀ x l m τ) (cBs x l m τ))
  (σ : K →+* K)

include hcupS in
/-- The cup base splits as a sum of split Kronecker products. -/
theorem qCupBase_split (a' : Fin Tb.letters) (p : Path J₀ ([] : List (Fin Tb.letters)))
    (q : Path J₀ [qDualLetter ρ a', a']) :
    qCupBase ρ cupQ a' p q = ∑ τ, krW spS (qCupBase ρ (fun x l m => cM₀ x l m τ) a' p q)
      (qCupBase ρ (fun x l m => cBs x l m τ) a' p q) := by
  unfold qCupBase
  by_cases h : ∃ x, ρ.letter x = a'
  · simp only [dite_eq_left h]
    exact castBlkW_sum_krW spS _ _ _ (fun τ p q => cM₀ h.choose (p 0) (q 1) τ) (fun τ p q => cBs h.choose (p 0) (q 1) τ)
      (fun p q => hcupS _ _ _) p q
  · simp only [dite_eq_right h]
    exact (sum_krW_zero spS).symm

/-- **The local matrix parts of the codes**: those of the forgotten atoms and of the cups at the label paths of their
label references, conjugate transposed for the reflected codes. -/
def qM₀C (a b : Fin kt → Fin D) (x : J₀) : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
    Fin 2 → Matrix (WordIdx (strandDim (d := sdT) sc) (qOutQ ρ o)) (WordIdx (strandDim (d := sdT) sc) (qInpQ ρ o)) K
  | (false, i, rs), τ => qLocGen ρ roleOf tagTr lineR (fun t a p q => M₀s t a p q τ) (fun x l m => cM₀ x l m τ) a b x
    i rs
  | (true, i, rs), τ =>
    (qLocGen ρ roleOf tagTr lineR (fun t a p q => M₀s t a p q τ) (fun x l m => cM₀ x l m τ) a b x i rs)ᵀ.map σ

end Split

section Data


variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ}

variable {dQ : Fin Tb.letters → ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) L.K)

variable {sdT : ℕ} (sc : Fin Tb.letters → ℕ) {μ : Fin Tb.letters → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (strandDim (d := sdT) sc x) × Fin (μ x))
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input a.1)) L.K)
  (Bs : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output a.1)) (WordIdx μ ((withReaders Tb.signature).input a.1)) L.K)
  (hBf : ∀ t a p q, Bf t a p q = ∑ τ, krW spS (M₀s t a p q τ) (Bs t a p q τ))
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) L.K)
  (cBs : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) L.K)
  (hcupS : ∀ x l m, cupQ x l m = ∑ τ, krW spS (cM₀ x l m τ) (cBs x l m τ))
  (σ : L.K →+* L.K)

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

end Data

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
