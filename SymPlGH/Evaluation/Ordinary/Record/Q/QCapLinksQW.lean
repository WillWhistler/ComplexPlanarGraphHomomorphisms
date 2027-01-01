module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksQ
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupRelValueW
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksW

/-!
# The links of the prefix witness of a type Q record at the Q tables with signed cups

Lemma 17.27 (the cup of `A` is the coproduct of a unit), Lemmas 17.27, 17.26 and 17.24, Clifford summands.

The links of the prefix witness (`QCapLinks`) and the data of the cap rule of type Q at the Q tables, when the cups of
the letters are the signed pure cups (`pureCupMatLW` with weights `w`, `σ(w) * w = 1`) and the comparison templates
read the codes with the signed relaxed cups (`qRelCupS` at the sectors `εS`): the padded restricted signed pure cups
are the signed pure cups (`padX_qPureCupRW`, `qPad_hcupQW`), the labelled four-copy expressions have the same value
with the signed pure and the signed relaxed cups when the weights are the signs of the sectors on the coordinates
paired by the relaxed cups (`hwS`, `lvalB_qCmpExpr_relCupS`), and the links follow from the readings of the printed
templates (`qCapLinks_readsW`): `qCapLinksQBW`, `qCapLinksQW`, `qCapWitnessDataQTBW`, `qCapWitnessDataQTW`.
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

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section PaddedCupsW

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  [NeZero Tb.letters] {D : ℕ} [NeZero D]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (hs : ∀ x, 0 < s x) {μ : Fin Tb.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {Gs : Type} [_root_.Group Gs] [DecidableEq Gs] {k : ℕ} (crd : Gs × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), Gs → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  {K : Type} [Field K]
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd * 2) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → K)
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (σ : K →+* K)

include hs hspQ in
/-- **The padded restricted signed pure cups of type Q are the signed pure cups**: the signed pure cups lie on the
embedded coordinates, as the pure cups do. -/
theorem padX_qPureCupRW (x : CompiledLetter N) :
    padX (qBitEmbK hμ spS) [] [ρ.letter (CompiledLetter.dualL x), ρ.letter x]
        (fun (p : Path J₀ ([] : List (Fin Tb.letters)))
          (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) =>
          qPureCupRW ρ hsd hμ spS crd spQ w x (p 0) (q 1)) =
      fun p q => pureCupMatLW ρ s hsd spQ (qCrd crd) w x (p 0) (q 1) :=
  padX_restrict (qBitEmbK hμ spS) (fun x => qBitEmbK_injective hμ spS hs x) _
    (fun p q => pureCupMatLW ρ s hsd spQ (qCrd crd) w x (p 0) (q 1))
    (fun p q y c h => pureCupMatL_qSupp ρ hsd hμ spS crd spQ hspQ (K := K) x (p 0) (q 1) y c fun h0 => h (by
      show w x (p 0) (q 1) y * pureCupMatL ρ s hsd spQ (qCrd crd) (K := K) x (p 0) (q 1) y c = 0
      rw [h0, mul_zero]))

include hs hspQ in
/-- **The padded cups of the letters are the signed pure cups of type Q** (the hypothesis `hcupQ` of
`qCapLinks_readsW`), for the blocks of the codes with the restricted signed pure cups. -/
theorem qPad_hcupQW (a b : Fin kt → Fin D) (ctx : List (LabRef (1 + 2 * N)))
    (rest : List (CompiledLetter N × LabRef (1 + 2 * N))) (x : CompiledLetter N × LabRef (1 + 2 * N)) :
    HEq (lvalB (padBlk (qBitEmbK hμ spS) (qBlkU ρ Bf σ (qPureCupRW ρ hsd hμ spS crd spQ w) a b))
        (.atom (qCupCode ρ false ctx rest x)))
      (lvalB (fun (y : CompiledLetter N) (p : Path J₀ (inpB (Sum.inr y : BentAtom Tb N)))
          (q : Path J₀ (outB ρ (Sum.inr y : BentAtom Tb N))) =>
            pureCupMatLW ρ s hsd spQ (qCrd crd) w y (p 0) (q 1))
        (PExpr.atom (inp := fun y => inpB (Sum.inr y : BentAtom Tb N)) (out := fun y => outB ρ (Sum.inr y)) x.1)) := by
  have h1 : HEq (qBase ρ Bf (qPureCupRW ρ hsd hμ spS crd spQ w) a b
      (Fin.natAdd _ (ρ.letter x.1)) (qNoRefs, ctx ++ bentLabs (rest.map Prod.snd), [revLab x.2, x.2]))
      (qCupBase ρ (qPureCupRW ρ hsd hμ spS crd spQ w) (ρ.letter x.1)) := by
    unfold qBase
    rw [Fin.addCases_right]
    exact castBlkW_heq _ _ _
  have h2 := h1.trans (qCupBase_letter ρ (qPureCupRW ρ hsd hμ spS crd spQ w) x.1)
  have h3 := padX_heq (qBitEmbK hμ spS) (qInpQ_cup ρ ctx rest x) (qOutQ_cup ρ ctx rest x) h2
  rw [padX_qPureCupRW ρ hsd hs hμ spS crd spQ hspQ w x.1] at h3
  exact lvalB_atom_heq _ _ _ x.1 (qInpQ_cup ρ ctx rest x) (qOutQ_cup ρ ctx rest x) h3

end PaddedCupsW

section LabelDataV

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (nb : Fin n → ℕ)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : PlanarCounting.Statement.ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (sc : Fin n → ℕ) (atomQ : A → List (RefEntryL m R nA nC × Bool)) {Oc : Type} (ocOf : A → Oc)
  (tabQ : Oc → QLocal) (offF : Oc → List (Option (Fin 2))) (pinF : Oc → Option (Fin 2)) (χF : Oc → List (ZMod 2))
  (ι : L.K)

/-- **The data of a closed expression at an exterior label up to its value** (Lemma 17.27, Clifford summands): local
matrices `mat'` with the value of the expression at `mat`, and the data of the label at `mat'`. -/
structure QLabelDataV (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (e : PExpr A inp out [] []) {dim : Fin n → ℕ}
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K) where
  /-- The local matrices that carry the data of the label. -/
  mat' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K
  hval : PExpr.value dim mat' e () () = PExpr.value dim mat e () ()
  data : QLabelData nb codeLetter L par Tab tabP sc atomQ ocOf tabQ offF pinF χF ι j z e mat'

/-- The data of a closed expression at an exterior label is its data up to its value. -/
def QLabelData.toV {j : Fin nJ} {z : List (Fin D) × List (Fin D)} {e : PExpr A inp out [] []} {dim : Fin n → ℕ}
    {mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K}
    (Dt : QLabelData nb codeLetter L par Tab tabP sc atomQ ocOf tabQ offF pinF χF ι j z e mat) :
    QLabelDataV nb codeLetter L par Tab tabP sc atomQ ocOf tabQ offF pinF χF ι j z e mat :=
  ⟨mat, rfl, Dt⟩

variable {Ob : Type} (ob : BitEncoding Ob) {ocOf' : A → Ob}
  (offF' : Fin nJ × (List (Fin D) × List (Fin D)) → Ob → List (Option (Fin 2)))
  (pinF' : Fin nJ × (List (Fin D) × List (Fin D)) → Ob → Option (Fin 2)) (χF' : Ob → List (ZMod 2))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QSkel Ob) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (qSkelBits ob))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (tabQ' : Fin nJ → List (Fin D) × List (Fin D) → Ob → QLocal)

/-- **The Q value of the template of a closed expression at an exterior label is its value** from the data of the
label up to the value. -/
theorem QLabelDataV.qValueL_eq_of
    (hbitP : ∀ j z sk, qBitL.run ((j, z), sk) =
      qBitShiftRun L ι (offF' (j, z)) (pinF' (j, z)) (effTab χF' (tabQ' j z)) sk)
    (hι : ι ^ 2 = -1) {j : Fin nJ} {z : List (Fin D) × List (Fin D)} {e : PExpr A inp out [] []} {dim : Fin n → ℕ}
    {mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K} {tq : Ob → QLocal} (htab : tabQ' j z = tq)
    (Dt : QLabelDataV nb codeLetter L par Tab tabP sc atomQ ocOf' tq (offF' (j, z)) (pinF' (j, z)) χF' ι j z e mat) :
    qValueL codeLetter L par Tab (qSkelBits ob) tabP qBitL j z (qTemplateOf nb sc atomQ ocOf' e) =
      PExpr.value dim mat e () () :=
  (QLabelData.qValueL_eq_of nb codeLetter L par Tab tabP sc atomQ ι ob offF' pinF' χF' qBitL tabQ' hbitP hι htab
    Dt.data).trans Dt.hval

end LabelDataV

section PrintedV

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dB ((withReaders Tb.signature).output a.1)) (WordIdx dB ((withReaders Tb.signature).input a.1)) L.K)
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hMo : ∀ t, Mo t = padBlk emb (Bf t))
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1) (cfg : ConfigRule N W)

include hinj hemb hMo hι in
/-- **The last test template reads the decorated closed expression of all the groups** with the blocks of the
forgotten atoms (the hypothesis `htestL` of `qCapLinks_printed`), from the data of every exterior label at the local
matrices. -/
theorem qReads_testLastV (groups : List (Group N W))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) (a : Fin kt → Fin D)
    (Dt : ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s
      (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _)) (fun c => (false, qLiftAtom c))
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
      (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a)) (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a))
      (fun o => χK o.1 o.2.1) ιq (eJ x)
      (List.ofFn a, List.ofFn a)
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)
      (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x)) :
    QReads codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) eJ (List.ofFn a, List.ofFn a)
      (qTemplateOf nb s (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _))
        (fun c => (false, qLiftAtom c))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0))
      (fun c => Mo a (forgetL c))
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) := by
  intro x
  rw [QLabelDataV.qValueL_eq_of (qBitL := qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq)
    (tabQ' := fun j z => qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF (eJ.symm j) z)
    (offF' := fun jz o => offQ.run (jz, o)) (pinF' := fun jz o => pinQ.run (jz, o)) (χF' := fun o => χK o.1 o.2.1)
    (hbitP := qBitQOf_run tagTr lineR eJ qCellF offQ pinQ χK ιq) (hι := hι)
    (htab := by simp only [Equiv.symm_apply_apply]) (Dt := Dt x), mo_forget emb Mo Bf hMo]
  exact (lvalB_prefix_closed_ref ρ roleOf tagTr lineR _ (Bf a) (hsupp a) x hinj cfg emb hemb groups eb hb).symm

include hinj hemb hMo hι in
/-- **The test template of a prefix reads the prefix followed by its reflected copy** with the reflected blocks of the
forgotten atoms (the hypothesis `htest` of `qCapLinks_printed`), from the data of every exterior label at the
reflected local matrices. -/
theorem qReads_testV (σ : L.K →+* L.K) (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩) (a : Fin kt → Fin D)
    (Dt : ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s (fun c => qAtomQC qT (qTestOc c)) qTestOc
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
      (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a)) (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a))
      (fun o => χK o.1 o.2.1) ιq (eJ x)
      (List.ofFn a, List.ofFn a)
      (.comp (PExpr.embedR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
        (prefixExpr ρ eb) 0 0))
        (PExpr.reflectR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ eb) 0 0)))
      (matR dQ σ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x))) :
    QReads codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) eJ (List.ofFn a, List.ofFn a)
      (qTemplateOf nb s (fun c => qAtomQC qT (qTestOc c)) qTestOc
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
            (prefixExpr ρ eb) 0 0))))
      (matRL σ (fun c => Mo a (forgetL c)))
      (.comp (PExpr.embedR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
        (prefixExpr ρ eb) 0 0))
        (PExpr.reflectR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ eb) 0 0))) := by
  intro x
  rw [QLabelDataV.qValueL_eq_of (qBitL := qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq)
    (tabQ' := fun j z => qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF (eJ.symm j) z)
    (offF' := fun jz o => offQ.run (jz, o)) (pinF' := fun jz o => pinQ.run (jz, o)) (χF' := fun o => χK o.1 o.2.1)
    (hbitP := qBitQOf_run tagTr lineR eJ qCellF offQ pinQ χK ιq) (hι := hι)
    (htab := by simp only [Equiv.symm_apply_apply]) (Dt := Dt x), mo_forget emb Mo Bf hMo]
  exact (lvalB_test_ref ρ roleOf tagTr lineR _ (Bf a) (hsupp a) x hinj cfg emb hemb σ groups j eb hb).symm

include hinj hemb hMo hι in
/-- **The last comparison template reads the copy of the decorated closed expression at the second tuple followed by
the reflected copy at the first** with the reflected blocks of the forgotten atoms at the two tuples (the hypothesis
`hcmpL` of `qCapLinks_printed`), from the data of every exterior label at the reflected local matrices of the two
copies. -/
theorem qReads_cmpLastV (σ : L.K →+* L.K) (groups : List (Group N W))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) (a b : Fin kt → Fin D)
    (Dt : ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
      (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b)) (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b))
      (fun o => χK o.1 o.2.1) ιq (eJ x)
      (List.ofFn a, List.ofFn b)
      (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ cfg groups)
        (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ cfg groups)
          (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0))))
      (matR dQ σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
        cond c.1 (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b) x c.2)
          (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c.2)))) :
    QReads codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) eJ (List.ofFn a, List.ofFn b)
      (qTemplateOf nb s (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ cfg groups)
          (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ cfg groups)
            (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))))
      (matRL σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo (cond c.1 b a) (forgetL c.2)))
      (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ cfg groups)
        (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ cfg groups)
          (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))) := by
  intro x
  rw [QLabelDataV.qValueL_eq_of (qBitL := qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq)
    (tabQ' := fun j z => qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF (eJ.symm j) z)
    (offF' := fun jz o => offQ.run (jz, o)) (pinF' := fun jz o => pinQ.run (jz, o)) (χF' := fun o => χK o.1 o.2.1)
    (hbitP := qBitQOf_run tagTr lineR eJ qCellF offQ pinQ χK ιq) (hι := hι)
    (htab := by simp only [Equiv.symm_apply_apply]) (Dt := Dt x), mo_cond emb Mo Bf hMo]
  exact (lvalB_copies_ref ρ roleOf tagTr lineR _ (Bf a) (hsupp a) x hinj cfg emb hemb σ _ (Bf b) (hsupp b)
    groups eb hb).symm

end PrintedV

section ReadsV

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dB ((withReaders Tb.signature).output a.1)) (WordIdx dB ((withReaders Tb.signature).input a.1)) L.K)
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hMo : ∀ t, Mo t = padBlk emb (Bf t))
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1) (σ : L.K →+* L.K)
  (blkQu : (Fin kt → Fin D) → (Fin kt → Fin D) →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Path J₀ (qInpQ ρ o) →
      Path J₀ (qOutQ ρ o) → Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) L.K)
  (matQ : (Fin kt → Fin D) → (Fin kt → Fin D) → J₀ →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) L.K)

include hinj hemb hs hsdT hι in
/-- **The comparison template of a group reads the labelled four-copy expression** with the padded blocks of the
codes (the hypothesis `hcmpR` of `qCapLinks_reads`; Lemmas 17.26 and 17.27) on tuples agreeing at the key of
the step, from the local data of the comparison (`QCmpLocal`) and the data of every exterior label at the local
matrices. -/
theorem qReads_cmpV (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (l r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩)
    (hlen : l.length = g.posOf) (a b : Fin kt → Fin D)
    (hk : keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b)
    (hloc : QCmpLocal ρ roleOf tagTr lineR Bf hsupp (blkQu a b) σ a b (matQ a b))
    (Dt : ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s (fun o => qAtomQC qT (id o)) id
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
      (List.ofFn a, List.ofFn b)
      (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).take
          g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ eb) 0 0)))
      (matQ a b x)) :
    QReads codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) eJ (List.ofFn a, List.ofFn b)
      (qCmpTOf ρ s nb qT groups j) (padBlk emb (blkQu a b))
      (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).take
          g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ eb) 0 0))) := by
  intro x
  obtain ⟨w₁, w', hrA, -⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e₁, hb₁⟩ := buildLayers_of_run ρ [.even] w₁ _ hrA
  have hw₁ : l ++ g.role.input ++ r = w₁ := by
    rw [hb] at hb₁
    exact congrArg Sigma.fst (Option.some.inj hb₁)
  have hr : runLayers ρ.words [.even] ((groups.take j).flatMap (Group.layers ρ.words)) =
      some (l ++ g.role.input ++ r) := by
    rw [hw₁]; exact hrA
  rw [qCmpTOf_eq ρ s nb hs hsdT qT groups j g hg hr eb hb,
    QLabelDataV.qValueL_eq_of (qBitL := qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq)
    (tabQ' := fun j z => qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF (eJ.symm j) z) (χF' := fun o => χK o.1 o.2.1)
    (offF' := fun jz o => offQ.run (jz, o)) (pinF' := fun jz o => pinQ.run (jz, o))
    (hbitP := qBitQOf_run tagTr lineR eJ qCellF offQ pinQ χK ιq) (hι := hι)
    (htab := by simp only [Equiv.symm_apply_apply]) (Dt := Dt x), lvalB_padBlk_closed emb hemb]
  exact (lvalB_qCmpExpr_local ρ roleOf hinj tagTr lineR Bf hsupp (stdConfig ρ.words) (blkQu a b) σ a b (matQ a b)
    hloc.swapB hloc.swapM hloc.copyB0 hloc.copyBT hloc.copyM0 hloc.copyMT hloc.cup hloc.cap groups hrun j g hg l r eb
    hb hlen hk x).symm

end ReadsV

section LinksW

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  [NeZero Tb.letters]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin Tb.letters → ι}
  {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) (e : Fin D ≃ Fin Dp)
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {Kc : KronCoords Tb.letters J₀} {C : QCoordsK Kc} (hμ : ∀ x, C.μx x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (C.dim₀ x)) ℂ)
  (tagTr : Fin D → Gt) (lineR : LineLetter N → Equiv.Perm J₀) {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) {kt : ℕ}
  {Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders Tb.signature)) (_ _ : J₀),
    Matrix (WordIdx Kc.dim ((withReaders Tb.signature).output a.1))
      (WordIdx Kc.dim ((withReaders Tb.signature).input a.1)) ℂ}
  (Sq : ∀ t : Fin kt → Fin D, QSplitK Kc (Ψk t) C)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (sOf ρ x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (sOf ρ x) → Fin k) (b : Fin (C.μx x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))

variable {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1)

include hinj hs hsdT hι hspQ in
/-- **The links of the prefix witness of a type Q record at the Q tables** (Lemma 17.27): at frames of
type Q on a support of index tuples with one bit on every strand (`hspQ`), dual under the cups (`hspDual`), with the
letter projections (`hP`) and the frames of the atoms and of the bent atoms (`FA`, `FB`), with the blocks of the atoms
`Bf`, when these blocks vanish off the fibre law (`hsupp`) and read the tags through their configuration (`hBflag`),
  from
the loop average, the average of the closed values and the data of every exterior label of the printed templates at
the local matrices, the comparison templates at the local matrices of the codes with the relaxed cups. -/
theorem qCapLinksQBW (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
      Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1))
        L.K)
    {O : CodeOps F} (hO : OpsLiteral Cf O) (x₀ : J₀) (hL : LoopAverage Cf x₀)
    (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) (hpos : ∀ x, 0 < sOf ρ x)
    (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
      WordIdx (strandDim (d := sd * 2) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
    (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)
    (hwS : ∀ x (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))),
      grSuppOn (qCrd crd) (sOf ρ) spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) →
      (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val →
      w x l m (padWordEmb (qBitEmbK hμ spS) _ (d, e, ())) =
        if εS (ρ.letter x) m l (spS _ e).1 = 1 ∧ (spS _ e).2.val = 1 then -1 else 1)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin (k * 2)), spQ (ρ.letter x) m l h ι' →
      spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd * 2) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn (qCrd crd) (sOf ρ) spQ))
    (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (FA : AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} kt
      (fun t => padBlk (qBitEmbK hμ spS) (Bf t)) Wf)
    (FB : AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ (qBentSet ρ groups) kt
      (fun t => sumMatL (padBlk (qBitEmbK hμ spS) (Bf t))
        (fun x p q => pureCupMatLW ρ (sOf ρ) hsd spQ (qCrd crd) w x (p 0) (q 1))) Wf)
    (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      Bf t a p q = 0)
    (hBflag : ∀ t k (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        Bf t (k, r) = Bf t (k, r'))
    (record : (Fin kt → Fin D) → L.K)
    (havg : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ → ∀ z,
        κ (record z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (padBlk (qBitEmbK hμ spS) (Bf z))
            (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
            (atLabel x, ()) (atLabel x, ())))
    (DtC : ∀ j (g : Group N W), groups[j]? = some g → ∀ (l r : List (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin kt → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b →
      ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s (fun o => qAtomQC qT (id o)) id
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).take
            g.posOf)
          (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.1).drop g.posOf).take
            g.role.input.length)
          ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
          (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
            (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
              (prefixExpr ρ eb) 0 0)))
        (qMatU ρ roleOf tagTr lineR (Bf) hsupp σ
          (qRelCupS ρ hsd C.μx spS crd (K := L.K) εS) a b x))
    (DtT : ∀ j (w : List (CompiledLetter N)) (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩ →
      ∀ (a : Fin kt → Fin D) (x : J₀), QLabelDataV nb codeLetter L par Tab tabQ s (fun c => qAtomQC qT (qTestOc c))
        qTestOc (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
        (matR dQ σ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a)
          (Bf a) (hsupp a) x)))
    (DtL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ (a b : Fin kt → Fin D) (x : J₀), QLabelDataV nb codeLetter L par Tab tabQ s
        (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))))
        (matR dQ σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
          cond c.1 (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b)
              (hsupp b) x c.2)
            (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a)
              (hsupp a) x c.2))))
    (DtTL : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ (a : Fin kt → Fin D) (x : J₀), QLabelDataV nb codeLetter L par Tab tabQ s
        (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _)) (fun c => (false, qLiftAtom c))
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0)
        (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a)
          (hsupp a) x)) :
    QCapLinks ρ σ codeLetter par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq)
      (readingFamily Cf (L.toMatrixValuePresentation D) κ e x₀ O hO)
      (qKerL (N := N) (sOf ρ) fun t => padBlk (qBitEmbK hμ spS) (Bf t)) groups
      (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups) (qTmpl ρ s nb qT [])
      (qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s groups groups.length)))
      (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s groups groups.length))) record := by
  have hemb : ∀ x, Function.Injective (qBitEmbK hμ spS x) := qBitEmbK_injective hμ spS hpos
  have hX := lvalB_qCmpExpr_relCupS (P := L.toMatrixValuePresentation D) ρ roleOf hinj tagTr lineR hsd hpos hμ spS
    crd spQ hspQ hspDual w εS hwS Bf hsupp hBflag σ hσ (stdConfig ρ.words) hP FA.toAtomRelL groups hrun
    (fun _ h => h)
  set emb := qBitEmbK hμ spS with hembdef
  set cupR := qPureCupRW ρ hsd hμ spS crd spQ w with hcup_r
  have hloc := fun a b => qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf)
    (hsupp := hsupp) (σ := σ) (cupQ := cupR) (hBflag := hBflag) hσ a b
  set cupX := qRelCupS ρ hsd C.μx spS crd (K := L.K) εS with hcupX
  have hlocX := fun a b => qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf)
    (hsupp := hsupp) (σ := σ) (cupQ := cupX) (hBflag := hBflag) hσ a b
  exact qCapLinks_readsW ρ κ hsd spQ (qCrd crd) σ hσ w hw (fun t => padBlk emb (Bf t))
    codeLetter par Tab eJ s nb hs qT tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) hsdT hO x₀ hL
    hspDual hP groups hrun FA FB
    record havg (fun a b => padBlk emb (qBlkU ρ Bf σ cupR a b))
    (fun a b => qPad_hsw (ρ := ρ) (emb := emb) (σ := σ) (blkQu := fun a b => qBlkU ρ Bf σ cupR a b) a b
      (hloc a b).swapB)
    (fun a b ctx rest x => qPad_hcupQW (ρ := ρ) (hsd := hsd) (hs := hpos) (hμ := hμ) (spS := spS)
      (crd := crd) (spQ := spQ) (hspQ := hspQ) (w := w) (Bf := Bf) (σ := σ) a b ctx rest x)
    (fun a b c => qPad_hcoupF (ρ := ρ) (emb := emb) (Mo := fun t => padBlk emb (Bf t)) (Bf := Bf)
      (hMo := fun _ => rfl) (blkQu := fun a b => qBlkU ρ Bf σ cupR a b) a b (hloc a b).copyB0 c)
    (fun a b ctx c => qPad_hcoupT (ρ := ρ) (emb := emb) (Mo := fun t => padBlk emb (Bf t)) (Bf := Bf)
      (hMo := fun _ => rfl) (blkQu := fun a b => qBlkU ρ Bf σ cupR a b) a b (hloc a b).copyBT ctx c)
    (fun j g hg l r eb hb hlen a b hk x => (qReads_cmpV (ρ := ρ) (roleOf := roleOf) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (eJ := eJ) (emb := emb) (hemb := hemb) (Bf := Bf) (hsupp := hsupp)
      (codeLetter := codeLetter) (par := par) (Tab := Tab) (s := s) (nb := nb) (hs := hs) (hsdT := hsdT) (qT := qT)
      (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ) (pinQ := pinQ) (χK := χK) (ιq := ιq) (hι := hι) (σ := σ)
      (blkQu := fun a b => qBlkU ρ Bf σ cupX a b)
      (matQ := fun a b => qMatU ρ roleOf tagTr lineR Bf hsupp σ cupX a b) groups hrun j g hg l r eb hb hlen a b hk
      (hlocX a b) (DtC j g hg l r eb hb hlen a b hk) x).trans
      (hX j g hg l r eb hb hlen a b hk x))
    (fun j w eb hb a => qReads_testV (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (eJ := eJ)
      (emb := emb) (Mo := fun t => padBlk emb (Bf t)) (Bf := Bf) (hsupp := hsupp) (codeLetter := codeLetter)
      (par := par) (Tab := Tab) (s := s) (nb := nb) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ)
      (pinQ := pinQ) (χK := χK) (ιq := ιq) (cfg := stdConfig ρ.words) hinj hemb (fun _ => rfl) hι σ groups (j + 1)
      eb hb a
      (DtT j w eb hb a))
    (fun a b i => qValueL_cmp0 (ρ := ρ) (tagTr := tagTr) (lineR := lineR) (eJ := eJ) (codeLetter := codeLetter)
      (par := par) (Tab := Tab) (s := s) (nb := nb) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ)
      (pinQ := pinQ) (χK := χK) (ιq := ιq) hs hι (List.ofFn a, List.ofFn b) i)
    (fun eb hb a b => qReads_cmpLastV (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (eJ := eJ)
      (emb := emb) (Mo := fun t => padBlk emb (Bf t)) (Bf := Bf) (hsupp := hsupp) (codeLetter := codeLetter)
      (par := par) (Tab := Tab) (s := s) (nb := nb) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ)
      (pinQ := pinQ) (χK := χK) (ιq := ιq) (cfg := stdConfig ρ.words) hinj hemb (fun _ => rfl) hι σ groups eb hb a b
      (DtL eb hb a b))
    (fun eb hb a => qReads_testLastV (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (eJ := eJ)
      (emb := emb) (Mo := fun t => padBlk emb (Bf t)) (Bf := Bf) (hsupp := hsupp) (codeLetter := codeLetter)
      (par := par) (Tab := Tab) (s := s) (nb := nb) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ)
      (pinQ := pinQ) (χK := χK) (ιq := ιq) (cfg := stdConfig ρ.words) hinj hemb (fun _ => rfl) hι groups eb hb a
      (DtTL eb hb a))


end LinksW

section WitnessW

open SymPlGH.Geometry


variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  [NeZero Tb.letters]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin Tb.letters → ι}
  {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) (e : Fin D ≃ Fin Dp)
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {Kc : KronCoords Tb.letters J₀} {C : QCoordsK Kc} (hμ : ∀ x, C.μx x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (C.dim₀ x)) ℂ)
  (tagTr : Fin D → Gt) (lineR : LineLetter N → Equiv.Perm J₀) {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (sOf ρ x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (sOf ρ x) → Fin k) (b : Fin (C.μx x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  {Ψk : ∀ (G : NonemptyConnectedPublicGraphInput),
    (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → ∀ (a : RefAtom (withReaders Tb.signature))
      (_ _ : J₀), Matrix (WordIdx Kc.dim ((withReaders Tb.signature).output a.1))
        (WordIdx Kc.dim ((withReaders Tb.signature).input a.1)) ℂ}
  (Sq : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    QSplitK Kc (Ψk G t) C)

variable {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1)

include hinj hs hsdT hι hcollect hcode hgroups hspQ in
/-- **The data of the cap rule of a type Q record at the Q tables** (Lemma 17.27): `qCapWitnessDataQ`
with the links of the prefix witness of `qCapLinksQBW` at every input, for the blocks `Bf` of the atoms at every
input. -/
def qCapWitnessDataQTBW (Bf : ∀ G : NonemptyConnectedPublicGraphInput,
      (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
      Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1))
        L.K)
    {O : CodeOps F} (hO : OpsLiteral Cf O) (x₀ : J₀) (hL : LoopAverage Cf x₀)
    (hfin : (projectiveRay (L.toMatrixValuePresentation D).K ''
      (readingFamily Cf (L.toMatrixValuePresentation D) κ e x₀ O hO).functions (D * D)).Finite)
    (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) (hκσ : ∀ z, κ (σ z) = star (κ z))
    (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
      WordIdx (strandDim (d := sd * 2) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
    (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)
    (hwS : ∀ x (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))),
      grSuppOn (qCrd crd) (sOf ρ) spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) →
      (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val →
      w x l m (padWordEmb (qBitEmbK hμ spS) _ (d, e, ())) =
        if εS (ρ.letter x) m l (spS _ e).1 = 1 ∧ (spS _ e).2.val = 1 then -1 else 1)
    (hpos : ∀ x, 0 < sOf ρ x)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin (k * 2)), spQ (ρ.letter x) m l h ι' →
      spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd * 2) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn (qCrd crd) (sOf ρ) spQ))
    (hrun : ∀ G, runLayers ρ.words [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap
      (Group.layers ρ.words)) = some [])
    (FA : ∀ G, AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
      (tagCount (compiledExprOf ρ hN collect (code G)))
      (fun t => padBlk (qBitEmbK hμ spS) (Bf G t)) Wf)
    (FB : ∀ G, AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      (qBentSet ρ (compiledGroupsOf hN ρ.words collect (code G))) (tagCount (compiledExprOf ρ hN collect (code G)))
      (fun t => sumMatL (padBlk (qBitEmbK hμ spS) (Bf G t))
        (fun x p q => pureCupMatLW ρ (sOf ρ) hsd spQ (qCrd crd) w x (p 0) (q 1))) Wf)
    (hsupp : ∀ G t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      Bf G t a p q = 0)
    (hBflag : ∀ G t k (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        Bf G t (k, r) = Bf G t (k, r'))
    (hMo : ∀ G (z z' : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (a : RefAtomL (withReaders
      Tb.signature) (1 + 2 * N)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
        padBlk (qBitEmbK hμ spS) (Bf G z) (forgetL a) =
          padBlk (qBitEmbK hμ spS) (Bf G z') (forgetL a))
    (hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
      (compiledGroupsOf hN ρ.words collect (code G)).length)
    (record : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
      → L.K)
    (havg : ∀ G (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) =
        some ⟨[], eb⟩ → ∀ z,
        κ (record G z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (padBlk (qBitEmbK hμ spS) (Bf G z))
            (decorate (compiledRefs ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (prefixExpr ρ eb) 0 0) (atLabel x, ()) (atLabel x, ())))
    (DtC : ∀ G, ∀ j (g : Group N W), (compiledGroupsOf hN ρ.words collect (code G))[j]? = some g → ∀ (l r : List
      (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take j).flatMap (Group.layers ρ.words)) =
        some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
        collect (code G)) j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
          collect (code G)) j)) b →
      ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s (fun o => qAtomQC qT (id o)) id
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
          collect (code G)) j).2.2.1).take
            g.posOf)
          (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect
            (code G)) j).2.2.1).drop g.posOf).take
            g.role.input.length)
          ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
          (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
            (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (prefixExpr ρ eb) 0 0)))
        (qMatU ρ roleOf tagTr lineR (Bf G) (hsupp G) σ
          (qRelCupS ρ hsd C.μx spS crd (K := L.K) εS) a b x))
    (DtT : ∀ G, ∀ j (w : List (CompiledLetter N)) (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (w.map ρ.letter)),
      buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take (j + 1)).flatMap (Group.layers
        ρ.words)) = some ⟨w, eb⟩ →
      ∀ (a : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s (fun c => qAtomQC qT (qTestOc c))
        qTestOc (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect
          (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ eb)
            0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code
            G)))
            (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ
              eb) 0 0)))
        (matR dQ σ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a)
          (Bf G a) (hsupp G a) x)))
    (DtL : ∀ G, ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) = some
        ⟨[], eb⟩ →
      ∀ (a b : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s
        (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN
          ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ eb)
            0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN
            ρ.words collect (code G)))
            (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ
              eb) 0 0))))
        (matR dQ σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
          cond c.1 (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf G b)
              (hsupp G b) x c.2)
            (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf G a)
              (hsupp G a) x c.2))))
    (DtTL : ∀ G, ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) = some
        ⟨[], eb⟩ →
      ∀ (a : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s
        (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _)) (fun c => (false, qLiftAtom c))
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ eb) 0 0)
        (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf G a)
          (hsupp G a) x))
    (hJ : Nonempty J₀) :
    CapWitnessData D (fun G => (tagCount (compiledExprOf ρ hN collect (code G)))) record :=
  qCapWitnessDataQ ρ hN roleCode collect hcollect code hcode groupsP hgroups s nb qT κ σ codeLetter par Tab tabQ
    (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) hO x₀ hfin
    (fun G t => padBlk (qBitEmbK hμ spS) (Bf G t)) record hκσ hσ hMo hguard
    (fun G => qCapLinksQBW (Bf := Bf G) (ρ := ρ) (roleOf := roleOf) (hinj := hinj) (Cf := Cf) (κ := κ) (e := e)
      (hsd := hsd) (crd := crd) (hμ := hμ) (spS := spS) (tagTr := tagTr) (lineR := lineR) (eJ := eJ)
      (spQ := spQ) (hspQ := hspQ) (codeLetter := codeLetter) (par := par) (Tab := Tab) (s := s)
      (nb := nb) (hs := hs) (hsdT := hsdT) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ) (pinQ := pinQ)
      (χK := χK) (ιq := ιq) (hι := hι) hO x₀ hL σ hσ hpos w hw εS hwS hspDual hP _ (hrun G) (FA G) (FB G) (hsupp G)
      (hBflag G)
      (record G) (havg G) (DtC G) (DtT G) (DtL G) (DtTL G))
    hJ


include hinj hs hsdT hι hcollect hcode hgroups hspQ in
/-- **The data of the cap rule of a type Q record at the Q tables** (Lemma 17.27): `qCapWitnessDataQ`
with the links of the prefix witness of `qCapLinksQW` at every input, for the blocks of the atoms given by the tables of
their matrix and bit parts at every input. -/
def qCapWitnessDataQTW {O : CodeOps F} (hO : OpsLiteral Cf O) (x₀ : J₀) (hL : LoopAverage Cf x₀)
    (hfin : (projectiveRay (L.toMatrixValuePresentation D).K ''
      (readingFamily Cf (L.toMatrixValuePresentation D) κ e x₀ O hO).functions (D * D)).Finite)
    (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) (hκσ : ∀ z, κ (σ z) = star (κ z))
    (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
      WordIdx (strandDim (d := sd * 2) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
    (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)
    (hwS : ∀ x (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))),
      grSuppOn (qCrd crd) (sOf ρ) spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) →
      (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val →
      w x l m (padWordEmb (qBitEmbK hμ spS) _ (d, e, ())) =
        if εS (ρ.letter x) m l (spS _ e).1 = 1 ∧ (spS _ e).2.val = 1 then -1 else 1)
    (hpos : ∀ x, 0 < sOf ρ x)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin (k * 2)), spQ (ρ.letter x) m l h ι' →
      spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd * 2) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn (qCrd crd) (sOf ρ) spQ))
    (hrun : ∀ G, runLayers ρ.words [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap
      (Group.layers ρ.words)) = some [])
    (FA : ∀ G, AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
      (tagCount (compiledExprOf ρ hN collect (code G)))
      (fun t => padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) t)) Wf)
    (FB : ∀ G, AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      (qBentSet ρ (compiledGroupsOf hN ρ.words collect (code G))) (tagCount (compiledExprOf ρ hN collect (code G)))
      (fun t => sumMatL (padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) t))
        (fun x p q => pureCupMatLW ρ (sOf ρ) hsd spQ (qCrd crd) w x (p 0) (q 1))) Wf)
    (hsupp : ∀ G t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      qBfQ ρ κ spS W₀ (Sq G) t a p q = 0)
    (hBflag : ∀ G t k (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        qBfQ ρ κ spS W₀ (Sq G) t (k, r) = qBfQ ρ κ spS W₀ (Sq G) t (k, r'))
    (hMo : ∀ G (z z' : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (a : RefAtomL (withReaders
      Tb.signature) (1 + 2 * N)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
        padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) z) (forgetL a) =
          padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) z') (forgetL a))
    (hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
      (compiledGroupsOf hN ρ.words collect (code G)).length)
    (record : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
      → L.K)
    (havg : ∀ G (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) =
        some ⟨[], eb⟩ → ∀ z,
        κ (record G z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) z))
            (decorate (compiledRefs ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (prefixExpr ρ eb) 0 0) (atLabel x, ()) (atLabel x, ())))
    (DtC : ∀ G, ∀ j (g : Group N W), (compiledGroupsOf hN ρ.words collect (code G))[j]? = some g → ∀ (l r : List
      (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take j).flatMap (Group.layers ρ.words)) =
        some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
        collect (code G)) j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
          collect (code G)) j)) b →
      ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s (fun o => qAtomQC qT (id o)) id
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
          collect (code G)) j).2.2.1).take
            g.posOf)
          (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect
            (code G)) j).2.2.1).drop g.posOf).take
            g.role.input.length)
          ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
          (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
            (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (prefixExpr ρ eb) 0 0)))
        (qMatU ρ roleOf tagTr lineR (qBfQ ρ κ spS W₀ (Sq G)) (hsupp G) σ
          (qRelCupS ρ hsd C.μx spS crd (K := L.K) εS) a b x))
    (DtT : ∀ G, ∀ j (w : List (CompiledLetter N)) (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (w.map ρ.letter)),
      buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take (j + 1)).flatMap (Group.layers
        ρ.words)) = some ⟨w, eb⟩ →
      ∀ (a : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s (fun c => qAtomQC qT (qTestOc c))
        qTestOc (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect
          (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ eb)
            0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code
            G)))
            (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ
              eb) 0 0)))
        (matR dQ σ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a)
          (qBfQ ρ κ spS W₀ (Sq G) a) (hsupp G a) x)))
    (DtL : ∀ G, ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) = some
        ⟨[], eb⟩ →
      ∀ (a b : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s
        (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN
          ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ eb)
            0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN
            ρ.words collect (code G)))
            (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ
              eb) 0 0))))
        (matR dQ σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
          cond c.1 (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (qBfQ ρ κ spS W₀ (Sq G) b)
              (hsupp G b) x c.2)
            (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (qBfQ ρ κ spS W₀ (Sq G) a)
              (hsupp G a) x c.2))))
    (DtTL : ∀ G, ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) = some
        ⟨[], eb⟩ →
      ∀ (a : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s
        (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _)) (fun c => (false, qLiftAtom c))
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ eb) 0 0)
        (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (qBfQ ρ κ spS W₀ (Sq G) a)
          (hsupp G a) x))
    (hJ : Nonempty J₀) :
    CapWitnessData D (fun G => (tagCount (compiledExprOf ρ hN collect (code G)))) record :=
  qCapWitnessDataQTBW (Bf := fun G => qBfQ ρ κ spS W₀ (Sq G)) (ρ := ρ) (roleOf := roleOf) (hinj := hinj) (Cf := Cf) (κ
    := κ) (e := e) (hsd := hsd) (crd := crd)
    (hμ := hμ) (spS := spS) (tagTr := tagTr) (lineR := lineR) (eJ := eJ) (spQ := spQ) (hspQ := hspQ) (hN := hN)
    (roleCode := roleCode) (collect := collect) (hcollect := hcollect) (code := code) (hcode := hcode)
    (groupsP := groupsP) (hgroups := hgroups)
    (codeLetter := codeLetter) (par := par) (Tab := Tab) (s := s) (nb := nb) (hs := hs) (hsdT := hsdT) (qT := qT)
    (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ) (pinQ := pinQ) (χK := χK) (ιq := ιq) (hι := hι)
    hO x₀ hL hfin σ hσ hκσ w hw εS hwS hpos hspDual hP hrun FA FB hsupp hBflag hMo hguard record havg DtC DtT DtL DtTL
    hJ

end WitnessW

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
