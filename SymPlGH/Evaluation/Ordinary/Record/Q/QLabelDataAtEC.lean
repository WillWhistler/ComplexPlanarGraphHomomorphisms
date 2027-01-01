module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLabelDataAtE
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsOffC

/-!
# The data of an exterior label at the offsets and pins of the cells at the sectors read off the configurations

The blocks of type Q, with the fixed changes of the sector (Lemmas 17.26 and 17.27).

When the sector vector of every coupon is read off its configuration and its outer labels (`εC`), the offsets of the
atoms of the coupons are those of their shifted port laws at that vector (`qCodeδC`). At a good code the cell of the
offsets at these sectors (`offCellC`) is the offsets of the sector law at `qCodeδC` (`qCellAt_offCellC_good`), as the
pin cell is the pin of the code (`qCellAt_pinCell`). So an expression over atoms carrying good codes has the data of
an exterior label at the indices read off its codes with the offsets and the pins of these cells (`qLabelDataAtEC`).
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

section OffsetsC

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  [NeZero T.letters] {G : Type} [CommGroup G] [DecidableEq G] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (nb : Fin T.letters → ℕ) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δcup : Fin T.letters → ℕ → Fin 2)
  (εC : ∀ k : Fin (withReaders T.signature).coupons, Config D → J₀ → J₀ → SecAtom ρ (k, qNoRefs)) {kt : ℕ}

/-- **The offsets of an atom at the sectors read off its configuration and its outer labels**: the offsets of the
shifted port laws of its coupon at its bits and at the sector vector read off the configuration of its references
and the labels `l`, `d` at its ends. -/
def qCodeδC (t : Fin kt → Fin D) (a' : RefAtom (withReaders T.signature)) (l d : J₀) :
    Fin ((withReaders T.signature).output a'.1).length ⊕ Fin ((withReaders T.signature).input a'.1).length → Fin 2 :=
  δKR ρ rS roleOf hcoup (epsRaw (εC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) l d)) a'.1
    (uC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) l d)

/-- **The offset cell at the sectors read off the configurations is the offsets of the sector law** at a code whose
tag references read one tuple and whose input references cover the input word of its kind. -/
theorem offPairCellC_eq (hin : ∀ k, ((withReaders T.signature).input k).length ≤ 2) (a b : Fin kt → Fin D) (x : J₀)
    (i : Fin ((withReaders T.signature).coupons + T.letters)) (rs : TagRefsL (1 + 2 * N))
    (hg : ∀ k, i = Fin.castAdd T.letters k → (rs.1.2.1.1 = rs.1.1.1 ∧ rs.1.2.2.1 = rs.1.1.1) ∧
      rs.2.2.length = ((withReaders T.signature).input k).length) :
    offPairCell tagTr lineR (δKC ρ rS tagTr lineR roleOf hcoup εC (refConfigL (List.ofFn a, List.ofFn b) rs).1
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt)) uC δcup i
        (refConfigL (List.ofFn a, List.ofFn b) rs).1
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt) =
      qCodeδ tagTr lineR (qCodeδC ρ rS roleOf hcoup uC εC) δcup a b x i rs := by
  induction i using Fin.addCases with
  | left k =>
    rw [offPairCell, qCodeδ, Fin.addCases_left, Fin.addCases_left]
    obtain ⟨⟨h1, h2⟩, hl⟩ := hg k rfl
    have hc : (refConfigL (List.ofFn a, List.ofFn b) rs).1 =
        refConfig (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) rs.1 :=
      refConfig_cond a b rs.1 h1 h2
    have hd : endLabel2 tagTr lineR ((withReaders T.signature).input k).length
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt) =
      wiresLabel (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
        ((rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).take ((withReaders T.signature).input k).length) := by
      unfold endLabel2 refConfigL
      have hm : (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).length =
          ((withReaders T.signature).input k).length := by rw [List.length_map, hl]
      rw [List.take_of_length_le (le_of_eq hm)]
      conv_rhs => rw [take_getD2 labDflt (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))) (hm ▸ hin k)]
      rw [hm]
    simp only [δKC, qCodeδC, wiresPath, List.take_zero, wiresLabel_nil, Fin.val_last, Fin.val_zero]
    rw [hc, hd]
    rfl
  | right a' =>
    rw [offPairCell, qCodeδ, Fin.addCases_right, Fin.addCases_right]

/-- **The offset cell at the sectors read off the configurations is the offsets of the sector law at a good code**,
with the offsets `qCodeδC` of the atoms. -/
theorem qCellAt_offCellC_good (hin : ∀ k, ((withReaders T.signature).input k).length ≤ 2) (a b : Fin kt → Fin D)
    (x : J₀) (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (hg : CodeGood (T := T) (N := N) o) :
    qCellAt (tagSteps tagTr) (codeTrOf lineR) (offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC) x
        (List.ofFn a, List.ofFn b) o =
      wordOff nb (QIsX ρ) (qOutQ ρ o) (qCodeδO tagTr lineR (qCodeδC ρ rS roleOf hcoup uC εC) δcup a b x o) ++
        wordOff nb (QIsX ρ) (qInpQ ρ o) (qCodeδI tagTr lineR (qCodeδC ρ rS roleOf hcoup uC εC) δcup a b x o) := by
  obtain ⟨bf, i, rs⟩ := o
  have hp : offPairCell tagTr lineR (δKC ρ rS tagTr lineR roleOf hcoup εC (refConfigL (List.ofFn a, List.ofFn b) rs).1
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt)) uC δcup i
        (refConfigL (List.ofFn a, List.ofFn b) rs).1
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt) =
      qCodeδ tagTr lineR (qCodeδC ρ rS roleOf hcoup uC εC) δcup a b x i rs :=
    offPairCellC_eq ρ rS tagTr lineR roleOf hcoup uC δcup εC hin a b x i rs hg
  unfold qCellAt offCellC offCell qCodeδO qCodeδI
  rw [hp]

end OffsetsC

section DataAtEC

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

variable (eC : ∀ (k : Fin (withReaders Tb.signature).coupons) (r : TagRefs), E (k, r))
  (gC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → Fin 2)

variable [DecidablePred (QIsX ρ)] (rdS : ∀ x, Fin (strandDim (d := sdT) sc x) → Fin 2) (rS : Fin Tb.letters → Bool)
  (uC : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (εC : ∀ k : Fin (withReaders Tb.signature).coupons, Config D → J₀ → J₀ → SecAtom ρ (k, qNoRefs))
  (δcup : Fin Tb.letters → ℕ → Fin 2)
  (pinC : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → Option (Fin 2))
  (fwd : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → QLocal)
  (acc : ∀ k : Fin (withReaders Tb.signature).coupons, Config D → Path J₀ ((withReaders Tb.signature).input k) → Prop)
  (cupTC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

include hBE hcupE hcoup in
open Classical in
/-- **The data of an exterior label at the indices read off the codes, at the offset and pin cells** (Lemma 17.27)
of a closed expression over atoms carrying good codes: as `qLabelDataAtE`, with the offsets those of the offset
cells at the sectors `εC` read off the configurations (`hoffC`) and the sectors of the matrix parts of the indexed
coupons at the offsets `qCodeδC` of these sectors (`hM₀s`), and the pins those of the pin cells (`hpinC`) with the
fixed twists of the indexed coupons at them (`hM₀pin`). -/
def qLabelDataAtEC (hin : ∀ k, ((withReaders Tb.signature).input k).length ≤ 2) (a b : Fin kt → Fin D) (x : J₀)
    (j : Fin nJ) {A : Type} {inp out : A → List (Fin Tb.letters)}
    (ocOf : A → QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (hi : inp = fun c => qInpQ ρ (ocOf c)) (ho : out = fun c => qOutQ ρ (ocOf c))
    (e : PExpr A inp out [] []) (mat : ∀ c, Matrix (WordIdx dQ (out c)) (WordIdx dQ (inp c)) L.K)
    (hm : ∀ c, HEq (mat c) (qMatUE ρ roleOf tagTr lineR BE cupE σ a b x
      ⟨ocOf c, qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x (ocOf c)⟩))
    (hg : ∀ o : AtomsOf e, CodeGood (T := Tb) (N := N) (ocOf o.1))
    (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)) (hnbX : ∀ x, QIsX ρ x → nb x ≠ 0)
    (hι : ι ^ 2 = -1) (hσι : σ ι = -ι)
    (hM₀s : ∀ t (a' : RefAtom (withReaders Tb.signature)) p q τ, EntrySec (QIsX ρ) rdS
      (posOut (qCodeδC ρ rS roleOf hcoup uC εC t a' (p 0) (p (Fin.last _))))
      (posIn (qCodeδC ρ rS roleOf hcoup uC εC t a' (p 0) (p (Fin.last _)))) τ
      (M₀E t ⟨a', eC a'.1 a'.2⟩ p q τ))
    (hcupsec : ∀ g a' p q τ, EntrySec (QIsX ρ) rdS (δcup a') (fun _ => 0) τ
      (qCupBase ρ (fun y l m => cM₀E y l m g τ) a' p q))
    (hoffC : ∀ o, offF o = qCellAt (tagSteps tagTr) (codeTrOf lineR)
      (offCellC ρ rS tagTr lineR nb roleOf hcoup uC δcup εC) x (List.ofFn a, List.ofFn b) o)
    (hM₀pin : ∀ t (a' : RefAtom (withReaders Tb.signature)) p q τ,
      TwistFixed (pinC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) (p 0) (p (Fin.last _))) τ
        (M₀E t ⟨a', eC a'.1 a'.2⟩ p q τ))
    (hpinC : ∀ o, pinF o = qCellAt (tagSteps tagTr) (codeTrOf lineR) (pinCell tagTr lineR pinC) x
      (List.ofFn a, List.ofFn b) o)
    (hBs : ∀ t (a' : RefAtom (withReaders Tb.signature)) (e' : E a') p q,
      QLocalForm nb bx ι (fun τ => BsE t ⟨a', e'⟩ p q τ) (fwd a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) (p 0)
        (p (Fin.last ((withReaders Tb.signature).input a'.1).length))))
    (hacc : ∀ (t : Fin kt → Fin D) k r p,
      (fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (k, r) p).isSome ↔
      acc k (refConfig (List.ofFn t, List.ofFn t) r) p)
    (hcupB : ∀ a' τc l (v₀ v₁ : LabVal D (1 + 2 * N)) p q,
      QLocalForm nb bx ι (fun τ => qCupBase ρ (fun y l' m => cBsE y l' m (gC a' τc l v₀ v₁) τ) a' p q)
        (cupTC a' τc l v₀ v₁))
    (htq : tq = qTabQ (tagSteps tagTr) (codeTrOf lineR) (bitCellC ρ tagTr lineR nb fwd acc cupTC) x
      (List.ofFn a, List.ofFn b))
    (Xd : QXPathData nb (PExpr.liftAtoms e) (fun c : AtomsOf e => offF (ocOf c.1))
      (qBitTableOf tq fun o : AtomsOf e => ocOf o.1) (fun k => χF (ocOf (PExpr.atomOf (PExpr.liftAtoms e) k).1)))
    (hopen : ∀ p, ¬ Xd.closed p → ∃ k f, xPathOf nb (PExpr.liftAtoms e) (fun c : AtomsOf e => offF (ocOf c.1)) k = p ∧
      pinF (ocOf (PExpr.atomOf (PExpr.liftAtoms e) k).1) = some f)
    (hR : AtomForm par sc
      (fun aw => ∑ τ, qWeight ι aw.2 τ • qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x
        ⟨ocOf aw.1.1, qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x (ocOf aw.1.1)⟩ τ)
      (qAtomProg (fun o : AtomsOf e => atomQ (ocOf o.1)) (instantiateRefL (tabOfProgramAt tabP j)
        (List.ofFn a, List.ofFn b)) codeLetter Tab))
    (hH : ∀ o : AtomsOf e, ∀ (c : Fin 4), ∀ tb ∈ atomQ (ocOf o.1),
      MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabP j) (List.ofFn a, List.ofFn b))
        codeLetter [c] (tb.1, (tb.2, 0))))) :
    QLabelData nb codeLetter L par Tab tabP sc (fun c => atomQ (ocOf c)) ocOf tq offF pinF χF ι j
      (List.ofFn a, List.ofFn b) e mat :=
  qLabelDataOcE ρ roleOf tagTr lineR BE cupE σ sc spS M₀E BsE hBE cM₀E cBsE hcupE codeLetter par Tab tabP nb atomQ tq
    offF pinF χF ι a b x j (List.ofFn a, List.ofFn b) ocOf
    (fun c => qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x (ocOf c))
    hi ho e mat hm bx (secRdOf nb rdS) (fun c => offF (ocOf c.1)) (fun _ => rfl)
    (fun c τ j' i' hne => by
      beta_reduce at hne
      rw [qM₀CE_idx ρ roleOf tagTr lineR σ sc M₀E cM₀E eC gC a b x (ocOf c.1) τ] at hne
      have h := secLaw_qM₀C ρ roleOf tagTr lineR (QIsX ρ) sc rdS (fun t a' => M₀E t ⟨a', eC a'.1 a'.2⟩)
        (fun y l m => cM₀E y l m (qCodeSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) x (ocOf c.1))) σ
        (qCodeδC ρ rS roleOf hcoup uC εC) δcup hM₀s (hcupsec _) nb hnbX a b x (ocOf c.1) τ j' i' hne
      beta_reduce
      rw [hoffC, qCellAt_offCellC_good ρ rS tagTr lineR nb roleOf hcoup uC δcup εC hin a b x _ (hg c)]
      exact h)
    (fun c => by
      rw [htq]
      exact qLocalForm_qBtCEC ρ roleOf tagTr lineR nb bx ι σ fwd acc cupTC hcoup eC gC BsE cBsE hBs hacc hcupB hι hσι
        a b x (ocOf c.1) (hg c))
    Xd (fun c => pinF (ocOf c.1)) (fun _ => rfl)
    (fun c τ j' i' hne f hf => by
      beta_reduce at hne
      rw [qM₀CE_idx ρ roleOf tagTr lineR σ sc M₀E cM₀E eC gC a b x (ocOf c.1) τ] at hne
      change pinF (ocOf c.1) = some f at hf
      rw [hpinC, qCellAt_pinCell tagTr lineR pinC hin a b x _ (hg c)] at hf
      exact pinLaw_qM₀C ρ roleOf tagTr lineR sc (fun t a' => M₀E t ⟨a', eC a'.1 a'.2⟩)
        (fun y l m => cM₀E y l m (qCodeSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) x (ocOf c.1))) σ
        (fun t a' l d => pinC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) l d) hM₀pin
        a b x (ocOf c.1) τ j' i' hne f hf)
    hopen hR hH

end DataAtEC

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
