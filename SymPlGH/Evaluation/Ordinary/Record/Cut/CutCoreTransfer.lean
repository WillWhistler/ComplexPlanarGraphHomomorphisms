module

public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProductAlg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImplsKeys
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCorePins
public import SymPlGH.Evaluation.Ordinary.Record.PhysRecordZValue
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableTransferLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PassageOne
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainEmpty
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MultResolutionTransfer
public import SymPlGH.Evaluation.Ordinary.TwistStar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs at the cut on algebraic tables

Lemma 17.29 (the finite tables can be chosen over a fixed number field for the evaluation and all
its tests). Take the inputs at the cut in the word gauge of their fibre
(`CutRecordCore.gauge`), where the tensor maps and coherence maps are permutation matrices. Their tables are the fibre
matrices of the finitely many generators of the palette of the assembly (`cutFiniteGens`), and the further entries are
the opened points of the code letter, the odd generator and its twists at the edges, the tags, the matrix units of the
letters, the implementers and three scalars: the weight of the loop average, its inverse, and the scalar of the passage
of the code (`CutAux`, `cutAuxVal`). The fixed-table corollary
(`exists_algebraic_tableFibre`) gives algebraic values of all of them at which every polynomial identity with algebraic
coefficients still holds; the fibre on these tables (`tableFibre`) carries inputs at the cut
(`cutRecordInputs_of_core`): every law of the inputs is such an identity of jointly polynomial readings, the code maps
being algebraic (`CutRecordCore.opsB_algebraic`), so are the read projections (`CutRecordCore.RP_algebraic`), and the
cups of the letters are algebraic by hypothesis; the passages of every power of the code follow from the transferred
passage of the code letter (`passageK_exists`), and the tables the assembly reads are algebraic.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp sgn)

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk
attribute [local instance] CutRecordCore.nD CutRecordCore.nB

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

section Entries

variable {L : Type} {F : Alphabet L} {n : ℕ} (σ : Fin n → L) {K : Subfield ℂ} (hK : ∀ z ∈ K, star z ∈ K)

include hK in
/-- **A map of words of one letter as a map of the letter has its entries in a conjugation-closed subfield
containing those of the map.** -/
theorem genLetter_entriesIn (w₁ w₂ : List (Fin n)) (x : Fin n) (h₁ : w₁ = [x]) (h₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) (hc : EntriesIn K c.1) :
    EntriesIn K (genLetter σ w₁ w₂ x h₁ h₂ c).1 := by
  subst h₁ h₂
  exact (entriesIn_ofEquiv _).mul (hc.mul ((entriesIn_ofEquiv _).conjTranspose hK))

include hK in
/-- **The exchange of the strand past a line from coupons has its entries in a conjugation-closed subfield containing
those of the coupons.** -/
theorem genSwap_entriesIn (wc₁ wc₂ we₁ we₂ wf₁ wf₂ : List (Fin n)) (l a x y : Fin n) (hc₁ : wc₁ = [a])
    (hc₂ : wc₂ = [x, y]) (he₁ : we₁ = [l, x]) (he₂ : we₂ = [x, l]) (hf₁ : wf₁ = [l, y]) (hf₂ : wf₂ = [y, l])
    (cc : F.homSpan (ofList σ wc₁) (ofList σ wc₂)) (ce : F.homSpan (ofList σ we₁) (ofList σ we₂))
    (cf : F.homSpan (ofList σ wf₁) (ofList σ wf₂)) (hcc : EntriesIn K cc.1) (hce : EntriesIn K ce.1)
    (hcf : EntriesIn K cf.1) :
    EntriesIn K (genSwap σ wc₁ wc₂ we₁ we₂ wf₁ wf₂ l a x y hc₁ hc₂ he₁ he₂ hf₁ hf₂ cc ce cf).1 := by
  subst hc₁ hc₂ he₁ he₂ hf₁ hf₂
  have hO : ∀ z : Fin n, EntriesIn K (oneRead (F := F) σ z).1 := fun z => entriesIn_ofEquiv _
  have hcup : EntriesIn K (gen12 σ [a] [x, y] a x y rfl rfl cc).1 :=
    ((entriesIn_one.kronecker (hO y)).mul hcc).mul ((hO a).conjTranspose hK)
  have hE : EntriesIn K (gen22 σ [l, x] [x, l] l x rfl rfl ce).1 :=
    ((entriesIn_one.kronecker (hO l)).mul hce).mul ((entriesIn_one.kronecker (hO x)).conjTranspose hK)
  have hF : EntriesIn K (gen22 σ [l, y] [y, l] l y rfl rfl cf).1 :=
    ((entriesIn_one.kronecker (hO l)).mul hcf).mul ((entriesIn_one.kronecker (hO y)).conjTranspose hK)
  exact ((((((((hcup.conjTranspose hK).kronecker entriesIn_one).mul ((entriesIn_ofEquiv _).conjTranspose hK)).mul
    (entriesIn_one.kronecker hF)).mul (entriesIn_ofEquiv _)).mul (hE.kronecker entriesIn_one)).mul
      ((entriesIn_ofEquiv _).conjTranspose hK)).mul (entriesIn_one.kronecker hcup))

end Entries

section Aux

variable [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)

/-- **The further entries of the transfer**: the entries of the opened points of the code letter, of the odd
generator and of its twists at the edges, of the tags and of the left and right matrix units of the letters, three
scalars, and the entries of the implementers. -/
abbrev CutAux : Type :=
  (Σ a : I.J₀, (Fin I.Dp × I.Rg.Idx codeLetter a a) ⊕
      (I.Rg.Idx (.letter (cutL .even)) a a ⊕ (Bool × Bool × I.Rg.Idx (.letter (cutL .even)) a a))) ⊕
    (Σ y : PLetter Lf.period, Σ _ : I.Gy y, Σ ab : I.J₀ × I.J₀,
      I.Rg.Idx (.letter y) ab.1 ab.2 × I.Rg.Idx (.letter y) ab.1 ab.2) ⊕
    (Σ y : PLetter Lf.period, Σ _ : I.Blk × Fin I.B × Fin I.B, Σ ab : I.J₀ × I.J₀,
      I.Rg.Idx (.letter y) ab.1 ab.2 × I.Rg.Idx (.letter y) ab.1 ab.2) ⊕
    (Σ y : PLetter Lf.period, Σ _ : I.Blk × Fin I.B × Fin I.B, Σ ab : I.J₀ × I.J₀,
      I.Rg.Idx (.letter y) ab.1 ab.2 × I.Rg.Idx (.letter y) ab.1 ab.2) ⊕
      (Unit ⊕ Unit ⊕ Unit ⊕ (GateKey Lf.period I.J₀ × Bool × I.Blk × Fin I.B × Fin I.B))

/-- The values of the further entries. -/
def cutAuxVal (pv : ∀ a : I.J₀, Fin I.Dp → I.Rg.Idx codeLetter a a → ℂ)
    (Tf : ∀ y, I.Gy y → ∀ a b, Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ)
    (mL mR : ∀ y : PLetter Lf.period, I.Blk → Fin I.B → Fin I.B → ∀ a b : I.J₀,
      Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ) (s₀ s₁ s₂ : ℂ)
    (impl : GateImpls I.Blk I.B Lf.period I.J₀) (uq : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (vq : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) :
    CutAux I → ℂ
  | .inl ⟨a, .inl (i, k)⟩ => pv a i k
  | .inl ⟨a, .inr (.inl j)⟩ => uq a j
  | .inl ⟨a, .inr (.inr (o, b, j))⟩ => vq o b a j
  | .inr (.inl ⟨y, g, ab, i, j⟩) => Tf y g ab.1 ab.2 i j
  | .inr (.inr (.inl ⟨y, ⟨bk, p, p'⟩, ab, i, j⟩)) => mL y bk p p' ab.1 ab.2 i j
  | .inr (.inr (.inr (.inl ⟨y, ⟨bk, p, p'⟩, ab, i, j⟩))) => mR y bk p p' ab.1 ab.2 i j
  | .inr (.inr (.inr (.inr (.inl ())))) => s₀
  | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => s₁
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => s₂
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k, b, bk, r, r'⟩)))))) =>
    if b then (impl.at k).W bk r r' else (impl.at k).Wi bk r r'

/-- The opened points read from values of the further entries. -/
def cutPv (w : CutAux I → ℂ) : ∀ a : I.J₀, Fin I.Dp → I.Rg.Idx codeLetter a a → ℂ :=
  fun a i k => w (.inl ⟨a, .inl (i, k)⟩)

/-- The odd generator read from values of the further entries. -/
def cutU (w : CutAux I → ℂ) : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ :=
  fun a j => w (.inl ⟨a, .inr (.inl j)⟩)

/-- The twists of the odd generator at the edges read from values of the further entries: `b = false` for the left
twist, `b = true` for the right one. -/
def cutVq (w : CutAux I → ℂ) : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ :=
  fun o b a j => w (.inl ⟨a, .inr (.inr (o, b, j))⟩)

/-- The tags read from values of the further entries. -/
def cutTf (w : CutAux I → ℂ) :
    ∀ y, I.Gy y → ∀ a b, Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ :=
  fun y g a b => Matrix.of fun i j => w (.inr (.inl ⟨y, g, (a, b), i, j⟩))

/-- The left matrix units read from values of the further entries. -/
def cutML (w : CutAux I → ℂ) : ∀ y : PLetter Lf.period, I.Blk → Fin I.B → Fin I.B → ∀ a b : I.J₀,
    Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ :=
  fun y bk p p' a b => Matrix.of fun i j => w (.inr (.inr (.inl ⟨y, (bk, p, p'), (a, b), i, j⟩)))

/-- The right matrix units read from values of the further entries. -/
def cutMR (w : CutAux I → ℂ) : ∀ y : PLetter Lf.period, I.Blk → Fin I.B → Fin I.B → ∀ a b : I.J₀,
    Matrix (I.Rg.Idx (.letter y) a b) (I.Rg.Idx (.letter y) a b) ℂ :=
  fun y bk p p' a b => Matrix.of fun i j => w (.inr (.inr (.inr (.inl ⟨y, (bk, p, p'), (a, b), i, j⟩))))

end Aux

section Transfer

variable [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}

/-- **The inputs at the cut in the word gauge of their fibre** (`CutRecordCore.gauge`), with the grading transported
to the word gauge (`RegularFibre.wordPar`). -/
abbrev cutGauged (I : CutRecordCore T) : CutRecordCore T :=
  I.gauge I.Rg.wordGauge I.Rg.wordGauge_letterTrivial (I.Rg.wordPar I.par) (I.Rg.wordGauge_par I.par I.hparJ)
    (fun _ _ => rfl)

/-- **The inputs at the cut on algebraic tables** (Lemma 17.29): inputs at the cut whose cups of
the letters are algebraic give inputs at the cut with algebraic tables, on the fibre of the transferred tables of the
word gauge. -/
theorem cutRecordInputs_of_core (I : CutRecordCore T)
    (hCupAlg : ∀ x i j, IsAlgebraic ℚ ((cutGenRead I.toCutPalData (.cup x)).1 i j)) :
    Nonempty (CutRecordInputs T) := by
  classical
  -- the inputs in the word gauge of their fibre, and the algebraic code maps
  obtain ⟨hcounit, hcopy, hKK, hKY⟩ := I.opsB_algebraic
  -- the scalars of the cup of the loop average and of the passage of the code letter
  have hPz := I.hPz
  obtain ⟨κω, hκω, hωalg⟩ := Palette.recordZ_rReal_scaled scale I.Z I.hZalg hPz I.hω
  have hgenB : ∀ {X Y : Word (PLetter Lf.period)} (g : (cutPalB I.toCutPalData).Gen X Y),
      ∃ (s : ℂ) (A : Mat (cutPalB I.toCutPalData).dim X Y), (∀ i j, IsAlgebraic ℚ (A i j)) ∧
        (cutPalB I.toCutPalData).read g = s • A := fun g => ray_of_scaled (cutGen_ray I.toCutPalData g)
  obtain ⟨s₁, A₁, hA₁r, hA₁, hMk₁⟩ := rreal_ray hgenB (I.hMk 1)
  -- the odd generator at multiplicity two
  let uq0 : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ := fun a j =>
    if h : I.μ = 2 then Classical.choose ((cutGauged I).hqueer h) a j else 0
  -- its twists at the edges
  let vq0 : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ := fun o b a j =>
    if h : I.μ = 2 then
      (if b then Classical.choose (Classical.choose_spec (Classical.choose_spec ((cutGauged I).hqueer h)).2.2) o a j
        else Classical.choose (Classical.choose_spec ((cutGauged I).hqueer h)).2.2 o a j)
    else 0
  -- the further entries and their transferred values
  have hq₀ : star κω * κω * I.qw ≠ 0 := mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hκω) hκω) I.hqw
  obtain ⟨t, wa, ht, htalg, hwalg, htr⟩ := exists_algebraic_tableFibre I.Rg (cutFiniteGens I.toCutPalData)
    (cutStdCups I) (cutAuxVal I (cutGauged I).C.pv I.Tf I.mL I.mR (star κω * κω * I.qw)
        (star κω * κω * I.qw)⁻¹ s₁ I.impl uq0 vq0)
  set zT := Sum.elim (fibreTables (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData))
    (cutAuxVal I (cutGauged I).C.pv I.Tf I.mL I.mR (star κω * κω * I.qw) (star κω * κω * I.qw)⁻¹ s₁ I.impl uq0
      vq0) with hzT
  set wT := Sum.elim t wa with hwT
  have hwall : ∀ v, IsAlgebraic ℚ (wT v) := fun v => by
    cases v
    · exact htalg _
    · exact hwalg _
  -- the further entries are jointly polynomial
  have hpv : ∀ (a : I.J₀) (i : Fin I.Dp), JVec zT wT ((cutGauged I).C.pv a i) (cutPv I wa a i) :=
    fun a i => JVec.of fun k => JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inl ⟨a, .inl (i, k)⟩))
  have huv : ∀ a : I.J₀, JVec zT wT (uq0 a) (cutU I wa a) :=
    fun a => JVec.of fun j => JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inl ⟨a, .inr (.inl j)⟩))
  have hvv : ∀ o b (a : I.J₀), JVec zT wT (vq0 o b a) (cutVq I wa o b a) :=
    fun o b a => JVec.of fun j => JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inl ⟨a, .inr (.inr (o, b, j))⟩))
  have hT : ∀ y g a b, JMat zT wT (I.Tf y g a b) (cutTf I wa y g a b) :=
    fun y g a b => JMat.of fun i j =>
      JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inr (Sum.inl ⟨y, g, (a, b), i, j⟩)))
  have hmL : ∀ y bk p p' a b, JMat zT wT (I.mL y bk p p' a b) (cutML I wa y bk p p' a b) :=
    fun y bk p p' a b => JMat.of fun i j =>
      JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨y, (bk, p, p'), (a, b), i, j⟩))))
  have hmR : ∀ y bk p p' a b, JMat zT wT (I.mR y bk p p' a b) (cutMR I wa y bk p p' a b) :=
    fun y bk p p' a b => JMat.of fun i j =>
      JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨y, (bk, p, p'), (a, b), i, j⟩)))))
  have hs₀ : JNum zT wT (star κω * κω * I.qw) (wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) :=
    JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
  have hs₁ : JNum zT wT (star κω * κω * I.qw)⁻¹ (wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) :=
    JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
  have hs₂ : JNum zT wT s₁ (wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) :=
    JNum.var (z := zT) (w := wT) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))
  -- the implementers of the gates are unknowns of the transfer
  have hWv : ∀ k b bk r r', JNum zT wT (if b then (I.impl.at k).W bk r r' else (I.impl.at k).Wi bk r r')
      (wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, b, bk, r, r'⟩)))))))) :=
    fun k b bk r r' => JNum.var (z := zT) (w := wT)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, b, bk, r, r'⟩))))))))
  let Wt : GateKey Lf.period I.J₀ → Bool → I.Blk → Matrix (Fin I.B) (Fin I.B) ℂ := fun k b bk =>
    Matrix.of fun r r' => wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, b, bk, r, r'⟩)))))))
  have hWm : ∀ k bk, JMat zT wT ((I.impl.at k).W bk) (Wt k true bk) := fun k bk =>
    JMat.of fun r r' => by
      have h := hWv k true bk r r'
      simp only [ite_true] at h
      exact h
  have hWim : ∀ k bk, JMat zT wT ((I.impl.at k).Wi bk) (Wt k false bk) := fun k bk =>
    JMat.of fun r r' => by
      have h := hWv k false bk r r'
      simp only [Bool.false_eq_true, ite_false] at h
      exact h
  let impl' : GateImpls I.Blk I.B Lf.period I.J₀ := GateImpls.ofAt fun k =>
    (I.impl.at k).withMats (Wt k true) (Wt k false)
      (fun bk => JMat.eq_of htr ((hWm k bk).mul (hWim k bk)) JMat.one ((I.impl.at k).mul_inv bk))
      (fun bk => JMat.eq_of htr ((hWim k bk).mul (hWm k bk)) JMat.one ((I.impl.at k).inv_mul bk))
  have himpl' : impl'.Alg := GateImpls.ofAt_alg _ fun k bk r r' =>
    ⟨hwalg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, true, bk, r, r'⟩))))))),
      hwalg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, false, bk, r, r'⟩)))))))⟩
  -- the code fibre on the transferred tables and its passages
  let C' : CodeFibre (PlainPalette.empty (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t
    ht)).fibre I.Dp := CodeFibre.transfer htr (cutGauged I).C (cutPv I wa) hpv
  have hP₁ : PassageK (cutGauged I).C 1 (s₁ • A₁) (Submodule.smul_mem _ s₁ hA₁r.mem) :=
    PassageK.congr (cutGauged I).C ((cutGauged I).hpass 1) hMk₁ _
  have hP₁' := PassageK.transfer (C₂ := C') htr hpv hA₁r.mem hA₁ hs₂ hP₁
  have hex := passageK_exists
    (passOne_real (hA₁r.smul (wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))
    (passage_of_passageK_one C' (hA₁r.smul _) hP₁')
  -- the weight of the loop average on the transferred tables
  have hω₀mem : κω • I.ω ∈ (cutPalB I.toCutPalData).homSpan _ _ := Submodule.smul_mem _ κω I.toCutPalData.ω_memB
  have hω₀alg : ∀ i j, IsAlgebraic ℚ ((κω • I.ω) i j) := fun i j => by
    simpa only [Matrix.smul_apply, smul_eq_mul] using hωalg i j
  have hwt₁ := loopAvg_transfer (P₂ := PlainPalette.empty (tableFibre (I.Rg.gauge I.Rg.wordGauge)
    (cutFiniteGens I.toCutPalData) t ht)) htr hω₀mem hω₀alg I.x₀ I.y hs₀
    (loopAvg_smul κω I.toCutPalData.ω_memB I.x₀ I.y (cutGauged I).hwt)
  have hinv := JNum.eq_of htr (hs₀.mul hs₁) (JNum.const isAlgebraic_one) (mul_inv_cancel₀ hq₀)
  have hq₀' : wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  -- the fibre maps the inputs read are jointly polynomial
  have jmap : ∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB I.toCutPalData).homSpan X Y),
      (∀ i j, IsAlgebraic ℚ (f.1 i j)) → ∀ a b, JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).map f a b)
        ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).map f a b) :=
    fun f hf a b => jmat_map I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht f hf a b
  have jrole : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) (a c : I.J₀),
      JMat zT wT (cutRoleF T R (cutGauged I).Pp k h a c) (cutRoleF T R (PlainPalette.empty (tableFibre
        (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht)) k h a c) :=
    fun R k h a c => jmap ⟨gRZ T R I.Z ((physRoles T R).coupon k) h, (gRZ_rRealB I.toCutPalData T R _ h).mem⟩
      (fun i j => mem_algNum.mp (gRZ_mem_algNum T R I.Z _ h i j)) a c
  have jsL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (w : List (Fin (physTables T R).letters)) (k : ℕ) (i : I.Blk) (p p' : Fin I.B) (a c : I.J₀),
      JMat zT wT (cutShape T R (cutGauged I).Pp I.mL w k i p p' a c) (cutShape T R (PlainPalette.empty (tableFibre
        (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht)) (cutML I wa) w k i p p' a c) :=
    fun R w k i p p' a c => jmat_shapeAt I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _
      (someL (physLetterT T R)) (fun x a b => I.mL (someL (physLetterT T R) x) i p p' a b)
      (fun x a b => cutML I wa (someL (physLetterT T R) x) i p p' a b) (fun x a b => hmL _ i p p' a b) w k a c
  have jsR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (w : List (Fin (physTables T R).letters)) (k : ℕ) (i : I.Blk) (p p' : Fin I.B) (a c : I.J₀),
      JMat zT wT (cutShape T R (cutGauged I).Pp I.mR w k i p p' a c) (cutShape T R (PlainPalette.empty (tableFibre
        (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht)) (cutMR I wa) w k i p p' a c) :=
    fun R w k i p p' a c => jmat_shapeAt I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _
      (someL (physLetterT T R)) (fun x a b => I.mR (someL (physLetterT T R) x) i p p' a b)
      (fun x a b => cutMR I wa (someL (physLetterT T R) x) i p p' a b) (fun x a b => hmR _ i p p' a b) w k a c
  have hmLc : ∀ k y bk p p' a b,
      JMat zT wT (unitConjF (I.impl.at k) I.mL y bk p p' a b) (unitConjF (impl'.at k) (cutML I wa) y bk p p' a b) :=
    fun k y bk p p' a b => by
      rw [show impl'.at k = _ from GateImpls.at_ofAt _ k]
      unfold unitConjF UnitImpl.conj UnitImpl.withMats
      exact JMat.sum _ fun r _ => JMat.sum _ fun r' _ =>
        JMat.smul ((JMat.entry (hWm k bk) r p).mul (JMat.entry (hWim k bk) p' r')) (hmL y _ r r' a b)
  have hmRc : ∀ k y bk p p' a b,
      JMat zT wT (unitConjF (I.impl.at k) I.mR y bk p p' a b) (unitConjF (impl'.at k) (cutMR I wa) y bk p p' a b) :=
    fun k y bk p p' a b => by
      rw [show impl'.at k = _ from GateImpls.at_ofAt _ k]
      unfold unitConjF UnitImpl.conj UnitImpl.withMats
      exact JMat.sum _ fun r _ => JMat.sum _ fun r' _ =>
        JMat.smul ((JMat.entry (hWm k bk) r p).mul (JMat.entry (hWim k bk) p' r')) (hmR y _ r r' a b)
  have jsLc : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (k : GateKey Lf.period I.J₀)
      (w : List (Fin (physTables T R).letters)) (k' : ℕ) (i : I.Blk) (p p' : Fin I.B) (a c : I.J₀),
      JMat zT wT (cutShape T R (cutGauged I).Pp (unitConjF (I.impl.at k) I.mL) w k' i p p' a c)
        (cutShape T R (PlainPalette.empty (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht))
          (unitConjF (impl'.at k) (cutML I wa)) w k' i p p' a c) :=
    fun R k w k' i p p' a c => jmat_shapeAt I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _
      (someL (physLetterT T R)) (fun x a b => unitConjF (I.impl.at k) I.mL (someL (physLetterT T R) x) i p p' a b)
      (fun x a b => unitConjF (impl'.at k) (cutML I wa) (someL (physLetterT T R) x) i p p' a b)
      (fun x a b => hmLc k _ i p p' a b) w k' a c
  have jsRc : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (k : GateKey Lf.period I.J₀)
      (w : List (Fin (physTables T R).letters)) (k' : ℕ) (i : I.Blk) (p p' : Fin I.B) (a c : I.J₀),
      JMat zT wT (cutShape T R (cutGauged I).Pp (unitConjF (I.impl.at k) I.mR) w k' i p p' a c)
        (cutShape T R (PlainPalette.empty (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht))
          (unitConjF (impl'.at k) (cutMR I wa)) w k' i p p' a c) :=
    fun R k w k' i p p' a c => jmat_shapeAt I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _
      (someL (physLetterT T R)) (fun x a b => unitConjF (I.impl.at k) I.mR (someL (physLetterT T R) x) i p p' a b)
      (fun x a b => unitConjF (impl'.at k) (cutMR I wa) (someL (physLetterT T R) x) i p p' a b)
      (fun x a b => hmRc k _ i p p' a b) w k' a c
  have jΓ : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (e' : ZMod 2)
      (w : List (Fin (physTables T R).letters)) (a c : I.J₀),
      JMat zT wT (cutParPow T R (cutGauged I).Pp (cutGauged I).par e' w a c)
        (cutParPow T R (PlainPalette.empty (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t
          ht)) (I.Rg.wordPar I.par) e' w a c) :=
    fun R e' w a c => jmat_shapeAt I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _
      (someL (physLetterT T R))
      (fun x a b => gradingOp fun s : I.Rg.Idx (.letter (someL (physLetterT T R) x)) a b => e' * I.par _ a b s)
      (fun x a b => gradingOp fun s : I.Rg.Idx (.letter (someL (physLetterT T R) x)) a b => e' * I.par _ a b s)
      (fun x a b => JMat.const (gradingOp_algebraic _)) w 0 a c
  have jcup : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period)
      (l m : I.J₀), JMat zT wT (cupKB (physRoles T R) (cutGauged I).Pp.fibre (physLetterT T R) (cutLB T R) x l m)
        (cupKB (physRoles T R) (PlainPalette.empty (tableFibre (I.Rg.gauge I.Rg.wordGauge)
          (cutFiniteGens I.toCutPalData) t ht)).fibre (physLetterT T R) (cutLB T R) x l m) :=
    fun R x l m => jmat_cupKB (physRoles T R) I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _
      (cutLB T R) x
      (hCupAlg x) l m
  have jcc : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : I.J₀) (i : Fin I.Dp),
      JMat zT wT (codeCompOf (cutGauged I).C ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ b c i)
        (codeCompOf C' ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ b c i) :=
    fun x b c i => jmat_codeCompOf hpv (⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ : (cutPalB I.toCutPalData).homSpan _ _)
      (I.hRQalg x) b c i
  have jRP : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : I.J₀),
      JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)
        ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).map
          ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) :=
    fun x b c => jmap (⟨I.RP x, I.toCutPalData.RP_memB x⟩ : (cutPalB I.toCutPalData).homSpan _ _) (I.RP_algebraic x) b c
  have jTGS : ∀ (y : PLetter Lf.period) (h : I.Gl) (a b : I.J₀),
      JMat zT wT (tagGradeSum I.Tf I.grOf y h a b) (tagGradeSum (cutTf I wa) I.grOf y h a b) :=
    fun y h a b => JMat.sum _ fun g _ => hT y g a b
  have jG : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (h : I.Gl)
      (w : List (Fin (physTables T R).letters)) (k : ℕ) (a c : I.J₀),
      JMat zT wT (cutGrade T R (cutGauged I).Pp I.Tf I.grOf h w k a c) (cutGrade T R (PlainPalette.empty (tableFibre
        (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht)) (cutTf I wa) I.grOf h w k a c) :=
    fun R h w k a c => jmat_shapeAt I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _
      (someL (physLetterT T R)) (fun x a b => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) x) h a b)
      (fun x a b => tagGradeSum (cutTf I wa) I.grOf (someL (physLetterT T R) x) h a b)
      (fun x a b => jTGS _ h a b) w k a c
  -- the inputs on the transferred tables
  -- the odd central involution at multiplicity two: its laws and the algebraicity of its multiplications
  have hqLA : ∀ h : I.μ = 2,
      queerLawsAt I.toCutPalData T (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht)
        (PlainPalette.empty _) C' I.e (I.Rg.wordPar I.par) (cutTf I wa)
        I.grOf I.lineR (cutU I wa) ∧
      ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
        (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
        (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
        (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even]) (a b : I.J₀),
        (∀ i j, (tableFibre (I.Rg.gauge I.Rg.wordGauge)
          (cutFiniteGens I.toCutPalData) t ht).leftMulMat (cutMulG I.toCutPalData T R hc hw₁ hw₂)
            (cutU I wa a) b i j ∈ algNum) ∧
        ∀ (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
          (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
          (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
          (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
          (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
          (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
          (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
          (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
          (h₄ : cutSigOut T R (.cap (!o)) = []),
          (∀ i j, (tableFibre (I.Rg.gauge I.Rg.wordGauge)
            (cutFiniteGens I.toCutPalData) t ht).leftMulMat (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄)
              (cutU I wa a) b i j ∈
            algNum) ∧
          ∀ i j, (tableFibre (I.Rg.gauge I.Rg.wordGauge)
            (cutFiniteGens I.toCutPalData) t ht).rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂)
              (cutU I wa a) b i j ∈ algNum := by
    intro h
    have hU : ∀ a, JVec zT wT (Classical.choose ((cutGauged I).hqueer h) a) (cutU I wa a) := fun a => by
      have e : uq0 a = Classical.choose ((cutGauged I).hqueer h) a := by
        funext j
        show (if h' : I.μ = 2 then _ else _) = _
        split_ifs
        rfl
      rw [← e]
      exact huv a
    have hspec := Classical.choose_spec ((cutGauged I).hqueer h)
    -- the reader of the unit grade and the images under it of the coordinate vectors, in its range
    have hTg : ∀ a, JMat zT wT (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a)
        (tagGradeSum (cutTf I wa) I.grOf (cutL .even) 1 a a) := fun a => by
      unfold tagGradeSum
      exact JMat.sum _ fun g _ => hT _ g a a
    have hPN : ∀ a (j : I.Rg.Idx (.letter (cutL .even)) a a),
        (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a).mulVec ((tagGradeSum I.Tf I.grOf (cutL .even) 1 a a).mulVec
          (Pi.single j 1)) = (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a).mulVec (Pi.single j 1) := fun a j => by
      rw [Matrix.mulVec_mulVec, I.tagGradeSum_mul_self]
    have hV : ∀ o b a, JVec zT wT (if b then Classical.choose (Classical.choose_spec hspec.2.2) o a
        else Classical.choose hspec.2.2 o a) (cutVq I wa o b a) := fun o b a => by
      have e : vq0 o b a = if b then Classical.choose (Classical.choose_spec hspec.2.2) o a
          else Classical.choose hspec.2.2 o a := by
        funext j
        show (if h' : I.μ = 2 then _ else _) = _
        split_ifs <;> rfl
      rw [← e]
      exact hvv o b a
    refine ⟨⟨fun R hc hr hw₁ hw₂ hv₀ hv₁ a => ?_,
      fun R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ a j z => ?_, fun o a => cutVq I wa o false a,
      fun o a => cutVq I wa o true a, fun R o he he₁ he₂ hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ a c => ?_,
      fun o => ⟨fun {extra} R hc hr hw₁ hw₂ hv₀ hv₁ a => ?_, fun {extra} R hc hr hw₁ hw₂ hv₀ hv₁ a => ?_⟩⟩, ?_⟩
    pick_goal 3
    · -- the fibre identities of the edges
      have hE := (Classical.choose_spec (Classical.choose_spec hspec.2.2)).1 R o he he₁ he₂ hs hs₁ hs₂ hcu hca h₁ h₂
        h₃ h₄ a c
      have hLa : ∀ i j, IsAlgebraic ℚ ((cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄).1 i j) := fun i j =>
        mem_algNum.mp (contract12_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB I.toCutPalData T R _ hcu).mem⟩
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.cap (!o))) hca, (gRZ_rRealB I.toCutPalData T R _ hca).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hcu i j)
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hca i j) i j)
      have hRa : ∀ i j, IsAlgebraic ℚ ((cutActRXG I.toCutPalData T R o hs hs₁ hs₂).1 i j) := fun i j =>
        mem_algNum.mp (adj12_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ _ _ hs₁ hs₂
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.split o)) hs, (gRZ_rRealB I.toCutPalData T R _ hs).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hs i j) i j)
      have hEa : ∀ i j, IsAlgebraic ℚ ((cutEdgeG I.toCutPalData T R o he he₁ he₂).1 i j) := fun i j =>
        mem_algNum.mp (genLetter_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ he₁ he₂
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.edge o)) he, (gRZ_rRealB I.toCutPalData T R _ he).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ he i j) i j)
      have jL : ∀ {b : I.J₀} {x x' : I.Rg.Idx (.letter (cutL .even)) b b → ℂ}, JVec zT wT x x' → ∀ e : I.J₀,
          JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMulMat (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) x e)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMulMat
              (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) x' e) := fun hx e => JMat.of fun i' j' => by
        unfold RegularFibre.leftMulMat RegularFibre.leftMul
        exact ((jmap _ hLa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ hx (JVec.single j')))).entry i'
      have jR : ∀ {b : I.J₀} {x x' : I.Rg.Idx (.letter (cutL .even)) b b → ℂ}, JVec zT wT x x' → ∀ e : I.J₀,
          JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) x e)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).rightMulMat
              (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) x' e) := fun hx e => JMat.of fun i' j' => by
        unfold RegularFibre.rightMulMat RegularFibre.rightMul
        exact ((jmap _ hRa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ (JVec.single j') hx))).entry i'
      have jE := jmap _ hEa a c
      have jG : JMat zT wT (gradingOp (I.Rg.wordPar I.par (.letter (cutL (.odd o))) a c))
          (gradingOp (I.Rg.wordPar I.par (.letter (cutL (.odd o))) a c)) := JMat.const (gradingOp_algebraic _)
      exact ⟨JMat.eq_of htr ((jL (hV o false a) c).mul jE) (jE.mul ((jR (hU c) a).mul jG)) hE.1,
        JMat.eq_of htr ((jR (hV o true c) a).mul jE) (jE.mul ((jL (hU a) c).mul jG)) hE.2⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h8⟩ := hspec.1 R hc hr hw₁ hw₂ hv₀ hv₁ a
    have hMa : ∀ i j, IsAlgebraic ℚ ((cutMulG I.toCutPalData T R hc hw₁ hw₂).1 i j) := fun i j => mem_algNum.mp
      (genMul_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
        (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ hw₁ hw₂
        ⟨gRZ T R I.Z ((physRoles T R).coupon .copy) hc, (gRZ_rRealB I.toCutPalData T R _ hc).mem⟩
        (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hc i j) i j)
    have hUa : ∀ i j, IsAlgebraic ℚ ((cutUnitG I.toCutPalData T R hr hv₀ hv₁).1 i j) := fun i j => mem_algNum.mp
      (genUnit_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _ _ _ _ hv₀ hv₁
        ⟨gRZ T R I.Z ((physRoles T R).coupon .root) hr, (gRZ_rRealB I.toCutPalData T R _ hr).mem⟩
        (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hr i j) i j)
    have jlm : ∀ {b m c : I.J₀} {x x' : I.Rg.Idx (.letter (cutL .even)) b m → ℂ}
        {y y' : I.Rg.Idx (.letter (cutL .even)) m c → ℂ}, JVec zT wT x x' → JVec zT wT y y' →
        JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) x c y)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMul
                (cutMulG I.toCutPalData T R hc hw₁ hw₂) x' c y') := fun hx hy => by
      unfold RegularFibre.leftMul
      exact (jmap _ hMa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
        (JVec.relTensor _ hx hy))
    have jLM : ∀ {b c : I.J₀} {x x' : I.Rg.Idx (.letter (cutL .even)) b b → ℂ}, JVec zT wT x x' →
        JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMulMat (cutMulG I.toCutPalData T R hc hw₁ hw₂) x c)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMulMat
                (cutMulG I.toCutPalData T R hc hw₁ hw₂) x' c) := fun hx =>
      JMat.of fun i j => by
        unfold RegularFibre.leftMulMat
        exact (jlm hx (JVec.single j)).entry i
    have jRM : ∀ {b c : I.J₀} {x x' : I.Rg.Idx (.letter (cutL .even)) b b → ℂ}, JVec zT wT x x' →
        JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).rightMulMat (cutMulG I.toCutPalData T R hc hw₁ hw₂) x c)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).rightMulMat
                (cutMulG I.toCutPalData T R hc hw₁ hw₂) x' c) := fun hx =>
      JMat.of fun i j => by
        unfold RegularFibre.rightMulMat RegularFibre.rightMul
        exact ((jmap _ hMa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ (JVec.single j) hx))).entry i
    have junit : JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
        ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).unitVec
            (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) := by
      unfold RegularFibre.unitVec
      exact (jmap _ hUa a a).mulVec (JVec.single _)
    have jco : JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).unitCoprod (cutMulG I.toCutPalData T R hc hw₁ hw₂)
        (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) ((tableFibre (I.Rg.gauge I.Rg.wordGauge)
            (cutFiniteGens I.toCutPalData) t ht).unitCoprod (cutMulG I.toCutPalData T R hc hw₁ hw₂)
                (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) := by
      unfold RegularFibre.unitCoprod
      exact (jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).conjTranspose.mulVec
        ((jmap _ hMa a a).conjTranspose.mulVec ((jmap _ hUa a a).mulVec (JVec.single _)))
    have hneg : ∀ {x y : I.Rg.Idx (.letter (cutL .even)) a a → ℂ}, JVec zT wT x y → JVec zT wT (-x) (-y) :=
      fun {x y} hxy => JVec.of fun i => by
        show JNum zT wT (-(x i)) (-(y i))
        simpa using (JNum.const (z := zT) (w := wT) isAlgebraic_one.neg).mul (hxy.entry i)
    refine ⟨JVec.eq_of htr ((JMat.const (gradingOp_algebraic _)).mulVec (hU a)) (hneg (hU a)) h1,
      fun w hw => (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMul_comm_of_proj
          _ (tagGradeSum (cutTf I wa) I.grOf (cutL .even) 1 a a) _
          (fun j => JVec.eq_of htr (jlm (hU a) ((hTg a).mulVec (JVec.single j)))
        (jlm ((hTg a).mulVec (JVec.single j)) (hU a)) (h2 _ (hPN a j))) w hw,
      JVec.eq_of htr (jlm (hU a) (hU a)) junit h3,
      JVec.eq_of htr (JVec.of fun j => by
        unfold RegularFibre.fibreStar
        exact JNum.sum _ fun i _ => ((hU a).entry i).star.mul (jco.entry _)) (hU a) h4,
      JVec.eq_of htr ((by unfold tagGradeSum; exact JMat.sum _ fun g _ => hT _ g a a :
        JMat zT wT (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a)
          (tagGradeSum (cutTf I wa) I.grOf (cutL .even) 1 a a)).mulVec (hU a)) (hU a) h5,
      fun m => JMat.eq_of htr ((jLM (hU a)).mul (jcup R .even a m))
        ((jcup R .even a m).mul (jRM (hU a)).transpose) (h6 m),
      fun o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ b => by
        have hLa : ∀ i j, IsAlgebraic ℚ ((cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄).1 i j) := fun i j =>
          mem_algNum.mp (contract12_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
            (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
            ⟨gRZ T R I.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB I.toCutPalData T R _ hcu).mem⟩
            ⟨gRZ T R I.Z ((physRoles T R).coupon (.cap (!o))) hca, (gRZ_rRealB I.toCutPalData T R _ hca).mem⟩
            (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hcu i j)
            (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hca i j) i j)
        have hRa : ∀ i j, IsAlgebraic ℚ ((cutActRXG I.toCutPalData T R o hs hs₁ hs₂).1 i j) := fun i j =>
          mem_algNum.mp (adj12_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
            (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ _ _ hs₁ hs₂
            ⟨gRZ T R I.Z ((physRoles T R).coupon (.split o)) hs, (gRZ_rRealB I.toCutPalData T R _ hs).mem⟩
            (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hs i j) i j)
        have jLX : JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMulMat
              (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (Classical.choose ((cutGauged I).hqueer h) a) b)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMulMat
              (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (cutU I wa a) b) := JMat.of fun i' j' => by
          unfold RegularFibre.leftMulMat RegularFibre.leftMul
          exact ((jmap _ hLa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
            (JVec.relTensor _ (hU a) (JVec.single j')))).entry i'
        have jRX : JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂)
              (Classical.choose ((cutGauged I).hqueer h) a) b)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).rightMulMat
              (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (cutU I wa a) b) := JMat.of fun i' j' => by
          unfold RegularFibre.rightMulMat RegularFibre.rightMul
          exact ((jmap _ hRa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
            (JVec.relTensor _ (JVec.single j') (hU a)))).entry i'
        have jG : JMat zT wT (gradingOp (I.Rg.wordPar I.par (.letter (cutL (.odd o))) a b))
            (gradingOp (I.Rg.wordPar I.par (.letter (cutL (.odd o))) a b)) := JMat.const (gradingOp_algebraic _)
        have hX := h8 o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ b
        exact fun v =>
            ⟨JMat.eq_of htr ((jcc _ a b (I.e v)).mul jLX) (jLX.mul (jcc _ a b (I.e v))) (hX v).1,
              JMat.eq_of htr ((jcc _ b a (I.e v)).mul jRX) (jRX.mul (jcc _ b a (I.e v))) (hX v).2.1,
              JMat.eq_of htr ((jcc _ a b (I.e v)).mul jG) (jG.mul (jcc _ a b (I.e v))) (hX v).2.2⟩⟩
    · -- the transport along a line maps the neutral fibre onto the neutral fibre
      have hσa : ∀ i j', IsAlgebraic ℚ ((cutSwapG I.toCutPalData T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂).1 i j') :=
        fun i j' => mem_algNum.mp (genSwap_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ _ _ _ _ _ _ _ hc₁ hc₂
          he₁ he₂ hf₁ hf₂
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB I.toCutPalData T R _ hcu).mem⟩
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.exch ℓ o)) he, (gRZ_rRealB I.toCutPalData T R _ he).mem⟩
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.exch ℓ (!o))) hf, (gRZ_rRealB I.toCutPalData T R _ hf).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hcu i j)
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ he i j)
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hf i j) i j')
      have jα : ∀ {x x' : I.Rg.Idx (.letter (cutL .even)) (I.lineR ℓ a) (I.lineR ℓ a) → ℂ}, JVec zT wT x x' →
          JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).lineAlphaF
              (cutSwapG I.toCutPalData T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j x)
            ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).lineAlphaF
              (cutSwapG I.toCutPalData T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j x') := fun hx =>
        JVec.of fun i => by
          unfold RegularFibre.lineAlphaF
          exact ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).conjTranspose.mulVec
            ((jmap _ hσa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
              (JVec.relTensor _ (JVec.single j) hx)))).entry _
      exact RegularFibre.lineAlphaF_comm_of_single _ _ j _ _ (fun k => JVec.eq_of htr
        (jα ((hTg _).mulVec (JVec.single k))) ((hTg a).mulVec (jα (JVec.single k)))
        (hspec.2.1 R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ a j (Pi.single k 1))) z
    · -- the laws of the twist vector v of the edges
      have hw0 : ∀ c, JVec zT wT (Classical.choose hspec.2.2 o c) (cutVq I wa o false c) :=
        fun c => hV o false c
      obtain ⟨g1, g2, g3, g5⟩ := ((Classical.choose_spec (Classical.choose_spec hspec.2.2)).2 o).1 R hc hr hw₁ hw₂ hv₀
        hv₁ a
      have hMa : ∀ i j, IsAlgebraic ℚ ((cutMulG I.toCutPalData T R hc hw₁ hw₂).1 i j) := fun i j => mem_algNum.mp
        (genMul_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ hw₁ hw₂
          ⟨gRZ T R I.Z ((physRoles T R).coupon .copy) hc, (gRZ_rRealB I.toCutPalData T R _ hc).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hc i j) i j)
      have hUa : ∀ i j, IsAlgebraic ℚ ((cutUnitG I.toCutPalData T R hr hv₀ hv₁).1 i j) := fun i j => mem_algNum.mp
        (genUnit_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _ _ _ _ hv₀ hv₁
          ⟨gRZ T R I.Z ((physRoles T R).coupon .root) hr, (gRZ_rRealB I.toCutPalData T R _ hr).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hr i j) i j)
      have jlm : ∀ {b m c : I.J₀} {x x' : I.Rg.Idx (.letter (cutL .even)) b m → ℂ}
          {y y' : I.Rg.Idx (.letter (cutL .even)) m c → ℂ}, JVec zT wT x x' → JVec zT wT y y' →
          JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) x c y)
              ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMul
                  (cutMulG I.toCutPalData T R hc hw₁ hw₂) x' c y') := fun hx hy => by
        unfold RegularFibre.leftMul
        exact (jmap _ hMa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ hx hy))
      have junit : JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
          ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).unitVec
              (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) := by
        unfold RegularFibre.unitVec
        exact (jmap _ hUa a a).mulVec (JVec.single _)
      have hneg : ∀ {x y : I.Rg.Idx (.letter (cutL .even)) a a → ℂ}, JVec zT wT x y → JVec zT wT (-x) (-y) :=
        fun {x y} hxy => JVec.of fun i => by
          show JNum zT wT (-(x i)) (-(y i))
          simpa using (JNum.const (z := zT) (w := wT) isAlgebraic_one.neg).mul (hxy.entry i)
      refine ⟨JVec.eq_of htr ((JMat.const (gradingOp_algebraic _)).mulVec (hw0 a)) (hneg (hw0 a)) g1,
        fun w hw => (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMul_comm_of_proj
          _ (tagGradeSum (cutTf I wa) I.grOf (cutL .even) 1 a a) _
          (fun j => JVec.eq_of htr (jlm (hw0 a) ((hTg a).mulVec (JVec.single j)))
            (jlm ((hTg a).mulVec (JVec.single j)) (hw0 a)) (g2 _ (hPN a j))) w hw,
        JVec.eq_of htr (jlm (hw0 a) (hw0 a)) (hneg junit) g3,
        JVec.eq_of htr ((by unfold tagGradeSum; exact JMat.sum _ fun g _ => hT _ g a a :
          JMat zT wT (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a)
            (tagGradeSum (cutTf I wa) I.grOf (cutL .even) 1 a a)).mulVec (hw0 a)) (hw0 a) g5⟩
    · -- the laws of the twist vector v' of the edges
      have hw0 : ∀ c, JVec zT wT (Classical.choose (Classical.choose_spec hspec.2.2) o c) (cutVq I wa o true c) :=
        fun c => hV o true c
      obtain ⟨g1, g2, g3, g5⟩ := ((Classical.choose_spec (Classical.choose_spec hspec.2.2)).2 o).2 R hc hr hw₁ hw₂ hv₀
        hv₁ a
      have hMa : ∀ i j, IsAlgebraic ℚ ((cutMulG I.toCutPalData T R hc hw₁ hw₂).1 i j) := fun i j => mem_algNum.mp
        (genMul_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ hw₁ hw₂
          ⟨gRZ T R I.Z ((physRoles T R).coupon .copy) hc, (gRZ_rRealB I.toCutPalData T R _ hc).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hc i j) i j)
      have hUa : ∀ i j, IsAlgebraic ℚ ((cutUnitG I.toCutPalData T R hr hv₀ hv₁).1 i j) := fun i j => mem_algNum.mp
        (genUnit_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _ _ _ _ hv₀ hv₁
          ⟨gRZ T R I.Z ((physRoles T R).coupon .root) hr, (gRZ_rRealB I.toCutPalData T R _ hr).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hr i j) i j)
      have jlm : ∀ {b m c : I.J₀} {x x' : I.Rg.Idx (.letter (cutL .even)) b m → ℂ}
          {y y' : I.Rg.Idx (.letter (cutL .even)) m c → ℂ}, JVec zT wT x x' → JVec zT wT y y' →
          JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) x c y)
              ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMul
                  (cutMulG I.toCutPalData T R hc hw₁ hw₂) x' c y') := fun hx hy => by
        unfold RegularFibre.leftMul
        exact (jmap _ hMa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ hx hy))
      have junit : JVec zT wT ((I.Rg.gauge I.Rg.wordGauge).unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
          ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).unitVec
              (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) := by
        unfold RegularFibre.unitVec
        exact (jmap _ hUa a a).mulVec (JVec.single _)
      have hneg : ∀ {x y : I.Rg.Idx (.letter (cutL .even)) a a → ℂ}, JVec zT wT x y → JVec zT wT (-x) (-y) :=
        fun {x y} hxy => JVec.of fun i => by
          show JNum zT wT (-(x i)) (-(y i))
          simpa using (JNum.const (z := zT) (w := wT) isAlgebraic_one.neg).mul (hxy.entry i)
      refine ⟨JVec.eq_of htr ((JMat.const (gradingOp_algebraic _)).mulVec (hw0 a)) (hneg (hw0 a)) g1,
        fun w hw => (tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMul_comm_of_proj
          _ (tagGradeSum (cutTf I wa) I.grOf (cutL .even) 1 a a) _
          (fun j => JVec.eq_of htr (jlm (hw0 a) ((hTg a).mulVec (JVec.single j)))
            (jlm ((hTg a).mulVec (JVec.single j)) (hw0 a)) (g2 _ (hPN a j))) w hw,
        JVec.eq_of htr (jlm (hw0 a) (hw0 a)) (hneg junit) g3,
        JVec.eq_of htr ((by unfold tagGradeSum; exact JMat.sum _ fun g _ => hT _ g a a :
          JMat zT wT (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a)
            (tagGradeSum (cutTf I wa) I.grOf (cutL .even) 1 a a)).mulVec (hw0 a)) (hw0 a) g5⟩
    · -- the multiplications by the involution have algebraic entries
      intro extra R hc hw₁ hw₂ a b
      have hMa : ∀ i j, IsAlgebraic ℚ ((cutMulG I.toCutPalData T R hc hw₁ hw₂).1 i j) := fun i j => mem_algNum.mp
        (genMul_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ hw₁ hw₂
          ⟨gRZ T R I.Z ((physRoles T R).coupon .copy) hc, (gRZ_rRealB I.toCutPalData T R _ hc).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hc i j) i j)
      have jLM : JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMulMat (cutMulG I.toCutPalData T R hc hw₁ hw₂)
            (Classical.choose ((cutGauged I).hqueer h) a) b)
          ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMulMat
            (cutMulG I.toCutPalData T R hc hw₁ hw₂) (cutU I wa a) b) := JMat.of fun i j => by
        unfold RegularFibre.leftMulMat RegularFibre.leftMul
        exact ((jmap _ hMa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ (hU a) (JVec.single j)))).entry i
      refine ⟨fun i j => mem_algNum.mpr (jLM.algebraic_right hwall i j),
        fun o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ => ?_⟩
      have hLa : ∀ i j, IsAlgebraic ℚ ((cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄).1 i j) := fun i j =>
        mem_algNum.mp (contract12_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB I.toCutPalData T R _ hcu).mem⟩
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.cap (!o))) hca, (gRZ_rRealB I.toCutPalData T R _ hca).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hcu i j)
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hca i j) i j)
      have hRa : ∀ i j, IsAlgebraic ℚ ((cutActRXG I.toCutPalData T R o hs hs₁ hs₂).1 i j) := fun i j =>
        mem_algNum.mp (adj12_entriesIn (F := cutPalB I.toCutPalData) (K := algNum.toSubfield) _
          (fun _ hz => SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum hz) _ _ _ _ _ hs₁ hs₂
          ⟨gRZ T R I.Z ((physRoles T R).coupon (.split o)) hs, (gRZ_rRealB I.toCutPalData T R _ hs).mem⟩
          (fun i j => show _ ∈ algNum from gRZ_mem_algNum T R I.Z _ hs i j) i j)
      have jLX : JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).leftMulMat
            (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (Classical.choose ((cutGauged I).hqueer h) a) b)
          ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).leftMulMat
            (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (cutU I wa a) b) := JMat.of fun i' j' => by
        unfold RegularFibre.leftMulMat RegularFibre.leftMul
        exact ((jmap _ hLa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ (hU a) (JVec.single j')))).entry i'
      have jRX : JMat zT wT ((I.Rg.gauge I.Rg.wordGauge).rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂)
            (Classical.choose ((cutGauged I).hqueer h) a) b)
          ((tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht).rightMulMat
            (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (cutU I wa a) b) := JMat.of fun i' j' => by
        unfold RegularFibre.rightMulMat RegularFibre.rightMul
        exact ((jmap _ hRa _ _).mulVec ((jmat_J I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht _ _ _ _).mulVec
          (JVec.relTensor _ (JVec.single j') (hU a)))).entry i'
      exact ⟨fun i j => mem_algNum.mpr (jLX.algebraic_right hwall i j),
        fun i j => mem_algNum.mpr (jRX.algebraic_right hwall i j)⟩
  let I' : CutRecordCore T :=
  { toCutPalData := I.toCutPalData
    htag := I.htag
    J₀ := I.J₀
    fJ := I.fJ
    dJ := I.dJ
    Gl := I.Gl
    gG := I.gG
    fG := I.fG
    dG := I.dG
    aG := I.aG
    D := I.D
    nD := I.nD
    tagTr := I.tagTr
    line := fun _ => False
    neutral := fun _ => False
    evenSort := fun _ => False
    reader := fun _ => ∅
    Rg := tableFibre (I.Rg.gauge I.Rg.wordGauge) (cutFiniteGens I.toCutPalData) t ht
    Pp := PlainPalette.empty _
    Dp := I.Dp
    C := C'
    e := I.e
    hO := OpsLiteral.transfer htr hpv hcounit hcopy hKK hKY (cutGauged I).hO
    lineR := I.lineR
    hlines := I.hlines
    hLdual := I.hLdual
    Gy := I.Gy
    fGy := I.fGy
    dGy := I.dGy
    Tf := cutTf I wa
    M := I.M
    grOf := I.grOf
    TF := TagFamilies.transfer htr hT (cutGauged I).TF
    B := I.B
    nB := I.nB
    μ := I.μ
    nμ := I.nμ
    hMA := I.hMA
    hμ12 := I.hμ12
    par := I.Rg.wordPar I.par
    hparMap f a b := tableFibre_parMap I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht htr (I.Rg.wordPar I.par)
      (cutGauged I).hparMap f a b
    hparJ := (cutGauged I).hparJ
    hread := I.hread
    hparEmpty := I.hparEmpty
    hqueer h := ⟨cutU I wa, (hqLA h).1⟩
    hone := fun y hy g a b => JMat.eq_of htr (hT y g a b) JMat.one ((cutGauged I).hone y hy g a b)
    hsub := I.hsub
    hM := I.hM
    tagIx := I.tagIx
    htagIx := I.htagIx
    htagGrade := I.htagGrade
    hxShift := I.hxShift
    ιA := I.ιA
    hιA := I.hιA
    hιg := I.hιg
    hcupStd := fun x => CupStandard.transfer htr (hCupAlg x)
      ((cutGauged I).hcupStd x)
    hC2 := fun R x l m => Matrix.ext fun i i' => JNum.eq_of htr
      (jnum_capKB (physRoles T R) I.Rg (cutFiniteGens I.toCutPalData) _ t wa ht (cutGauged I).Pp _ (cutLB T R) x
        (hCupAlg _) m l i i')
      ((jcup R x l m).conjTranspose.entry i i') (congrFun (congrFun ((cutGauged I).hC2 R x l m) i) i')
    hC3 := fun R g l m => JMat.eq_of htr ((hT _ g l m).mul (jcup R .even l m))
      ((jcup R .even l m).mul (hT _ _ m l).transpose) ((cutGauged I).hC3 R g l m)
    Blk := I.Blk
    fBlk := I.fBlk
    dBlk := I.dBlk
    mL := cutML I wa
    mR := cutMR I wa
    hmActA := MatrixUnitActs.transfer htr hmL hmR (cutGauged I).hmActA
    hmActX := fun o => MatrixUnitActsP.transfer htr hmL hmR (fun l m => jRP _ l m) ((cutGauged I).hmActX o)
    upar := I.upar
    hmPar := fun x hx i p q a b => ⟨
      JMat.eq_of htr (((JMat.const (gradingOp_algebraic _)).mul (hmL _ i p q a b)).mul
          (JMat.const (gradingOp_algebraic _)))
        (JMat.smul (JNum.const (sgn_algebraic _)) (hmL _ i p q a b)) ((cutGauged I).hmPar x hx i p q a b).1,
      JMat.eq_of htr (((JMat.const (gradingOp_algebraic _)).mul (hmR _ i p q a b)).mul
          (JMat.const (gradingOp_algebraic _)))
        (JMat.smul (JNum.const (sgn_algebraic _)) (hmR _ i p q a b)) ((cutGauged I).hmPar x hx i p q a b).2⟩
    blkOf := I.blkOf
    hιblk := I.hιblk
    blkXv := I.blkXv
    hRQalg := I.hRQalg
    hRQA := fun v b c => JMat.eq_of htr (jcc _ b c (I.e v)) (hT _ _ b c) ((cutGauged I).hRQA v b c)
    hRQX := fun o v b c h => JMat.eq_of htr (jcc _ b c (I.e v)) JMat.zero ((cutGauged I).hRQX o v b c h)
    hRQXblk := fun o v b c => JMat.eq_of htr (jcc _ b c (I.e v))
      (((JMat.sum _ fun p _ => hmL _ _ p p b c).mul (JMat.sum _ fun q _ => hmR _ _ q q b c)).mul (jcc _ b c (I.e v)))
      ((cutGauged I).hRQXblk o v b c)
    hRQsum := fun x b c => JMat.eq_of htr (JMat.sum _ fun v _ => jcc x b c (I.e v)) (jRP x b c)
      ((cutGauged I).hRQsum x b c)
    hRPidem := fun x b c => JMat.eq_of htr ((jRP x b c).mul (jRP x b c)) (jRP x b c) ((cutGauged I).hRPidem x b c)
    hRQP := fun x v b c => ⟨JMat.eq_of htr ((jcc x b c (I.e v)).mul (jRP x b c)) (jcc x b c (I.e v))
        ((cutGauged I).hRQP x v b c).1,
      JMat.eq_of htr ((jRP x b c).mul (jcc x b c (I.e v))) (jcc x b c (I.e v)) ((cutGauged I).hRQP x v b c).2⟩
    hScale := I.hScale
    hScaleA := I.hScaleA
    hRQsq := fun o v b c => JMat.eq_of htr ((jcc _ b c (I.e v)).mul (jcc _ b c (I.e v)))
      (JMat.smul (JNum.const (I.hScaleAlg _)) (jcc _ b c (I.e v))) ((cutGauged I).hRQsq o v b c)
    hScaleAlg := I.hScaleAlg
    hGRcopy := fun R h g g₁ g₂ a c hne => JMat.eq_of htr ((((jG R g₁ _ _ a c).mul (jG R g₂ _ _ a c)).mul
      (jrole R _ h a c)).mul (jG R g _ _ a c)) JMat.zero ((cutGauged I).hGRcopy R h g g₁ g₂ a c hne)
    hGRcounit := fun R h g a c hne => JMat.eq_of htr ((jrole R _ h a c).mul (jG R g _ _ a c)) JMat.zero
      ((cutGauged I).hGRcounit R h g a c hne)
    hGRroot := fun R h g a c hne => JMat.eq_of htr ((jG R g _ _ a c).mul (jrole R _ h a c)) JMat.zero
      ((cutGauged I).hGRroot R h g a c hne)
    hTagBlk := fun g b c => JMat.eq_of htr (hT _ g b c) (((jTGS _ _ b c).mul
      (JMat.sum _ fun p _ => hmL _ _ p p b c)).mul (JMat.sum _ fun p _ => hmR _ _ p p b c))
      ((cutGauged I).hTagBlk g b c)
    hGRm := fun g i p p' b c => ⟨JMat.eq_of htr ((jTGS _ g b c).mul (hmL _ i p p' b c))
        ((hmL _ i p p' b c).mul (jTGS _ g b c)) ((cutGauged I).hGRm g i p p' b c).1,
      JMat.eq_of htr ((jTGS _ g b c).mul (hmR _ i p p' b c))
        ((hmR _ i p p' b c).mul (jTGS _ g b c)) ((cutGauged I).hGRm g i p p' b c).2⟩
    hRQm := fun x hx v i p p' b c => ⟨JMat.eq_of htr ((jcc _ b c (I.e v)).mul (hmL _ i p p' b c))
        ((hmL _ i p p' b c).mul (jcc _ b c (I.e v))) ((cutGauged I).hRQm x hx v i p p' b c).1,
      JMat.eq_of htr ((jcc _ b c (I.e v)).mul (hmR _ i p p' b c))
        ((hmR _ i p p' b c).mul (jcc _ b c (I.e v))) ((cutGauged I).hRQm x hx v i p p' b c).2⟩
    hmCopy := fun R h i p p' a c => ⟨
      JMat.eq_of htr ((jsL R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsL R _ _ i p p' a c)) ((cutGauged I).hmCopy R h i p p' a c).1,
      JMat.eq_of htr ((jsR R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmCopy R h i p p' a c).2.1,
      JMat.eq_of htr ((jsR R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jsL R _ _ i p p' a c).mul (jrole R _ h a c)) ((cutGauged I).hmCopy R h i p p' a c).2.2⟩
    hmCounit := fun R h i p p' a c => JMat.eq_of htr ((jrole R _ h a c).mul (jsL R _ _ i p p' a c))
      ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmCounit R h i p p' a c)
    hmRoot := fun R h i p p' a c => JMat.eq_of htr ((jsL R _ _ i p p' a c).mul (jrole R _ h a c))
      ((jsR R _ _ i p p' a c).mul (jrole R _ h a c)) ((cutGauged I).hmRoot R h i p p' a c)
    hmSplit := fun R o h i p p' a c => ⟨
      JMat.eq_of htr ((jsL R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsL R _ _ i p p' a c)) ((cutGauged I).hmSplit R o h i p p' a c).1,
      JMat.eq_of htr ((jsR R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmSplit R o h i p p' a c).2.1,
      JMat.eq_of htr ((jsR R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jsL R _ _ i p p' a c).mul (jrole R _ h a c)) ((cutGauged I).hmSplit R o h i p p' a c).2.2⟩
    hmCup := fun R o h i p p' a c => ⟨
      JMat.eq_of htr ((jsL R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsL R _ _ i p p' a c)) ((cutGauged I).hmCup R o h i p p' a c).1,
      JMat.eq_of htr ((jsR R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmCup R o h i p p' a c).2.1,
      JMat.eq_of htr ((jsR R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jsL R _ _ i p p' a c).mul (jrole R _ h a c)) ((cutGauged I).hmCup R o h i p p' a c).2.2⟩
    hmCap := fun R o h i p p' a c => ⟨
      JMat.eq_of htr ((jrole R _ h a c).mul (jsR R _ _ i p p' a c))
        ((jrole R _ h a c).mul (jsL R _ _ i p p' a c)) ((cutGauged I).hmCap R o h i p p' a c).1,
      JMat.eq_of htr ((jrole R _ h a c).mul (jsL R _ _ i p p' a c))
        ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmCap R o h i p p' a c).2⟩
    impl := impl'
    implDeg := I.implDeg
    hupar2 := I.hupar2
    hpvEven := fun a i => JVec.eq_of htr ((JMat.const (gradingOp_algebraic _)).mulVec (hpv a i)) (hpv a i)
      ((cutGauged I).hpvEven a i)
    himplDeg := fun k i r p h => by
      rw [show impl'.at k = _ from GateImpls.at_ofAt _ k] at h ⊢
      have h1 := hWv k true i r p
      have h2 := hWv k false i p r
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
      exact ⟨JNum.eq_of htr h1 (JNum.const isAlgebraic_zero) ((cutGauged I).himplDeg k i r p h).1,
        JNum.eq_of htr h2 (JNum.const isAlgebraic_zero) ((cutGauged I).himplDeg k i r p h).2⟩
    hstrand := I.hstrand
    hswap := I.hswap
    hactX := I.hactX
    hmEdge := fun R o h i p p' a c => ⟨
      JMat.eq_of htr ((jrole R _ h a c).mul (jsR R _ _ i p' p a c))
        (JMat.smul (JNum.const (sgn_algebraic _)) (((jsLc R (.inl (o, a, c)) _ _ i p p' a c).mul
          (jΓ R _ _ a c)).mul (jrole R _ h a c)))
        ((cutGauged I).hmEdge R o h i p p' a c).1,
      JMat.eq_of htr ((jrole R _ h a c).mul (jsL R _ _ i p' p a c))
        (JMat.smul (JNum.const (sgn_algebraic _)) (((jsRc R (.inr (.inl (o, a, c))) _ _ i p p' a c).mul
          (jΓ R _ _ a c)).mul (jrole R _ h a c)))
        ((cutGauged I).hmEdge R o h i p p' a c).2⟩
    hTfPar := fun g l m => JMat.eq_of htr ((hT _ g l m).mul (JMat.const (gradingOp_algebraic _)))
      ((JMat.const (gradingOp_algebraic _)).mul (hT _ g l m)) ((cutGauged I).hTfPar g l m)
    hmEvenField := fun R r h i p p' a c => ⟨
      JMat.eq_of htr ((jsLc R (.inr (.inr (.inr (.inr (.inl (r, a, c)))))) _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul ((jΓ R _ _ a c).mul (jsL R _ _ i p p' a c)))
            ((cutGauged I).hmEvenField R r h i p p' a c).1,
      JMat.eq_of htr ((jsRc R (.inr (.inr (.inr (.inr (.inr (.inl (r, a, c))))))) _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmEvenField R r h i p p' a c).2⟩
    hmOddField := fun R r o h i p p' a c => ⟨
      JMat.eq_of htr ((jsLc R (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c)))))))) _ _ i p p' a c).mul
          (jrole R _ h a c))
        ((jrole R _ h a c).mul ((jΓ R _ _ a c).mul (jsL R _ _ i p p' a c)))
            ((cutGauged I).hmOddField R r o h i p p' a c).1,
      JMat.eq_of htr ((jsRc R (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, o, a, c))))))))) _ _ i p p' a c).mul
          (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmOddField R r o h i p p' a c).2⟩
    hmOddLeaf := fun R r o h i p p' a c => JMat.eq_of htr
      ((jrole R _ h a c).mul ((jΓ R _ _ a c).mul
        (jsLc R (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, o, a, c))))))))) _ _ i p p' a c)))
      ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmOddLeaf R r o h i p p' a c)
    hmExch := fun R ℓ o h i p p' a c => ⟨
      JMat.eq_of htr ((jsLc R (.inr (.inr (.inl (ℓ, o, a, c)))) _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul ((jΓ R _ _ a c).mul (jsL R _ _ i p p' a c))) ((cutGauged I).hmExch R ℓ o h i p p' a c).1,
      JMat.eq_of htr ((jsRc R (.inr (.inr (.inr (.inl (ℓ, o, a, c))))) _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul ((jΓ R _ _ a c).mul (jsR R _ _ i p p' a c))) ((cutGauged I).hmExch R ℓ o h i p p' a c).2⟩
    hmBlock := fun R w h i p p' a c => ⟨
      JMat.eq_of htr ((jsL R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsL R _ _ i p p' a c)) ((cutGauged I).hmBlock R w h i p p' a c).1,
      JMat.eq_of htr ((jsR R _ _ i p p' a c).mul (jrole R _ h a c))
        ((jrole R _ h a c).mul (jsR R _ _ i p p' a c)) ((cutGauged I).hmBlock R w h i p p' a c).2⟩
    hmBend := fun R x hx i p p' l m => ⟨JMat.eq_of htr ((hmL _ i p p' l m).mul (jcup R x l m))
        ((jcup R x l m).mul (hmR _ i p p' m l).transpose) ((cutGauged I).hmBend R x hx i p p' l m).1,
      JMat.eq_of htr ((hmR _ i p p' l m).mul (jcup R x l m))
        ((jcup R x l m).mul (hmL _ i p p' m l).transpose) ((cutGauged I).hmBend R x hx i p p' l m).2⟩
    x₀ := I.x₀
    Mk := fun m => (hex m).choose
    hMk := fun m => (hex m).choose_spec.choose
    hpass := fun m => (hex m).choose_spec.choose_spec
    Y := I.Y
    y := I.y
    qw := (star κω * κω)⁻¹ * wa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    hqw := mul_ne_zero (inv_ne_zero (mul_ne_zero (star_ne_zero.mpr hκω) hκω)) hq₀'
    hdep := fun m N hN' hN p => by
      obtain ⟨κ, hκ, hNalg⟩ := Palette.recordZ_rReal_scaled scale I.Z I.hZalg hPz hN'
      have h₀ : ∃ f : I.Y → ℂ, ∀ b, rval (cutGauged I).C b (κ • N) (Submodule.smul_mem _ κ hN) p = f (I.y b) := by
        obtain ⟨f, hf⟩ := (cutGauged I).hdep m N hN' hN p
        exact ⟨fun y₀ => star κ * f y₀, fun b =>
          (rval_smul (cutGauged I).C b hN κ p).trans (congrArg (star κ * ·) (hf b))⟩
      obtain ⟨f₀, hf₀⟩ := rval_class_transfer (C₂ := C') htr hpv I.y (κ • N) (Submodule.smul_mem _ κ hN)
        (fun i j => by simpa only [Matrix.smul_apply, smul_eq_mul] using hNalg i j) p h₀
      exact ⟨fun y₀ => (star κ)⁻¹ * f₀ y₀, fun b => (eq_inv_mul_iff_mul_eq₀ (star_ne_zero.mpr hκ)).mpr
        ((rval_smul C' b hN κ p).symm.trans (hf₀ b))⟩
    hwt := loopAvg_unsmul hκω I.toCutPalData.ω_memB I.x₀ I.y hwt₁ }
  exact ⟨{ toCutRecordCore := I'
           hqueerA := fun h => ⟨cutU I wa, (hqLA h).1, (hqLA h).2⟩
           himpl := himpl'
           hJalg := fun _ x w _ l m => ⟨(wordGauge_algCoherent I.Rg).J (.letter (cutLt x)) (ofList cutLt w) l m,
             (wordGauge_algCoherent I.Rg).J (ofList cutLt [x]) (ofList cutLt w) l m,
             tableFibre_map_algebraic I.Rg _ t ht htalg (appInv (F := cutPalB I.toCutPalData) cutLt [x] w)
               (fun i j => ofEquiv_algebraic _ i j) l m⟩
           hUalg := fun x l m =>
             ⟨tableFibre_map_algebraic I.Rg _ t ht htalg ⟨_, mem_unitR_symm (.letter (cutLt x))⟩
               (fun i j => ofEquiv_algebraic _ i j) l m,
             tableFibre_map_algebraic I.Rg _ t ht htalg ⟨_, mem_unitR' (.letter (cutLt x))⟩
               (fun i j => ofEquiv_algebraic _ i j) l m⟩
           hgRZalg := fun R c h l m i j => tableFibre_map_algebraic I.Rg _ t ht htalg
             ⟨gRZ T R I.Z c h, (gRZ_rRealB I.toCutPalData T R c h).mem⟩
             (fun i j => mem_algNum.mp (gRZ_mem_algNum T R I.Z c h i j)) l m i j
           hCalg := fun R x l m i j => mem_algNum.mpr ((jcup R x l m).algebraic_right hwall i j)
           halg := fun _ _ _ _ _ => mem_algNum.mpr (hwalg _)
           hmAlg := fun _ _ => ⟨fun _ _ _ _ _ _ _ => mem_algNum.mpr (hwalg _),
             fun _ _ _ _ _ _ _ => mem_algNum.mpr (hwalg _)⟩
           hRQcompAlg := fun x v b c i j => (jcc x b c (I.e v)).algebraic_right hwall i j
           hRPalg := fun x l m i j => (jRP x l m).algebraic_right hwall i j }⟩

end Transfer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
