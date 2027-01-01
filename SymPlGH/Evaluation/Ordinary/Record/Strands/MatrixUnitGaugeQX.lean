module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitBasisQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coherent matrix-unit gauge of type Q on the typed `X` and its dual

The even involution $lr$ has eigenvalues $(-1)^\sigma$; on each eigenspace an even basis is chosen with its image
under $l$ as the odd basis, and in coordinates $(\sigma,c,u)$, $l$ toggles $c$ and $r$ toggles it with sign
$(-1)^\sigma$; the pair of mutually dual fibre bases is identified by the standard pairing, and the dual basis can be
taken as the basis on a reversed wire (Lemma 17.27).

The multiplicity numbers of type Q (`qMultStd`) are a bit, a sector, a flag of the dead coordinates and a number
(`qEnc`); the toggle changes the bit. A coherent matrix-unit gauge with a multiplicity on `A` and the A-part of type Q
becomes a gauge of type Q (`exists_cutGaugeQ_of`) when the typed `X` takes the coherent basis of type Q of
`exists_unitBasisXQ`, with the right multiplication by the odd generator as the plain toggle and the left one as the
signed toggle, and its dual the partner basis across the cup of `X`: the cup carries the left multiplication on the
dual to the transposed right multiplication on `X` and the right one to the transposed left one (the slide of the cups
of the odd letter), so on the dual the left multiplication is the plain toggle and the right one the signed toggle.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open Matrix
open scoped Matrix BigOperators

section Std

/-- The multiplicity number of a bit, a sector, a flag and a number. -/
def qEnc (K : ℕ) (c σ d : Fin 2) (k : Fin K) : Fin (2 * (2 * (2 * K))) :=
  finProdFinEquiv (c, finProdFinEquiv (σ, finProdFinEquiv (d, k)))

/-- **The standard multiplicity coordinates of type Q**: the first factor is the bit, the second the sector. -/
def qMultStd (K : ℕ) : QMultCoords (2 * (2 * (2 * K))) where
  tog k := finProdFinEquiv ((finProdFinEquiv.symm k).1 + 1, (finProdFinEquiv.symm k).2)
  sec k := (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1
  bit k := (finProdFinEquiv.symm k).1
  tog_tog k := by
    simp only [Equiv.symm_apply_apply]
    rw [add_assoc, show (1 : Fin 2) + 1 = 0 by decide, add_zero]
    exact finProdFinEquiv.apply_symm_apply k
  sec_tog k := by simp only [Equiv.symm_apply_apply]
  bit_tog k := by simp only [Equiv.symm_apply_apply]

/-- The type Q encoding of indices is injective. -/
theorem qEnc_injective {K : ℕ} {c σ d c' σ' d' : Fin 2} {k k' : Fin K} (h : qEnc K c σ d k = qEnc K c' σ' d' k') :
    c = c' ∧ σ = σ' ∧ d = d' ∧ k = k' := by
  simp only [qEnc, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact h

/-- The toggle of an encoded index flips its bit. -/
theorem qMultStd_tog {K : ℕ} (c σ d : Fin 2) (k : Fin K) :
    (qMultStd K).tog (qEnc K c σ d k) = qEnc K (c + 1) σ d k := by
  simp only [qMultStd, qEnc, Equiv.symm_apply_apply]

/-- The sector of the encoded index `qEnc K c σ d k` is `σ`. -/
theorem qMultStd_sec {K : ℕ} (c σ d : Fin 2) (k : Fin K) : (qMultStd K).sec (qEnc K c σ d k) = σ := by
  simp only [qMultStd, qEnc, Equiv.symm_apply_apply]

/-- The bit of the encoded index `qEnc K c σ d k` is `c`. -/
theorem qMultStd_bit {K : ℕ} (c σ d : Fin 2) (k : Fin K) : (qMultStd K).bit (qEnc K c σ d k) = c := by
  simp only [qMultStd, qEnc, Equiv.symm_apply_apply]

/-- `a = b + 1` iff `b = a + 1` in `Fin 2`. -/
theorem fin2_add_one_comm {a b : Fin 2} : a = b + 1 ↔ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

end Std

section Gauge

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ') {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  {G' : Type} [Fintype G'] [DecidableEq G']
  (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
  (ιg : G' → G') (blkOf : G' → Blk × Blk) {K : ℕ}
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)

open scoped Notation.LA_strands

set_option hygiene false in
local notation "XL" => (letterX ρ σ' false)

set_option hygiene false in
local notation "XR" => (letterX ρ σ' true)

set_option hygiene false in
local notation "C0" => (cupKBX0 ρ P.fibre σ' LB)

set_option maxHeartbeats 1600000 in
/-- **A coherent matrix-unit gauge of type Q exists** (Lemma 17.27, type Q) from a coherent matrix-unit gauge with
a multiplicity on `A` whose part on `A` is of type Q, for maps `lX`, `rX`, `GrX` on the typed `X` satisfying the
hypotheses of `exists_unitBasisXQ` (`rX` the toggle, `lX` the signed toggle, `GrX` the grading) and carried by the cup
of `X` from its dual: `lX` on the dual to the transposed `rX`, `rX` on the dual to the transposed `lX`, the grading to
the transposed grading. The typed `X` takes the coherent basis of type Q, its dual the partner basis; `A` keeps its
gauge. -/
theorem exists_cutGaugeQ_of [NeZero B] [Nonempty Blk] (hσ : Function.Injective σ')
    {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
    {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
    {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
    {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
    {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
    {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
    {πX : ∀ l m : J₀, R.Idx (.letter XR) l m ≃ R.Idx (.letter XL) m l}
    (hG : CutGaugeMult ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX)
    (lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (hlA : ∀ l m, V LA l m * lA l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
      if famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧ rowA l m c' = rowA l m c ∧
        colA l m c' = colA l m c then 1 else 0)
    (hGrA : ∀ l m, V LA l m * GrA l m * (V LA l m)ᴴ = diagonal fun c => (-1 : ℂ) ^ (multA l m c).val)
    (hActX : ∀ b, MatrixUnitActsP ML MR (letterX ρ σ' b) (PX b))
    (hLa : ∀ b i p q (l m : J₀) a c, ML (letterX ρ σ' b) i p q l m a c ∈ algNum)
    (hRa : ∀ b i p q (l m : J₀) a c, MR (letterX ρ σ' b) i p q l m a c ∈ algNum)
    (hC1 : ∀ l m, (C0 l m)ᴴ * C0 l m = 1 ∧ C0 l m * (C0 l m)ᴴ = 1)
    (hC2 : ∀ l m, capKB ρ P.fibre σ' LB (.odd false) m l = (cupKB ρ P.fibre σ' LB (.odd false) l m)ᴴ)
    (hCalg : ∀ l m i j, C0 l m i j ∈ algNum)
    (hCU : ∀ i p q (l m : J₀), ML XR i p q l m * C0 l m = C0 l m * (MR XL i p q m l)ᵀ ∧
      MR XR i p q l m * C0 l m = C0 l m * (ML XL i p q m l)ᵀ)
    (hKX : ∀ l m, Fintype.card (R.Idx (.letter XL) l m) ≤ K)
    (lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
      (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)
    (htH : ∀ l m, (lX false l m)ᴴ = lX false l m) (hsH : ∀ l m, (rX false l m)ᴴ = rX false l m)
    (hGH : ∀ l m, (GrX false l m)ᴴ = GrX false l m)
    (ht2 : ∀ l m, lX false l m * lX false l m = PX false l m) (hs2 : ∀ l m, rX false l m * rX false l m = PX false l m)
    (hG2 : ∀ l m, GrX false l m * GrX false l m = 1)
    (htP : ∀ l m, lX false l m * PX false l m = lX false l m) (hsP : ∀ l m, rX false l m * PX false l m = rX false l m)
    (hGP : ∀ l m, GrX false l m * PX false l m = PX false l m * GrX false l m)
    (hts : ∀ l m, lX false l m * rX false l m = rX false l m * lX false l m)
    (hGt : ∀ l m, GrX false l m * lX false l m = -(lX false l m * GrX false l m))
    (hGs : ∀ l m, GrX false l m * rX false l m = -(rX false l m * GrX false l m))
    (htU : ∀ i p q l m, lX false l m * ML XL i p q l m = ML XL i p q l m * lX false l m ∧
      lX false l m * MR XL i p q l m = MR XL i p q l m * lX false l m)
    (hsU : ∀ i p q l m, rX false l m * ML XL i p q l m = ML XL i p q l m * rX false l m ∧
      rX false l m * MR XL i p q l m = MR XL i p q l m * rX false l m)
    (hGU : ∀ i p q l m, GrX false l m * ML XL i p q l m = ML XL i p q l m * GrX false l m ∧
      GrX false l m * MR XL i p q l m = MR XL i p q l m * GrX false l m)
    (hta : ∀ l m a b, lX false l m a b ∈ algNum) (hsa : ∀ l m a b, rX false l m a b ∈ algNum)
    (hGa : ∀ l m a b, GrX false l m a b ∈ algNum)
    (hcupL : ∀ l m, lX true l m * C0 l m = C0 l m * (rX false m l)ᵀ)
    (hcup_r : ∀ l m, rX true l m * C0 l m = C0 l m * (lX false m l)ᵀ)
    (hcupG : ∀ l m, GrX true l m * C0 l m = C0 l m * (GrX false m l)ᵀ) :
    ∃ (V' : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
      (blkX' : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
      (rowX' colX' : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
      (multX' : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin (2 * (2 * (2 * K))))
      (liveX' : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
      (πX' : ∀ l m : J₀, R.Idx (.letter XR) l m ≃ R.Idx (.letter XL) m l),
      CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V' famA multA rowA colA blkX' rowX' colX' multX' liveX' πX' lA GrA
        lX rX GrX (qMultStd K) ∧ V' LA = V LA := by
  classical
  have hXf := fun l m => exists_unitBasisXQ ((hActX false).unit_relations_p l m)
    (fun i p q a c => hLa false i p q l m a c) (fun i p q a c => hRa false i p q l m a c)
    (lX false l m) (rX false l m) (GrX false l m) (htH l m) (hsH l m) (hGH l m) (ht2 l m) (hs2 l m) (hG2 l m)
    (htP l m) (hsP l m) (hGP l m) (hts l m) (hGt l m) (hGs l m) (fun i p q => htU i p q l m)
    (fun i p q => hsU i p q l m) (fun i p q => hGU i p q l m) (hta l m) (hsa l m) (hGa l m)
  choose VXf liveF blkF rowF colF numF bitF secF hVu hVa hVi hVn hVpos hVdsec hVld hVl hVR hVP hVs hVt hVG
    using hXf
  let idxF : ∀ l m, R.Idx (.letter XL) l m → Fin K := fun l m x =>
    Fin.castLE (hKX l m) (Fintype.equivFin _ (numF l m x))
  let dF : ∀ l m, R.Idx (.letter XL) l m → Fin 2 := fun l m x => if liveF l m x = true then 0 else 1
  let multF : ∀ l m, R.Idx (.letter XL) l m → Fin (2 * (2 * (2 * K))) := fun l m x =>
    qEnc K (bitF l m x) (secF l m x) (dF l m x) (idxF l m x)
  have hidx : ∀ l m x x', idxF l m x = idxF l m x' → numF l m x = numF l m x' := fun l m x x' h =>
    (Fintype.equivFin _).injective (Fin.castLE_injective _ h)
  -- the multiplicity numbers of two live coordinates: equal, or toggled
  have hM1 : ∀ l m x x', multF l m x' = multF l m x → numF l m x' = numF l m x ∧ bitF l m x' = bitF l m x :=
    fun l m x x' h => by
      obtain ⟨h1, -, -, h4⟩ := qEnc_injective h
      exact ⟨hidx l m _ _ h4, h1⟩
  have hM2 : ∀ l m x x', liveF l m x = true → liveF l m x' = true → numF l m x' = numF l m x →
      bitF l m x' = bitF l m x → multF l m x' = multF l m x := fun l m x x' hl hl' hn hb => by
    have hs := (hVn l m x' x hl' hl hn).2
    simp only [multF, dF, idxF, hb, hs, hn, hl, hl']
  have hMt : ∀ l m x x', liveF l m x = true → liveF l m x' = true →
      (multF l m x' = (qMultStd K).tog (multF l m x) ↔ numF l m x' = numF l m x ∧ bitF l m x' = bitF l m x + 1) :=
    fun l m x x' hl hl' => by
      constructor
      · intro h
        rw [qMultStd_tog] at h
        obtain ⟨h1, -, -, h4⟩ := qEnc_injective h
        exact ⟨hidx l m _ _ h4, h1⟩
      · rintro ⟨hn, hb⟩
        have hs := (hVn l m x' x hl' hl hn).2
        show qEnc K _ _ _ _ = (qMultStd K).tog (qEnc K _ _ _ _)
        rw [qMultStd_tog]
        all_goals simp only [dF, idxF, hb, hs, hn, hl, hl']
  have hMsec : ∀ l m x, (qMultStd K).sec (multF l m x) = secF l m x := fun l m x => qMultStd_sec _ _ _ _
  have hMbit : ∀ l m x, (qMultStd K).bit (multF l m x) = bitF l m x := fun l m x => qMultStd_bit _ _ _ _
  -- the dual of `X`: the partner bases across the cup of `X`
  have hcardX : ∀ l m, Fintype.card (R.Idx (.letter XL) m l) = Fintype.card (R.Idx (.letter XR) l m) := fun l m =>
    card_eq_of_unitary (C0 l m) (hC1 l m).1 (hC1 l m).2
  let πX' : ∀ l m, R.Idx (.letter XR) l m ≃ R.Idx (.letter XL) m l :=
    fun l m => Fintype.equivOfCardEq (hcardX l m).symm
  let VXt : ∀ l m, Matrix (R.Idx (.letter XR) l m) (R.Idx (.letter XR) l m) ℂ := fun l m =>
    partnerGauge (πX' l m).symm (VXf m l) (C0 l m)
  let VX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
      (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ := fun b => match b with
    | false => VXf
    | true => VXt
  have hcupX1 : ∀ l m, cupKBX1 ρ P.fibre σ' LB m l = (C0 l m)ᵀ := fun l m => by
    ext j i'
    exact cupKB_dual_of_cap ρ P.fibre σ' LB (.odd false) l m (hC2 l m) j i'
  have hPcup : ∀ l m, PX true l m * C0 l m = C0 l m * (PX false m l)ᵀ :=
    fun l m => MatrixUnitActsP.bend_readProj ML MR (hActX false) (hActX true) C0
      (fun i p q l m => (hCU i p q l m).1) l m
  have hPA := patchGauge_A ρ σ' (V LA) VX V
  have hPX := patchGauge_X ρ σ' (V LA) VX V hσ
  have hconjT : ∀ (l m : J₀) (Y : Matrix (R.Idx (.letter XR) l m) (R.Idx (.letter XR) l m) ℂ)
      (Z : Matrix (R.Idx (.letter XL) m l) (R.Idx (.letter XL) m l) ℂ), Y * C0 l m = C0 l m * Zᵀ →
      patchGauge ρ σ' (V LA) VX V XR l m * Y * (patchGauge ρ σ' (V LA) VX V XR l m)ᴴ =
        Matrix.of fun c' c => (VXf m l * Z * (VXf m l)ᴴ) (πX' l m c) (πX' l m c') := fun l m Y Z h => by
    rw [hPX true]
    refine (partnerGauge_conj (πX' l m).symm (VXf m l) (C0 l m) (hC1 l m).1 Y Z h).trans ?_
    simp only [Equiv.symm_symm]
  have hconjF : ∀ (l m : J₀) (Y : Matrix (R.Idx (.letter XL) l m) (R.Idx (.letter XL) l m) ℂ),
      patchGauge ρ σ' (V LA) VX V XL l m * Y * (patchGauge ρ σ' (V LA) VX V XL l m)ᴴ =
        VXf l m * Y * (VXf l m)ᴴ := fun l m Y => by rw [hPX false]
  refine ⟨patchGauge ρ σ' (V LA) VX V,
    fun b => match b with
      | false => blkF
      | true => fun l m x => (blkF m l (πX' l m x)).swap,
    fun b => match b with
      | false => rowF
      | true => fun l m x => colF m l (πX' l m x),
    fun b => match b with
      | false => colF
      | true => fun l m x => rowF m l (πX' l m x),
    fun b => match b with
      | false => multF
      | true => fun l m x => multF m l (πX' l m x),
    fun b => match b with
      | false => liveF
      | true => fun l m x => liveF m l (πX' l m x), πX',
    { unitary := ?_, alg := ?_, diag_a := ?_, injA := hG.injA, rowsA := hG.rowsA, colsA := hG.colsA, leftA := ?_,
      rightA := ?_, cupA := ?_, partnerA := hG.partnerA, injX := ?_, rowsX := ?_, colsX := ?_, leftX := ?_,
      rightX := ?_, projX := ?_, partnerX := ?_, livePartnerX := fun _ _ _ => rfl, cupX1 := ?_, cupX0 := ?_,
      lines := ?_, leftQA := ?_, parA := ?_, leftQX := ?_, rightQX := ?_, parX := ?_ }, hPA⟩
  · -- unitary
    intro y l m
    by_cases hA : y = LA
    · subst hA
      rw [hPA]
      exact hG.unitary _ l m
    by_cases hT : y = XR
    · subst hT
      rw [hPX true]
      exact partnerGauge_unitary _ _ _ (hVu m l) (hC1 l m)
    by_cases hF : y = XL
    · subst hF
      rw [hPX false]
      exact hVu l m
    rw [patchGauge_other ρ σ' (V LA) VX V hA hT hF]
    exact hG.unitary y l m
  · -- algebraic
    intro y l m
    by_cases hA : y = LA
    · subst hA
      rw [hPA]
      exact hG.alg _ l m
    by_cases hT : y = XR
    · subst hT
      rw [hPX true]
      exact partnerGauge_alg _ _ _ (hVa m l) (hCalg l m)
    by_cases hF : y = XL
    · subst hF
      rw [hPX false]
      exact hVa l m
    rw [patchGauge_other ρ σ' (V LA) VX V hA hT hF]
    exact hG.alg y l m
  · intro g l m
    rw [hPA]
    exact hG.diag_a g l m
  · intro i r s l m
    rw [hPA]
    exact hG.leftA i r s l m
  · intro i r s l m
    rw [hPA]
    exact hG.rightA i r s l m
  · intro l m c' c
    rw [hPA, gaugeSgA_congr ρ P σ' LB famA fun l m => by rw [hPA]]
    exact hG.cupA l m c' c
  · -- the coordinates of `X` and its dual are determined by their data
    intro b l m c c' h1 h2 h3 h4
    cases b
    · obtain ⟨hn, hb⟩ := hM1 l m c c' (show multF l m c' = multF l m c from h4.symm)
      exact hVi l m c c' h1 h2 h3 hn.symm hb.symm
    · obtain ⟨hn, hb⟩ := hM1 m l (πX' l m c) (πX' l m c')
        (show multF m l (πX' l m c') = multF m l (πX' l m c) from h4.symm)
      exact (πX' l m).injective (hVi m l _ _ (Prod.swap_injective h1) h3 h2 hn.symm hb.symm)
  · intro b l m c r hl
    cases b
    · obtain ⟨x', hl', h1, h2, h3, h4⟩ := hVpos l m c r (colF l m c) (bitF l m c) hl
      exact ⟨x', hl', (hVn l m x' c hl' hl h3).1, h1, h2, hM2 l m c x' hl hl' h3 h4⟩
    · obtain ⟨x', hl', h1, h2, h3, h4⟩ := hVpos m l (πX' l m c) (rowF m l (πX' l m c)) r
        (bitF m l (πX' l m c)) hl
      refine ⟨(πX' l m).symm x', ?_, ?_, ?_, ?_, ?_⟩
      · show liveF m l (πX' l m ((πX' l m).symm x')) = true
        rw [Equiv.apply_symm_apply, hl']
      · show (blkF m l (πX' l m ((πX' l m).symm x'))).swap = (blkF m l (πX' l m c)).swap
        rw [Equiv.apply_symm_apply, (hVn m l x' _ hl' hl h3).1]
      · show colF m l (πX' l m ((πX' l m).symm x')) = r
        rw [Equiv.apply_symm_apply, h2]
      · show rowF m l (πX' l m ((πX' l m).symm x')) = rowF m l (πX' l m c)
        rw [Equiv.apply_symm_apply, h1]
      · show multF m l (πX' l m ((πX' l m).symm x')) = multF m l (πX' l m c)
        rw [Equiv.apply_symm_apply]
        exact hM2 m l _ x' hl hl' h3 h4
  · intro b l m c q hl
    cases b
    · obtain ⟨x', hl', h1, h2, h3, h4⟩ := hVpos l m c (rowF l m c) q (bitF l m c) hl
      exact ⟨x', hl', (hVn l m x' c hl' hl h3).1, h1, h2, hM2 l m c x' hl hl' h3 h4⟩
    · obtain ⟨x', hl', h1, h2, h3, h4⟩ := hVpos m l (πX' l m c) q (colF m l (πX' l m c))
        (bitF m l (πX' l m c)) hl
      refine ⟨(πX' l m).symm x', ?_, ?_, ?_, ?_, ?_⟩
      · show liveF m l (πX' l m ((πX' l m).symm x')) = true
        rw [Equiv.apply_symm_apply, hl']
      · show (blkF m l (πX' l m ((πX' l m).symm x'))).swap = (blkF m l (πX' l m c)).swap
        rw [Equiv.apply_symm_apply, (hVn m l x' _ hl' hl h3).1]
      · show colF m l (πX' l m ((πX' l m).symm x')) = colF m l (πX' l m c)
        rw [Equiv.apply_symm_apply, h2]
      · show rowF m l (πX' l m ((πX' l m).symm x')) = q
        rw [Equiv.apply_symm_apply, h1]
      · show multF m l (πX' l m ((πX' l m).symm x')) = multF m l (πX' l m c)
        rw [Equiv.apply_symm_apply]
        exact hM2 m l _ x' hl hl' h3 h4
  · -- the left units on `X` and its dual
    intro b i r s l m
    cases b
    · show patchGauge ρ σ' (V LA) VX V XL l m * ML XL i r s l m * (patchGauge ρ σ' (V LA) VX V XL l m)ᴴ = _
      rw [hconjF, hVl l m i r s]
      ext x' x
      simp only [Matrix.of_apply]
      refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ => ⟨l1, h1, h2, l2, (hVn l m x' x l2 l1 h3).1, h5, h6,
          hM2 l m x x' l1 l2 h3 h4⟩,
        fun ⟨l1, h1, h2, l2, _, h4, h5, h6⟩ => ⟨l1, h1, h2, l2, (hM1 l m x x' h6).1, (hM1 l m x x' h6).2, h4, h5⟩⟩
        rfl rfl
    · show patchGauge ρ σ' (V LA) VX V XR l m * ML XR i r s l m * (patchGauge ρ σ' (V LA) VX V XR l m)ᴴ = _
      rw [hconjT l m _ (MR XL i r s m l) (hCU i r s l m).1, hVR m l i r s]
      ext x' x
      simp only [Matrix.of_apply]
      refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ => ?_, fun ⟨l2, h1, h6, l1, hb', h2, h5', hm⟩ => ?_⟩
        rfl rfl
      · have hb := (hVn m l _ _ l2 l1 h3).1
        exact ⟨l2, by show (blkF m l _).2 = i; rw [hb]; exact h1, h6, l1, by rw [hb], h2, h5.symm,
          hM2 m l _ _ l2 l1 h3.symm h4.symm⟩
      · have hb : blkF m l (πX' l m x') = blkF m l (πX' l m x) := Prod.swap_injective hb'
        have H := hM1 m l _ _ hm
        exact ⟨l1, by rw [hb]; exact h1, h2, l2, H.1.symm, H.2.symm, h5'.symm, h6⟩
  · -- the right units on `X` and its dual
    intro b i r s l m
    cases b
    · show patchGauge ρ σ' (V LA) VX V XL l m * MR XL i r s l m * (patchGauge ρ σ' (V LA) VX V XL l m)ᴴ = _
      rw [hconjF, hVR l m i r s]
      ext x' x
      simp only [Matrix.of_apply]
      refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ => ⟨l1, h1, h2, l2, (hVn l m x' x l2 l1 h3).1, h5, h6,
          hM2 l m x x' l1 l2 h3 h4⟩,
        fun ⟨l1, h1, h2, l2, _, h4, h5, h6⟩ => ⟨l1, h1, h2, l2, (hM1 l m x x' h6).1, (hM1 l m x x' h6).2, h4, h5⟩⟩
        rfl rfl
    · show patchGauge ρ σ' (V LA) VX V XR l m * MR XR i r s l m * (patchGauge ρ σ' (V LA) VX V XR l m)ᴴ = _
      rw [hconjT l m _ (ML XL i r s m l) (hCU i r s l m).2, hVl m l i r s]
      ext x' x
      simp only [Matrix.of_apply]
      refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ => ?_, fun ⟨l2, h1, h5, l1, hb', h6', h2, hm⟩ => ?_⟩
        rfl rfl
      · have hb := (hVn m l _ _ l2 l1 h3).1
        exact ⟨l2, by show (blkF m l _).1 = i; rw [hb]; exact h1, h5, l1, by rw [hb], h6.symm, h2,
          hM2 m l _ _ l2 l1 h3.symm h4.symm⟩
      · have hb : blkF m l (πX' l m x') = blkF m l (πX' l m x) := Prod.swap_injective hb'
        have H := hM1 m l _ _ hm
        exact ⟨l1, by rw [hb]; exact h1, h2, l2, H.1.symm, H.2.symm, h5, h6'.symm⟩
  · -- the read projections
    intro b l m
    cases b
    · show patchGauge ρ σ' (V LA) VX V XL l m * PX false l m * (patchGauge ρ σ' (V LA) VX V XL l m)ᴴ = _
      rw [hconjF, hVP l m]
    · show patchGauge ρ σ' (V LA) VX V XR l m * PX true l m * (patchGauge ρ σ' (V LA) VX V XR l m)ᴴ = _
      rw [hconjT l m _ (PX false m l) (hPcup l m), hVP m l]
      ext x' x
      simp only [Matrix.of_apply, diagonal_apply]
      by_cases hx : x' = x
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right fun e => hx ((πX' l m).injective e).symm, ite_eq_right hx]
  · intro l m c
    exact ⟨(Prod.swap_swap _).symm, rfl, rfl, rfl⟩
  · intro l m
    rw [hPX false, hPX true]
    show VXf m l * cupKBX1 ρ P.fibre σ' LB m l * (partnerGauge (πX' l m).symm (VXf m l) (C0 l m))ᵀ = _
    rw [hcupX1 l m]
    exact partnerGauge_cup_rev (πX' l m).symm (VXf m l) _ (hVu m l).2 (hC1 l m).1
  · intro l m
    rw [hPX true, hPX false]
    exact partnerGauge_cup (πX' l m).symm (VXf m l) _ (hVu m l).2 (hC1 l m).1
  · intro r o l m j' j
    have h1 := letterLine_ne ρ σ' hσ (-r) (!o)
    have h2 := letterLine_ne ρ σ' hσ r o
    rw [patchGauge_other ρ σ' (V LA) VX V h1.1 h1.2.1 h1.2.2, patchGauge_other ρ σ' (V LA) VX V h2.1 h2.2.1 h2.2.2]
    exact hG.lines r o l m j' j
  · intro l m
    rw [hPA]
    exact hlA l m
  · intro l m
    rw [hPA]
    exact hGrA l m
  · -- the left multiplication by the odd generator
    intro b l m
    cases b
    · show patchGauge ρ σ' (V LA) VX V XL l m * lX false l m * (patchGauge ρ σ' (V LA) VX V XL l m)ᴴ = _
      rw [hconjF, hVt l m]
      ext x' x
      simp only [Matrix.of_apply, qSign, ite_true, hMsec, qBitSign]
      by_cases hl : liveF l m x = true ∧ liveF l m x' = true
      · refine if_congr ⟨fun ⟨l1, l2, h3, h4, h5, h6⟩ => ⟨l1, l2, (hVn l m x' x l2 l1 h3).1, h5, h6,
            (hMt l m x x' l1 l2).2 ⟨h3, h4⟩⟩,
          fun ⟨l1, l2, _, h4, h5, h6⟩ => ⟨l1, l2, ((hMt l m x x' l1 l2).1 h6).1, ((hMt l m x x' l1 l2).1 h6).2, h4,
            h5⟩⟩ rfl rfl
      · rw [ite_eq_right fun h => hl ⟨h.1, h.2.1⟩, ite_eq_right fun h => hl ⟨h.1, h.2.1⟩]
    · show patchGauge ρ σ' (V LA) VX V XR l m * lX true l m * (patchGauge ρ σ' (V LA) VX V XR l m)ᴴ = _
      rw [hconjT l m _ (rX false m l) (hcupL l m), hVs m l]
      ext x' x
      simp only [Matrix.of_apply, qSign, Bool.false_eq_true, ite_false]
      refine if_congr ⟨fun ⟨l1, l2, h3, h4, h5, h6⟩ => ?_, fun ⟨l2, l1, hb', h6', h5', hm⟩ => ?_⟩ rfl rfl
      · have hb := (hVn m l _ _ l2 l1 h3).1
        exact ⟨l2, l1, by rw [hb], h6.symm, h5.symm, (hMt m l _ _ l2 l1).2 ⟨h3.symm, fin2_add_one_comm.1 h4⟩⟩
      · have H := (hMt m l _ _ l2 l1).1 hm
        exact ⟨l1, l2, H.1.symm, fin2_add_one_comm.1 H.2, h5'.symm, h6'.symm⟩
  · -- the right multiplication by the odd generator
    intro b l m
    cases b
    · show patchGauge ρ σ' (V LA) VX V XL l m * rX false l m * (patchGauge ρ σ' (V LA) VX V XL l m)ᴴ = _
      rw [hconjF, hVs l m]
      ext x' x
      simp only [Matrix.of_apply, qSign, Bool.true_eq_false, ite_false]
      by_cases hl : liveF l m x = true ∧ liveF l m x' = true
      · refine if_congr ⟨fun ⟨l1, l2, h3, h4, h5, h6⟩ => ⟨l1, l2, (hVn l m x' x l2 l1 h3).1, h5, h6,
            (hMt l m x x' l1 l2).2 ⟨h3, h4⟩⟩,
          fun ⟨l1, l2, _, h4, h5, h6⟩ => ⟨l1, l2, ((hMt l m x x' l1 l2).1 h6).1, ((hMt l m x x' l1 l2).1 h6).2, h4,
            h5⟩⟩ rfl rfl
      · rw [ite_eq_right fun h => hl ⟨h.1, h.2.1⟩, ite_eq_right fun h => hl ⟨h.1, h.2.1⟩]
    · show patchGauge ρ σ' (V LA) VX V XR l m * rX true l m * (patchGauge ρ σ' (V LA) VX V XR l m)ᴴ = _
      rw [hconjT l m _ (lX false m l) (hcup_r l m), hVt m l]
      ext x' x
      simp only [Matrix.of_apply, qSign, ite_true, hMsec, qBitSign]
      by_cases hl : liveF m l (πX' l m x) = true ∧ liveF m l (πX' l m x') = true
      · by_cases hc : numF m l (πX' l m x) = numF m l (πX' l m x') ∧
            bitF m l (πX' l m x) = bitF m l (πX' l m x') + 1 ∧
            rowF m l (πX' l m x) = rowF m l (πX' l m x') ∧ colF m l (πX' l m x) = colF m l (πX' l m x')
        · have hb : (blkF m l (πX' l m x')).swap = (blkF m l (πX' l m x)).swap := by
            rw [(hVn m l _ _ hl.1 hl.2 hc.1).1]
          have hm := (hMt m l (πX' l m x) (πX' l m x') hl.1 hl.2).2 ⟨hc.1.symm, fin2_add_one_comm.1 hc.2.1⟩
          rw [ite_eq_left ⟨hl.2, hl.1, hc⟩, ite_eq_left ⟨hl.1, hl.2, hb, hc.2.2.2.symm, hc.2.2.1.symm, hm⟩,
            (hVn m l _ _ hl.1 hl.2 hc.1).2]
        · rw [ite_eq_right fun h => hc h.2.2, ite_eq_right fun h => hc ⟨((hMt m l _ _ h.1 h.2.1).1 h.2.2.2.2.2).1.symm,
            fin2_add_one_comm.1 ((hMt m l _ _ h.1 h.2.1).1 h.2.2.2.2.2).2, h.2.2.2.2.1.symm, h.2.2.2.1.symm⟩]
      · rw [ite_eq_right fun h => hl ⟨h.2.1, h.1⟩, ite_eq_right fun h => hl ⟨h.1, h.2.1⟩]
  · -- the grading
    intro b l m
    cases b
    · show patchGauge ρ σ' (V LA) VX V XL l m * GrX false l m * (patchGauge ρ σ' (V LA) VX V XL l m)ᴴ = _
      rw [hconjF, hVG l m]
      ext x' x
      simp only [diagonal_apply, hMbit, qBitSign]
    · show patchGauge ρ σ' (V LA) VX V XR l m * GrX true l m * (patchGauge ρ σ' (V LA) VX V XR l m)ᴴ = _
      rw [hconjT l m _ (GrX false m l) (hcupG l m), hVG m l]
      ext x' x
      simp only [Matrix.of_apply, diagonal_apply, hMbit, qBitSign]
      by_cases hx : x' = x
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right fun e => hx ((πX' l m).injective e).symm, ite_eq_right hx]

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
