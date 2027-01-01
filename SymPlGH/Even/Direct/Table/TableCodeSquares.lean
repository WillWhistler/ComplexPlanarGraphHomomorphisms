module

public import SymPlGH.Even.Direct.LetterCodeCable
public import SymPlGH.Even.Direct.FoldedExtractionOfTransport
public import SymPlGH.Even.Direct.Table.TableTypedReads
public import SymPlGH.Even.Direct.DualWordPath

/-!
# The code squares of the letter transports of the replay table

Lemma 14.24 (the code moves through the gate; a transport is the restriction of
the cable through `End(A_s)`, and the square on the rail `A_s` and its bent form on the rail `A_s^v` compose to the
square of the cable; the passage `c^t` of a code through a strand at the source
`t`; the passage of a code through a current is the restriction of the mixed cable of these
passages), Section 14. Read in `ℂ`, the passage `c^t` of the code numbered `c` through the strand `s` is the
probe passage `codeStrandL`/`codeStrandR` at the source `t`, numbered (`EvenTableLetters.codePassage`); it is unitary
with self-adjoint blocks (`codePassage_unitary`). A current of a bank is read at the source `p` with the restriction to
its coordinates of the cable of `c^p` through the strand of the bank (`codeAtSource`); at the source one these are the
blocks of the table, by the code read of a bank current (`codeAtSource_one`, from `codeRead_bankL`, `codeRead_bankR`).
Given the gate squares of every letter between the passages at the two ends of its path (`CodeGates`, the hypothesis
of the gate squares of Lemma 14.24 in the form `LetterGate`), the cable identity of every letter for every code
other than
the class code follows (`codeCable_of_gates`), and the code squares of the letter transports
(`letterTransport_codeSquare`) give the field `EvenTableLetters.TransportCodeSquares` (`transportCodeSquares`).

* `TransportLabel.map_letterCable`, `TransportLabel.map_letterTransport`, `restrictedMixed_conj_apply`.
* `EvenTableLetters.sourceAt`, `codeStrand`, `codePassage`, `codePassage_unitary`, `codeAtSource`, `codePass_key`,
  `codePass_bankL_read`, `codePass_bankR_read`, `codePass_bankL`, `codePass_bankR`, `codeAtSource_one`, `stepNatural_code`, `CodeGates`, `transportCodeSquares`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped BigOperators Matrix

namespace TransportLabel

variable {K L' : Type} [Field K] [StarRing K] [Field L'] [StarRing L'] (φ : K →+* L')

omit [StarRing K] [StarRing L'] in
/-- An embedding commutes with the cable of a letter. -/
theorem map_letterCable (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → K) (b : ℕ) (X : ℕ → ℕ → K) (u v j : ℕ) :
    φ (letterCable q d h b X u v j) =
      letterCable q d (fun j i a b => φ (h j i a b)) b (fun a' b'' => φ (X a' b'')) u v j := by
  simp only [letterCable, map_sum, map_mul]

/-- A star-compatible embedding commutes with the letter transport. -/
theorem map_letterTransport (star_map : ∀ z, φ (star z) = star (φ z)) (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → K)
    (Mc Nc : ℕ → ℕ → ℕ → K) (n j b a : ℕ) :
    φ (letterTransport q d h Mc Nc n j b a) =
      letterTransport q d (fun j i a b => φ (h j i a b)) (fun a u v => φ (Mc a u v)) (fun n u v => φ (Nc n u v))
        n j b a := by
  simp only [letterTransport, map_sum, map_mul, star_map, map_letterCable]

end TransportLabel

/-- **The restricted mixed cable read through a comparison** (for Lemma 14.13): if the comparison `A` of the coordinates
of a letter with a chart `V` of its matrix host reads the matrix coordinates `W` (`V Aᴴ = W`), the block of the
restriction to `V` of the mixed cable of a passage `P`, carried by `A`, is the cable `X ↦ Σ_k P_(k i) X P_(k j)` in the
matrix coordinates. -/
theorem restrictedMixed_conj_apply {S X I Z : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype Z] (A : Matrix S X ℂ) (V : Matrix (I × I) X ℂ) (W : Matrix (I × I) S ℂ) (hW : V * Aᴴ = W)
    (P : Matrix (I × Z) (Z × I) ℂ) (j i : Z) (s' s : S) :
    (A * passageBlock (restrictProbePassage V (mixedProbePassage P P)) j i * Aᴴ) s' s =
      ∑ u : I, ∑ v : I, star (W (u, v) s') *
        ∑ k : Z, ∑ u' : I, ∑ v' : I, P (u, k) (i, u') * W (u', v') s * P (v', k) (j, v) := by
  have e : A * passageBlock (restrictProbePassage V (mixedProbePassage P P)) j i * Aᴴ =
      Wᴴ * passageBlock (mixedProbePassage P P) j i * W := by
    rw [restrictProbePassage_block, ← hW]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, passageBlock,
    mixedProbePassage_apply, Finset.sum_mul, Finset.mul_sum]
  rw [TransportLabel.sum_comm_23]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
  ring

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The source unit of the exponent `t` (the source one when `t` is the exponent of no source). -/
def sourceAt (_E : EvenTableLetters D DL DR C) (t : ℕ) : NativeSourceUnit period phasePeriod :=
  if h : t < period ∧ t.Coprime phasePeriod then ⟨⟨t, h.1⟩, h.2⟩ else nativeSourceOne C.large

/-- The source at the value of a unit is the unit. -/
theorem sourceAt_val (u : NativeSourceUnit period phasePeriod) : E.sourceAt u.val.val = u := by
  unfold sourceAt
  rw [dite_eq_left (And.intro u.val.isLt u.property)]

/-- The source at one is the native source one. -/
theorem sourceAt_one : E.sourceAt 1 = nativeSourceOne C.large := by
  unfold sourceAt
  rw [dite_eq_left (And.intro C.large (Nat.coprime_one_left phasePeriod))]
  rfl

/-- **The passage `c^t` of a code through a strand** (for Lemma 14.13): `codeStrandL` through `A_L`,
`codeStrandR` through
`A_R` (at the mirrored source). -/
def codeStrand (_E : EvenTableLetters D DL DR C) (s : Bool) (t : NativeSourceUnit period phasePeriod)
    (c : EntranceCode) :
    Matrix (Fin q × EntranceCodeType D (L := L) (T := T) DR c) (EntranceCodeType D (L := L) (T := T) DR c × Fin q) ℂ :=
  match s with
  | false => codeStrandL D DL DR C t c
  | true => codeStrandR D DL DR C t c

/-- The code strand is an isometry. -/
theorem codeStrand_iso (s : Bool) (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) :
    (E.codeStrand s t c)ᴴ * E.codeStrand s t c = 1 := by
  cases s
  · change (codeStrandL D DL DR C t c)ᴴ * codeStrandL D DL DR C t c = 1
    rw [← E.probeL_pass t c]
    exact (E.probeL t c).iso
  · change (codeStrandR D DL DR C t c)ᴴ * codeStrandR D DL DR C t c = 1
    rw [← E.probeR_pass t c]
    exact (E.probeR t c).iso

/-- The code strand is a coisometry. -/
theorem codeStrand_coiso (s : Bool) (t : NativeSourceUnit period phasePeriod) (c : EntranceCode) :
    E.codeStrand s t c * (E.codeStrand s t c)ᴴ = 1 := by
  cases s
  · change codeStrandL D DL DR C t c * (codeStrandL D DL DR C t c)ᴴ = 1
    rw [← E.probeL_pass t c]
    exact (E.probeL t c).coiso
  · change codeStrandR D DL DR C t c * (codeStrandR D DL DR C t c)ᴴ = 1
    rw [← E.probeR_pass t c]
    exact (E.probeR t c).coiso

/-- The blocks of the code strand are Hermitian. -/
theorem codeStrand_hermitian (s : Bool) (t : NativeSourceUnit period phasePeriod) (c : EntranceCode)
    (k i : EntranceCodeType D (L := L) (T := T) DR c) : (passageBlock (E.codeStrand s t c) k i).IsHermitian := by
  cases s
  · change (passageBlock (codeStrandL D DL DR C t c) k i).IsHermitian
    rw [← E.probeL_pass t c]
    exact (E.probeL t c).hermitian_block k i
  · change (passageBlock (codeStrandR D DL DR C t c) k i).IsHermitian
    rw [← E.probeR_pass t c]
    exact (E.probeR t c).hermitian_block k i

/-- **The passage of a code through a strand at a source, numbered** (for Lemma 14.13): `σ(f, l; y, x)` for the code
numbered `c`, the strand `s` and the source of exponent `t`, the code entering at `y`, the strand at `x`, leaving at
`l` and `f`, with the colours of the code numbered as in the table; zero out of range. -/
def codePassage (c : ℕ) (s : Bool) (t f l y x : ℕ) : ℂ :=
  natBlock (reindexPassage (Equiv.refl (Fin q)) (E.Ts.eZ (codeOfNat c))
    (E.codeStrand s (E.sourceAt t) (codeOfNat c))) l y f x

/-- The code passage at indices in range is the code strand entry. -/
theorem codePassage_lt (c : ℕ) (s : Bool) (t : ℕ) {f l y x : ℕ} (hf : f < q) (hl : l < E.codeSize c)
    (hy : y < E.codeSize c) (hx : x < q) :
    E.codePassage c s t f l y x = E.codeStrand s (E.sourceAt t) (codeOfNat c)
      (⟨f, hf⟩, (E.Ts.eZ (codeOfNat c)).symm ⟨l, hl⟩) ((E.Ts.eZ (codeOfNat c)).symm ⟨y, hy⟩, ⟨x, hx⟩) := by
  unfold codePassage natBlock
  rw [dite_eq_left (show f < q ∧ x < q ∧ l < E.Ts.size (codeOfNat c) ∧ y < E.Ts.size (codeOfNat c) from
    ⟨hf, hx, hl, hy⟩)]
  rfl

/-- The code passage at values is the code strand entry. -/
theorem codePassage_fin (c : ℕ) (s : Bool) (t : ℕ) (f x : Fin q) (l y : Fin (E.codeSize c)) :
    E.codePassage c s t f.val l.val y.val x.val = E.codeStrand s (E.sourceAt t) (codeOfNat c)
      (f, (E.Ts.eZ (codeOfNat c)).symm l) ((E.Ts.eZ (codeOfNat c)).symm y, x) :=
  E.codePassage_lt c s t f.isLt l.isLt y.isLt x.isLt

/-- The code passage outside the ranges is zero. -/
theorem codePassage_eq_zero (c : ℕ) (s : Bool) (t : ℕ) {f l y x : ℕ}
    (h : ¬ (f < q ∧ x < q ∧ l < E.codeSize c ∧ y < E.codeSize c)) : E.codePassage c s t f l y x = 0 := by
  unfold codePassage natBlock
  rw [dite_eq_right (show ¬ (f < q ∧ x < q ∧ l < E.Ts.size (codeOfNat c) ∧ y < E.Ts.size (codeOfNat c)) from h)]

/-- **The passages `c^t` are unitary with self-adjoint blocks** (Lemma 14.24: they are the passages of probe
placements). -/
theorem codePassage_unitary (c : ℕ) (s : Bool) (t : ℕ) : UnitaryPassage q (E.codeSize c) (E.codePassage c s t) where
  iso v k v' k' := by
    simp only [E.codePassage_fin]
    have h := congrFun (congrFun (E.codeStrand_iso s (E.sourceAt t) (codeOfNat c))
      ((E.Ts.eZ (codeOfNat c)).symm v, k)) ((E.Ts.eZ (codeOfNat c)).symm v', k')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
    simp only [Matrix.conjTranspose_apply] at h
    calc
      _ = ∑ z : Fin q, ∑ w : EntranceCodeType D (L := L) (T := T) DR (codeOfNat c),
            star (E.codeStrand s (E.sourceAt t) (codeOfNat c) (z, w) ((E.Ts.eZ (codeOfNat c)).symm v, k)) *
              E.codeStrand s (E.sourceAt t) (codeOfNat c) (z, w) ((E.Ts.eZ (codeOfNat c)).symm v', k') :=
        Finset.sum_congr rfl fun z _ => Fintype.sum_equiv (E.Ts.eZ (codeOfNat c)).symm _ _ fun w => rfl
      _ = _ := h
      _ = _ := by
        have e : ∀ a b : Fin (E.codeSize c),
            ((E.Ts.eZ (codeOfNat c)).symm a = (E.Ts.eZ (codeOfNat c)).symm b) = (a = b) :=
          fun a b => propext (E.Ts.eZ (codeOfNat c)).symm.injective.eq_iff
        simp only [Prod.mk.injEq, e]
  coiso f c' f' c'' := by
    simp only [E.codePassage_fin]
    have h := congrFun (congrFun (E.codeStrand_coiso s (E.sourceAt t) (codeOfNat c))
      (f', (E.Ts.eZ (codeOfNat c)).symm c'')) (f, (E.Ts.eZ (codeOfNat c)).symm c')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
    simp only [Matrix.conjTranspose_apply] at h
    calc
      _ = ∑ y : EntranceCodeType D (L := L) (T := T) DR (codeOfNat c), ∑ x : Fin q,
            E.codeStrand s (E.sourceAt t) (codeOfNat c) (f', (E.Ts.eZ (codeOfNat c)).symm c'') (y, x) *
              star (E.codeStrand s (E.sourceAt t) (codeOfNat c) (f, (E.Ts.eZ (codeOfNat c)).symm c') (y, x)) :=
        Fintype.sum_equiv (E.Ts.eZ (codeOfNat c)).symm _ _ fun y =>
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = _ := h
      _ = _ := by
        have e : ∀ a b : Fin (E.codeSize c),
            ((E.Ts.eZ (codeOfNat c)).symm a = (E.Ts.eZ (codeOfNat c)).symm b) = (a = b) :=
          fun a b => propext (E.Ts.eZ (codeOfNat c)).symm.injective.eq_iff
        simp only [Prod.mk.injEq, e, @eq_comm _ f' f, @eq_comm _ c'' c']
  hermitian f c' y x := by
    simp only [E.codePassage_fin]
    have h := congrFun (congrFun (E.codeStrand_hermitian s (E.sourceAt t) (codeOfNat c)
      ((E.Ts.eZ (codeOfNat c)).symm c') ((E.Ts.eZ (codeOfNat c)).symm y)).eq x) f
    simpa only [Matrix.conjTranspose_apply, passageBlock] using h

open Classical in
/-- **The blocks of a code through a current read at a source** (for Lemma 14.13): for a current of either bank,
the restriction to its coordinates of the cable of the passage `c^p` of the code through the strand of the bank; for
every other letter, the blocks of the table. -/
def codeAtSource (c p M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℂ :=
  if M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false then
    TransportLabel.currentCode q (E.codeSize c) (fun l y f x => E.codePassage c false p f l y x)
      (fun M a u v => E.K.complexEmbedding (E.strandCoord false M a u v)) M
  else if M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true then
    TransportLabel.currentCode q (E.codeSize c) (fun l y f x => E.codePassage c true p f l y x)
      (fun M a u v => E.K.complexEmbedding (E.strandCoord true M a u v)) M
  else mapBlocks E.K.complexEmbedding (E.codePass c) (M, false)

/-- The code at a source of a strand bank member, in closed form. -/
theorem codeAtSource_of_mem (c p : ℕ) (s : Bool) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.codeAtSource c p M = TransportLabel.currentCode q (E.codeSize c) (fun l y f x => E.codePassage c s p f l y x)
      (fun M a u v => E.K.complexEmbedding (E.strandCoord s M a u v)) M := by
  cases s
  · simp only [codeAtSource, hM, ite_true]
  · have := strandBank_disjoint true M hM
    simp only [Bool.not_true] at this
    simp only [codeAtSource, this, hM, ite_false, ite_true]

/-- **The blocks of a code through a letter are the numbered transport of its read** (for Lemma 14.13). -/
theorem codePass_key (c : ℕ) (k : EntranceTableKey D period phasePeriod DL DR) (j i a b : ℕ) :
    E.K.complexEmbedding (E.codePass c (tableLetterIndex D DL DR k, false) j i a b) =
      natBlock (reindexPassage (E.eX k) (E.Ts.eZ (codeOfNat c))
        (transportCodePassage ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
          (E.codeReads k (codeOfNat c)).operator)) j i a b := by
  unfold codePass keyedCodePass
  rw [codeBlocks_index _ (tableLetterIndex_injective D DL DR)]
  simp only [orientedPass, Bool.false_eq_true, ite_false, codeBlockOf]
  exact map_numberedCodeEntry E.ι E.star_emb E.ι_emb (E.Ls.eY k) (E.Ts.eZ (codeOfNat c)) _ (E.Ls.coordinatesIso k)
    (E.Ts.chartIso (codeOfNat c)) (E.Ls.E k) (E.Ls.read k) (E.Ts.E (codeOfNat c)) (E.Ts.read (codeOfNat c)) j i a b

/-- **The blocks of a code vanish out of range.** -/
theorem codePass_eq_zero (c : ℕ) (k : EntranceTableKey D period phasePeriod DL DR) (j i a b : ℕ)
    (h : ¬ (j < E.codeSize c ∧ i < E.codeSize c ∧ a < E.dim (tableLetterIndex D DL DR k) ∧
      b < E.dim (tableLetterIndex D DL DR k))) :
    E.codePass c (tableLetterIndex D DL DR k, false) j i a b = 0 := by
  apply E.K.complexEmbedding_injective
  rw [map_zero, E.codePass_key c k]
  have hd := E.dim_index k
  have h' : ¬ (a < (E.letter k).dim ∧ b < (E.letter k).dim ∧ j < E.Ts.size (codeOfNat c) ∧
      i < E.Ts.size (codeOfNat c)) := by
    rw [← hd]
    exact fun h' => h ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩
  unfold natBlock
  rw [dite_eq_right h']

/-- **The read of a code through a current of `Bank_L`** (Lemma 14.24 at the source one): the blocks of the table are
the numbered transport, by the comparison of the coordinates of the letter with the chart of the current, of the
restriction to the carried atom chart of the mixed cable of the passage `c^1` of the code through `A_L`. -/
theorem codePass_bankL_read (c : ℕ) (M : TableBank DL DR false) (j i a b : ℕ) :
    E.K.complexEmbedding (E.codePass c (E.bankN false M, false) j i a b) =
      natBlock (reindexPassage (E.eX (bankKey DL DR false M)) (E.Ts.eZ (codeOfNat c))
        (transportCodePassage (E.bankBL M)
          (restrictProbePassage (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root)
            (mixedProbePassage (codeStrandL D DL DR C (nativeSourceOne C.large) (codeOfNat c))
              (codeStrandL D DL DR C (nativeSourceOne C.large) (codeOfNat c)))))) j i a b := by
  have hRd : (E.codeReads (bankKey DL DR false M) (codeOfNat c)).operator =
      restrictProbePassage (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root)
        (mixedProbePassage (codeStrandL D DL DR C (nativeSourceOne C.large) (codeOfNat c))
          (codeStrandL D DL DR C (nativeSourceOne C.large) (codeOfNat c))) :=
    E.codeRead_bankL M (codeOfNat c)
  rw [show E.bankN false M = tableLetterIndex D DL DR (bankKey DL DR false M) from rfl,
    E.codePass_key c (bankKey DL DR false M), hRd]
  rfl

/-- **The read of a code through a current of `Bank_R`** (Lemma 14.24 at the source one, the mirror). -/
theorem codePass_bankR_read (c : ℕ) (M : TableBank DL DR true) (j i a b : ℕ) :
    E.K.complexEmbedding (E.codePass c (E.bankN true M, false) j i a b) =
      natBlock (reindexPassage (E.eX (bankKey DL DR true M)) (E.Ts.eZ (codeOfNat c))
        (transportCodePassage (E.bankBR M)
          (restrictProbePassage (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root)
            (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) (codeOfNat c))
              (codeStrandR D DL DR C (nativeSourceOne C.large) (codeOfNat c)))))) j i a b := by
  have hRd : (E.codeReads (bankKey DL DR true M) (codeOfNat c)).operator =
      restrictProbePassage (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) (codeOfNat c))
          (codeStrandR D DL DR C (nativeSourceOne C.large) (codeOfNat c))) :=
    E.codeRead_bankR M (codeOfNat c)
  rw [show E.bankN true M = tableLetterIndex D DL DR (bankKey DL DR true M) from rfl,
    E.codePass_key c (bankKey DL DR true M), hRd]
  rfl

/-- **A code through a current of `Bank_L`, in the coordinates of the letter** (Lemma 14.24 at the source one): the
restriction to the matrix coordinates `M_a` of the cable `X ↦ Σ_l B_(l i) X B_(l j)` of the passage `c^1` of the code
through `A_L`. -/
theorem codePass_bankL (c : ℕ) (M : TableBank DL DR false) (j i a' a : ℕ) (hj : j < E.codeSize c)
    (hi : i < E.codeSize c) (ha' : a' < E.dim (E.bankN false M)) (ha : a < E.dim (E.bankN false M)) :
    E.K.complexEmbedding (E.codePass c (E.bankN false M, false) j i a' a) =
      ∑ u : Fin q, ∑ v : Fin q,
        star (E.K.complexEmbedding (E.embed (E.bankN false M) a'
          (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u, v))))) *
        ∑ l : Fin (E.codeSize c), ∑ u' : Fin q, ∑ v' : Fin q,
          E.codePassage c false 1 u.val l.val i u'.val *
            E.K.complexEmbedding (E.embed (E.bankN false M) a
              (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u', v')))) *
            E.codePassage c false 1 v'.val l.val j v.val := by
  have hd : E.dim (E.bankN false M) = (E.letter (bankKey DL DR false M)).dim := E.dim_index (bankKey DL DR false M)
  have ha₁ : a' < (E.letter (bankKey DL DR false M)).dim := lt_of_lt_of_eq ha' hd
  have ha₂ : a < (E.letter (bankKey DL DR false M)).dim := lt_of_lt_of_eq ha hd
  have hj₁ : j < E.Ts.size (codeOfNat c) := hj
  have hi₁ : i < E.Ts.size (codeOfNat c) := hi
  rw [E.codePass_bankL_read c M j i a' a, natBlock_lt _ hj₁ hi₁ ha₁ ha₂, passageBlock_reindexPassage,
    Matrix.submatrix_apply, transportCodePassage_block, restrictedMixed_conj_apply _ _ _ (E.chartCoordL M),
    show E.bankN false M = tableLetterIndex D DL DR (bankKey DL DR false M) from rfl]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have e1 := E.embed_read (bankKey DL DR false M) ⟨a', ha₁⟩ (physicalChannelNumbering (bankShoreColour q false) (u, v))
  simp only at e1
  rw [pinChart_conjTranspose_mul]
  erw [e1]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Fintype.sum_equiv (E.Ts.eZ (codeOfNat c)) _ _ fun z => ?_
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
  have e2 := E.embed_read (bankKey DL DR false M) ⟨a, ha₂⟩ (physicalChannelNumbering (bankShoreColour q false) (u', v'))
  simp only at e2
  rw [pinChart_conjTranspose_mul]
  erw [e2]
  rw [E.codePassage_lt c false 1 u.isLt (E.Ts.eZ (codeOfNat c) z).isLt hi u'.isLt,
    E.codePassage_lt c false 1 v'.isLt (E.Ts.eZ (codeOfNat c) z).isLt hj v.isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply, E.sourceAt_one]
  rfl

/-- **A code through a current of `Bank_R`, in the coordinates of the letter** (Lemma 14.24 at the source one, the
mirror): the restriction to the matrix coordinates `M_a` of the cable of the passage `c^1` of the code through
`A_R`. -/
theorem codePass_bankR (c : ℕ) (M : TableBank DL DR true) (j i a' a : ℕ) (hj : j < E.codeSize c)
    (hi : i < E.codeSize c) (ha' : a' < E.dim (E.bankN true M)) (ha : a < E.dim (E.bankN true M)) :
    E.K.complexEmbedding (E.codePass c (E.bankN true M, false) j i a' a) =
      ∑ u : Fin q, ∑ v : Fin q,
        star (E.K.complexEmbedding (E.embed (E.bankN true M) a'
          (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u, v))))) *
        ∑ l : Fin (E.codeSize c), ∑ u' : Fin q, ∑ v' : Fin q,
          E.codePassage c true 1 u.val l.val i u'.val *
            E.K.complexEmbedding (E.embed (E.bankN true M) a
              (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u', v')))) *
            E.codePassage c true 1 v'.val l.val j v.val := by
  have hd : E.dim (E.bankN true M) = (E.letter (bankKey DL DR true M)).dim := E.dim_index (bankKey DL DR true M)
  have ha₁ : a' < (E.letter (bankKey DL DR true M)).dim := lt_of_lt_of_eq ha' hd
  have ha₂ : a < (E.letter (bankKey DL DR true M)).dim := lt_of_lt_of_eq ha hd
  have hj₁ : j < E.Ts.size (codeOfNat c) := hj
  have hi₁ : i < E.Ts.size (codeOfNat c) := hi
  rw [E.codePass_bankR_read c M j i a' a, natBlock_lt _ hj₁ hi₁ ha₁ ha₂, passageBlock_reindexPassage,
    Matrix.submatrix_apply, transportCodePassage_block, restrictedMixed_conj_apply _ _ _ (E.chartCoordR M),
    show E.bankN true M = tableLetterIndex D DL DR (bankKey DL DR true M) from rfl]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have e1 := E.embed_read (bankKey DL DR true M) ⟨a', ha₁⟩ (physicalChannelNumbering (bankShoreColour q true) (u, v))
  simp only at e1
  rw [pinChart_conjTranspose_mul]
  erw [e1]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Fintype.sum_equiv (E.Ts.eZ (codeOfNat c)) _ _ fun z => ?_
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
  have e2 := E.embed_read (bankKey DL DR true M) ⟨a, ha₂⟩ (physicalChannelNumbering (bankShoreColour q true) (u', v'))
  simp only at e2
  rw [pinChart_conjTranspose_mul]
  erw [e2]
  rw [E.codePassage_lt c true 1 u.isLt (E.Ts.eZ (codeOfNat c) z).isLt hi u'.isLt,
    E.codePassage_lt c true 1 v'.isLt (E.Ts.eZ (codeOfNat c) z).isLt hj v.isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply, E.sourceAt_one]
  rfl

/-- The coordinates of a bank current in the matrix entries of its strand. -/
theorem strandCoord_bank_fin (s : Bool) (M : TableBank DL DR s) (a : ℕ) (u v : Fin q) :
    E.strandCoord s (E.bankN s M) a u.val v.val =
      E.embed (E.bankN s M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q s) (u, v))) := by
  rw [E.strandCoord_bankLetter, E.tableBankCoord_fin]

/-- **The blocks of a code through a current at the source one are the blocks of the table** (for Lemma 14.13). -/
theorem codeAtSource_one (c : ℕ) (M : ℕ) (j i a' a : ℕ) :
    E.codeAtSource c 1 M j i a' a = E.K.complexEmbedding (E.codePass c (M, false) j i a' a) := by
  by_cases hB : ∃ s, M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s
  · obtain ⟨s, N, rfl⟩ := hB
    rw [E.codeAtSource_of_mem c 1 s _ ⟨N, rfl⟩]
    by_cases hr : j < E.codeSize c ∧ i < E.codeSize c ∧ a' < E.dim (E.bankN s N) ∧ a < E.dim (E.bankN s N)
    · obtain ⟨hj, hi, ha', ha⟩ := hr
      change TransportLabel.currentCode q (E.codeSize c) (fun l y f x => E.codePassage c s 1 f l y x)
        (fun M a u v => E.K.complexEmbedding (E.strandCoord s M a u v)) (E.bankN s N) j i a' a = _
      simp only [TransportLabel.currentCode, E.strandCoord_bank_fin]
      cases s
      · rw [E.codePass_bankL c N j i a' a hj hi ha' ha]
      · rw [E.codePass_bankR c N j i a' a hj hi ha' ha]
    · have hz : E.codePass c (E.bankN s N, false) j i a' a = 0 :=
        E.codePass_eq_zero c (bankKey DL DR s N) j i a' a hr
      rw [hz, map_zero]
      simp only [TransportLabel.currentCode]
      simp only [not_and_or, not_lt] at hr
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      rcases hr with h | h | h | h
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u' _ =>
          Finset.sum_eq_zero fun v' _ => ?_)
        rw [E.codePassage_eq_zero c s 1 (fun h' => absurd h'.2.2.2 (not_lt.mpr h)), mul_zero]
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u' _ =>
          Finset.sum_eq_zero fun v' _ => ?_)
        rw [E.codePassage_eq_zero c s 1 (fun h' => absurd h'.2.2.2 (not_lt.mpr h)), zero_mul, zero_mul]
      · rw [E.strandCoord_eq_zero_of_le s _ a' _ _ h, map_zero, star_zero, zero_mul]
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u' _ =>
          Finset.sum_eq_zero fun v' _ => ?_)
        rw [E.strandCoord_eq_zero_of_le s _ a _ _ h, map_zero, mul_zero, zero_mul]
  · push Not at hB
    rw [show E.codeAtSource c 1 M = mapBlocks E.K.complexEmbedding (E.codePass c) (M, false) by
      simp only [codeAtSource, hB false, hB true, ite_false]]
    rfl

/-- **The code laws of the letter transports** (for Lemma 14.13): given, for both strands, the gate squares of
every letter between the passages of the code at the two ends of its path, the letter transports of the table, read in
`ℂ`, are natural for the passage of the code, a current of either bank read at each source with the restricted cable
of the passage of the code through the strand of its bank. -/
theorem stepNatural_code (c : ℕ)
    (gates : ∀ (s : Bool) (a : Letter), a.1 ∈ E.oldLetters →
      LetterGate E.dim q (E.codeSize c) (mapBlocks E.K.complexEmbedding (E.pass s))
        (mapBlocks E.K.complexEmbedding (E.codePass c)) a
        (E.codePassage c s (letterPathOf E.letterPath a).1) (E.codePassage c s (letterPathOf E.letterPath a).2)) :
    TransportLabel.StepNatural E.dim E.letterTr (fun y M n j b a => E.K.complexEmbedding (E.letterBeta y M n j b a))
      (E.codeSize c) (mapBlocks E.K.complexEmbedding (E.codePass c)) (E.codeAtSource c) E.letterPath
      {x | x ∈ E.oldLetters} := by
  intro y hy M _ i j hi hj n' b'' b a hn' hb'' hb ha
  dsimp only
  by_cases hB : ∃ s, M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s
  · obtain ⟨s, hS⟩ := hB
    have hN := E.shoreTr_mem s y M hS
    rw [E.letterTr_of_mem s y M hS] at hn' ⊢
    rw [E.letterBeta_of_mem s y M hS]
    simp only [shoreBeta, TransportLabel.map_letterTransport E.K.complexEmbedding E.star_emb]
    have rng := E.shore_range s y hy M hS
    have gate := gates s y hy
    have gateDual := gates s (y.1, !y.2) hy
    rw [letterPathOf_flip E.letterPath y] at gateDual
    have cable := codeCable_of_gates gate gateDual
      (fun j' i' r s' => congrArg E.K.complexEmbedding (E.mate s y hy j' i' r s'))
      (fun j' i' r s' => congrArg E.K.complexEmbedding (E.codeMate c y hy j' i' r s'))
      (E.codePassage_unitary c s _) (E.codePassage_unitary c s _)
    exact TransportLabel.letterTransport_codeSquare (mapBlocks E.K.complexEmbedding (E.pass s) y)
      (mapBlocks E.K.complexEmbedding (E.codePass c) y)
      (fun l y' f x => E.codePassage c s (letterPathOf E.letterPath y).1 f l y' x)
      (fun l y' f x => E.codePassage c s (letterPathOf E.letterPath y).2 f l y' x)
      (fun a u v => E.K.complexEmbedding (E.strandCoord s M a u v))
      (fun n u v => E.K.complexEmbedding (E.strandCoord s (E.shoreTr s y M) n u v))
      (E.codeAtSource c (letterPathOf E.letterPath y).2 M)
      (E.codeAtSource c (letterPathOf E.letterPath y).1 (E.shoreTr s y M))
      (fun c' y' a' a => by rw [E.codeAtSource_of_mem c _ s M hS]; rfl)
      (fun c' y' n' n => by rw [E.codeAtSource_of_mem c _ s _ hN]; rfl)
      cable
      (fun b' a' u v j' hb' ha' hu hv hj' => by
        have e := congrArg E.K.complexEmbedding (rng.1 b' a' u v j' hb' ha' hu hv hj')
        simp only [map_sum, map_mul, TransportLabel.map_letterTransport E.K.complexEmbedding E.star_emb,
          TransportLabel.map_letterCable] at e
        exact e)
      (fun n₁ b₁ b₀ k j' hn₁ hb₁ hb₀ hk hj' => by
        have e := congrArg E.K.complexEmbedding (rng.2 n₁ b₁ b₀ k j' hn₁ hb₁ hb₀ hk hj')
        simp only [map_sum, map_mul, E.star_emb, TransportLabel.map_letterTransport E.K.complexEmbedding E.star_emb]
          at e
        exact e)
      i j hi hj n' b'' b a hn' hb'' hb ha
  · push Not at hB
    rw [E.letterBeta_of_not_mem y M (hB false) (hB true)]
    simp

/-- **The gate squares of the codes** (for Lemma 14.13): for every code other than the class code
and both strands, every
old letter carries the gate square from the passage of the code through the strand at the first source of its path to
the passage at its last source. -/
def CodeGates : Prop :=
  ∀ c ≤ 2, c ≠ 2 → ∀ (s : Bool) (a : Letter), a.1 ∈ E.oldLetters →
    LetterGate E.dim q (E.codeSize c) (mapBlocks E.K.complexEmbedding (E.pass s))
      (mapBlocks E.K.complexEmbedding (E.codePass c)) a
      (E.codePassage c s (letterPathOf E.letterPath a).1) (E.codePassage c s (letterPathOf E.letterPath a).2)

/-- **The code squares of the letter transports** (for Lemma 14.13), from the gate squares of the codes. -/
theorem transportCodeSquares (gates : E.CodeGates) : E.TransportCodeSquares :=
  ⟨E.codeAtSource, fun c hc hc2 => E.stepNatural_code c (gates c hc hc2),
    fun c _ _ M _ j i a' a => E.codeAtSource_one c M j i a' a⟩

end EvenTableLetters

end SymPlGH.Record.Direct
