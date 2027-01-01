module

public import SymPlGH.Even.Direct.FoldedExtractionOfVacua
public import SymPlGH.Even.Direct.FoldedExtractionOfTransport
public import SymPlGH.Even.Direct.TransportDual
public import SymPlGH.Decision.Even.Exist.BankOps
public import SymPlGH.Decision.Even.Open.DiskBend

/-!
# The folded extraction of the replay table of even inputs

Lemmas 14.13 and 14.20 (Section 14), Section 14
(Section 14), Lemma 14.34 (Section 14), with the labelled copies of the class code of
Lemma 14.24. On the replay table of even inputs whose transport
label is the transport of the table (`EvenTableLetters.tableTransport`), the folded extraction is assembled from its
laws: the vacua, decoders and products (`FoldedExtractionOfVacua`), the transports (`FoldedExtractionOfTransport`) and
the transport through the dual word (`TransportDual`). Its two further inputs are the code squares of the letter
transports for the codes other than the class code (`EvenTableLetters.TransportCodeSquares`, Lemma 14.34) and the
labelled copies of the class code with the naturality of the transports for their packed code Lemma 14.24. The
vacuum of a current of a bank carries the letter of the current (`foldedExtractionOf_vacLetter`).

Read as a map on its input and output words, the transport coupon of the table is the fold of the letter transports
(`EvenTableLetters.tableTransportFold_eq`), natural for both strands (`EvenTableInputs.fold_transportMapNatural`, from
`TransportLabel.isNaturalMap_transportFold`). Feeding its output current with its vacuum gives the inverse scale times
the vacuum of the input current (`EvenTableLetters.transport_coVacuum`, `EvenTableInputs.fold_transportCoVacuum`): the
state form of the transport is `S(x ++ [a] ++ x'.reverse ++ [n]) = conj β(n :: x', x ++ [a])`, so the vacuum law
`Σ_a S(x ++ [a] ++ x'.reverse ++ [n]) ω_M(a) = c [x' = x] ω_N(n)` says `conj β (e_x ⊗ ω_M) = c (ω_N ⊗ e_x)`, and the
isometry `β^† β = 1` of the fold (`SymPlGH.Decision.Even.Exist.foldN_iso`) turns it into
`Σ_n β(n :: x', x ++ [a]) ω_N(n) = c⁻¹ [x' = x] ω_M(a)`.

* `EvenTableLetters.tableTransportFold_eq`, `EvenTableLetters.transportFold_isometry_table`,
  `EvenTableLetters.transport_coVacuum`.
* `EvenTableInputs.transportCoupon_map`, `EvenTableInputs.fold_transportMapNatural`,
  `EvenTableInputs.fold_transportCoVacuum`.
* `EvenTableInputs.foldedExtractionOf`, `EvenTableInputs.foldedExtractionOf_vacLetter`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The map form of the transport is the fold of the letter transports** (for Lemma 14.13): on index lists of the
lengths of its output word `(N, false) :: X` and input word `X ++ [(M, false)]`, the fold of the letter-transport
coupons is the fold `transportFold` of the letter transports. -/
theorem tableTransportFold_eq : ∀ (X : Word) (M : ℕ) (o i : List ℕ), o.length = X.length + 1 →
    i.length = X.length + 1 →
    tableTransportFold E.dim E.letterTr E.letterTransportEntry X M o i =
      TransportLabel.transportFold E.dim E.letterTr E.letterBeta X M o i
  | [], M, o, i, ho, hi => by
      match o, i, ho, hi with
      | [n], [a], _, _ => simp [tableTransportFold, TransportLabel.transportFold_nil]
  | y :: X, M, o, i, ho, hi => by
      match o, i, ho, hi with
      | n :: b' :: o', b :: i', ho, hi =>
          simp only [tableTransportFold, TransportLabel.transportFold_cons, letterTransportEntry]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [tableTransportFold_eq X M (m.val :: o') i' (by simp at ho ⊢; omega) (by simp at hi ⊢; omega)]

/-- **The fold of the letter transports through a word is an isometry** (for Lemma 14.13), in the table field. -/
theorem transportFold_isometry_table (s : Bool) (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (z z' : List ℕ) (vz : Valid E.dim X z) (vz' : Valid E.dim X z') (b b' : ℕ) (hb : b < E.dim M)
    (hb' : b' < E.dim M) :
    ∑ n : Fin (E.dim (trW E.letterTr X M)), sumOver E.dim X (fun o =>
        star (TransportLabel.transportFold E.dim E.letterTr E.letterBeta X M (n.val :: o) (z' ++ [b'])) *
          TransportLabel.transportFold E.dim E.letterTr E.letterBeta X M (n.val :: o) (z ++ [b])) =
      if z' = z ∧ b' = b then 1 else 0 := by
  apply E.K.complexEmbedding_injective
  have e := SymPlGH.Decision.Even.Exist.foldN_iso (E := E) X hX s M hM z z' vz vz' b b' hb hb'
  simp only [SymPlGH.Decision.Even.Exist.foldN] at e
  simp only [map_sum, map_sumOver, map_mul, E.star_emb]
  rw [e]
  split_ifs <;> simp

/-- **The vacuum at the output of the transport** (Section 14 read through the adjoint `β⁻¹ = β†`): feeding the output
current of the fold of the letter transports with its flagged vacuum gives the inverse of the scale `σ_M σ_N⁻¹` times
the flagged vacuum of the input current. -/
theorem transport_coVacuum (s : Bool) (X : Word) (hX : ∀ a ∈ X, a.1 ∈ E.oldLetters) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (x x' : List ℕ) (vx : Valid E.dim X x) (vx' : Valid E.dim X x') (a : ℕ) (ha : a < E.dim M) :
    ∑ n : Fin (E.dim (trW E.letterTr X M)),
        TransportLabel.transportFold E.dim E.letterTr E.letterBeta X M (n.val :: x') (x ++ [a]) *
          E.strandVac s (trW E.letterTr X M) [n.val] =
      (((E.strandScale s M * (E.strandScale s (trW E.letterTr X M))⁻¹)⁻¹ : E.K.Kˣ) : E.K.K) *
        (if x' = x then 1 else 0) * E.strandVac s M [a] := by
  set β := TransportLabel.transportFold E.dim E.letterTr E.letterBeta X M
  set N := trW E.letterTr X M
  set c : E.K.Kˣ := E.strandScale s M * (E.strandScale s N)⁻¹ with hc
  -- the vacuum law of the state form, read through `S(x' ++ [a'] ++ o.reverse ++ [n]) = conj β(n :: o, x' ++ [a'])`
  have st : ∀ o : List ℕ, Valid E.dim X o → ∀ n, n < E.dim N →
      ∑ a' : Fin (E.dim M), star (β (n :: o) (x' ++ [a'.val])) * E.strandVac s M [a'.val] =
        (c : E.K.K) * (if o = x' then 1 else 0) * E.strandVac s N [n] := by
    intro o vo n hn
    have h := E.transportVacuum_strand s X hX M hM x' o vx' vo n hn
    simp only [TransportLabel.transportLabelEntry_apply E.dim E.letterTr E.letterBeta X M x' o _ n
      (List.Forall₂.length_eq vx').symm] at h
    rw [hc, Units.val_mul]
    exact h
  have iso := E.transportFold_isometry_table s X hX M hM
  have hc0 : ((c⁻¹ : E.K.Kˣ) : E.K.K) * (c : E.K.K) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    _ = ∑ n : Fin (E.dim N), sumOver E.dim X (fun o =>
          β (n.val :: o) (x ++ [a]) * ((if x' = o then 1 else 0) * E.strandVac s N [n.val])) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← MagicBlocks.sumOver_delta E.dim X x' vx' (fun o => β (n.val :: o) (x ++ [a]) * E.strandVac s N [n.val])]
      exact sumOver_congr E.dim X fun o _ => by ring
    _ = ∑ n : Fin (E.dim N), sumOver E.dim X (fun o => β (n.val :: o) (x ++ [a]) *
          (((c⁻¹ : E.K.Kˣ) : E.K.K) * ∑ a' : Fin (E.dim M), star (β (n.val :: o) (x' ++ [a'.val])) *
            E.strandVac s M [a'.val])) := by
      refine Finset.sum_congr rfl fun n _ => sumOver_congr E.dim X fun o vo => ?_
      rw [st o vo n.val n.isLt, ← mul_assoc ((c⁻¹ : E.K.Kˣ) : E.K.K), ← mul_assoc ((c⁻¹ : E.K.Kˣ) : E.K.K), hc0,
        one_mul]
      by_cases e : x' = o
      · subst e; simp
      · simp [e, Ne.symm e]
    _ = ((c⁻¹ : E.K.Kˣ) : E.K.K) * ∑ a' : Fin (E.dim M), E.strandVac s M [a'.val] *
          ∑ n : Fin (E.dim N), sumOver E.dim X (fun o =>
            star (β (n.val :: o) (x' ++ [a'.val])) * β (n.val :: o) (x ++ [a])) := by
      simp only [Finset.mul_sum, sumOver_finsetSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← sumOver_mul_left, ← sumOver_mul_left]
      exact sumOver_congr E.dim X fun o _ => by ring
    _ = ((c⁻¹ : E.K.Kˣ) : E.K.K) * ∑ a' : Fin (E.dim M), E.strandVac s M [a'.val] *
          (if x' = x ∧ a'.val = a then 1 else 0) := by
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun a' _ => by rw [iso x x' vx vx' a a'.val ha a'.isLt]
    _ = _ := by
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · by_cases e : x' = x
        · simp [e]
        · simp [e]
      · intro a' _ ha'
        have : a'.val ≠ a := fun h => ha' (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- **The transport coupon of the replay table read as a map** (for Lemma 14.13): on the transport shape
`X ++ [(M, false)] → (N, false) :: X` it is the fold of the letter-transport coupons. -/
theorem transportCoupon_map (hI : I.transportEntry = E.tableTransport) (X : Word) (M : ℕ) :
    (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel (X ++ [(M, false)])
        ((trW E.letterTr X M, false) :: X) =
      tableTransportFold E.dim E.letterTr E.letterTransportEntry X M := by
  change I.tableCoupon tableTransportLabel (X ++ [(M, false)]) ((trW E.letterTr X M, false) :: X) = _
  rw [I.tableCoupon_transport, hI, E.tableTransport_of_ne_nil (by simp), tableTransportEntry_shape]

/-- **The field `transportMapNatural`** (for Lemma 14.13): through every word of old letters based
at the source one, the
transport coupon read as a map is natural for the passages of both strands. -/
theorem fold_transportMapNatural (hI : I.transportEntry = E.tableTransport) :
    ∀ X M, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → M ∈ (I.replayTable FD typing).oldLetters →
      PathChain (I.replayTable FD typing).letterPath 1 X → ∀ s,
      IsNaturalMap (I.replayTable FD typing).old.dim (I.replayTable FD typing).q ((I.replayTable FD typing).pass s)
        (X ++ [(M, false)]) ((trW E.letterTr X M, false) :: X)
        ((I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel (X ++ [(M, false)])
          ((trW E.letterTr X M, false) :: X)) := by
  intro X M hX hM based s
  obtain ⟨stepS, oneS, closed, -⟩ := E.strandLaws_closed
  have hN : trW E.letterTr X M ∈ {x | x ∈ E.oldLetters} :=
    TransportLabel.trW_mem E.letterTr {x | x ∈ E.oldLetters} closed X M hM
  have fn := TransportLabel.foldNatural E.dim E.letterTr E.letterBeta q (E.pass s) (E.strandBlocks s) E.letterPath
    {x | x ∈ E.oldLetters} (stepS s) closed X 1 M hX hM based
  have nat := TransportLabel.isNaturalMap_transportFold E.dim E.letterTr E.letterBeta q (E.pass s) (E.strandBlocks s)
    {x | x ∈ E.oldLetters} (oneS s) X M hM hN fn
  rw [I.transportCoupon_map FD typing hI X M]
  exact SymPlGH.Decision.Even.Open.isNaturalMap_congr nat fun y x vy vx =>
    (E.tableTransportFold_eq X M y x (by rw [(List.Forall₂.length_eq vy).symm]; simp)
      (by rw [(List.Forall₂.length_eq vx).symm]; simp)).symm

/-- **The field `transportCoVacuum`** (Section 14 read through the adjoint `β⁻¹ = β†`): through every word of old
letters, feeding the output current of the transport with its vacuum gives the inverse scale times the vacuum of
the input current. -/
theorem fold_transportCoVacuum (hI : I.transportEntry = E.tableTransport) :
    ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s, ∀ X : Word, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) →
      PathChain (I.replayTable FD typing).letterPath 1 X → ∀ x x' : List ℕ,
      Valid (I.replayTable FD typing).old.dim X x → Valid (I.replayTable FD typing).old.dim X x' →
      ∀ a, a < (I.replayTable FD typing).old.dim (I.foldVacLetter ω) →
        ∑ n : Fin ((I.replayTable FD typing).old.dim (trW E.letterTr X (I.foldVacLetter ω))),
            (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel
              (X ++ [(I.foldVacLetter ω, false)]) ((trW E.letterTr X (I.foldVacLetter ω), false) :: X)
              (n.val :: x') (x ++ [a]) *
            (I.replayTable FD typing).old.coupon (I.foldVacuumOf (trW E.letterTr X (I.foldVacLetter ω))) []
              [(trW E.letterTr X (I.foldVacLetter ω), true)] [n.val] [] =
          (((E.transportScaleOf X (I.foldVacLetter ω))⁻¹ : E.K.Kˣ) : E.K.K) * (if x' = x then 1 else 0) *
            (I.replayTable FD typing).old.coupon ω [] [(I.foldVacLetter ω, true)] [a] [] := by
  intro s ω hω X hX _ x x' vx vx' a ha
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacLetter_vacuum] at ha ⊢
  obtain ⟨M₁, hM₁⟩ := E.trW_strandBank s X (E.bankN s M) ⟨M, rfl⟩
  change E.bankN s M₁ = trW E.letterTr X (E.bankN s M) at hM₁
  have hv : I.foldVacuumOf (trW E.letterTr X (E.bankN s M)) =
      labelNumber (.vacuum s M₁ : TableLabel (TableBank DL DR) St Cat) := by
    rw [← hM₁, I.foldVacuumOf_bankN]
  rw [hv, E.transportScaleOf_bankN, I.transportCoupon_map FD typing hI X (E.bankN s M)]
  change ∑ n : Fin (E.dim (trW E.letterTr X (E.bankN s M))),
      tableTransportFold E.dim E.letterTr E.letterTransportEntry X (E.bankN s M) (n.val :: x') (x ++ [a]) *
        I.tableCoupon (labelNumber (.vacuum s M₁ : TableLabel (TableBank DL DR) St Cat)) []
          [(trW E.letterTr X (E.bankN s M), true)] [n.val] [] =
    (((E.strandScale s (E.bankN s M) * (E.strandScale s (trW E.letterTr X (E.bankN s M)))⁻¹)⁻¹ : E.K.Kˣ) : E.K.K) *
        (if x' = x then 1 else 0) *
      I.tableCoupon (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s M, true)] [a] []
  simp only [I.tableCoupon_vacuum_strandVac s M₁ _ hM₁, I.tableCoupon_vacuum_strandVac s M _ rfl]
  rw [← E.transport_coVacuum s X hX (E.bankN s M) ⟨M, rfl⟩ x x' vx vx' a ha]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [E.tableTransportFold_eq X (E.bankN s M) (n.val :: x') (x ++ [a])
    (by simp [(List.Forall₂.length_eq vx').symm]) (by simp [(List.Forall₂.length_eq vx).symm])]

/-- **The current cup of a vacuum** (for Lemma 14.13): the current cup of the current of the vacuum. -/
def foldCurrentCup (ω : ℕ) : ℕ :=
  match I.tableLabelAt ω with
  | some (.vacuum s M) => labelNumber (.currentCup s M : TableLabel (TableBank DL DR) St Cat)
  | _ => 0

/-- The folded current cup of a vacuum label is its current cup label. -/
theorem foldCurrentCup_vacuum (s : Bool) (M : TableBank DL DR s) :
    I.foldCurrentCup (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) =
      labelNumber (.currentCup s M : TableLabel (TableBank DL DR) St Cat) := by
  rw [foldCurrentCup, I.tableLabelAt_number]

/-- **The field `cupOld`**: a current cup is an old coupon, no bounded local map and no vacuum. -/
theorem fold_cupOld : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s,
    I.foldCurrentCup ω ∈ (I.replayTable FD typing).oldLabels ∧
      I.foldCurrentCup ω ∉ (I.replayTable FD typing).localLabels ∧
        ∀ s', I.foldCurrentCup ω ∉ (I.replayTable FD typing).vacua s' := by
  intro s ω hω
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldCurrentCup_vacuum]
  exact I.product_old FD typing _ rfl fun _ => rfl

/-- **The field `cupEntry`**: the current cup of a vacuum reads `1` exactly on equal coordinates. -/
theorem fold_cupEntry : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s, ∀ a b,
    a < (I.replayTable FD typing).old.dim (I.foldVacLetter ω) →
    b < (I.replayTable FD typing).old.dim (I.foldVacLetter ω) →
    (I.replayTable FD typing).old.coupon (I.foldCurrentCup ω) []
      [(I.foldVacLetter ω, false), (I.foldVacLetter ω, true)] [a, b] [] = if a = b then 1 else 0 := by
  intro s ω hω a b _ _
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldCurrentCup_vacuum, I.foldVacLetter_vacuum]
  change I.tableCoupon (labelNumber (.currentCup s M : TableLabel (TableBank DL DR) St Cat)) []
    [(E.bankN s M, false), (E.bankN s M, true)] [a, b] [] = _
  rw [labelNumber, I.tableCoupon_old _ rfl, oldCoupon_number _ _ _ _ rfl]
  simp only [oldWord, and_self, ↓reduceIte]
  exact E.cupState_pair s M a b

/-- **The folded extraction of the replay table of even inputs** (for Lemma 14.13): when the
transport entry of the inputs is the transport of the table, the vacua,
decoders, products and transports of the table, given the code squares of the letter transports for the codes other than
the class code `2`, and labelled copies of the class code with the naturality of the transports for their packed code.
-/
def foldedExtractionOf (hI : I.transportEntry = E.tableTransport) (codes : E.TransportCodeSquares)
    (V : (I.replayTable FD typing).VariantCodes) (hV : V.code = 2)
    (natV : ∀ X M, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → M ∈ (I.replayTable FD typing).oldLetters →
      PathChain (I.replayTable FD typing).letterPath 1 X →
      IsNaturalState (I.replayTable FD typing).old.dim V.size V.packedPass (transportWord X M (trW E.letterTr X M))
        (fun y => (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
          (transportWord X M (trW E.letterTr X M)) y [])) :
    (I.replayTable FD typing).FoldedExtraction where
  vacLetter := I.foldVacLetter
  vacDecoder := I.foldVacDecoder
  vacScale := I.foldVacScale
  unitDecoder := I.foldUnitDecoder
  letterOld := I.fold_letterOld FD typing
  decoderMem := I.fold_decoderMem FD typing
  unitMem := I.fold_unitMem FD typing
  unitEntry := I.fold_unitEntry FD typing
  vacuumOf := I.foldVacuumOf
  vacuumOf_letter := I.fold_vacuumOf_letter FD typing
  vacBased := I.fold_vacBased FD typing
  transported := trW E.letterTr
  transportScale := E.transportScaleOf
  transportedOld := I.fold_transportedOld FD typing
  transportedCons := fold_transportedCons
  transportFoldLaw := I.fold_transportFoldLaw FD typing hI
  variants := V
  transportNatural X M hX hM based :=
    ⟨I.fold_transportNatural_strand FD typing hI X M hX hM based, fun c hc hc2 =>
      I.fold_transportNatural_code FD typing hI codes X M hX hM based c hc (hV ▸ hc2)⟩
  transportNaturalVariants := natV
  transportMapNatural := I.fold_transportMapNatural FD typing hI
  transportVacuum := I.fold_transportVacuum FD typing hI
  transportCoVacuum := I.fold_transportCoVacuum FD typing hI
  transportedDual := I.fold_transportedDual FD typing
  transportMem := I.fold_transportMem FD typing
  productLetter := I.foldProductLetter
  product := I.foldProduct
  productScale := I.foldProductScale
  productOld := I.fold_productOld FD typing
  productLetterOld := I.fold_productLetterOld FD typing
  productMem := I.fold_productMem FD typing
  productVacuum := I.fold_productVacuum FD typing
  productAdjoint := I.foldProductAdjoint
  productAdjointScale := I.foldProductAdjointScale
  productAdjointOld := I.fold_productAdjointOld FD typing
  productAdjointVacuum := I.fold_productAdjointVacuum FD typing
  vacuumFold := I.fold_vacuumFold FD typing
  currentCup := I.foldCurrentCup
  cupOld := I.fold_cupOld FD typing
  cupEntry := I.fold_cupEntry FD typing

/-- **The vacuum of a current of a bank carries the letter of the current** (Lemma 14.13): the letter law of the folded
extraction, read by the island completion. -/
theorem foldedExtractionOf_vacLetter (hI : I.transportEntry = E.tableTransport) (codes : E.TransportCodeSquares)
    (V : (I.replayTable FD typing).VariantCodes) (hV : V.code = 2)
    (natV : ∀ X M, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → M ∈ (I.replayTable FD typing).oldLetters →
      PathChain (I.replayTable FD typing).letterPath 1 X →
      IsNaturalState (I.replayTable FD typing).old.dim V.size V.packedPass (transportWord X M (trW E.letterTr X M))
        (fun y => (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
          (transportWord X M (trW E.letterTr X M)) y []))
    (s : Bool) (M : TableBank DL DR s) :
    (I.foldedExtractionOf FD typing hI codes V hV natV).vacLetter
        (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M :=
  I.foldVacLetter_vacuum s M

end EvenTableInputs

end SymPlGH.Record.Direct
