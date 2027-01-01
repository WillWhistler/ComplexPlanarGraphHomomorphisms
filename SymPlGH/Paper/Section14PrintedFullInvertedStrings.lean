module

public import SymPlGH.Paper.Section14StepsInvertedDatum

/-!
# Lemma 14.28 in full: every passage `c`, and maps between strings

Lemma 14.28 (Step II: an induced passage, inverted), as printed:

* for every passage `c` of `D` through the colour wire of a side, between label wires, the map
  `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the inverse of `T^D` formed with `c⁻¹` (`invertedMap_inverse_every`,
  and at the datum for every `c` of `𝒱` through either colour wire);
* the passages of `𝒜_L` and `𝒜_R` through a wire `D_c` of the family are the restrictions of `T^D`, formed with
  `c⁻¹` and with `R^D`;
* the last assertion of Lemma 14.27 holds for maps between strings of factors and of wires `D_c`: the passage of
  the algebra through a string `X X'` is the composite `stringComp P P'` of its passages through the letters
  (first `X`, then `X'`), a string of letters whose passages are restrictions of `T` has the restriction of
  `T^{XX'}` as its passage (`IsStringOf.restricts`), and a map between two strings that commutes with the passages
  of the colour commutes with those of the algebra (`string_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsInvertedPrinted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Paper.StepsBothLegs
open scoped Kronecker

/-! ### The composite of two passages along a string -/

section Strings

/-- **The passage through a string** `X X'`: first `T` (from `M ⊗ X` to `X ⊗ N`), then `T'` (from `N ⊗ X'` to
`X' ⊗ O`), as a map from `M ⊗ (X ⊗ X')` to `(X ⊗ X') ⊗ O`. -/
def stringComp {X X' M N O : Type} [Fintype N] (T : Matrix (X × N) (M × X) ℂ) (T' : Matrix (X' × O) (N × X') ℂ) :
    Matrix ((X × X') × O) (M × (X × X')) ℂ :=
  fun p r => ∑ n, T' (p.1.2, p.2) (n, r.2.2) * T (p.1.1, n) (r.1, r.2.1)

variable {K X X' : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- **Lemma 14.27(ii)** in the form of `stringComp`: `T^{XX'}` is `T^X` followed by `T^{X'}`. -/
theorem bothLegs_stringPass (pass : Matrix (X × K) (K × X) ℂ) (pass' : Matrix (X' × K) (K × X') ℂ) :
    bothLegs (stringPass pass pass') = stringComp (bothLegs pass) (bothLegs pass') := by
  ext ⟨⟨a, a'⟩, m⟩ ⟨m₀, b, b'⟩
  change (passageBlock (stringPass pass pass') m.1 m₀.1 * passageBlock (stringPass pass pass') m.2 m₀.2)
    (a, a') (b, b') = ∑ n : K × K, bothLegs pass' (a', m) (n, b') * bothLegs pass (a, n) (m₀, b)
  simp only [bothLegs_apply, passageBlock_stringPass, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul,
    Matrix.sum_apply, kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_comm _ _

variable {M N O G : Type} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O]
  [Fintype G] [DecidableEq G]

omit [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype G] [DecidableEq G] in
theorem mul_kron_one_apply_string {R Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix R (M × Y) ℂ) (ι : Matrix M G ℂ)
    (r : R) (g : G) (y : Y) :
    (A * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) r (g, y) = ∑ m, A r (m, y) * ι m g := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single y (fun y' _ hy => by simp [hy]) (by simp)]
  simp

omit [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] [DecidableEq G] in
theorem one_kron_mul_apply_string {C Y : Type} [Fintype Y] [DecidableEq Y] (ι : Matrix O G ℂ) (B : Matrix (Y × G) C ℂ)
    (y : Y) (o : O) (c : C) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ ι) * B) (y, o) c = ∑ g, ι o g * B (y, g) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y
    (fun y' _ hy => Finset.sum_eq_zero fun g _ => by simp [Ne.symm hy])
    (by simp)]
  simp

theorem stringComp_mul_input (T : Matrix (X × N) (M × X) ℂ) (T' : Matrix (X' × O) (N × X') ℂ)
    (ι : Matrix M G ℂ) :
    stringComp T T' * (ι ⊗ₖ (1 : Matrix (X × X') (X × X') ℂ)) =
      stringComp (T * (ι ⊗ₖ (1 : Matrix X X ℂ))) T' := by
  ext ⟨⟨a, a'⟩, o⟩ ⟨g, b, b'⟩
  simp only [mul_kron_one_apply_string, stringComp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem stringComp_exchange {G' : Type} [Fintype G'] [DecidableEq G'] (P : Matrix (X × G') (M × X) ℂ)
    (T' : Matrix (X' × O) (N × X') ℂ) (ι : Matrix N G' ℂ) :
    stringComp (((1 : Matrix X X ℂ) ⊗ₖ ι) * P) T' = stringComp P (T' * (ι ⊗ₖ (1 : Matrix X' X' ℂ))) := by
  ext ⟨⟨a, a'⟩, o⟩ ⟨m, b, b'⟩
  simp only [mul_kron_one_apply_string, one_kron_mul_apply_string, stringComp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem stringComp_mul_output (P : Matrix (X × N) (M × X) ℂ) (P' : Matrix (X' × G) (N × X') ℂ)
    (ι : Matrix O G ℂ) :
    stringComp P (((1 : Matrix X' X' ℂ) ⊗ₖ ι) * P') =
      ((1 : Matrix (X × X') (X × X') ℂ) ⊗ₖ ι) * stringComp P P' := by
  ext ⟨⟨a, a'⟩, o⟩ ⟨m, b, b'⟩
  rw [one_kron_mul_apply_string]
  simp only [one_kron_mul_apply_string, stringComp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Strings

/-! ### Passages restricted from `T` -/

section Restricts

variable {K G : Type} [Fintype K] [DecidableEq K] [Fintype G] [DecidableEq G]

/-- **The passage `P` of the algebra through `X` is the restriction of `T^X`**: `T^X (ι ⊗ 1) = (1 ⊗ ι) P`, with
`ι` the isometry of the algebra (a label wire with the basis `G`) into the matrices of the colour wire. -/
def Restricts (ι : Matrix (K × K) G ℂ) {X : Type} [Fintype X] [DecidableEq X] (pass : Matrix (X × K) (K × X) ℂ)
    (P : Matrix (X × G) (G × X) ℂ) : Prop :=
  bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ ι) * P

/-- **Restrictions along a string**: if the passages of the algebra through `X` and `X'` are the restrictions of
`T^X` and `T^{X'}`, then the passage through the string `X X'` (through `X`, then `X'`) is the restriction of
`T^{XX'}`. -/
theorem Restricts.string {ι : Matrix (K × K) G ℂ} {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] {pass : Matrix (X × K) (K × X) ℂ} {pass' : Matrix (X' × K) (K × X') ℂ}
    {P : Matrix (X × G) (G × X) ℂ} {P' : Matrix (X' × G) (G × X') ℂ}
    (h : Restricts ι pass P) (h' : Restricts ι pass' P') :
    Restricts ι (stringPass pass pass') (stringComp P P') := by
  unfold Restricts at *
  rw [bothLegs_stringPass, stringComp_mul_input, h, stringComp_exchange, h', stringComp_mul_output]

/-- **The strings of a class of letters**: a letter `(X, pass, P)` (a wire `X` with the passage `pass` of the colour
through it and the passage `P` of the algebra through it) is a string, and so is `X X'` for two strings, with the
passages `stringPass pass pass'` of the colour and `stringComp P P'` of the algebra. -/
inductive IsStringOf
    (letter : (X : Type) → [Fintype X] → [DecidableEq X] → Matrix (X × K) (K × X) ℂ → Matrix (X × G) (G × X) ℂ →
      Prop) :
    (X : Type) → [Fintype X] → [DecidableEq X] → Matrix (X × K) (K × X) ℂ → Matrix (X × G) (G × X) ℂ → Prop
  | single {X : Type} [Fintype X] [DecidableEq X] {pass : Matrix (X × K) (K × X) ℂ} {P : Matrix (X × G) (G × X) ℂ} :
      letter X pass P → IsStringOf letter X pass P
  | string {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
      {pass : Matrix (X × K) (K × X) ℂ} {pass' : Matrix (X' × K) (K × X') ℂ}
      {P : Matrix (X × G) (G × X) ℂ} {P' : Matrix (X' × G) (G × X') ℂ} :
      IsStringOf letter X pass P → IsStringOf letter X' pass' P' →
        IsStringOf letter (X × X') (stringPass pass pass') (stringComp P P')

/-- Every string of letters whose passages are restrictions of `T` has a passage restricted from `T`. -/
theorem IsStringOf.restricts {ι : Matrix (K × K) G ℂ}
    {letter : (X : Type) → [Fintype X] → [DecidableEq X] → Matrix (X × K) (K × X) ℂ → Matrix (X × G) (G × X) ℂ →
      Prop}
    (hl : ∀ (X : Type) [Fintype X] [DecidableEq X] (pass : Matrix (X × K) (K × X) ℂ) (P : Matrix (X × G) (G × X) ℂ),
      letter X pass P → Restricts ι pass P)
    {X : Type} [Fintype X] [DecidableEq X] {pass : Matrix (X × K) (K × X) ℂ} {P : Matrix (X × G) (G × X) ℂ}
    (h : IsStringOf letter X pass P) : Restricts ι pass P := by
  induction h with
  | single hx => exact hl _ _ _ hx
  | string _ _ ih ih' => exact ih.string ih'

/-- **The last assertion of Lemma 14.27, for strings**: for two strings of letters whose passages are restrictions
of `T`, a map `f` between them that commutes with the passages of the colour commutes with those of the algebra. -/
theorem string_map {ι : Matrix (K × K) G ℂ} (iso : ιᴴ * ι = 1)
    {letter : (X : Type) → [Fintype X] → [DecidableEq X] → Matrix (X × K) (K × X) ℂ → Matrix (X × G) (G × X) ℂ →
      Prop}
    (hl : ∀ (X : Type) [Fintype X] [DecidableEq X] (pass : Matrix (X × K) (K × X) ℂ) (P : Matrix (X × G) (G × X) ℂ),
      letter X pass P → Restricts ι pass P)
    {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    {pass : Matrix (X × K) (K × X) ℂ} {P : Matrix (X × G) (G × X) ℂ}
    {pass' : Matrix (X' × K) (K × X') ℂ} {P' : Matrix (X' × G) (G × X') ℂ}
    (h : IsStringOf letter X pass P) (h' : IsStringOf letter X' pass' P') (f : Matrix X' X ℂ)
    (hf : ∀ x' x, passageBlock pass' x' x * f = f * passageBlock pass x' x) :
    P' * ((1 : Matrix G G ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix G G ℂ)) * P :=
  labelPassage_map hf iso (h.restricts hl) (h'.restricts hl)

/-- **Maps between strings commute with the passages of the algebra**: for every two strings of letters whose
passages of the algebra are restricted from `T` (the factors, and the wires `D_c`), every map between them that
commutes with the passages of the colour commutes with the passages of the algebra. -/
def StringMaps (ι : Matrix (K × K) G ℂ) : Prop :=
  ∀ (X X' : Type) [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (pass : Matrix (X × K) (K × X) ℂ) (P : Matrix (X × G) (G × X) ℂ)
    (pass' : Matrix (X' × K) (K × X') ℂ) (P' : Matrix (X' × G) (G × X') ℂ),
    IsStringOf (fun (Y : Type) [Fintype Y] [DecidableEq Y] pass P => Restricts ι (X := Y) pass P) X pass P →
    IsStringOf (fun (Y : Type) [Fintype Y] [DecidableEq Y] pass P => Restricts ι (X := Y) pass P) X' pass' P' →
    ∀ f : Matrix X' X ℂ, (∀ x' x, passageBlock pass' x' x * f = f * passageBlock pass x' x) →
      P' * ((1 : Matrix G G ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix G G ℂ)) * P

theorem stringMaps_of_iso {ι : Matrix (K × K) G ℂ} (iso : ιᴴ * ι = 1) : StringMaps ι :=
  fun _ _ _ _ _ _ _ _ _ _ h h' f hf => string_map iso (fun _ _ _ _ _ hl => hl) h h' f hf

end Restricts

/-- **Lemma 14.28, the first assertion, for every passage**: for every passage `c` of a label wire `D` through a
label wire (the colour wire of either side), the map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the inverse of `T^D`
formed with `c⁻¹ = cᴴ`. -/
theorem invertedMap_inverse_every {K Dw : Type} [Fintype K] [DecidableEq K] [Fintype Dw] [DecidableEq Dw]
    (c : Matrix (K × Dw) (Dw × K) ℂ) (hc : SymPlGH.Paper.CarriedPassage.IsLabelPassage c) :
    StepsInverted.invertedMap c * bothLegs cᴴ = 1 ∧ bothLegs cᴴ * StepsInverted.invertedMap c = 1 :=
  StepsInverted.invertedMap_inverse hc

end SymPlGH.Paper.StepsInvertedPrinted

namespace SymPlGH.Paper.StepsInvertedDatum

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.LabelWiresSlides SymPlGH.Paper.StepsSquareRange
  SymPlGH.Paper.StepsSquareClassWire SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsInverted
  SymPlGH.Paper.StepsInvertedPrinted
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **Lemma 14.28 (Step II: an induced passage, inverted), as printed**, at an even datum of finite type:

* for **every** passage `c` of `D` through a colour wire (of either side) in `𝒱`, the map
  `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the inverse of `T^D` formed with `c⁻¹`;
* for the algebra `𝒜_L` and every `c ∈ 𝒱` of the left colour, the passage of `D_c` through `𝒜_L` is the
  compression `S` of `ĉ`, it is invertible, and the passage of `𝒜_L` through `D_c` (its inverse) is the restriction
  of `T^D` formed with `c⁻¹`; for `𝒜_R` the same with the passage `c' = (R^D)^*`, the passage of `𝒜_R` through every
  `D_c` being the restriction of `T^D` formed with `R^D`;
* for each of `𝒜_L`, `𝒜_R`, the last assertion of Lemma 14.27 holds for maps between strings of factors and of
  wires `D_c`: for two strings of letters whose passages of the algebra are restrictions of `T` (the factors, by
  the definition of their passages, and the wires `D_c`, by the previous item), a map between the strings that
  commutes with the passages of the colour commutes with the passages of the algebra (`StringMaps`). -/
theorem lemma_14_28_printed {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (positive : 0 < q) [Nonempty (Fin q)] (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Q : SquareClasses (blockMatrix D) Cl) (chordC : ChordCols (blockMatrix D) Q.clL) :
    let wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
    let V := classWire D wide leftDivides rightDivides positive torsion had Q
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (W : FramedWire D ι) (c : Matrix (ι × Cl) (Cl × ι) ℂ),
      IsClassPassage D V W c →
        invertedMap c * bothLegs cᴴ = 1 ∧ bothLegs cᴴ * invertedMap c = 1) ∧
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D lc) A ∧
      let ι := dispBasis (StepsDecompositions.DisplacementWire.one A)
      (∀ c, IsClassPassage D V (controlWire D lc) c →
        let S := dispCompress (inducedPass (passageBlock c)) ι
        invertedMap c * ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) * S ∧
        (∃ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 ∧ P * S = 1) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 → Restricts ι cᴴ P)) ∧
      StringMaps ι) ∧
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D rc) A ∧
        let ι := dispBasis (StepsDecompositions.DisplacementWire.one A)
        let S := dispCompress (inducedPass (passageBlock (RDmat D Q)ᴴ)) ι
        IsClassPassage D V (controlWire D rc) (RDmat D Q)ᴴ ∧
        invertedMap (RDmat D Q)ᴴ * ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) * S ∧
        (∃ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 ∧ P * S = 1) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 → Restricts ι (RDmat D Q) P) ∧
        StringMaps ι) := by
  intro wide V
  obtain ⟨⟨r, d, nz, A, hA, hl⟩, ⟨r', d', nz', A', hA', hcr, -, hcomp, hex, hrestr, -⟩⟩ :=
    lemma_14_28 D even leftDivides rightDivides positive torsion had lc rc finiteType Q chordC
  refine ⟨fun W c hc => invertedMap_inverse (label_of_class D hc), ⟨r, d, nz, A, hA, fun c hc => ?_, ?_⟩,
    ⟨r', d', nz', A', hA', hcr, hcomp, hex, hrestr, ?_⟩⟩
  · obtain ⟨-, hcomp, hex, hrestr, -⟩ := hl c hc
    exact ⟨hcomp, hex, hrestr⟩
  · exact stringMaps_of_iso (dispBasis_iso (StepsDecompositions.DisplacementWire.one A))
  · exact stringMaps_of_iso (dispBasis_iso (StepsDecompositions.DisplacementWire.one A'))

end SymPlGH.Paper.StepsInvertedDatum
