module

public import SymPlGH.Even.Direct.RowSquareWord
public import SymPlGH.Problem.EvenChargeFieldClasses
public import SymPlGH.Problem.Placed.PlacedFieldDecoderExact
public import SymPlGH.Problem.Native.NativeInverseSquareProjector

@[expose] public section

attribute [local simp] Function.swap

/-!
# The native row reader gadget

Lemma 14.13 mirrored, Lemmas 14.13 and 14.21. The
native left field decoder (`exists_nativeLeftFieldDecoder_onEnvelope`), built from the inverse square projector of
charge `k`, the left reader of the transposed palette at the exponents `(a, b)` and the native left square word, is a
placed gadget from `n + 1` square letters and the two field ports to one port of `A_L`. Its decoder is the occupied
read of the projector and the reader Gram (`occupiedFieldDecoder_apply`); read against the square word
(`leftInverseSquare_mul_repeated_star`) and the field range, its table at the colour `x` of `A_L` is a nonzero multiple
of the product of the squares `H_(x c_i)^2` of the letters times the field class inclusion read against the field range
at `x` (`exists_nativeLeftReaderGadget`).
-/

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "embed" => P.field.complexEmbedding
local notation "g" => inverseSquareFundamentalCurrent R
local notation "h" => leftSquareFundamentalCurrent R
local notation "leftSites[" m "]" => (fun _ : Fin m => false)
local notation "rightSites[" m "]" => (fun _ : Fin m => true)

/-- **The native row reader gadget** (Lemma 14.13 mirrored, Lemma 14.21): for a left field `mark` of charge `2k`,
read by the left reader of the transposed palette at the exponents `(a, b)` with `a + 2k ≡ b`, there is a placed
gadget from `n + 1` square letters (`n + 1 ≡ -k` modulo `N`) and the two field ports to one port of `A_L`, and a class
chart of the field rows of `(a, b)`, such that the table of the gadget at the colour `x` of `A_L`, the right colours `c`
of the letters and the colours `p` of the field ports read in the exchanged order is a nonzero multiple of
`∏ H_(x c_i)^2` times the field class inclusion read against the field range at `(x, p)`. -/
theorem exists_nativeLeftReaderGadget
    (order : 0 < q) (N k : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ 2*N) (rightDivides : R.rightOrder ∣ 2*N)
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, embed (conj z) = star (embed z))
    (hadamard : (Matrix.of fun x y => embed (P.block x y)).IsHadamard)
    (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (mark : Fin P.leftFields.length)
    (markCharge : R.left_grade mark + 2*k ≡ 0 [MOD R.leftOrder])
    (fieldLive : ∃ y, P.leftFields.get mark y ≠ 0)
    (unitOnSupport : ∀ y, P.leftFields.get mark y ≠ 0 → ‖embed (P.leftFields.get mark y)‖ = 1)
    (finiteLeft : (ResidueBoundaryGadget.rays R (operatorContour leftSites[1] leftSites[1])).Finite)
    (finiteRight : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite)
    (entry : ℕ) (entryPositive : 0 < entry) (entryDivides : entry ∣ 2*N)
    (entryPeriodic : ∀ x y, P.block x y ^ entry = 1)
    (a b : Fin (2*N)) (aUnit : a.val.Coprime entry) (bUnit : b.val.Coprime entry)
    (difference : a.val + 2*k ≡ b.val [MOD 2*N]) :
    ∃ n : ℕ, n+1 ≤ N ∧ (n+1+k) % N = 0 ∧ (k % N = 0 → n+1 = N) ∧
      ∃ G : MarkedRectangularOperator R (Fin.append rightSites[n+1] rightSites[2]) leftSites[1]
          (Fin.append (fun _ => g) 0) 0,
        ∃ (fieldChart : FieldReaderClassChart conj
            (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K)
            ((Finset.univ : Finset (Fin q)).filter (fun y => P.leftFields.get mark y ≠ 0)).card)
          (κ : ℂ), κ ≠ 0 ∧ ∀ (x : Fin q) (c : Fin (n+1) → Fin q) (p : Fin q × Fin q),
          embed (G.table (leftColourEmbedding q q x)
              (Sum.swap ∘ Fin.append (Sum.inl ∘ c) (outputEmbedding q q p))) =
            κ * ((∏ i, embed (P.block x (c i) ^ 2)) *
              (fieldClassInclusion fieldChart embed *
                (fieldRangeInclusion embed
                  (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K)
                  ((Finset.univ : Finset (Fin q)).filter (fun y => P.leftFields.get mark y ≠ 0)).card)ᴴ) x p) := by
  have posPeriod : 0 < 2*N := Nat.mul_pos (by decide) positive
  let Ms := M.swapShores
  let readSwap := P.transpose.field.complexEmbedding
  have swappedHadamard : (Matrix.of fun x y => readSwap (P.transpose.block x y)).IsHadamard := hadamard.transpose
  have swappedCompatible (z : P.transpose.field.K) : readSwap (conj z) = star (readSwap z) := compatible z
  have finiteMirror := ResidueBoundaryGadget.finite_rays_transpose R _ (operatorContour rightControl rightControl)
    (by intro i; fin_cases i <;> rfl) finiteLeft
  -- the classes of the mixed reader of the transposed palette
  obtain ⟨grade, reader, ⟨fieldChart₀⟩⟩ :=
    exists_fieldClasses_of_coprimePowers (R := R.transpose) order entry (2*N) (2*k) entryPositive posPeriod
      entryDivides rightDivides leftDivides readSwap conj swappedCompatible swappedHadamard
      (fun y x => entryPeriodic x y) Ms (fun y x => edge x y) right left mark markCharge fieldLive unitOnSupport
      finiteMirror a b aUnit bUnit difference
  have fieldChart : FieldReaderClassChart conj
      (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K)
      ((Finset.univ : Finset (Fin q)).filter (fun y => P.leftFields.get mark y ≠ 0)).card := fieldChart₀
  have blockUnit (x y : Fin q) : ‖readSwap (P.transpose.block x y)‖ = 1 := by
    have root : readSwap (P.transpose.block x y) ^ (2*N) = 1 := by
      rw [← map_pow]
      change embed (P.block y x ^ (2*N)) = 1
      rw [periodic, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one root posPeriod.ne'
  -- the left square classes, the inverse square projector of charge `k` and its read
  obtain ⟨squareChart⟩ := nonempty_squareClassChart_of_frt Ms order order readSwap conj swappedCompatible
    (fun y x => edge x y) right left blockUnit finiteMirror
  let p₀ := inputCurrent R.transpose a b
  have current (i : Fin 1) : (p₀ i).2 = -((2 * k : ℕ) : ZMod R.transpose.rightOrder) := by
    have d : R.transpose.rightOrder ∣ 2*N := leftDivides
    change -(controlDegree a b : ZMod R.transpose.rightOrder) = _
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((controlDegree_modEq a b difference).of_dvd d)]
  let _ : Fintype (FieldReaderClass (leftSquareRows P)) := Fintype.ofFinite _
  let _ : Fintype (FieldReaderClass (rightSquareRows P)) := Fintype.ofFinite _
  let _ : Fintype (FieldReaderClass (rightSquareRows P.transpose)) := Fintype.ofFinite _
  obtain ⟨W, scaleW, -, liveW, squareIso, squareRead⟩ :=
    exists_native_inverseSquareProjector squareChart order (2*N) k posPeriod leftDivides
      (fun y x => periodic x y) readSwap swappedCompatible Ms (fun y x => edge x y) right left p₀ current
  -- the reader, its Gram and the occupied decoder
  let mass := ((Finset.univ : Finset (Fin q)).filter (fun y => P.leftFields.get mark y ≠ 0)).card
  let F := placedReader R.transpose a b posPeriod rightDivides leftDivides mark grade
  let Y := placedReaderGram F Ms
  let scaleY : P.field.K := (q : P.field.K) * conj (q : P.field.K)
  have gramRead : (Y.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map readSwap =
      readSwap scaleY • (fieldReaderGramMatrix conj (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q ×
          Fin q → P.field.K)).map readSwap := by
    rw [placedReaderGram_table F Ms readSwap conj swappedCompatible (fun y x => edge x y) right left
      (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K) (q : P.field.K) reader]
    ext x y
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, scaleY]
    rfl
  have positiveMass : 0 < mass := by
    obtain ⟨y, live⟩ := fieldLive
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, live⟩⟩
  have qLive : (q : P.field.K) ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [map_natCast, Nat.cast_ne_zero]
    exact order.ne'
  have liveY : scaleY ≠ 0 := mul_ne_zero qLive ((map_ne_zero conj).mpr qLive)
  obtain ⟨Ld, -, scalar, decoder, -, scalarLive, -, decode, -⟩ :=
    exists_exact_occupiedFieldDecoder W Y fieldChart positiveMass swappedCompatible
      (fieldReaderClass (rightSquareRows P.transpose)) (inverseSquareClassPhase (P := P.transpose) conj k)
      squareChart.width
      squareChart.width_pos (inverseSquareClassPhase_unit squareChart readSwap swappedCompatible k)
      scaleW scaleY liveW liveY squareIso squareRead gramRead
  -- the field read of the conjugated reader
  obtain ⟨rightChart⟩ := nonempty_squareClassChart_of_frt M order order embed conj compatible
    edge left right (fun x y => by
      have root : embed (P.block x y) ^ (2*N) = 1 := by rw [← map_pow, periodic, map_one]
      exact Complex.norm_eq_one_of_pow_eq_one root posPeriod.ne') finiteRight
  obtain ⟨Lf, -, root, -, rootRead⟩ := P.field.exists_extension_positiveNatSqrt (mass*fieldChart.width)
  let sf := (q : Lf.K) * root
  have sfRead : Lf.complexEmbedding sf = star (embed (q : P.field.K)) *
      ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (fieldChart.width : ℝ) : ℂ)) := by
    change Lf.complexEmbedding ((q : Lf.K) * root) = _
    rw [map_mul, map_natCast, map_natCast, star_natCast, rootRead, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  have sfLive : sf ≠ 0 := by
    apply mul_ne_zero
    · apply (map_ne_zero Lf.complexEmbedding).mp
      rw [map_natCast, Nat.cast_ne_zero]
      exact order.ne'
    · apply (map_ne_zero Lf.complexEmbedding).mp
      rw [rootRead]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
        (Nat.cast_pos.mpr (Nat.mul_pos positiveMass fieldChart.width_pos))).ne'
  let Yr := fieldRangeInclusion embed (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K)
      mass
  have targetIso : Yrᴴ * Yr = 1 := fieldRangeInclusion_isometry fieldChart embed positiveMass compatible
  have fieldRead : ((F.conjugate Ms).table.submatrix (outputEmbedding q q) (controlEmbedding q q)).map embed *
      fieldClassInclusion fieldChart embed = Lf.complexEmbedding sf • Yr := by
    rw [sfRead]
    exact placedFieldRange_occupiedRead F Ms readSwap conj swappedCompatible
      (fun y x => edge x y) right left (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K)
          (q : P.field.K) reader
      fieldChart positiveMass
  have charge : inputCurrent R.transpose a b = (fun _ => (-(k • h)).swap) := by
    funext i
    apply Prod.ext
    · change (0 : ZMod R.rightOrder) = -(k • (0 : ZMod R.rightOrder))
      rw [nsmul_zero, neg_zero]
    · change -(controlDegree a b : ZMod R.leftOrder) = -(k • (2 : ZMod R.leftOrder))
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((controlDegree_modEq a b difference).of_dvd leftDivides)]
      push_cast
      simp [nsmul_eq_mul, mul_comm]
  -- the sewn decoder on the square word and the field range
  obtain ⟨-, T, -, -, factor, n, nLe, nResidue, nZero, G, L, -, s, -, sLive, -, -, placed⟩ :=
    exists_nativeLeftFieldDecoder_onEnvelope conj squareChart rightChart fieldChart order positiveMass N positive
      leftDivides periodic compatible k charge F W M edge left right q reader Yr targetIso Lf sf sfLive fieldRead
      Ld scalar scalarLive decoder decode
  -- the decoder, explicitly
  have bIso : (leftInverseSquareCarrierChart conj squareChart k)ᴴ * leftInverseSquareCarrierChart conj squareChart k
      = 1 := squareIso
  have dIso : (fieldClassInclusion fieldChart embed)ᴴ * fieldClassInclusion fieldChart embed = 1 :=
    fieldClassInclusion_isometry fieldChart embed compatible
  have bRead : (W.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed =
      embed scaleW • (leftInverseSquareCarrierChart conj squareChart k *
        (leftInverseSquareCarrierChart conj squareChart k)ᴴ) := squareRead
  have dRead : (Y.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed =
      (embed scaleY * ((mass : ℂ) * (fieldChart.width : ℂ))) •
        (fieldClassInclusion fieldChart embed * (fieldClassInclusion fieldChart embed)ᴴ) := by
    rw [← smul_smul]
    exact gramRead.trans (congrArg (readSwap scaleY • ·)
      (fieldReaderGram_eq_classInclusion_projector fieldChart readSwap swappedCompatible))
  have scalarLive' : Ld.complexEmbedding scalar ≠ 0 := (map_ne_zero _).mpr scalarLive
  have entryRead : ∀ x (j : FieldReaderClass (leftSquareRows P))
      (a' : FieldReaderClass (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K)),
      decoder.map Ld.complexEmbedding x (j, a') = (Ld.complexEmbedding scalar)⁻¹ *
        (embed scaleW * (embed scaleY * ((mass : ℂ) * (fieldChart.width : ℂ))) *
          leftInverseSquareCarrierChart conj squareChart k x j * fieldClassInclusion fieldChart embed x a') := by
    intro x j a'
    have h1 : occupiedFieldDecoder W Y embed (leftInverseSquareCarrierChart conj squareChart k)
        (fieldClassInclusion fieldChart embed) x (j, a') =
          Ld.complexEmbedding scalar * decoder.map Ld.complexEmbedding x (j, a') :=
      congrFun (congrFun decode x) (j, a')
    rw [occupiedFieldDecoder_apply W Y embed _ _ bIso dIso (embed scaleW) _ bRead dRead x j a'] at h1
    rw [h1, inv_mul_cancel_left₀ scalarLive']
  have divides : N ∣ k + (n+1) := by
    rw [Nat.add_comm]
    exact Nat.dvd_of_mod_eq_zero nResidue
  refine ⟨n, nLe, nResidue, nZero, G, fieldChart,
    L.complexEmbedding s * ((Ld.complexEmbedding scalar)⁻¹ *
      (embed scaleW * (embed scaleY * ((mass : ℂ) * (fieldChart.width : ℂ))))) *
      ((Real.sqrt (squareChart.width : ℝ) : ℂ)⁻¹ * squareLetterScale conj squareChart rightChart ^ (n+1)),
    ?_, fun x c p => ?_⟩
  · have h1 : L.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr sLive
    have h3 : embed scaleW * (embed scaleY * ((mass : ℂ) * (fieldChart.width : ℂ))) ≠ 0 := by
      refine mul_ne_zero ((map_ne_zero _).mpr liveW) (mul_ne_zero ((map_ne_zero _).mpr liveY) ?_)
      exact mul_ne_zero (Nat.cast_ne_zero.mpr positiveMass.ne') (Nat.cast_ne_zero.mpr fieldChart.width_pos.ne')
    have h4 : (Real.sqrt (squareChart.width : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast squareChart.width_pos)).ne')
    have h5 := pow_ne_zero (n+1) (squareLetterScale_ne_zero conj squareChart rightChart order)
    exact mul_ne_zero (mul_ne_zero h1 (mul_ne_zero (inv_ne_zero scalarLive') h3)) (mul_ne_zero h4 h5)
  · have at₀ : embed (G.table (leftColourEmbedding q q x)
          (Sum.swap ∘ Fin.append (Sum.inl ∘ c) (outputEmbedding q q p))) =
        L.complexEmbedding s * ∑ j : FieldReaderClass (leftSquareRows P),
          ∑ a' : FieldReaderClass (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K),
            decoder.map Ld.complexEmbedding x (j, a') *
              star ((repeatedClassInclusion (inverseSquareCarrierChart embed conj rightChart 1 * Tᴴ) (n+1) ⊗ₖ Yr)
                (c, p) (j, a')) := by
      have e := congrFun (congrFun placed x) (c, p)
      refine e.trans ?_
      change L.complexEmbedding s * ∑ ja, _ = _
      rw [Fintype.sum_prod_type]
      rfl
    rw [at₀]
    have split : ∀ (j : FieldReaderClass (leftSquareRows P))
        (a' : FieldReaderClass (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q → P.field.K)),
        decoder.map Ld.complexEmbedding x (j, a') *
            star ((repeatedClassInclusion (inverseSquareCarrierChart embed conj rightChart 1 * Tᴴ) (n+1) ⊗ₖ Yr)
              (c, p) (j, a')) =
          ((Ld.complexEmbedding scalar)⁻¹ * (embed scaleW * (embed scaleY * ((mass : ℂ) * (fieldChart.width : ℂ))))) *
            ((leftInverseSquareCarrierChart conj squareChart k x j *
              star (repeatedClassInclusion (inverseSquareCarrierChart embed conj rightChart 1 * Tᴴ) (n+1) c j)) *
              (fieldClassInclusion fieldChart embed x a' * star (Yr p a'))) := by
      intro j a'
      rw [entryRead, Matrix.kroneckerMap_apply, star_mul']
      ring
    simp only [split, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [leftInverseSquare_mul_repeated_star compatible order N periodic factor k (n+1) divides x c]
    have fieldPart : ∑ a' : FieldReaderClass (mixedRows (P := P.transpose) conj mark a b : Fin q → Fin q × Fin q →
        P.field.K),
        fieldClassInclusion fieldChart embed x a' * star (Yr p a') =
          (fieldClassInclusion fieldChart embed * Yrᴴ) x p := by
      rw [Matrix.mul_apply]
      rfl
    rw [fieldPart]
    ring

end SymPlGH.TwoSorted.FieldReaderCycle
