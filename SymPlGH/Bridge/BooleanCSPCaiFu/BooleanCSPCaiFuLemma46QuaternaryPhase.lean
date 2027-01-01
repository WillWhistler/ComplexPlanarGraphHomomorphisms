module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46TernaryHard
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticParity

/-!
# The phase signs on a full even quaternary table

Each affine section makes one mod-four cross difference even.
The three zero sections fix the quadratic terms on the free cube.
The remaining corner differs by two when the source is nonaffine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine
  binaryWordBits binaryWordBitsEquiv)
open LinearMap (BilinForm)

private def quaternaryEvenLift : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x := ![x 0,x 1,x 2,x 0 + x 1 + x 2]
  map_add' x y := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) =
        (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2)
      abel
  map_smul' a x := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change a * x 0 + a * x 1 + a * x 2 = a * (x 0 + x 1 + x 2)
      rw [mul_add, mul_add]

private theorem quaternaryEvenLift_iff :
    ∀ word : Fin 4 → Fin 2, booleanHammingWeight word % 2 = 0 ↔
      ∃ x : Fin 3 → ZMod 2, quaternaryEvenLift x = binaryWordBits word := by
  decide

private theorem quaternaryEven_iff_affineRows :
    ∀ word : Fin 4 → Fin 2, booleanHammingWeight word % 2 = 0 ↔
      SymPlGH.GHStatement.BinaryAffineSupport [(![1,1,1,1], (0 : ZMod 2))] word := by
  intro word
  simp only [SymPlGH.GHStatement.BinaryAffineSupport, List.mem_singleton, forall_eq]
  exact (by decide : ∀ x : Fin 4 → Fin 2, booleanHammingWeight x % 2 = 0 ↔
    SymPlGH.GHStatement.binaryAffineRowEval ![1,1,1,1] x = 0) word

private def quaternaryEvenChart (f : SymPlGH.Statement.Signature ℂ 2) (arity : f.arity = 4)
    (support : ∀ x : Fin 4 → Fin 2, f.table (x ∘ Fin.cast arity) ≠ 0 ↔ booleanHammingWeight x % 2 = 0) :
    BinaryAffineCoordinateChart f := by
  rcases f with ⟨n, read⟩
  dsimp at arity
  subst n
  exact ⟨3, ⟨Fin.castAdd 1, Fin.castAdd_injective 3 1⟩, quaternaryEvenLift,
    fun x i => by fin_cases i <;> rfl, fun word => (support word).trans (quaternaryEvenLift_iff word)⟩

private theorem fourthPhase_square_eq_iff (a b : ZMod 4) :
    (fourthPhase Complex.I a) ^ 2 = (fourthPhase Complex.I b) ^ 2 ↔ a + a = b + b := by
  rw [pow_two, pow_two, ← fourthPhase_add _ Complex.I_sq, ← fourthPhase_add _ Complex.I_sq]
  exact (fourthPhase_injective Complex.I Complex.I_sq).eq_iff

private theorem affine_rectangle_square
    (f : SymPlGH.Statement.Signature ℂ 2)
    (affine : IsCFGWBinaryAffine Complex.I f)
    (a b c d : Fin f.arity → Fin 2)
    (aIn : f.table a ≠ 0) (bIn : f.table b ≠ 0) (cIn : f.table c ≠ 0) (dIn : f.table d ≠ 0)
    (sum : binaryWordBits a + binaryWordBits b = binaryWordBits c + binaryWordBits d) :
    (f.table a * f.table b) ^ 2 = (f.table c * f.table d) ^ 2 := by
  obtain ⟨scale, rows, terms, table⟩ := affine
  let Q := affineCoefficientPhase terms
  let constant := affineCoefficientOffsetExponent terms
  let ex (word : Fin f.arity → Fin 2) := constant + Q (binaryWordBits word)
  have read (word : Fin f.arity → Fin 2) (present : f.table word ≠ 0) :
      f.table word = scale * fourthPhase Complex.I (ex word) := by
    have inside : SymPlGH.GHStatement.BinaryAffineSupport rows word := by
      by_contra outside
      exact present (by rw [table, ite_eq_right outside])
    rw [table, ite_eq_left inside, affineCoefficientRawExponent_eq]
  have paritySum := congrArg (fun v => phaseParity (Q v)) sum
  rw [Q.phaseParity_add, Q.phaseParity_add] at paritySum
  have even : phaseParity (ex a + ex b) = phaseParity (ex c + ex d) := by
    simp only [ex, phaseParity_add]
    calc
      _ = (phaseParity constant + phaseParity constant) +
          (phaseParity (Q (binaryWordBits a)) + phaseParity (Q (binaryWordBits b))) := by abel
      _ = _ := by rw [paritySum]; abel
  have phases : (fourthPhase Complex.I (ex a + ex b)) ^ 2 =
      (fourthPhase Complex.I (ex c + ex d)) ^ 2 := by
    apply (fourthPhase_square_eq_iff _ _).mpr
    exact (by decide : ∀ x y : ZMod 4, phaseParity x = phaseParity y → x+x = y+y) _ _ even
  rw [read a aIn, read b bIn, read c cIn, read d dIn]
  rw [mul_mul_mul_comm scale _ scale _, mul_mul_mul_comm scale _ scale _]
  rw [← fourthPhase_add _ Complex.I_sq, ← fourthPhase_add _ Complex.I_sq, mul_pow, mul_pow, phases]
  ring

private theorem section_rectangle_square (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (slot : Fin 4) (bit : Fin 2)
    (affine : IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P 2 source slot bit))
    (a b c d : {word : Fin 4 → Fin 2 // word slot = bit})
    (aIn : source.sourceValue a.val ≠ 0) (bIn : source.sourceValue b.val ≠ 0)
    (cIn : source.sourceValue c.val ≠ 0) (dIn : source.sourceValue d.val ≠ 0)
    (sum : binaryWordBits a.val + binaryWordBits b.val = binaryWordBits c.val + binaryWordBits d.val) :
    (source.sourceValue a.val * source.sourceValue b.val) ^ 2 =
      (source.sourceValue c.val * source.sourceValue d.val) ^ 2 := by
  let emb := presentationComplexEmbedding P
  let sectionSig := caiFuSelectedFibreSignature P 2 source slot bit
  let e := caiFuSelectedRightFibreEquiv 3 slot bit
  have read (word : {word : Fin 4 → Fin 2 // word slot = bit}) :
      sectionSig.table (e.symm word) = emb (source.sourceValue word.val) := by
    change emb (source.sourceValue (caiFuSelectedRightFibreWord 3 slot bit (e.symm word))) = _
    exact congrArg (fun w => emb (source.sourceValue w)) (congrArg Subtype.val (e.apply_symm_apply word))
  have present (word : {word : Fin 4 → Fin 2 // word slot = bit}) (h : source.sourceValue word.val ≠ 0) :
      sectionSig.table (e.symm word) ≠ 0 := by rw [read]; exact (map_ne_zero emb).mpr h
  let erase := caiFuSelectedTailLinear 2 slot
  have sum' : binaryWordBits (e.symm a) + binaryWordBits (e.symm b) =
      binaryWordBits (e.symm c) + binaryWordBits (e.symm d) := by
    change binaryWordBits ((caiFuSelectedRightFibreEquiv 3 slot bit).symm a) +
      binaryWordBits ((caiFuSelectedRightFibreEquiv 3 slot bit).symm b) =
      binaryWordBits ((caiFuSelectedRightFibreEquiv 3 slot bit).symm c) +
      binaryWordBits ((caiFuSelectedRightFibreEquiv 3 slot bit).symm d)
    simp_rw [caiFuSelectedRightFibreEquiv_inverse_bits 2 slot bit]
    change erase (binaryWordBits a.val) + erase (binaryWordBits b.val) =
      erase (binaryWordBits c.val) + erase (binaryWordBits d.val)
    rw [← map_add, ← map_add, sum]
  have result := affine_rectangle_square sectionSig affine (e.symm a) (e.symm b) (e.symm c) (e.symm d)
    (present a aIn) (present b bIn) (present c cIn) (present d dIn) sum'
  rw [read, read, read, read, ← map_mul, ← map_mul, ← map_pow, ← map_pow] at result
  exact emb.injective result

private theorem cubeQuadratic_of_evenCross
    (f : (Fin 3 → ZMod 2) → ZMod 4)
    (r s t : ZMod 4) (e₁ e₂ e₃ : ZMod 2)
    (h000 : f ![0,0,0] = 0) (h001 : f ![0,0,1] = r)
    (h010 : f ![0,1,0] = s) (h100 : f ![1,0,0] = t)
    (h011 : f ![0,1,1] = r + s + evenLift e₁)
    (h101 : f ![1,0,1] = r + t + evenLift e₂)
    (h110 : f ![1,1,0] = s + t + evenLift e₃)
    (h111 : f ![1,1,1] = r + s + t + evenLift e₁ + evenLift e₂ + evenLift e₃) :
    ∃ (B : BilinForm (ZMod 2) (Fin 3 → ZMod 2)) (Q : BooleanModFourQuadratic B),
      ∀ x, Q x = f x := by
  let x := affineCoordinateLinear (0 : Fin 3)
  let y := affineCoordinateLinear (1 : Fin 3)
  let z := affineCoordinateLinear (2 : Fin 3)
  let unary := ((affineUnaryPhase t x).add (affineUnaryPhase s y)).add (affineUnaryPhase r z)
  let cross := ((affineCrossPhase e₁ y z).add (affineCrossPhase e₂ x z)).add (affineCrossPhase e₃ x y)
  refine ⟨_, unary.add cross, ?_⟩
  intro w
  have eq : w = ![w 0,w 1,w 2] := by funext i; fin_cases i <;> rfl
  rw [eq]
  generalize w 0 = i, w 1 = j, w 2 = k
  have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl <;> rcases bit k with rfl | rfl <;>
    simp [unary, cross, x, y, z, BooleanModFourQuadratic.add_apply, affineCoordinateLinear,
      h000, h001, h010, h100, h011, h101, h110, h111] <;> abel


/-- The four affine face constraints supply signs in the original
field. The cubic residual forces their product to be negative. -/
theorem caiFuEvenQuaternary_phaseSigns (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (full : ∀ word, source.sourceValue word ≠ 0 ↔ booleanHammingWeight word % 2 = 0)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (sections : ∀ slot bit, IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P 2 source slot bit))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    let a := fun word => source.sourceValue word / source.sourceValue (fun _ => 0)
    ∃ e₁ e₂ e₃ e₄ : P.K,
      e₁ ^ 2 = 1 ∧ e₂ ^ 2 = 1 ∧ e₃ ^ 2 = 1 ∧ e₄ ^ 2 = 1 ∧
      e₁ * e₂ * e₃ * e₄ = -1 ∧
      a ![0,1,1,0] = e₁ * a ![0,0,1,1] * a ![0,1,0,1] ∧
      a ![1,0,1,0] = e₂ * a ![0,0,1,1] * a ![1,0,0,1] ∧
      a ![1,1,0,0] = e₃ * a ![0,1,0,1] * a ![1,0,0,1] ∧
      a ![1,1,1,1] = e₄ * a ![0,0,1,1] * a ![0,1,0,1] * a ![1,0,0,1] := by
  intro a
  let emb := presentationComplexEmbedding P
  let f := caiFuComplexBoundarySignature P source
  let scale := source.sourceValue (fun _ => 0)
  have vacuum : scale ≠ 0 := (full _).mpr (by decide)
  have scaleNZ : emb scale ≠ 0 := (map_ne_zero emb).mpr vacuum
  have complexSupport (word : Fin 4 → Fin 2) :
      f.table word ≠ 0 ↔ booleanHammingWeight word % 2 = 0 := (map_ne_zero emb).trans (full word)
  have affineSupport : IsBinaryAffineSupport f :=
    ⟨[(![1,1,1,1], 0)], fun x => (complexSupport x).trans (quaternaryEven_iff_affineRows x)⟩
  let chart := quaternaryEvenChart f rfl complexSupport
  obtain ⟨exp, expZero, table⟩ := caiFuActualChart_exists_fourthExponent P source chart vacuum roots
  have read (x : Fin chart.dimension → ZMod 2) : emb (a (chart.word x)) = fourthPhase Complex.I (exp x) := by
    change emb (source.sourceValue (chart.word x) / scale) = _
    have entry := table x
    change emb (source.sourceValue (chart.word x)) = emb scale * fourthPhase Complex.I (exp x) at entry
    rw [map_div₀, entry, mul_div_cancel_left₀ _ scaleNZ]
  have normalizedRectangle (slot : Fin 4) (bit : Fin 2)
      (x y z w : Fin chart.dimension → ZMod 2)
      (fx : chart.word x slot = bit) (fy : chart.word y slot = bit)
      (fz : chart.word z slot = bit) (fw : chart.word w slot = bit) (sum : x + y = z + w) :
      let diff := (exp x + exp y) - (exp z + exp w)
      diff + diff = 0 := by
    intro diff
    have present (x : Fin chart.dimension → ZMod 2) : source.sourceValue (chart.word x) ≠ 0 :=
      (map_ne_zero emb).mp (chart.supportEquiv x).property
    have sum' : binaryWordBits (chart.word x) + binaryWordBits (chart.word y) =
        binaryWordBits (chart.word z) + binaryWordBits (chart.word w) := by
      rw [chart.bits_word, chart.bits_word, chart.bits_word, chart.bits_word, ← map_add, ← map_add, sum]
    have unscaled := section_rectangle_square P source slot bit (sections slot bit)
      ⟨chart.word x, fx⟩ ⟨chart.word y, fy⟩ ⟨chart.word z, fz⟩ ⟨chart.word w, fw⟩
      (present x) (present y) (present z) (present w) sum'
    have normalized : (a (chart.word x) * a (chart.word y)) ^ 2 =
        (a (chart.word z) * a (chart.word w)) ^ 2 := by
      change (source.sourceValue (chart.word x) / scale * (source.sourceValue (chart.word y) / scale)) ^ 2 =
        (source.sourceValue (chart.word z) / scale * (source.sourceValue (chart.word w) / scale)) ^ 2
      rw [div_mul_div_comm, div_mul_div_comm, div_pow, div_pow]
      exact congrArg (fun v => v / (scale * scale) ^ 2) unscaled
    have phases := congrArg emb normalized
    rw [map_pow, map_pow, map_mul, map_mul, read, read, read, read,
      ← fourthPhase_add _ Complex.I_sq, ← fourthPhase_add _ Complex.I_sq] at phases
    have equality := (fourthPhase_square_eq_iff _ _).mp phases
    dsimp only [diff]
    calc
      _ = ((exp x + exp y) + (exp x + exp y)) - ((exp z + exp w) + (exp z + exp w)) := by abel
      _ = _ := sub_eq_zero.mpr equality
  let r := exp ![0,0,1]
  let s := exp ![0,1,0]
  let t := exp ![1,0,0]
  have zero : exp ![0,0,0] = 0 := by
    have word : (![0,0,0] : Fin 3 → ZMod 2) = 0 := by decide
    exact congrArg exp word |>.trans expZero
  have wordSum₁ : (![0,1,1] : Fin 3 → ZMod 2) + ![0,0,0] = ![0,0,1] + ![0,1,0] := by decide
  have rect₁ := normalizedRectangle 0 0 ![0,1,1] ![0,0,0] ![0,0,1] ![0,1,0]
    rfl rfl rfl rfl wordSum₁
  have wordSum₂ : (![1,0,1] : Fin 3 → ZMod 2) + ![0,0,0] = ![0,0,1] + ![1,0,0] := by decide
  have rect₂ := normalizedRectangle 1 0 ![1,0,1] ![0,0,0] ![0,0,1] ![1,0,0]
    rfl rfl rfl rfl wordSum₂
  have wordSum₃ : (![1,1,0] : Fin 3 → ZMod 2) + ![0,0,0] = ![0,1,0] + ![1,0,0] := by decide
  have rect₃ := normalizedRectangle 2 0 ![1,1,0] ![0,0,0] ![0,1,0] ![1,0,0]
    rfl rfl rfl rfl wordSum₃
  have wordSum₄ : (![1,1,1] : Fin 3 → ZMod 2) + ![1,0,0] = ![1,0,1] + ![1,1,0] := by decide
  have rect₄ := normalizedRectangle 0 1 ![1,1,1] ![1,0,0] ![1,0,1] ![1,1,0]
    rfl rfl rfl rfl wordSum₄
  dsimp only at rect₁ rect₂ rect₃ rect₄
  rw [zero, add_zero] at rect₁ rect₂ rect₃
  let d₁ := exp ![0,1,1] - (r + s)
  let d₂ := exp ![1,0,1] - (r + t)
  let d₃ := exp ![1,1,0] - (s + t)
  let d₄ := exp ![1,1,1] - (r + s + t)
  have twice₄ : d₄ + d₄ = 0 := by
    dsimp only [d₄, r, s, t]
    linear_combination rect₄ + rect₂ + rect₃
  have evenExponent : ∀ d : ZMod 4, d + d = 0 → ∃ b : ZMod 2, evenLift b = d := by decide
  obtain ⟨e₁, h₁⟩ := evenExponent d₁ rect₁
  obtain ⟨e₂, h₂⟩ := evenExponent d₂ rect₂
  obtain ⟨e₃, h₃⟩ := evenExponent d₃ rect₃
  obtain ⟨e₄, h₄⟩ := evenExponent d₄ twice₄
  have ex011 : exp ![0,1,1] = r + s + evenLift e₁ := by rw [h₁]; dsimp [d₁]; abel
  have ex101 : exp ![1,0,1] = r + t + evenLift e₂ := by rw [h₂]; dsimp [d₂]; abel
  have ex110 : exp ![1,1,0] = s + t + evenLift e₃ := by rw [h₃]; dsimp [d₃]; abel
  have ex111 : exp ![1,1,1] = r + s + t + evenLift e₄ := by rw [h₄]; dsimp [d₄]; abel
  have sumOne : e₁ + e₂ + e₃ + e₄ = 1 := by
    apply (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (e₁ + e₂ + e₃ + e₄) |>.resolve_left
    intro sumZero
    apply outside
    have finalBit : e₄ = e₁ + e₂ + e₃ :=
      (by decide : ∀ a b c d : ZMod 2, a+b+c+d = 0 → d = a+b+c) _ _ _ _ sumZero
    have last : exp ![1,1,1] = r + s + t + evenLift e₁ + evenLift e₂ + evenLift e₃ := by
      rw [ex111, finalBit, evenLift_add, evenLift_add]
      abel
    obtain ⟨_, quad, values⟩ := cubeQuadratic_of_evenCross exp r s t e₁ e₂ e₃ zero rfl rfl rfl
      ex011 ex101 ex110 last
    exact chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I (emb scale) affineSupport quad
      (fun x => (table x).trans (congrArg (fun z => emb scale * fourthPhase Complex.I z) (values x).symm))
  let sign := fun b : ZMod 2 => booleanSign (K := P.K) b
  have signSq : ∀ b, (sign b) ^ 2 = 1 := by
    intro b
    rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) b with rfl | rfl <;>
      simp [sign, booleanSign]
  have signProd : sign e₁ * sign e₂ * sign e₃ * sign e₄ = -1 := by
    change booleanSign (K := P.K) e₁ * booleanSign e₂ * booleanSign e₃ * booleanSign e₄ = _
    rw [← booleanSign_add, ← booleanSign_add, ← booleanSign_add, sumOne]
    rfl
  have embSign (e : ZMod 2) : emb (sign e) = booleanSign (K := ℂ) e := by
    rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) e with rfl | rfl <;> simp [sign, booleanSign]
  have atR : emb (a ![0,0,1,1]) = fourthPhase Complex.I r := by
    have value := read ![0,0,1]
    have word : chart.word ![0,0,1] = ![0,0,1,1] := by
      funext i
      fin_cases i <;> rfl
    rw [word] at value
    exact value
  have atS : emb (a ![0,1,0,1]) = fourthPhase Complex.I s := by
    have value := read ![0,1,0]
    have word : chart.word ![0,1,0] = ![0,1,0,1] := by
      funext i
      fin_cases i <;> rfl
    rw [word] at value
    exact value
  have atT : emb (a ![1,0,0,1]) = fourthPhase Complex.I t := by
    have value := read ![1,0,0]
    have word : chart.word ![1,0,0] = ![1,0,0,1] := by
      funext i
      fin_cases i <;> rfl
    rw [word] at value
    exact value
  have atA : emb (a ![0,1,1,0]) = fourthPhase Complex.I (exp ![0,1,1]) := by
    have value := read ![0,1,1]
    have word : chart.word ![0,1,1] = ![0,1,1,0] := by
      funext i
      fin_cases i <;> rfl
    rw [word] at value
    exact value
  have atG : emb (a ![1,0,1,0]) = fourthPhase Complex.I (exp ![1,0,1]) := by
    have value := read ![1,0,1]
    have word : chart.word ![1,0,1] = ![1,0,1,0] := by
      funext i
      fin_cases i <;> rfl
    rw [word] at value
    exact value
  have atC : emb (a ![1,1,0,0]) = fourthPhase Complex.I (exp ![1,1,0]) := by
    have value := read ![1,1,0]
    have word : chart.word ![1,1,0] = ![1,1,0,0] := by
      funext i
      fin_cases i <;> rfl
    rw [word] at value
    exact value
  have atD : emb (a ![1,1,1,1]) = fourthPhase Complex.I (exp ![1,1,1]) := by
    have value := read ![1,1,1]
    have word : chart.word ![1,1,1] = ![1,1,1,1] := by
      funext i
      fin_cases i <;> rfl
    rw [word] at value
    exact value
  refine ⟨sign e₁, sign e₂, sign e₃, sign e₄, signSq e₁, signSq e₂, signSq e₃, signSq e₄,
    signProd, ?_, ?_, ?_, ?_⟩
  · apply emb.injective
    rw [atA, ex011, map_mul, map_mul, embSign, atR, atS, fourthPhase_add _ Complex.I_sq,
      fourthPhase_add _ Complex.I_sq, fourthPhase_evenLift _ Complex.I_sq]
    ring
  · apply emb.injective
    rw [atG, ex101, map_mul, map_mul, embSign, atR, atT, fourthPhase_add _ Complex.I_sq,
      fourthPhase_add _ Complex.I_sq, fourthPhase_evenLift _ Complex.I_sq]
    ring
  · apply emb.injective
    rw [atC, ex110, map_mul, map_mul, embSign, atS, atT, fourthPhase_add _ Complex.I_sq,
      fourthPhase_add _ Complex.I_sq, fourthPhase_evenLift _ Complex.I_sq]
    ring
  · apply emb.injective
    rw [atD, ex111, map_mul, map_mul, map_mul, embSign, atR, atS, atT,
      fourthPhase_add _ Complex.I_sq, fourthPhase_add _ Complex.I_sq, fourthPhase_add _ Complex.I_sq,
      fourthPhase_evenLift _ Complex.I_sq]
    ring

/-- The two inverse-face diagonals make both outer coefficients
one and express the remaining normalized coefficients using the
four phase signs. -/
theorem caiFuLemma46Quaternary_dressedPhases
    {K : Type} [Field K] (b c A B G D d e₁ e₂ e₃ e₄ : K)
    (bRoot : b ^ 4 = 1) (BRoot : B ^ 4 = 1) (DRoot : D ^ 4 = 1)
    (he₃ : e₃ ^ 2 = 1)
    (phaseA : A = e₁ * b * B) (phaseG : G = e₂ * b * D)
    (phaseC : c = e₃ * B * D) (phaseTop : d = e₄ * b * B * D) :
    let u := b ^ 2
    let v := D ^ 2
    let alpha := b * D
    u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ alpha ^ 2 = u * v ∧
      B * c ^ 3 * b ^ 3 = e₃ * u * v * alpha ∧
      A * c ^ 3 = e₁ * e₃ * v * alpha ∧
      D * b ^ 3 = u * alpha ∧ G = e₂ * alpha ∧
      d * c ^ 3 * b ^ 3 = e₃ * e₄ := by
  let u := b ^ 2
  let v := D ^ 2
  let alpha := b * D
  have hu : u ^ 2 = 1 := by dsimp [u]; rw [← pow_mul]; exact bRoot
  have hv : v ^ 2 = 1 := by dsimp [v]; rw [← pow_mul]; exact DRoot
  have alphaSq : alpha ^ 2 = u * v := mul_pow b D 2
  have cEq : c = e₃ * B * D := phaseC
  have eCube : e₃ ^ 3 = e₃ := by rw [pow_succ, he₃, one_mul]
  have dressedB : B * c ^ 3 * b ^ 3 = e₃ * u * v * alpha := by
    calc
      _ = e₃ ^ 3 * B ^ 4 * D ^ 3 * b ^ 3 := by rw [cEq]; ring
      _ = _ := by rw [eCube, BRoot]; dsimp [u, v, alpha]; ring
  have dressedA : A * c ^ 3 = e₁ * e₃ * v * alpha := by
    have h : A = e₁ * b * B := phaseA
    calc
      _ = e₁ * b * e₃ ^ 3 * B ^ 4 * D ^ 3 := by rw [h, cEq]; ring
      _ = _ := by rw [eCube, BRoot]; dsimp [v, alpha]; ring
  have dressedD : D * b ^ 3 = u * alpha := by dsimp [u, alpha]; ring
  have dressedG : G = e₂ * alpha := by
    change G = e₂ * (b * D)
    exact (show G = e₂ * b * D from phaseG).trans (mul_assoc _ _ _)
  have dressedd : d * c ^ 3 * b ^ 3 = e₃ * e₄ := by
    have h : d = e₄ * b * B * D := phaseTop
    calc
      _ = e₃ ^ 3 * e₄ * b ^ 4 * B ^ 4 * D ^ 4 := by rw [h, cEq]; ring
      _ = _ := by rw [eCube, bRoot, BRoot, DRoot]; simp
  exact ⟨hu, hv, alphaSq, dressedB, dressedA, dressedD, dressedG, dressedd⟩

end SymPlGH.Bridge
