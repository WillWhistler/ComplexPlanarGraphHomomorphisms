module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma217PhysicalSections

/-!
# The phase obstruction on a full even ternary table

The first two ports are free and the third is their parity. The
fourth-root table is affine if its relative opposite corner has
the same square as the product of the other two. A nonaffine table
therefore has the opposite square needed by the ternary readout.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine
  binaryWordBits)
open LinearMap (BilinForm)

private def ternaryEvenLift : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x := ![x 0,x 1,x 0 + x 1]
  map_add' x y := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change (x 0 + y 0) + (x 1 + y 1) = (x 0 + x 1) + (y 0 + y 1)
      abel
  map_smul' a x := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change a * x 0 + a * x 1 = a * (x 0 + x 1)
      rw [mul_add]

private theorem ternaryEvenLift_iff :
    ∀ word : Fin 3 → Fin 2, booleanHammingWeight word % 2 = 0 ↔
      ∃ x : Fin 2 → ZMod 2, ternaryEvenLift x = binaryWordBits word := by
  decide

private theorem ternaryEven_iff_affineRows :
    ∀ word : Fin 3 → Fin 2, booleanHammingWeight word % 2 = 0 ↔
      SymPlGH.GHStatement.BinaryAffineSupport [(![1,1,1], (0 : ZMod 2))] word := by
  intro word
  simp only [SymPlGH.GHStatement.BinaryAffineSupport, List.mem_singleton, forall_eq]
  exact (by decide : ∀ x : Fin 3 → Fin 2, booleanHammingWeight x % 2 = 0 ↔
    SymPlGH.GHStatement.binaryAffineRowEval ![1,1,1] x = 0) word

private def ternaryEvenChart (f : SymPlGH.Statement.Signature ℂ 2) (arity : f.arity = 3)
    (support : ∀ x : Fin 3 → Fin 2, f.table (x ∘ Fin.cast arity) ≠ 0 ↔ booleanHammingWeight x % 2 = 0) :
    BinaryAffineCoordinateChart f := by
  rcases f with ⟨n, read⟩
  dsimp at arity
  subst n
  exact ⟨2, ⟨Fin.castAdd 1, Fin.castAdd_injective 2 1⟩, ternaryEvenLift,
    fun x i => by fin_cases i <;> rfl, fun word => by
      exact (support word).trans (ternaryEvenLift_iff word)⟩

private theorem phaseSquare_eq_iff (a b : ZMod 4) :
    (fourthPhase Complex.I a) ^ 2 = (fourthPhase Complex.I b) ^ 2 ↔ a + a = b + b := by
  rw [pow_two, pow_two, ← fourthPhase_add _ Complex.I_sq, ← fourthPhase_add _ Complex.I_sq]
  exact (fourthPhase_injective Complex.I Complex.I_sq).eq_iff

/-- The normalized full even ternary phase satisfies the defective
cross-square law used by the original-field diagonal readout. -/
theorem caiFuEvenTernary_defectiveCrossSquare (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (full : ∀ word, source.sourceValue word ≠ 0 ↔ booleanHammingWeight word % 2 = 0)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    let scale := source.sourceValue (fun _ => 0)
    let a := source.sourceValue ![0,1,1] / scale
    let b := source.sourceValue ![1,0,1] / scale
    let c := source.sourceValue ![1,1,0] / scale
    c ^ 2 = -((a * b) ^ 2) := by
  intro scale a b c
  let emb := presentationComplexEmbedding P
  let f := caiFuComplexBoundarySignature P source
  have vacuum : source.sourceValue (fun _ => 0) ≠ 0 := (full _).mpr (by decide)
  have cNZ : emb scale ≠ 0 := (map_ne_zero emb).mpr vacuum
  have complexSupport (x : Fin 3 → Fin 2) : f.table x ≠ 0 ↔ booleanHammingWeight x % 2 = 0 :=
    (map_ne_zero emb).trans (full x)
  have affineSupport : IsBinaryAffineSupport f :=
    ⟨[(![1,1,1], 0)], fun x => (complexSupport x).trans (ternaryEven_iff_affineRows x)⟩
  let chart := ternaryEvenChart f rfl complexSupport
  obtain ⟨exp, expZero, read⟩ := caiFuActualChart_exists_fourthExponent P source chart vacuum roots
  have normalized (x : Fin chart.dimension → ZMod 2) :
      emb (source.sourceValue (chart.word x) / scale) = fourthPhase Complex.I (exp x) := by
    have exactValue := read x
    change emb (source.sourceValue (chart.word x)) = emb scale * fourthPhase Complex.I (exp x) at exactValue
    rw [map_div₀, exactValue, mul_div_cancel_left₀ _ cNZ]
  have x01 : chart.word ![0,1] = ![0,1,1] := by
    funext i
    fin_cases i <;> rfl
  have x10 : chart.word ![1,0] = ![1,0,1] := by
    funext i
    fin_cases i <;> rfl
  have x11 : chart.word ![1,1] = ![1,1,0] := by
    funext i
    fin_cases i <;> rfl
  have phaseA : emb a = fourthPhase Complex.I (exp ![0,1]) := by
    have equality := normalized ![0,1]
    rw [x01] at equality
    exact equality
  have phaseB : emb b = fourthPhase Complex.I (exp ![1,0]) := by
    have equality := normalized ![1,0]
    rw [x10] at equality
    exact equality
  have phaseC : emb c = fourthPhase Complex.I (exp ![1,1]) := by
    have equality := normalized ![1,1]
    rw [x11] at equality
    exact equality
  have unequal : c ^ 2 ≠ (a * b) ^ 2 := by
    intro equal
    apply outside
    have phases := congrArg emb equal
    rw [map_pow, map_pow, map_mul, phaseA, phaseB, phaseC, ← fourthPhase_add _ Complex.I_sq] at phases
    have exponents := (phaseSquare_eq_iff _ _).mp phases
    let mixed := exp ![1,1] - (exp ![0,1] + exp ![1,0])
    have twice : mixed + mixed = 0 := by
      calc
        _ = (exp ![1,1] + exp ![1,1]) - ((exp ![0,1] + exp ![1,0]) + (exp ![0,1] + exp ![1,0])) := by
          dsimp only [mixed]
          abel
        _ = _ := sub_eq_zero.mpr exponents
    obtain ⟨bit, evenBit⟩ := (by decide : ∀ a : ZMod 4, a + a = 0 → ∃ b : ZMod 2, evenLift b = a) mixed twice
    have mixedValue : exp ![1,1] = exp ![1,0] + exp ![0,1] + evenLift bit := by
      rw [evenBit]
      dsimp only [mixed]
      abel
    obtain ⟨B, Q, equalPhases⟩ :=
      (exists_booleanModFourQuadratic_twoCoordinates_iff exp expZero).mpr ⟨bit, mixedValue⟩
    refine chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I (emb scale) affineSupport Q (fun x => ?_)
    calc
      f.table (chart.word x) = emb scale * fourthPhase Complex.I (exp x) := read x
      _ = _ := congrArg (fun value => emb scale * fourthPhase Complex.I value) (equalPhases x).symm
  have aRoot : a ^ 4 = 1 := roots ![0,1,1] ((full _).mpr (by decide))
  have bRoot : b ^ 4 = 1 := roots ![1,0,1] ((full _).mpr (by decide))
  have cRoot : c ^ 4 = 1 := roots ![1,1,0] ((full _).mpr (by decide))
  have abRoot : (a * b) ^ 4 = 1 := by rw [mul_pow, aRoot, bRoot, one_mul]
  have op : c ^ 2 = (a * b) ^ 2 ∨ c ^ 2 = -((a * b) ^ 2) := by
    have equality : (c ^ 2) ^ 2 = ((a * b) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      exact cRoot.trans abRoot.symm
    exact eq_or_eq_neg_of_sq_eq_sq _ _ equality
  exact op.resolve_left unequal

end SymPlGH.Bridge
