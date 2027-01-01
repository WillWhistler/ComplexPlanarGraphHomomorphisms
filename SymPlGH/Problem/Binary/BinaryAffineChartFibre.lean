module

public import SymPlGH.Problem.Binary.BinaryAffineCoordinates

/-!
# Sum over one fixed coordinate of an affine Boolean support

A source fibre over one selected port reindexes to the remaining free
coordinates once the zero terms off the affine support are removed.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Statement

/-- At a selected source port the chart word has exactly the declared
free-coordinate bit. -/
theorem BinaryAffineCoordinateChart.word_apply_port {K : Type} [Field K] {f : Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) (x : Fin chart.dimension → ZMod 2)
    (i : Fin chart.dimension) : chart.word x (chart.ports i) = if x i = 0 then 0 else 1 := by
  change (if chart.lift x (chart.ports i) = 0 then (0 : Fin 2) else 1) = _
  rw [chart.selected]

/-- The word of the zero coordinate vector of a binary affine chart is the all-zero word. -/
@[simp] theorem BinaryAffineCoordinateChart.word_zero {K : Type} [Field K] {f : Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) : chart.word 0 = fun _ => 0 := by
  unfold BinaryAffineCoordinateChart.word
  rw [map_zero]
  rfl

private theorem chart_sourceBit_roundtrip (bit : Fin 2) :
    (if (if bit = 0 then (0 : ZMod 2) else 1) = 0 then (0 : Fin 2) else 1) = bit := by
  fin_cases bit <;> rfl

/-- Sum a term supported on an affine support over the first free
source bit by enumerating the remaining chart coordinates. -/
theorem BinaryAffineCoordinateChart.sum_firstFibre
    {K M : Type} [Field K] [AddCommMonoid M] {f : Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) (k : ℕ) (width : chart.dimension = k + 1)
    (bit : Fin 2) (value : (Fin f.arity → Fin 2) → M)
    (outside : ∀ word, f.table word = 0 → value word = 0) :
    (∑ word : {word : Fin f.arity → Fin 2 // word (chart.ports (Fin.cast width.symm 0)) = bit},
      value word.val) =
    ∑ x : Fin k → ZMod 2, value (chart.word (fun i =>
      @Fin.cons k (fun _ => ZMod 2) (if bit = 0 then 0 else 1) x (Fin.cast width i))) := by
  classical
  rcases chart with ⟨d, ports, lift, selected, support⟩
  dsimp at width
  subst d
  let chart : BinaryAffineCoordinateChart f := ⟨k + 1, ports, lift, selected, support⟩
  let b : ZMod 2 := if bit = 0 then 0 else 1
  let F := {word : Fin f.arity → Fin 2 // word (ports 0) = bit}
  let inside : F → Prop := fun word => f.table word.val ≠ 0
  let fullOf (x : Fin k → ZMod 2) := @Fin.cons k (fun _ => ZMod 2) b x
  let toWord (x : Fin k → ZMod 2) : F := ⟨chart.word (fullOf x), by
    change chart.word (fullOf x) (chart.ports 0) = bit
    rw [chart.word_apply_port, show fullOf x 0 = b from rfl]
    exact chart_sourceBit_roundtrip bit⟩
  let toSupported (x : Fin k → ZMod 2) : {word : F // inside word} :=
    ⟨toWord x, (chart.supportEquiv (fullOf x)).property⟩
  let exactChart : (Fin k → ZMod 2) ≃ {word : F // inside word} :=
    Equiv.ofBijective toSupported ⟨by
      intro x y equal
      have full : fullOf x = fullOf y := by
        apply chart.supportEquiv.injective
        apply Subtype.ext
        exact congrArg (fun z : {word : F // inside word} => z.val.val) equal
      exact congrArg Fin.tail full,
    by
      intro word
      let full := chart.supportEquiv.symm ⟨word.val.val, word.property⟩
      have exactWord : chart.word full = word.val.val :=
        congrArg Subtype.val (chart.supportEquiv.apply_symm_apply ⟨word.val.val, word.property⟩)
      have atFirst : full 0 = b := by
        have equals := congrArg (fun u => binaryWordBits u (ports 0)) exactWord
        rw [chart.bits_word, selected] at equals
        change full 0 = if word.val.val (ports 0) = 1 then 1 else 0 at equals
        rw [word.val.property] at equals
        rw [equals]
        dsimp [b]
        fin_cases bit <;> rfl
      refine ⟨Fin.tail full, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change chart.word (Fin.cons b (Fin.tail full)) = word.val.val
      rw [← atFirst, Fin.cons_self_tail, exactWord]⟩
  change (∑ word : F, value word.val) = ∑ x : Fin k → ZMod 2, value (chart.word (Fin.cons b x))
  have vanish : (∑ word : {word : F // ¬ inside word}, value word.val.val) = 0 := by
    apply Finset.sum_eq_zero
    intro word _
    have no : ¬ f.table word.val.val ≠ 0 := word.property
    exact outside _ (not_ne_iff.mp no)
  rw [← Fintype.sum_subtype_add_sum_subtype inside (fun word : F => value word.val), vanish, add_zero]
  symm
  apply Fintype.sum_equiv exactChart
  intro x
  rfl

end SymPlGH.GHStatement
