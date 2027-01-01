module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledPassStep
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersCost

/-!
# The growth of the labelled pass

See Section 17. A line exchange or a collected block puts the tag reference of its sort input into
the label reference of its sort output, so one step of the labelled pass can add to the label references the size of
a stored reference, not only a constant times the size of the annotated code. The measure therefore comes in two
parts: a step adds to the weights of the strand counts and references (`measureW`) at most a constant times the size
of the code (`measureW_stepSL`), to the measure with the label references (`measureL`) at most a constant times the
size of the code plus `measureW` (`measureL_stepSL`), and to the size of the state at most a constant times the square
of the size of the code plus `measureL` (`size_stepSL`). A fold whose step grows in this nested way has a polynomial
envelope (`nested_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

/-! ## A nested envelope -/

section Envelope

variable {C X E : Type} (cb : BitEncoding C) (xb : BitEncoding X) (eb : BitEncoding E)
  (step : (C × X) × E → C × X) (a : ℕ)

/-- A step with nested measured growth has bounded intermediate states. -/
theorem nested_growth (σ μ : X → ℕ) (b : ℕ) (hC : ∀ c x e, (step ((c, x), e)).1 = c)
    (hσ : ∀ c x e, σ (step ((c, x), e)).2 ≤ σ x + b * (eb.size e + 1))
    (hμ : ∀ c x e, μ (step ((c, x), e)).2 ≤ μ x + b * (eb.size e + 1 + σ x))
    (hX : ∀ c x e, xb.size (step ((c, x), e)).2 ≤ xb.size x + a * (eb.size e + cb.size c + μ x + 1) ^ 2) :
    ∀ (consumed : List E) (c : C) (x : X),
      (stateAfter step (c, x) consumed).1 = c ∧
        σ (stateAfter step (c, x) consumed).2 ≤ σ x + b * entriesWeight eb consumed ∧
        μ (stateAfter step (c, x) consumed).2 ≤
          μ x + b * (entriesWeight eb consumed + consumed.length * (σ x + b * entriesWeight eb consumed)) ∧
        xb.size (stateAfter step (c, x) consumed).2 ≤ xb.size x + a * consumed.length *
          (entriesWeight eb consumed + cb.size c + μ x +
            b * (entriesWeight eb consumed + consumed.length * (σ x + b * entriesWeight eb consumed)) + 1) ^ 2
  | [], c, x => by simp [stateAfter, entriesWeight]
  | e :: rest, c, x => by
    have h1 : (step ((c, x), e)).1 = c := hC c x e
    have h2 := hX c x e
    have h3 := hσ c x e
    have h4 := hμ c x e
    have e1 : stateAfter step (c, x) (e :: rest) =
        stateAfter step ((step ((c, x), e)).1, (step ((c, x), e)).2) rest := rfl
    obtain ⟨g1, g2, g3, g4⟩ := nested_growth σ μ b hC hσ hμ hX rest (step ((c, x), e)).1 (step ((c, x), e)).2
    rw [h1] at g1 g2 g3 g4 e1
    rw [e1]
    have hw : entriesWeight eb (e :: rest) = eb.size e + 1 + entriesWeight eb rest := by
      simp [entriesWeight]
    rw [hw, List.length_cons]
    set Tw := entriesWeight eb rest
    set n := rest.length
    set y := (step ((c, x), e)).2
    set Ee := eb.size e
    set A := σ x
    set Bμ := μ x
    -- the measures after the step
    have hb1 : b * (Ee + 1 + Tw) = b * (Ee + 1) + b * Tw := by ring
    have hσy : σ y + b * Tw ≤ A + b * (Ee + 1 + Tw) := by omega
    have k1 : n * (σ y + b * Tw) ≤ n * (A + b * (Ee + 1 + Tw)) := Nat.mul_le_mul_left _ hσy
    have k2 : b * (Tw + n * (σ y + b * Tw)) ≤ b * (Tw + n * (A + b * (Ee + 1 + Tw))) :=
      Nat.mul_le_mul_left _ (by omega)
    have hid : b * (Ee + 1 + Tw + (n + 1) * (A + b * (Ee + 1 + Tw))) =
        b * (Ee + 1 + A) + b * (Tw + n * (A + b * (Ee + 1 + Tw))) + b * (b * (Ee + 1 + Tw)) := by ring
    refine ⟨g1, by omega, by omega, ?_⟩
    -- the size after the step
    set Q := Ee + 1 + Tw + cb.size c + Bμ + b * (Ee + 1 + Tw + (n + 1) * (A + b * (Ee + 1 + Tw))) + 1
    have hQy : Tw + cb.size c + μ y + b * (Tw + n * (σ y + b * Tw)) + 1 ≤ Q := by omega
    have hQx : Ee + cb.size c + Bμ + 1 ≤ Q := by omega
    have p1 : (Ee + cb.size c + Bμ + 1) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQx 2
    have p2 : (Tw + cb.size c + μ y + b * (Tw + n * (σ y + b * Tw)) + 1) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQy 2
    have q1 : a * (Ee + cb.size c + Bμ + 1) ^ 2 ≤ a * Q ^ 2 := Nat.mul_le_mul_left _ p1
    have q2 : a * n * (Tw + cb.size c + μ y + b * (Tw + n * (σ y + b * Tw)) + 1) ^ 2 ≤ a * n * Q ^ 2 :=
      Nat.mul_le_mul_left _ p2
    have : a * (n + 1) * Q ^ 2 = a * Q ^ 2 + a * n * Q ^ 2 := by ring
    omega

/-- **The nested envelope**: the first measure `σ` grows by at most `b (|e| + 1)`, the second measure `μ` by at most
`b (|e| + 1 + σ)`, both are at most the size of the state, and a step adds at most `a (|e| + |c| + μ + 1)²` to the
state. -/
theorem nested_prefixBound (σ μ : X → ℕ) (b : ℕ) (hC : ∀ c x e, (step ((c, x), e)).1 = c)
    (hσ0 : ∀ x, σ x ≤ xb.size x) (hμ0 : ∀ x, μ x ≤ xb.size x)
    (hσ : ∀ c x e, σ (step ((c, x), e)).2 ≤ σ x + b * (eb.size e + 1))
    (hμ : ∀ c x e, μ (step ((c, x), e)).2 ≤ μ x + b * (eb.size e + 1 + σ x))
    (hX : ∀ c x e, xb.size (step ((c, x), e)).2 ≤ xb.size x + a * (eb.size e + cb.size c + μ x + 1) ^ 2) :
    IntermediateStateSizeBound (prodBitEncoding cb xb) eb step
      (monomialMajorant (a * (b + 2) ^ 4 + 2) 5) := by
  intro initial entries consumed remaining hsplit
  obtain ⟨c, x⟩ := initial
  obtain ⟨h1, -, -, h4⟩ := nested_growth cb xb eb step a σ μ b hC hσ hμ hX consumed c x
  set r := stateAfter step (c, x) consumed
  set E := (listBitEncoding eb).size entries
  have hT : entriesWeight eb consumed ≤ E := by
    have a1 : entriesWeight eb consumed ≤ (listBitEncoding eb).size consumed := by
      rw [entriesWeight, listBitEncoding_size, tokenCount_eq]; omega
    have a2 := listBitEncoding_size_append eb consumed remaining
    have a3 : 2 ≤ (listBitEncoding eb).size remaining := by rw [listBitEncoding_size, tokenCount_eq]; omega
    simp only [E, hsplit]; omega
  have hlen : consumed.length ≤ E := by
    have := length_le_listSize eb entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    simp only [E]; omega
  have hσx := hσ0 x
  have hμx := hμ0 x
  have hr : (prodBitEncoding cb xb).size r = 2 * cb.size r.1 + 1 + xb.size r.2 := prodBitEncoding_size _ _ _
  rw [monomialMajorant_eval, hr, h1, show (inputEncoding (prodBitEncoding cb xb) eb).size ((c, x), entries) =
    2 * (2 * cb.size c + 1 + xb.size x) + 1 + E from by simp only [prodBitEncoding_size, E]]
  set S := 2 * (2 * cb.size c + 1 + xb.size x) + 1 + E
  set W := entriesWeight eb consumed
  set n := consumed.length
  have hW : W ≤ S := by omega
  have hn : n ≤ S := by omega
  have hA : σ x ≤ S := by omega
  have hB : μ x ≤ S := by omega
  have hc : cb.size c ≤ S := by omega
  have m1 : b * W ≤ b * S := Nat.mul_le_mul_left _ hW
  have m2 : n * (σ x + b * W) ≤ S * (S + b * S) := Nat.mul_le_mul hn (by omega)
  have m3 : b * (W + n * (σ x + b * W)) ≤ b * (S + S * (S + b * S)) := Nat.mul_le_mul_left _ (by omega)
  have e3 : b * (S + S * (S + b * S)) = b * S + b * S ^ 2 + b ^ 2 * S ^ 2 := by ring
  have e4 : (b + 2) ^ 2 * (S + 1) ^ 2 = (3 * S + 1 + b * S + b * S ^ 2 + b ^ 2 * S ^ 2) +
      (2 * b ^ 2 * S + b ^ 2 + 3 * b * S ^ 2 + 7 * b * S + 4 * b + 4 * S ^ 2 + 5 * S + 3) := by ring
  have hQ : W + cb.size c + μ x + b * (W + n * (σ x + b * W)) + 1 ≤ (b + 2) ^ 2 * (S + 1) ^ 2 := by omega
  have p1 := Nat.pow_le_pow_left hQ 2
  have p2 : a * n * (W + cb.size c + μ x + b * (W + n * (σ x + b * W)) + 1) ^ 2 ≤
      a * S * ((b + 2) ^ 2 * (S + 1) ^ 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) p1
  have e5 : a * S * ((b + 2) ^ 2 * (S + 1) ^ 2) ^ 2 = a * (b + 2) ^ 4 * (S * (S + 1) ^ 4) := by ring
  have p3 : S * (S + 1) ^ 4 ≤ (S + 1) ^ 5 := by
    have : S * (S + 1) ^ 4 ≤ (S + 1) * (S + 1) ^ 4 := Nat.mul_le_mul_right _ (Nat.le_succ S)
    calc S * (S + 1) ^ 4 ≤ (S + 1) * (S + 1) ^ 4 := this
      _ = (S + 1) ^ 5 := by ring
  have p4 : a * (b + 2) ^ 4 * (S * (S + 1) ^ 4) ≤ a * (b + 2) ^ 4 * (S + 1) ^ 5 := Nat.mul_le_mul_left _ p3
  have p5 : 2 * S + 1 ≤ 2 * (S + 1) ^ 5 := by
    have : S + 1 ≤ (S + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have e6 : (a * (b + 2) ^ 4 + 2) * (S + 1) ^ 5 = a * (b + 2) ^ 4 * (S + 1) ^ 5 + 2 * (S + 1) ^ 5 := by ring
  have hcS : 2 * cb.size c + 1 + xb.size x ≤ S := by omega
  omega

end Envelope

/-! ## Sizes of labelled references and entries -/

section Sizes

variable {m R nA nC : ℕ}

/-- The size of a label reference. -/
theorem size_labRef (f : Bool) (r : TagRef) (c : Fin nC) (o : Bool) :
    (labRefBits nC).size (f, r, c, o) = 2 * tagRefBits.size r + 2 * (finBitEncoding nC).size c + 6 := by
  simp only [labRefBits, prodBitEncoding_size, boolBitEncoding_size]
  omega

/-- A picked reference is no larger than the references. -/
theorem size_pickRef_le (refs : TagRefs) (i : ℕ) : tagRefBits.size (pickRef refs i) ≤ refsBits.size refs := by
  obtain ⟨r1, r2, r3⟩ := refs
  rw [size_refs]
  unfold pickRef
  split_ifs <;> simp only <;> omega

/-- The size of a resolved label reference is bounded. -/
theorem size_resolveLab_le {N : ℕ} (refs : TagRefs) (p : Bool × ℕ × Fin (1 + 2 * N)) :
    (labRefBits (1 + 2 * N)).size (resolveLab refs p) ≤
      2 * refsBits.size refs + 2 * finBitEncodingUniformBound (1 + 2 * N) + 6 := by
  obtain ⟨f, i, c⟩ := p
  have hc := finBitEncoding_size_le_uniformBound (1 + 2 * N) c
  have h3 : tagRefBits.size ((false, 0) : TagRef) ≤ refsBits.size refs := by
    have hge : ∀ r : TagRef, 3 ≤ tagRefBits.size r := fun ⟨b, n⟩ => by rw [size_tagRef]; omega
    obtain ⟨r1, r2, r3⟩ := refs
    rw [size_refs, size_tagRef_default]
    have := hge r1
    omega
  have hp := size_pickRef_le refs i
  cases f
  · simp only [resolveLab, Bool.false_eq_true, ↓reduceIte]
    rw [size_labRef]
    omega
  · simp only [resolveLab, ↓reduceIte]
    rw [size_labRef]
    omega

/-- The weight of resolved label references is bounded. -/
theorem wt_resolveLab_le {N : ℕ} (refs : TagRefs) (P : List (Bool × ℕ × Fin (1 + 2 * N))) :
    wt (labRefBits (1 + 2 * N)) (P.map (resolveLab refs)) ≤
      P.length * (2 * refsBits.size refs + 2 * finBitEncodingUniformBound (1 + 2 * N) + 7) := by
  have h := wt_le_of_forall (labRefBits (1 + 2 * N)) (P.map (resolveLab refs))
    (2 * refsBits.size refs + 2 * finBitEncodingUniformBound (1 + 2 * N) + 6) (by
      intro v hv
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hv
      exact size_resolveLab_le refs p)
  simpa using h

/-- The size of a placed labelled entry. -/
theorem size_placeEntryL (A : Fin nA × TagRefsL nC) (e : LocalEntry m R) :
    (refEntryLBits m R nA nC).size (placeEntryL A e) =
      (localEntryBits m R).size e + 2 * (atomRefsLBits nA nC).size A + 1 := by
  obtain ⟨μ, b, κ⟩ := e
  simp only [placeEntryL, refEntryLBits, localEntryBits, atomRefsLBits, prodBitEncoding_size]
  omega

/-- The weight of placed labelled entries. -/
theorem wt_placeEntryL (A : Fin nA × TagRefsL nC) (P : List (LocalEntry m R)) :
    wt (refEntryLBits m R nA nC) (P.map (placeEntryL A)) =
      wt (localEntryBits m R) P + P.length * (2 * (atomRefsLBits nA nC).size A + 1) := by
  induction P with
  | nil => simp [wt]
  | cons e P ih =>
    simp only [wt, List.map_cons, List.sum_cons, List.length_cons, List.map_map, Function.comp_def,
      size_placeEntryL] at ih ⊢
    rw [ih]; ring

/-- The size of the labelled references of an atom. -/
theorem size_atomRefsL (κ : Fin nA) (refs : TagRefs) (lefts ins : List (LabRef nC)) :
    (atomRefsLBits nA nC).size (κ, refs, lefts, ins) =
      2 * (finBitEncoding nA).size κ + 1 + (2 * refsBits.size refs + 1 +
        (2 * (2 * wt (labRefBits nC) lefts + 2) + 1 + (2 * wt (labRefBits nC) ins + 2))) := by
  simp only [atomRefsLBits, tagRefsLBits, prodBitEncoding_size, size_eq_wt]

/-- The size of a labelled template layer. -/
theorem size_layerTL (o w : ℕ) (es : List (RefEntryL m R nA nC)) :
    (layerBitsTL m R nA nC).size (o, w, es) =
      2 * natBitEncoding.size o + 1 + (2 * natBitEncoding.size w + 1 + (2 * wt (refEntryLBits m R nA nC) es + 2)) := by
  simp only [layerBitsTL, prodBitEncoding_size, size_eq_wt]

/-- The measure of the strand counts and references of a state. -/
def measureW (x : LStateL m R nA nC) : ℕ := wt natBitEncoding x.1 + wt tagRefBits x.2.1

/-- The measure of a state with its label references. -/
def measureL (x : LStateL m R nA nC) : ℕ := measureW x + wt (labRefBits nC) x.2.2.1

/-- The size of a labelled layer state. -/
theorem size_stateL (x : LStateL m R nA nC) :
    (stateBitsL m R nA nC).size x = 4 * measureL x + 15 + (listBitEncoding (layerBitsTL m R nA nC)).size x.2.2.2 := by
  obtain ⟨ss, rs, ls, acc⟩ := x
  simp only [stateBitsL, prodBitEncoding_size, size_eq_wt, measureL, measureW]
  ring

/-- The width measure is at most the labelled measure. -/
theorem measureW_le_measureL (x : LStateL m R nA nC) : measureW x ≤ measureL x := by
  unfold measureL; omega

/-- The labelled measure is at most the size of the state. -/
theorem measureL_le_size (x : LStateL m R nA nC) : measureL x ≤ (stateBitsL m R nA nC).size x := by
  rw [size_stateL]; omega

end Sizes

/-! ## The growth of one step -/

section Step

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- **The constant of the labelled pass**: maxima over the letters and the roles, and the sizes of the kinds of atoms
and of the codes. -/
def passConstL : ℕ :=
  fsup (fun r : Fin M => wt natBitEncoding (strandsOf ρ s ((roleCode.symm r).output ρ.words)) +
      (outSpec ρ.words (roleCode.symm r)).length + wt (localEntryBits m R) (couponL (ρ.coupon (roleCode.symm r))) +
      (couponL (ρ.coupon (roleCode.symm r))).length + letterStrands ρ s (roleCode.symm r).input +
      (sortIdx (roleCode.symm r)).length + nFwd ρ (roleCode.symm r) + (outSpecL ρ.words (roleCode.symm r)).length) +
    fsup (fun a : Fin T.letters => wt (localEntryBits m R) (readerL a) + (readerL a).length + s a) +
    finBitEncodingUniformBound (withReaders T.signature).coupons + finBitEncodingUniformBound (1 + 2 * N) + 1

/-- The labelled pass constant bounds the role contributions. -/
theorem passConstL_role (r : Fin M) :
    wt natBitEncoding (strandsOf ρ s ((roleCode.symm r).output ρ.words)) +
      (outSpec ρ.words (roleCode.symm r)).length + wt (localEntryBits m R) (couponL (ρ.coupon (roleCode.symm r))) +
      (couponL (ρ.coupon (roleCode.symm r))).length + letterStrands ρ s (roleCode.symm r).input +
      (sortIdx (roleCode.symm r)).length + nFwd ρ (roleCode.symm r) + (outSpecL ρ.words (roleCode.symm r)).length +
      finBitEncodingUniformBound (withReaders T.signature).coupons + finBitEncodingUniformBound (1 + 2 * N) + 1 ≤
      passConstL ρ roleCode s couponL readerL := by
  have := le_fsup (fun r : Fin M => wt natBitEncoding (strandsOf ρ s ((roleCode.symm r).output ρ.words)) +
      (outSpec ρ.words (roleCode.symm r)).length + wt (localEntryBits m R) (couponL (ρ.coupon (roleCode.symm r))) +
      (couponL (ρ.coupon (roleCode.symm r))).length + letterStrands ρ s (roleCode.symm r).input +
      (sortIdx (roleCode.symm r)).length + nFwd ρ (roleCode.symm r) + (outSpecL ρ.words (roleCode.symm r)).length) r
  unfold passConstL; omega

/-- The labelled pass constant bounds the reader contributions. -/
theorem passConstL_reader (a : Fin T.letters) :
    wt (localEntryBits m R) (readerL a) + (readerL a).length + s a +
      finBitEncodingUniformBound (withReaders T.signature).coupons + finBitEncodingUniformBound (1 + 2 * N) + 1 ≤
      passConstL ρ roleCode s couponL readerL := by
  have := le_fsup (fun a : Fin T.letters => wt (localEntryBits m R) (readerL a) + (readerL a).length + s a) a
  unfold passConstL; omega

/-- The pass constant is at least `1`. -/
theorem one_le_passConstL : 1 ≤ passConstL ρ roleCode s couponL readerL := by
  unfold passConstL; omega

/-- **The strand counts and references grow by at most a constant times the size of the code.** -/
theorem measureW_stepSL (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
    (e : LayerCode T.letters M × ℕ) :
    measureW (stepSL ρ roleCode s couponL readerL x e) ≤
      measureW x + (16 * passConstL ρ roleCode s couponL readerL + 8) * ((annotBits T M).size e + 1) := by
  obtain ⟨ss, rs, ls, acc⟩ := x
  obtain ⟨⟨pos, b, a, r⟩, t⟩ := e
  have hK := passConstL_role ρ roleCode s couponL readerL r
  have ht := size_annot_ge (T := T) (M := M) (pos, b, a, r) t
  set K := passConstL ρ roleCode s couponL readerL
  set E := (annotBits T M).size ((pos, b, a, r), t)
  cases b
  · -- a role
    simp only [stepSL, Bool.false_eq_true, ↓reduceIte, measureW, stdConfig]
    set k := roleCode.symm r
    have h1 := wt_slices natBitEncoding pos k.input.length ss
    have h2 := wt_slices tagRefBits pos k.input.length rs
    have o1 := wt_outspec_le tagRefBits ((rs.drop pos).take k.input.length) ((false, 0) : TagRef) (outSpec ρ.words k)
      (outSpec_nodup ρ.words k)
    rw [size_tagRef, natBitEncoding_size_eq_natSize] at o1
    simp only [Nat.size_zero] at o1
    simp only [wt_append, inRefs]
    have hE : 1 ≤ E + 1 := by omega
    have : 16 * K + 8 ≤ (16 * K + 8) * (E + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · -- a reader
    simp only [stepSL, ↓reduceIte, measureW]
    have r1 := wt_set_le tagRefBits rs pos ((false, t) : TagRef)
    rw [size_tagRef] at r1
    have : 16 * K + 8 ≤ (16 * K + 8) * (E + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have : E + 8 ≤ (16 * K + 8) * (E + 1) := by nlinarith
    omega

/-- **The tag references of a role** weigh at most a constant times the references and the reader count. -/
theorem size_stdRefs_le (rs : List TagRef) (pos t : ℕ) (r : Fin M) :
    refsBits.size ((stdConfig ρ.words).refs (roleCode.symm r) (inRefs pos (roleCode.symm r).input.length rs) t) ≤
      256 * ((passConstL ρ roleCode s couponL readerL) ^ 2 * (wt tagRefBits rs + natBitEncoding.size t + 1)) := by
  have hK := passConstL_role ρ roleCode s couponL readerL r
  set K := passConstL ρ roleCode s couponL readerL
  set k := roleCode.symm r
  set inR := inRefs pos k.input.length rs
  have hinR : wt tagRefBits inR ≤ wt tagRefBits rs :=
    (wt_take_le _ _ _).trans (wt_drop_le _ _ _)
  have hsort : wt tagRefBits ((plainIdx k).map fun i => inR.getD i (false, 0)) ≤
      (plainIdx k).length * (wt tagRefBits rs + 4) := by
    have := wt_le_of_forall tagRefBits ((plainIdx k).map fun i => inR.getD i (false, 0)) (wt tagRefBits rs + 3) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      have := size_getD_le tagRefBits inR i (false, 0)
      rw [size_tagRef_default] at this
      omega)
    simpa using this
  have hback := wt_offRefs_le (t - nIn k) t (nIn k) (by omega) (backIdx k) (by
    intro j hj; unfold backIdx at hj; split_ifs at hj <;> simp_all)
  have hfwd := wt_offRefs_le t t (nFwd ρ k) le_rfl (fwdIdx ρ.words k) (by
    intro j hj; unfold fwdIdx at hj; unfold nFwd; split_ifs at hj ⊢ <;> simp_all)
  have hlp : (plainIdx k).length ≤ (sortIdx k).length := by unfold plainIdx; split_ifs <;> simp
  have hlb : (backIdx k).length ≤ (sortIdx k).length := by
    unfold backIdx nIn sortIdx; split_ifs <;> simp
  have hlf : (fwdIdx ρ.words k).length ≤ nFwd ρ k := by unfold fwdIdx nFwd; split_ifs <;> simp
  have hnI : nIn k ≤ (sortIdx k).length := by unfold nIn sortIdx; simp
  have hrefs := size_takeRefs_le ((plainIdx k).map (fun i => inR.getD i (false, 0)) ++
    (backIdx k).map (fun j => ((false, t - nIn k + j) : TagRef)) ++
    (fwdIdx ρ.words k).map (fun j => ((false, t + j) : TagRef)))
  rw [wt_append, wt_append] at hrefs
  simp only [stdConfig]
  set V := wt tagRefBits rs + natBitEncoding.size t + 1
  have hK1 : 1 ≤ K := by omega
  have hV1 : 1 ≤ V := by omega
  have a1 : (plainIdx k).length * (wt tagRefBits rs + 4) ≤ K * (5 * V) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : (fwdIdx ρ.words k).length * (natBitEncoding.size t + nFwd ρ k + 5) ≤ K * (K + 5 * V) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a3 : (backIdx k).length * (natBitEncoding.size t + nIn k + 5) ≤ K * (K + 5 * V) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : K * (5 * V) = 5 * (K * V) := by ring
  have e2 : K * (K + 5 * V) = K * K + 5 * (K * V) := by ring
  have hKV : K * V ≤ K ^ 2 * V := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_left K (by omega))
  have hKK : K * K ≤ K ^ 2 * V := by rw [← sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hP1 : 1 ≤ K ^ 2 * V := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
  rw [e1] at a1
  rw [e2] at a2 a3
  generalize K ^ 2 * V = P at hKV hKK hP1 ⊢
  generalize K * V = Q at a1 a2 a3 hKV
  generalize K * K = Z at a2 a3 hKK
  omega

/-- **The label references grow by at most a constant times the size of the code and the measure of the strand counts
and references.** -/
theorem measureL_stepSL (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
    (e : LayerCode T.letters M × ℕ) :
    measureL (stepSL ρ roleCode s couponL readerL x e) ≤
      measureL x +
        1024 * (passConstL ρ roleCode s couponL readerL) ^ 3 * ((annotBits T M).size e + 1 + measureW x) := by
  have hW := measureW_stepSL ρ roleCode s couponL readerL x e
  have hK1 := one_le_passConstL ρ roleCode s couponL readerL
  obtain ⟨ss, rs, ls, acc⟩ := x
  obtain ⟨⟨pos, b, a, r⟩, t⟩ := e
  have ht := size_annot_ge (T := T) (M := M) (pos, b, a, r) t
  have hR := passConstL_role ρ roleCode s couponL readerL r
  have hRd := passConstL_reader ρ roleCode s couponL readerL a
  have hrefs := size_stdRefs_le ρ roleCode s couponL readerL rs pos t r
  set K := passConstL ρ roleCode s couponL readerL
  set E := (annotBits T M).size ((pos, b, a, r), t)
  have hK3 : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
  have hK23 : K * K ≤ K ^ 3 := by
    have : K * K ≤ K * K * K := Nat.le_mul_of_pos_right _ (by omega)
    calc K * K ≤ K * K * K := this
      _ = K ^ 3 := by ring
  cases b
  · -- a role
    simp only [measureL, measureW] at hW ⊢
    simp only [stepSL, Bool.false_eq_true, ↓reduceIte] at hW ⊢
    rw [outLabs_eq_spec]
    simp only [wt_append] at hW ⊢
    have hsl := wt_slices (labRefBits (1 + 2 * N)) pos (roleCode.symm r).input.length ls
    set k := roleCode.symm r
    set refs := (stdConfig ρ.words).refs k (inRefs pos k.input.length rs) t
    have hout := wt_resolveLab_le refs (outSpecL ρ.words k)
    set V := wt tagRefBits rs + natBitEncoding.size t + 1
    set mW := wt natBitEncoding ss + wt tagRefBits rs
    have hVm : V ≤ E + 1 + mW := by omega
    have hO : (outSpecL ρ.words k).length *
        (2 * refsBits.size refs + 2 * finBitEncodingUniformBound (1 + 2 * N) + 7) ≤
        K * (512 * (K ^ 2 * V) + 2 * K + 7) := Nat.mul_le_mul (by omega) (by omega)
    have e1 : K * (512 * (K ^ 2 * V) + 2 * K + 7) = 512 * (K ^ 3 * V) + 2 * (K * K) + 7 * K := by ring
    have hV3 : K ^ 3 * V ≤ K ^ 3 * (E + 1 + mW) := Nat.mul_le_mul_left _ hVm
    have hE3 : (16 * K + 8) * (E + 1) ≤ 24 * (K ^ 3 * (E + 1 + mW)) := by
      have : (16 * K + 8) * (E + 1) ≤ 24 * K * (E + 1) := Nat.mul_le_mul_right _ (by omega)
      have : K * (E + 1) ≤ K ^ 3 * (E + 1 + mW) := Nat.mul_le_mul hK3 (by omega)
      have e : 24 * K * (E + 1) = 24 * (K * (E + 1)) := by ring
      omega
    have hP : 1 ≤ K ^ 3 * (E + 1 + mW) := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
    have hK3' : K ^ 3 ≤ K ^ 3 * (E + 1 + mW) := Nat.le_mul_of_pos_right _ (by omega)
    have e2 : 1024 * K ^ 3 * (E + 1 + mW) = 1024 * (K ^ 3 * (E + 1 + mW)) := by ring
    rw [e1] at hO
    rw [e2]
    generalize K ^ 3 * (E + 1 + mW) = P at hV3 hE3 hP hK3' ⊢
    generalize K ^ 3 * V = Q at hO hV3
    omega
  · -- a reader
    simp only [measureL, measureW] at hW ⊢
    simp only [stepSL, ↓reduceIte] at hW ⊢
    have r1 := wt_set_le (labRefBits (1 + 2 * N)) ls pos (tagLab (false, t))
    have hlab : (labRefBits (1 + 2 * N)).size (tagLab (false, t)) ≤ 2 * E + 2 * K + 12 := by
      have hfin := finBitEncoding_size_le_uniformBound (1 + 2 * N) unitTrCode
      simp only [tagLab]
      rw [size_labRef, size_tagRef]
      omega
    set mW := wt natBitEncoding ss + wt tagRefBits rs
    have hE3 : (16 * K + 8) * (E + 1) ≤ 24 * (K ^ 3 * (E + 1 + mW)) := by
      have : (16 * K + 8) * (E + 1) ≤ 24 * K * (E + 1) := Nat.mul_le_mul_right _ (by omega)
      have : K * (E + 1) ≤ K ^ 3 * (E + 1 + mW) := Nat.mul_le_mul hK3 (by omega)
      have e : 24 * K * (E + 1) = 24 * (K * (E + 1)) := by ring
      omega
    have hEK : 2 * E + 2 * K + 13 ≤ 15 * (K ^ 3 * (E + 1 + mW)) := by
      have : E + 1 ≤ K ^ 3 * (E + 1 + mW) := by
        have : E + 1 ≤ E + 1 + mW := by omega
        calc E + 1 ≤ E + 1 + mW := this
          _ ≤ K ^ 3 * (E + 1 + mW) := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 3)
      have : K ≤ K ^ 3 * (E + 1 + mW) := hK3.trans (Nat.le_mul_of_pos_right _ (by omega))
      omega
    have e2 : 1024 * K ^ 3 * (E + 1 + mW) = 1024 * (K ^ 3 * (E + 1 + mW)) := by ring
    rw [e2]
    generalize K ^ 3 * (E + 1 + mW) = P at hE3 hEK ⊢
    omega

/-- The size of the layer printed at a reader. -/
theorem size_readLayerL (ss : List ℕ) (ls : List (LabRef (1 + 2 * N))) (pos t : ℕ) (a : Fin T.letters) :
    (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N)).size ((ss.take pos).sum, s a,
      (readerL a).map (placeEntryL (Fin.natAdd T.signature.coupons a,
        (readerRefs t, ls.take pos, (ls.drop pos).take 1)))) ≤
      256 * ((passConstL ρ roleCode s couponL readerL) ^ 2 *
        (wt natBitEncoding ss + wt (labRefBits (1 + 2 * N)) ls + natBitEncoding.size t + 1)) := by
  have hK := passConstL_reader ρ roleCode s couponL readerL a
  set K := passConstL ρ roleCode s couponL readerL
  have hoff : natBitEncoding.size (ss.take pos).sum ≤ wt natBitEncoding ss :=
    (natSize_sum_le _).trans (wt_take_le _ _ _)
  have hk : natBitEncoding.size (s a) ≤ s a := natSize_le _
  have hkind := finBitEncoding_size_le_uniformBound (withReaders T.signature).coupons
    (Fin.natAdd T.signature.coupons a)
  have hS0 : refsBits.size (readerRefs t) ≤ 5 * (natBitEncoding.size t + 3) + 2 := by
    simp only [readerRefs, size_refs, size_tagRef]; omega
  have hl1 := wt_take_le (labRefBits (1 + 2 * N)) pos ls
  have hl2 : wt (labRefBits (1 + 2 * N)) ((ls.drop pos).take 1) ≤ wt (labRefBits (1 + 2 * N)) ls :=
    (wt_take_le _ _ _).trans (wt_drop_le _ _ _)
  have hent := wt_placeEntryL (Fin.natAdd T.signature.coupons a, (readerRefs t, ls.take pos, (ls.drop pos).take 1))
    (readerL a)
  rw [size_layerTL, hent, size_atomRefsL]
  set V := wt natBitEncoding ss + wt (labRefBits (1 + 2 * N)) ls + natBitEncoding.size t + 1
  set n := (readerL a).length
  set w := wt (localEntryBits m R) (readerL a)
  set Sz := 2 * (finBitEncoding (withReaders T.signature).coupons).size (Fin.natAdd T.signature.coupons a) + 1 +
    (2 * refsBits.size (readerRefs t) + 1 + (2 * (2 * wt (labRefBits (1 + 2 * N)) (ls.take pos) + 2) + 1 +
      (2 * wt (labRefBits (1 + 2 * N)) ((ls.drop pos).take 1) + 2)))
  have hn : n ≤ K := by omega
  have hw : w ≤ K := by omega
  have hsa : s a ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hV1 : 1 ≤ V := by omega
  have hSz : Sz ≤ 60 * (K * V) := by
    have : K ≤ K * V := Nat.le_mul_of_pos_right _ (by omega)
    have : V ≤ K * V := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hnS : n * (2 * Sz + 1) ≤ K * (120 * (K * V) + 1) := Nat.mul_le_mul hn (by omega)
  have e1 : K * (120 * (K * V) + 1) = 120 * (K ^ 2 * V) + K := by ring
  rw [e1] at hnS
  have hKV : K ≤ K ^ 2 * V := by
    have : K ≤ K ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left K (by omega)
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hVK : V ≤ K ^ 2 * V := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2)
  generalize K ^ 2 * V = P at hnS hKV hVK ⊢
  omega

/-- The size of the layer printed at a role. -/
theorem size_roleLayerL (ss : List ℕ) (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (pos t : ℕ) (r : Fin M) :
    (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N)).size ((ss.take pos).sum,
      letterStrands ρ s (roleCode.symm r).input,
      (couponL (ρ.coupon (roleCode.symm r))).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon (roleCode.symm r)),
        ((stdConfig ρ.words).refs (roleCode.symm r) (inRefs pos (roleCode.symm r).input.length rs) t, ls.take pos,
          (ls.drop pos).take (roleCode.symm r).input.length)))) ≤
      4096 * ((passConstL ρ roleCode s couponL readerL) ^ 3 *
        (wt natBitEncoding ss + wt tagRefBits rs + wt (labRefBits (1 + 2 * N)) ls + natBitEncoding.size t + 1)) := by
  have hK := passConstL_role ρ roleCode s couponL readerL r
  have hrefs := size_stdRefs_le ρ roleCode s couponL readerL rs pos t r
  set K := passConstL ρ roleCode s couponL readerL
  set k := roleCode.symm r
  have hoff : natBitEncoding.size (ss.take pos).sum ≤ wt natBitEncoding ss :=
    (natSize_sum_le _).trans (wt_take_le _ _ _)
  have hk : natBitEncoding.size (letterStrands ρ s k.input) ≤ letterStrands ρ s k.input := natSize_le _
  have hkind := finBitEncoding_size_le_uniformBound (withReaders T.signature).coupons
    (Fin.castAdd T.letters (ρ.coupon k))
  have hl1 := wt_take_le (labRefBits (1 + 2 * N)) pos ls
  have hl2 : wt (labRefBits (1 + 2 * N)) ((ls.drop pos).take k.input.length) ≤ wt (labRefBits (1 + 2 * N)) ls :=
    (wt_take_le _ _ _).trans (wt_drop_le _ _ _)
  set refs := (stdConfig ρ.words).refs k (inRefs pos k.input.length rs) t
  have hent := wt_placeEntryL (Fin.castAdd T.letters (ρ.coupon k), (refs, ls.take pos,
    (ls.drop pos).take k.input.length)) (couponL (ρ.coupon k))
  rw [size_layerTL, hent, size_atomRefsL]
  set V := wt natBitEncoding ss + wt tagRefBits rs + wt (labRefBits (1 + 2 * N)) ls + natBitEncoding.size t + 1
  set V' := wt tagRefBits rs + natBitEncoding.size t + 1
  set n := (couponL (ρ.coupon k)).length
  set w := wt (localEntryBits m R) (couponL (ρ.coupon k))
  set Sz := 2 * (finBitEncoding (withReaders T.signature).coupons).size (Fin.castAdd T.letters (ρ.coupon k)) + 1 +
    (2 * refsBits.size refs + 1 + (2 * (2 * wt (labRefBits (1 + 2 * N)) (ls.take pos) + 2) + 1 +
      (2 * wt (labRefBits (1 + 2 * N)) ((ls.drop pos).take k.input.length) + 2)))
  have hn : n ≤ K := by omega
  have hw : w ≤ K := by omega
  have hkK : letterStrands ρ s k.input ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hV1 : 1 ≤ V := by omega
  have h_vv : V' ≤ V := by omega
  have hK2V : K ^ 2 * V' ≤ K ^ 2 * V := Nat.mul_le_mul_left _ h_vv
  have hKV2 : K * V ≤ K ^ 2 * V := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_left K (by omega))
  have hKV : K ≤ K * V := Nat.le_mul_of_pos_right _ (by omega)
  have hVK : V ≤ K * V := Nat.le_mul_of_pos_left _ (by omega)
  have hSz : Sz ≤ 530 * (K ^ 2 * V) := by
    generalize K ^ 2 * V' = P' at hrefs hK2V
    generalize K ^ 2 * V = P at hK2V hKV2 ⊢
    generalize K * V = Q at hKV2 hKV hVK
    omega
  have hnS : n * (2 * Sz + 1) ≤ K * (1060 * (K ^ 2 * V) + 1) := Nat.mul_le_mul hn (by omega)
  have e1 : K * (1060 * (K ^ 2 * V) + 1) = 1060 * (K ^ 3 * V) + K := by ring
  rw [e1] at hnS
  have hK3 : K ≤ K ^ 3 * V := (Nat.le_self_pow (by norm_num) K).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hV3 : V ≤ K ^ 3 * V := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 3)
  generalize K ^ 3 * V = P at hnS hK3 hV3 ⊢
  omega

/-- **The layer printed by one step** weighs at most a constant times the size of the code plus the measure. -/
theorem stepSL_layer (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) (e : LayerCode T.letters M × ℕ) :
    ∃ ℓ, (stepSL ρ roleCode s couponL readerL x e).2.2.2 = x.2.2.2 ++ [ℓ] ∧
      (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N)).size ℓ ≤
        4096 * ((passConstL ρ roleCode s couponL readerL) ^ 3 * ((annotBits T M).size e + measureL x + 1)) := by
  have hK1 := one_le_passConstL ρ roleCode s couponL readerL
  obtain ⟨ss, rs, ls, acc⟩ := x
  obtain ⟨⟨pos, b, a, r⟩, t⟩ := e
  have ht := size_annot_ge (T := T) (M := M) (pos, b, a, r) t
  cases b
  · refine ⟨_, rfl, (size_roleLayerL ρ roleCode s couponL readerL ss rs ls pos t r).trans ?_⟩
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    simp only [measureL, measureW]
    omega
  · refine ⟨_, rfl, (size_readLayerL ρ roleCode s couponL readerL ss ls pos t a).trans ?_⟩
    have hV : wt natBitEncoding ss + wt (labRefBits (1 + 2 * N)) ls + natBitEncoding.size t + 1 ≤
        (annotBits T M).size ((pos, true, a, r), t) + measureL (ss, rs, ls, acc) + 1 := by
      simp only [measureL, measureW]; omega
    have h23 : (passConstL ρ roleCode s couponL readerL) ^ 2 ≤ (passConstL ρ roleCode s couponL readerL) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.mul_le_mul h23 hV
    omega

/-- **The size of the state grows by at most a constant times the square of the size of the code plus the
measure.** -/
theorem size_stepSL (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) (e : LayerCode T.letters M × ℕ) :
    (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)).size (stepSL ρ roleCode s couponL readerL x e) ≤
      (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)).size x +
        16384 * (passConstL ρ roleCode s couponL readerL) ^ 3 * ((annotBits T M).size e + measureL x + 1) ^ 2 := by
  have hμ := measureL_stepSL ρ roleCode s couponL readerL x e
  have hWL := measureW_le_measureL x
  have hK1 := one_le_passConstL ρ roleCode s couponL readerL
  obtain ⟨ℓ, hℓ, hsz⟩ := stepSL_layer ρ roleCode s couponL readerL x e
  have hlist : (listBitEncoding (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))).size
      (x.2.2.2 ++ [ℓ]) = (listBitEncoding (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))).size
        x.2.2.2 + 2 * ((layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N)).size ℓ + 1) := by
    simp only [size_eq_wt, wt_append]; simp [wt]; ring
  rw [size_stateL (m := m) (R := R) (nA := (withReaders T.signature).coupons) (nC := 1 + 2 * N)
      (stepSL ρ roleCode s couponL readerL x e),
    size_stateL (m := m) (R := R) (nA := (withReaders T.signature).coupons) (nC := 1 + 2 * N) x, hℓ, hlist]
  set K := passConstL ρ roleCode s couponL readerL
  set E := (annotBits T M).size e
  set μ := measureL x
  set Z := E + μ + 1
  have hZ1 : 1 ≤ Z := by omega
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hW3 : 1024 * K ^ 3 * (E + 1 + measureW x) ≤ 1024 * (K ^ 3 * Z) := by
    have : E + 1 + measureW x ≤ Z := by omega
    have := Nat.mul_le_mul_left (K ^ 3) this
    have e : 1024 * K ^ 3 * (E + 1 + measureW x) = 1024 * (K ^ 3 * (E + 1 + measureW x)) := by ring
    omega
  have hfin : K ^ 3 * Z ≤ K ^ 3 * Z ^ 2 := Nat.mul_le_mul_left _ hZZ
  have hP : 1 ≤ K ^ 3 * Z := Nat.mul_pos (by omega) (by omega)
  have e4 : 16384 * K ^ 3 * Z ^ 2 = 16384 * (K ^ 3 * Z ^ 2) := by ring
  rw [e4]
  generalize K ^ 3 * Z ^ 2 = P2 at hfin ⊢
  generalize K ^ 3 * Z = P at hW3 hfin hP hsz
  omega

end Step

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
