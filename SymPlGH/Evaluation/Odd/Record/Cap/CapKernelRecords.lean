module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegRead

/-!
# Root readings of labelled maps read on two copies of the legs

See Section 15.

The masked records of closed expressions (`MaskedRoot`) are a special case of root readings of labelled maps on the
labels of a closed expression: when a labelled map holds at the labels with any set of slot permutations inverted and
its root values are central, its masked root readings on legs are zero or members of the family
(`maskedLegRecordF_mem`). A sum of such readings over labels whose copied codes are read on two copies of the legs of
an expression and whose identified codes agree, the other labels free, is a doubled record (`DoubledRecordF`,
`doubledRecordF_of_srcA2`; without identified positions `doubledRecordF_of_src2`), hence a member of the family with
zero adjoined (`exists_mem_withZero_of_doubledF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

local notation "⟦" s "⟧" => Shape.Idx R.Reg R.letterDim s

include hr in
/-- **The masked root readings of a labelled map lie in the family** when the map holds at the labels with any set
of slot permutations inverted and its root values are central. -/
theorem maskedLegRecordF_mem (D : Expr R.signature [] [])
    (T : Expr.Labels R.Perms R.readerCount D → Matrix ⟦.prod .ref (.word [])⟧ ⟦.prod (.prod .ref .ref) (.word [])⟧ L.K)
    (hT : ∀ m : ℕ → Bool, (legCalculus R laws CL).Holds (σ := Expr.labelShape D)
      fun x => T (Expr.invAt D m (Expr.labelsEquiv R.Perms R.readerCount D x)))
    (hc : ∀ ℓ, R.IsCentral (R.rootValue (T ℓ))) (mask : Fin (Expr.arity D) → Bool)
    (hmask : ∀ i, mask i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm) :
    R.maskedLegRecordF code CL D (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (T ℓ)) mask = 0 ∨
      R.maskedLegRecordF code CL D (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (T ℓ)) mask ∈
        (planarFamily R laws CL).scaled.functions (R.legArity laws CL D) := by
  rw [R.maskedLegRecordF_eq code hr CL D _ mask hmask]
  obtain ⟨f, reading⟩ := root_reading_of R laws CL code hr D _ (hT (Expr.maskNat mask)) (fun x => hc _)
  have key := TermGadgets.RootReading.eq_blockRecord (CL.termBlocks_injective code D) reading
  have e1 : (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
      ((fun x => T (Expr.invAt D (Expr.maskNat mask) (Expr.labelsEquiv R.Perms R.readerCount D x)))
        ((Expr.labelsEquiv R.Perms R.readerCount D).symm ℓ))) =
      fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
        (T (Expr.invAt D (Expr.maskNat mask) ℓ)) := by
    funext ℓ
    simp only [Equiv.apply_symm_apply]
  rw [e1] at key
  exact key ▸ reading.member

variable {R}

/-- **A doubled record of a function of labels**: the complex value of a nonzero multiple of a masked record on legs
of a function of the labels of a closed expression lying in the family, each leg read at a leg of the tuple or
summed. -/
def DoubledRecordF {n : ℕ} (G : (Fin n → Fin q) → ℂ) : Prop :=
  ∃ (D : Expr R.signature [] []) (F : Expr.Labels R.Perms R.readerCount D → L.K) (mask : Fin (Expr.arity D) → Bool),
    (R.maskedLegRecordF code CL D F mask = 0 ∨
      R.maskedLegRecordF code CL D F mask ∈ (planarFamily R laws CL).scaled.functions (R.legArity laws CL D)) ∧
    ∃ (k : ℕ) (σ : Fin (R.legArity laws CL D) → Fin n ⊕ Fin k) (c : L.K), c ≠ 0 ∧
      ∀ t, L.complexEmbedding (c * ∑ w : Fin k → Fin q,
        R.maskedLegRecordF code CL D F mask (fun i => Sum.elim t w (σ i))) = G t

/-- **A doubled record of a function of labels lies in the scaled family with zero adjoined.** -/
theorem exists_mem_withZero_of_doubledF {n : ℕ} {G : (Fin n → Fin q) → ℂ} (h : DoubledRecordF code CL G) :
    ∃ f ∈ (planarFamily R laws CL).withZero.scaled.functions n, ∀ t, L.complexEmbedding (f t) = G t := by
  obtain ⟨D, F, mask, hmem, k, σ, c, hc, hG⟩ := h
  have hD := ClosedRecordFamily.mem_withZero_scaled (planarFamily R laws CL) hmem
  let τ : Fin (R.legArity laws CL D) → Fin (n + k) := fun i => Sum.elim (Fin.castAdd k) (Fin.natAdd n) (σ i)
  have hre := (planarFamily R laws CL).withZero.scaled.reindex hD τ
  have hsum := sum_append_mem (planarFamily R laws CL).withZero.scaled k hre
  obtain ⟨c', hc', f₀, hf₀, heq⟩ := hsum
  let g : (Fin n → Fin q) → L.K := fun t => ∑ w : Fin k → Fin q,
    R.maskedLegRecordF code CL D F mask (fun i => Sum.elim t w (σ i))
  have hg : ∀ t, g t = (c' • f₀) t := by
    intro t
    refine Eq.trans ?_ (congrFun heq t)
    refine Finset.sum_congr rfl fun w _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    funext i
    simp only [Function.comp, τ]
    rcases σ i with a | b
    · simp
    · simp
  refine ⟨fun t => c * g t, ⟨@HMul.hMul L.K L.K L.K _ c c', @mul_ne_zero L.K _ _ _ c c' hc hc', f₀, hf₀, ?_⟩, hG⟩
  funext t
  rw [hg]
  exact (mul_assoc (G := L.K) c c' (f₀ t)).symm

/-! ### Copies on two halves of the legs -/

section Read2

variable (R) in
/-- The leg of the tuple of two halves at a leg of one half. -/
def halfLeg (e : Expr R.signature [] []) (hb : Bool) (x : Σ p : Fin (Expr.arity e), Fin (CL.termWidth e p)) :
    Fin (R.legArity laws CL e + R.legArity laws CL e) :=
  if hb then Fin.natAdd _ (finSigmaFinEquiv x) else Fin.castAdd _ (finSigmaFinEquiv x)

variable (e D : Expr R.signature [] []) (src : Fin (Expr.arity D) → Option ((Bool × Fin (Expr.arity e)) × Bool))
  (ali : Fin (Expr.arity D) → Option (Fin (Expr.arity D) × Bool))
  (hkind : ∀ i hb p b, src i = some ((hb, p), b) → Expr.kindAt D i = Expr.kindAt e p)
  (hakind : ∀ i r b, ali i = some (r, b) → Expr.kindAt D i = Expr.kindAt D r)
  (hown : ∀ i r b, ali i = some (r, b) → src i = none ∧ src r = none ∧ ali r = none)

/-- The half of a tuple on two halves of the legs: the first half (`false`) or the second (`true`). -/
def halfT (hb : Bool) (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) :
    Fin (R.legArity laws CL e) → Fin q :=
  fun i => u (if hb then Fin.natAdd _ i else Fin.castAdd _ i)

/-- The blocks of a half of a doubled leg tuple at a coupon read the tuple at the corresponding
    half legs. -/
theorem blocksOf_halfT (hb : Bool) (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q)
    (p : Fin (Expr.arity e)) :
    blocksOf (CL.termWidth e) (halfT CL e hb u) p = fun k => u (halfLeg R CL e hb ⟨p, k⟩) := by
  funext k
  cases hb <;> rfl

open Classical in
include hkind hakind hown in
/-- **A function of the labels of `D` with copied codes read on two halves of the legs of `e` and identified codes
agreeing forms a doubled record on the two halves**, when its masked records lie in the family. -/
theorem doubledRecordF_of_srcA2 (hperm : ∀ i hb p, src i = some ((hb, p), true) → Expr.kindAt D i = 0)
    (hpermA : ∀ i r, ali i = some (r, true) → Expr.kindAt D i = 0)
    (F : Expr.Labels R.Perms R.readerCount D → L.K)
    (hF : ∀ mask : Fin (Expr.arity D) → Bool,
      (∀ i, mask i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm) →
      R.maskedLegRecordF code CL D F mask = 0 ∨
        R.maskedLegRecordF code CL D F mask ∈ (planarFamily R laws CL).scaled.functions (R.legArity laws CL D))
    (c : L.K) (hc : c ≠ 0) :
    DoubledRecordF code CL (fun u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q =>
      L.complexEmbedding (c * ∑ ℓD : Expr.Labels R.Perms R.readerCount D,
        if (∀ i hb p b, src i = some ((hb, p), b) → CL.termBlocks code e p
              (R.maskCode code b (Expr.codeTuple code hr D ℓD i)) =
                some (blocksOf (CL.termWidth e) (halfT CL e hb u) p)) ∧
            (∀ i r b, ali i = some (r, b) →
              Expr.codeTuple code hr D ℓD i = R.maskCode code b (Expr.codeTuple code hr D ℓD r))
        then F ℓD else 0)) := by
  have hmask : ∀ i, R.maskA e D src ali i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm := fun i hi => by
    rw [R.maskA_kind e D src ali hperm hpermA i hi]
    rfl
  refine ⟨D, F, R.maskA e D src ali, hF _ hmask, _,
    srcLegsA R CL e D (halfLeg R CL e) src ali hkind hakind hown, c, hc, fun u => ?_⟩
  congr 2
  rw [R.sum_maskedLegRecordF_alias code hr CL e D (halfLeg R CL e) src ali hkind hakind hown hperm hpermA]
  simp only [blocksOf_halfT]

open Classical in
include hkind in
/-- **Records of a function of the labels of `D` with copied codes read on two halves of the legs of `e` form a
doubled record on the two halves**: the case of `doubledRecordF_of_srcA2` without identified positions. -/
theorem doubledRecordF_of_src2 (hperm : ∀ i hb p, src i = some ((hb, p), true) → Expr.kindAt D i = 0)
    (F : Expr.Labels R.Perms R.readerCount D → L.K)
    (hF : ∀ mask : Fin (Expr.arity D) → Bool,
      (∀ i, mask i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm) →
      R.maskedLegRecordF code CL D F mask = 0 ∨
        R.maskedLegRecordF code CL D F mask ∈ (planarFamily R laws CL).scaled.functions (R.legArity laws CL D))
    (c : L.K) (hc : c ≠ 0) :
    DoubledRecordF code CL (fun u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q =>
      L.complexEmbedding (c * ∑ ℓD : Expr.Labels R.Perms R.readerCount D,
        if (∀ i hb p b, src i = some ((hb, p), b) → CL.termBlocks code e p
            (R.maskCode code b (Expr.codeTuple code hr D ℓD i)) = some (blocksOf (CL.termWidth e) (halfT CL e hb u) p))
        then F ℓD else 0)) := by
  have h := doubledRecordF_of_srcA2 code hr CL e D src (fun _ => none) hkind (fun _ _ _ h => by cases h)
    (fun _ _ _ h => by cases h) hperm (fun _ _ h => by cases h) F hF c hc
  simpa using h

end Read2

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
