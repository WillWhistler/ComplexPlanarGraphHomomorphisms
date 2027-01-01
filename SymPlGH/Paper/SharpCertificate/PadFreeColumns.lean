module

public import SymPlGH.Paper.SharpCertificate.PadFreeVectors

@[expose] public section

attribute [local simp] Function.swap

/-!
# The column vectors without the closing pad

The column string of degree `k` is the dual of the padded carry `N_L[1 → a] ⊗ X ⊗ N_L[1 → 1]`; its first letter is the
flagged closing pad `N_L[1 → 1]`. Its vector at the colour `x` is the encoded class vector `ω ⊗ v ⊗ ω` in the
coordinates of the table, so its value at `p :: l` is a product of a factor of `l` and the coordinate `(T ω)(p)` of the
vacuum of the closing pad, the same for every degree and colour (`columnVec_split`). The strand `A_R` crosses the
flagged pad transparently (`columnPadVec_transparent`), so the vectors without the pad are matched
(`columnVecFree_matched`).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T) (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass fineRows

/-- The flagged closing pad `N_L[1 → 1]` of the column strings as a letter. -/
abbrev columnPadLetter : Letter := (tableLetterIndex D DL DR (closingKeyL D DL DR C), true)

/-- **The column string of degree `k` without its closing pad**: the flagged carry and the flagged pad
`N_L[1 → a]`. -/
def columnFreeWord (k : ℕ) : Word :=
  [(tableLetterIndex D DL DR (carryKey D DL DR (stringLabel C divides twoPower k)), true),
    (tableLetterIndex D DL DR (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start),
      true)]

theorem columnWord_eq_free (k : ℕ) :
    WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower k)) =
      columnPadLetter D DL DR C :: columnFreeWord D DL DR C divides twoPower k := rfl

theorem columnFreeWord_length (k : ℕ) : (columnFreeWord D DL DR C divides twoPower k).length = 2 := rfl

variable {D DL DR C}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

local notation "πC" => columnPadLetter D DL DR C
local notation "UC" => columnFreeWord D DL DR C divides twoPower

/-- The coordinate `(T ω)(p)` of the vacuum of the closing pad `N_L[1 → 1]`. -/
def columnPadRead (p : ℕ) : ℂ :=
  if h : p < E.dim (πC).1 then
    ∑ z, E.orientedCoord (closingKeyL D DL DR C) false ⟨p, h⟩ z * DL.identityCutVacuum.vacuum z ()
  else 0

/-- The factor of the first pad and the carry in the column vector. -/
def columnFreeRead (k : ℕ) (c : Fine) : List ℕ → ℂ
  | [a₂, a₁] =>
      (if h : a₁ < E.dim (tableLetterIndex D DL DR
          (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start)) then
        ∑ z, E.orientedCoord (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start)
          false ⟨a₁, h⟩ z * DL.identityCutVacuum.vacuum z ()
      else 0) *
      (if h : a₂ < E.dim (tableLetterIndex D DL DR (carryKey D DL DR (stringLabel C divides twoPower k))) then
        E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false ⟨a₂, h⟩ c
      else 0)
  | _ => 0

omit [Nonempty (Fin q)] in
/-- A Kronecker coordinate of three factors applied to a product vector. -/
theorem kron3_mulVec {A B Z TA TB TZ : Type} [Fintype A] [Fintype B] [Fintype Z] (Ta : Matrix TA A ℂ)
    (Tb : Matrix TB B ℂ) (Tz : Matrix TZ Z ℂ) (fa : A → ℂ) (fb : B → ℂ) (fz : Z → ℂ) (a : TA) (b : TB) (t : TZ) :
    ((Ta ⊗ₖ (Tb ⊗ₖ Tz)) *ᵥ (fun w => fa w.1 * (fb w.2.1 * fz w.2.2))) (a, (b, t)) =
      (∑ u, Ta a u * fa u) * ((∑ l, Tb b l * fb l) * ∑ z, Tz t z * fz z) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  calc ∑ w : A × (B × Z), Ta a w.1 * (Tb b w.2.1 * Tz t w.2.2) * (fa w.1 * (fb w.2.1 * fz w.2.2))
      = ∑ w : A × (B × Z), (Ta a w.1 * fa w.1) * ((Tb b w.2.1 * fb w.2.1) * (Tz t w.2.2 * fz w.2.2)) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]

/-- **The encoded class coordinates are a product over the three letters.** -/
theorem classCoord_split (k : ℕ) (c : Fine)
    (a₁ : Fin (E.dim (tableLetterIndex D DL DR
      (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start))))
    (a₂ : Fin (E.dim (tableLetterIndex D DL DR (carryKey D DL DR (stringLabel C divides twoPower k)))))
    (a₃ : Fin (E.dim (πC).1)) :
    E.classCoord divides twoPower k c (a₁, (a₂, (a₃, ()))) =
      E.columnFreeRead divides twoPower k c [a₂.val, a₁.val] * E.columnPadRead a₃.val := by
  have h := kron3_mulVec (A := Fin L.split.blockCount) (B := Fine) (Z := Fin L.split.blockCount)
    (TA := Fin (E.dim (tableLetterIndex D DL DR
      (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start))))
    (TB := Fin (E.dim (tableLetterIndex D DL DR (carryKey D DL DR (stringLabel C divides twoPower k)))))
    (TZ := WordAssign E.dim [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)])
    (E.orientedCoord (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start) false)
    (E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false)
    (Matrix.of fun (t : WordAssign E.dim [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)]) z =>
      E.orientedCoord (closingKeyL D DL DR C) false t.1 z)
    (fun z => DL.identityCutVacuum.vacuum z ()) (fun l => (1 : Matrix Fine Fine ℂ) l c)
    (fun z => DL.identityCutVacuum.vacuum z ()) a₁ a₂ (a₃, ())
  have e : E.classCoord divides twoPower k c (a₁, (a₂, (a₃, ()))) =
      ((E.orientedCoord (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start) false ⊗ₖ
        (E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false ⊗ₖ
          Matrix.of fun (t : WordAssign E.dim [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)]) z =>
            E.orientedCoord (closingKeyL D DL DR C) false t.1 z)) *ᵥ
        (fun w => DL.identityCutVacuum.vacuum w.1 () *
          ((1 : Matrix Fine Fine ℂ) w.2.1 c * DL.identityCutVacuum.vacuum w.2.2 ()))) (a₁, (a₂, (a₃, ()))) := rfl
  refine e.trans (h.trans ?_)
  have h2 : ∑ l, E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false a₂ l *
      (1 : Matrix Fine Fine ℂ) l c =
        E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false a₂ c := by
    simp [Matrix.one_apply]
  have h3 : ∑ z, (Matrix.of fun (t : WordAssign E.dim [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)]) z =>
      E.orientedCoord (closingKeyL D DL DR C) false t.1 z) (a₃, ()) z * DL.identityCutVacuum.vacuum z () =
      E.columnPadRead a₃.val := by
    rw [columnPadRead, dite_eq_left a₃.isLt]
    rfl
  have h1 : E.columnFreeRead divides twoPower k c [a₂.val, a₁.val] =
      (∑ u, E.orientedCoord (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start) false
        a₁ u * DL.identityCutVacuum.vacuum u ()) *
        E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false a₂ c := by
    simp only [columnFreeRead, dite_eq_left a₁.isLt, dite_eq_left a₂.isLt, Fin.eta]
  have key : (∑ u, E.orientedCoord (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start)
        false a₁ u * DL.identityCutVacuum.vacuum u ()) *
      ((∑ l, E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false a₂ l *
          (1 : Matrix Fine Fine ℂ) l c) *
        ∑ z, (Matrix.of fun (t : WordAssign E.dim [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)]) z =>
          E.orientedCoord (closingKeyL D DL DR C) false t.1 z) (a₃, ()) z * DL.identityCutVacuum.vacuum z ()) =
      ((∑ u, E.orientedCoord (padKeyL D DL DR (nativeSourceOne C.large) (stringLabel C divides twoPower k).start)
        false a₁ u * DL.identityCutVacuum.vacuum u ()) *
        E.orientedCoord (carryKey D DL DR (stringLabel C divides twoPower k)) false a₂ c) * E.columnPadRead a₃.val := by
    rw [h2, h3]
    ring
  rw [h1]
  exact key

/-- **The column vector read as a product with the closing factor.** -/
theorem columnVec_read_split (k : ℕ) (x : Fin q) (l : List ℕ) (p : ℕ)
    (hv : Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower k))) (p :: l)) :
    E.K.complexEmbedding (E.columnVec divides twoPower k x.val (p :: l)) =
      (columnVecScale (DL := DL) (C := C) * E.columnFreeRead divides twoPower k (fieldReaderClass fineRows x) l) *
        E.columnPadRead p := by
  obtain ⟨t, ht⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord hv)
  obtain ⟨a₁, a₂, a₃, ⟨⟩⟩ := t
  have hl : p :: l = [a₃.val, a₂.val, a₁.val] := by
    have := congrArg List.reverse ht
    rw [List.reverse_reverse] at this
    rw [← this]
    rfl
  have e := E.columnVec_read divides twoPower k x (a₁, (a₂, (a₃, ())))
  change E.K.complexEmbedding (E.columnVec divides twoPower k x.val [a₃.val, a₂.val, a₁.val]) = _ at e
  rw [hl, e, classCoord_split]
  simp only [List.cons.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  ring

omit [Nonempty (Fin q)] in
/-- An isometry keeps the norm of a vector. -/
theorem sum_star_mulVec {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] (M : Matrix W Z ℂ) (iso : Mᴴ * M = 1)
    (v : Z → ℂ) : ∑ w, star ((M *ᵥ v) w) * (M *ᵥ v) w = ∑ z, star (v z) * v z := by
  have hiso : ∀ z z', ∑ w, star (M w z) * M w z' = if z = z' then 1 else 0 := by
    intro z z'
    have e := congrFun (congrFun iso z) z'
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using e
  calc ∑ w, star ((M *ᵥ v) w) * (M *ᵥ v) w
      = ∑ w, ∑ z, ∑ z', star (v z) * v z' * (star (M w z) * M w z') := by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
        ring
    _ = ∑ z, ∑ z', star (v z) * v z' * ∑ w, star (M w z) * M w z' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z' _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ z, star (v z) * v z := by
        simp only [hiso, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Nonempty (Fin q)] in
/-- **A pad crossed transparently, in coordinates**: for an isometry `T`, a vector `ω` with `A ω = c ω`, the coordinates
`T ω` are fixed by the transported transposed block up to `c`. -/
theorem transparent_coords {Bt : Type} [Fintype Bt] [DecidableEq Bt] {d : ℕ} (Tm : Matrix (Fin d × Unit) Bt ℂ)
    (iso : Tmᴴ * Tm = 1) (ω : Bt → ℂ) (A : Matrix Bt Bt ℂ) (c : ℂ) (hA : A *ᵥ ω = c • ω) (p' : Fin d) :
    ∑ p : Fin d, (∑ z, Tm (p, ()) z * ω z) * ∑ b', (∑ b, star (Tm (p, ()) b) * A b' b) * Tm (p', ()) b' =
      c * ∑ z, Tm (p', ()) z * ω z := by
  have hiso : ∀ b z, ∑ p : Fin d, star (Tm (p, ()) b) * Tm (p, ()) z = if b = z then 1 else 0 := by
    intro b z
    have e := congrFun (congrFun iso b) z
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fintype.univ_unit, Finset.sum_singleton] using e
  have step : ∀ b, ∑ p : Fin d, (∑ z, Tm (p, ()) z * ω z) * star (Tm (p, ()) b) = ω b := by
    intro b
    calc ∑ p : Fin d, (∑ z, Tm (p, ()) z * ω z) * star (Tm (p, ()) b)
        = ∑ z, ω z * ∑ p : Fin d, star (Tm (p, ()) b) * Tm (p, ()) z := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => by ring
      _ = ω b := by simp only [hiso, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hA' : ∀ b', ∑ b, ω b * A b' b = c * ω b' := by
    intro b'
    have e := congrFun hA b'
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
    rw [← e]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  calc ∑ p : Fin d, (∑ z, Tm (p, ()) z * ω z) * ∑ b', (∑ b, star (Tm (p, ()) b) * A b' b) * Tm (p', ()) b'
      = ∑ b', (∑ b, (∑ p : Fin d, (∑ z, Tm (p, ()) z * ω z) * star (Tm (p, ()) b)) * A b' b) * Tm (p', ()) b' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = c * ∑ z, Tm (p', ()) z * ω z := by
        simp only [step, hA', Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- **The flagged closing pad is crossed transparently by `A_R`**, read in `ℂ`. -/
theorem columnPadRead_transparent (m i : Fin q) (p' : Fin (E.dim (πC).1)) :
    ∑ p : Fin (E.dim (πC).1), E.columnPadRead p.val *
        E.K.complexEmbedding (E.pass true πC m.val i.val p.val p'.val) =
      if m = i then E.columnPadRead p'.val else 0 := by
  have r : ∀ p : Fin (E.dim (πC).1),
      E.K.complexEmbedding (E.pass true πC m.val i.val p.val p'.val) =
        ∑ b', (∑ b, star ((E.padChainL).coord (p, ()) b) *
          passageBlock (packetPassage (E.padChainL).packet true).operator i m b' b) *
            (E.padChainL).coord (p', ()) b' := by
    intro p
    have h := E.wordChain_wordBlock_read E.padChainLd true m i (p, ()) (p', ())
    rw [← wordBlock_singleLetter_eq q (E.pass true) πC m.val i.val p.val p'.val m.isLt]
    refine h.trans ?_
    rw [WordChain.dual_packet, packetPassage_dual, passageBlock_checkerboardMatePassage]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, E.dual_single_coord, star_star]
    rfl
  simp only [r, columnPadRead, dite_eq_left (Fin.isLt _), Fin.eta]
  have own := padKeyL_vacuum_own (C := C) (DL := DL) (nativeSourceOne C.large) (nativeSourceOne C.large) i m
  have hA : passageBlock (packetPassage (orientedSegment D DL DR C (closingKeyL D DL DR C) false).packet true).operator
      i m *ᵥ (fun z => DL.identityCutVacuum.vacuum z ()) =
      (if m = i then (1 : ℂ) else 0) • (fun z => DL.identityCutVacuum.vacuum z ()) := by
    rw [own]
    by_cases h : m = i
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_smul]
  have t := transparent_coords (E.padChainL).coord ((E.padChainL).transport true).iso
    (fun z => DL.identityCutVacuum.vacuum z ()) _ _ hA p'
  refine t.trans ?_
  by_cases h : m = i
  · simp only [ite_eq_left h, one_mul]
    rfl
  · simp only [ite_eq_right h, zero_mul]

theorem exists_columnBase : ∃ t : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower 1)),
    E.columnVec divides twoPower 1 (Classical.arbitrary (Fin q)).val (WordAssign.toList _ t).reverse ≠ 0 := by
  by_contra h
  push Not at h
  have norm := sum_star_mulVec (E.paddedChain (stringLabel C divides twoPower 1)).coord
    ((E.paddedChain (stringLabel C divides twoPower 1)).transport true).iso
    (fun z => padInsert D DL DR z (fieldReaderClass fineRows (Classical.arbitrary (Fin q))))
  have po : ∑ z : (E.paddedChain (stringLabel C divides twoPower 1)).Index,
      star (padInsert D DL DR z (fieldReaderClass fineRows (Classical.arbitrary (Fin q)))) *
        padInsert D DL DR z (fieldReaderClass fineRows (Classical.arbitrary (Fin q))) = 1 := by
    have := padInsert_orthonormal (DL := DL) (fieldReaderClass fineRows (Classical.arbitrary (Fin q)))
      (fieldReaderClass fineRows (Classical.arbitrary (Fin q)))
    rw [ite_eq_left rfl] at this
    exact this
  rw [po] at norm
  have zero : ∀ t, E.classCoord divides twoPower 1 (fieldReaderClass fineRows (Classical.arbitrary (Fin q))) t = 0 := by
    intro t
    have e := E.columnVec_read divides twoPower 1 (Classical.arbitrary (Fin q)) t
    rw [h t, map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (columnVecScale_ne_zero (DL := DL) (C := C))
  have : ∀ t, ((E.paddedChain (stringLabel C divides twoPower 1)).coord *ᵥ
      fun z => padInsert D DL DR z (fieldReaderClass fineRows (Classical.arbitrary (Fin q)))) t = 0 := zero
  simp [this] at norm

/-- The base point of the column vectors: an assignment of the string of degree one where the vector does not
vanish. -/
def columnBase : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower 1)) :=
  Classical.choose (E.exists_columnBase divides twoPower)

/-- A point of the closing pad of the column strings where the base vector does not vanish. -/
def columnPadPoint : Fin (E.dim (πC).1) := (E.columnBase divides twoPower).2.2.1

local notation "p₀C" => EvenTableLetters.columnPadPoint divides twoPower E

/-- The rest of the base assignment, reversed. -/
def columnBaseList : List ℕ := [(E.columnBase divides twoPower).2.1.val, (E.columnBase divides twoPower).1.val]

theorem columnBase_valid (p : ℕ) (hp : p < E.dim (πC).1) :
    Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)))
      (p :: E.columnBaseList divides twoPower) :=
  List.Forall₂.cons hp (List.Forall₂.cons (E.columnBase divides twoPower).2.1.isLt
    (List.Forall₂.cons (E.columnBase divides twoPower).1.isLt List.Forall₂.nil))

/-- **The vector of the flagged closing pad of the column strings** in the table. -/
def columnPadVec (p : ℕ) : E.K.K :=
  E.columnVec divides twoPower 1 (Classical.arbitrary (Fin q)).val (p :: E.columnBaseList divides twoPower)

theorem columnPadVec_point_ne_zero :
    E.columnPadVec divides twoPower (p₀C).val ≠ 0 := by
  have h := Classical.choose_spec (E.exists_columnBase divides twoPower)
  exact h

/-- **The vector of the column string of degree `k` without its closing pad.** -/
def columnVecFree (k x : ℕ) (l : List ℕ) : E.K.K :=
  E.columnVec divides twoPower k x ((p₀C).val :: l) /
    E.columnPadVec divides twoPower (p₀C).val

/-- **The column vector is the vector of the pad times the vector without the closing pad.** -/
theorem columnVec_split (k x : ℕ) (l : List ℕ) (p : ℕ)
    (hv : Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower k))) (p :: l)) :
    E.columnVec divides twoPower k x (p :: l) =
      E.columnPadVec divides twoPower p * E.columnVecFree divides twoPower k x l := by
  have ne := E.columnPadVec_point_ne_zero divides twoPower
  by_cases hx : x < q
  · have hl : Valid E.dim (columnFreeWord D DL DR C divides twoPower k) l := by
      rw [columnWord_eq_free] at hv
      cases hv with
      | cons _ hl => exact hl
    have hp : p < E.dim (πC).1 := by
      rw [columnWord_eq_free] at hv
      cases hv with
      | cons hp _ => exact hp
    have okf : ∀ (k : ℕ) (l : List ℕ) (p : ℕ), Valid E.dim (columnFreeWord D DL DR C divides twoPower k) l →
        p < E.dim (πC).1 →
        Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower k))) (p :: l) :=
      fun k l p hl hp => by
        rw [columnWord_eq_free]
        exact List.Forall₂.cons hp hl
    have cross := rank_one_cross E.K.complexEmbedding
      (fun (i : ℕ × Fin q) l p => E.columnVec divides twoPower i.1 i.2.val (p :: l))
      (fun i l => columnVecScale (DL := DL) (C := C) *
        E.columnFreeRead divides twoPower i.1 (fieldReaderClass fineRows i.2) l)
      (E.columnPadRead)
      (fun i l p => Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower i.1)))
        (p :: l))
      (fun i l p h => E.columnVec_read_split divides twoPower i.1 i.2 l p h)
      (i := (k, ⟨x, hx⟩)) (i₀ := (1, Classical.arbitrary (Fin q))) (l₀ := E.columnBaseList divides twoPower)
      (p₀ := (p₀C).val) hv (okf k l _ hl (p₀C).isLt)
      (E.columnBase_valid divides twoPower p hp)
      (E.columnBase_valid divides twoPower _ (p₀C).isLt)
    rw [columnVecFree, mul_div_assoc', eq_div_iff ne]
    simp only at cross
    simp only [columnPadVec]
    rw [cross]
    ring
  · simp only [columnVecFree, columnVec, dite_eq_right hx, zero_div, mul_zero]

/-- The vector of the flagged closing pad, read in `ℂ`. -/
theorem columnPadVec_read : ∃ G : ℂ, G ≠ 0 ∧ ∀ p, p < E.dim (πC).1 →
    E.K.complexEmbedding (E.columnPadVec divides twoPower p) = G * E.columnPadRead p := by
  refine ⟨columnVecScale (DL := DL) (C := C) * E.columnFreeRead divides twoPower 1
    (fieldReaderClass fineRows (Classical.arbitrary (Fin q))) (E.columnBaseList divides twoPower), ?_,
    fun p hp => E.columnVec_read_split divides twoPower 1 _ _ p (E.columnBase_valid divides twoPower p hp)⟩
  intro h0
  apply E.columnPadVec_point_ne_zero divides twoPower
  apply E.K.complexEmbedding_injective
  unfold columnPadVec
  rw [E.columnVec_read_split divides twoPower 1 _ _ _
    (E.columnBase_valid divides twoPower _ (p₀C).isLt), h0, zero_mul, map_zero]

/-- **The flagged closing pad is crossed transparently by `A_R`**, in the table. -/
theorem columnPadVec_transparent (m i : Fin q) (p' : ℕ) (hp' : p' < E.dim (πC).1) :
    ∑ p : Fin (E.dim (πC).1), E.columnPadVec divides twoPower p.val *
        E.pass true πC m.val i.val p.val p' =
      if m = i then E.columnPadVec divides twoPower p' else 0 := by
  obtain ⟨G, -, hG⟩ := E.columnPadVec_read divides twoPower
  apply E.K.complexEmbedding_injective
  have t := E.columnPadRead_transparent m i ⟨p', hp'⟩
  rw [map_sum]
  simp only [map_mul, hG _ (Fin.isLt _)]
  have e : ∑ p : Fin (E.dim (πC).1), G * E.columnPadRead p.val *
      E.K.complexEmbedding (E.pass true πC m.val i.val p.val p') =
      G * ∑ p : Fin (E.dim (πC).1), E.columnPadRead p.val *
        E.K.complexEmbedding (E.pass true πC m.val i.val p.val p') := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, t]
  by_cases h : m = i
  · rw [ite_eq_left h, ite_eq_left h, hG _ hp']
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, map_zero]

/-- **The column vectors without the closing pad are matched** (Lemmas 14.13 and 14.15). -/
theorem columnVecFree_matched (deg : ℕ) (i k : Fin q) (y' : List ℕ)
    (valid : Valid E.dim (UC deg) y') :
    sumOver E.dim (UC deg) (fun y =>
        E.columnVecFree divides twoPower deg i.val y *
          wordBlock q (E.pass true) (UC deg) k.val i.val y y') =
      if k = i then E.columnVecFree divides twoPower deg i.val y' else 0 := by
  have ne := E.columnPadVec_point_ne_zero divides twoPower
  have full : ∀ l (p : ℕ), Valid E.dim (UC deg) l → p < E.dim (πC).1 →
      Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower deg))) (p :: l) :=
    fun l p hl hp => by
      rw [columnWord_eq_free]
      exact List.Forall₂.cons hp hl
  have old := E.columnVec_matched divides twoPower deg i k ((p₀C).val :: y') (full y' _ valid (p₀C).isLt)
  rw [E.columnVec_split divides twoPower deg i.val y' (p₀C).val (full y' _ valid (p₀C).isLt)] at old
  rw [columnWord_eq_free] at old
  have inner : ∀ p : Fin (E.dim (πC).1),
      sumOver E.dim (UC deg) (fun l => E.columnVec divides twoPower deg i.val (p.val :: l) *
        wordBlock q (E.pass true) (πC :: (UC deg)) k.val i.val (p.val :: l) ((p₀C).val :: y')) =
      ∑ m : Fin q, (E.columnPadVec divides twoPower p.val * E.pass true πC m.val i.val p.val (p₀C).val) *
        sumOver E.dim (UC deg) (fun l => E.columnVecFree divides twoPower deg i.val l *
          wordBlock q (E.pass true) (UC deg) k.val m.val l y') := by
    intro p
    have e1 : ∀ m : Fin q, (E.columnPadVec divides twoPower p.val * E.pass true πC m.val i.val p.val (p₀C).val) *
        sumOver E.dim (UC deg) (fun l => E.columnVecFree divides twoPower deg i.val l *
          wordBlock q (E.pass true) (UC deg) k.val m.val l y') =
        sumOver E.dim (UC deg) (fun l =>
          (E.columnPadVec divides twoPower p.val * E.pass true πC m.val i.val p.val (p₀C).val) *
          (E.columnVecFree divides twoPower deg i.val l * wordBlock q (E.pass true) (UC deg) k.val m.val l y')) :=
      fun m => (sumOver_mul_left E.dim (UC deg) _ _).symm
    rw [Finset.sum_congr rfl fun m _ => e1 m, ← sumOver_finset_sum]
    refine sumOver_congr E.dim (UC deg) fun l hl => ?_
    rw [E.columnVec_split divides twoPower deg i.val l p.val (full l _ hl p.isLt)]
    change _ * ∑ m : Fin q, E.pass true πC m.val i.val p.val (p₀C).val *
      wordBlock q (E.pass true) (UC deg) k.val m.val l y' = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hcons : ∀ (F : List ℕ → E.K.K), sumOver E.dim (πC :: (UC deg)) F =
      ∑ p : Fin (E.dim (πC).1), sumOver E.dim (UC deg) (fun l => F (p.val :: l)) := fun _ => rfl
  rw [hcons, Finset.sum_congr rfl fun p _ => inner p, Finset.sum_comm] at old
  simp only [← Finset.sum_mul, E.columnPadVec_transparent divides twoPower _ i (p₀C).val (p₀C).isLt, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at old
  by_cases hk : k = i
  · rw [ite_eq_left hk] at old ⊢
    exact mul_left_cancel₀ ne old
  · rw [ite_eq_right hk] at old ⊢
    exact (mul_eq_zero.mp old).resolve_left ne

end EvenTableLetters

end SymPlGH.Record.Direct
