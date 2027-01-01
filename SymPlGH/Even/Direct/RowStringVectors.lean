module

public import SymPlGH.Even.Direct.RowJunctionValue

/-!
# The matched vectors of the letters of the row strings

Lemma 14.13 mirrored, Lemmas 14.13 and 14.21. The strand
`A_L` crosses a letter `W` of the row strings by its left read, whose diagonal block at the colour `x` is the rank-one
projection onto the conjugate of the reading `Λ(x)`; the blocks are orthogonal projections, so the conjugate reading is
fixed by the diagonal block at its colour and killed by every other block of the same input. The conjugate placed
reading of the letter is a placed state on its site with the read `J conj(Λ(x))`.

* `rowLetter_columnMatched`: the matched column of the left read of a letter `W`.
* `rowLetterState`, `rowLetterState_read`: the conjugate placed reading as a placed state and its read.
* `padCostatePlaced`, `rowStringPlaced`: the placed costates of the pads and the placed string read, with their reads.
* `EvenTableLetters.rowStringVec`, `rowStringVec_read`: the vector of a row string in the coordinates of the table, a
  constant times the costate of the string read.
* `EvenTableLetters.rowString_own`, `rowString_matched`, `rowStringVec_matched`: the own squares of the string read for
  the strand `A_L`, and the matched identity of the vector of a row string in the table (costate form).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding

variable {C} in
/-- **The conjugate placed reading of a letter `W`** (Lemma 14.13): at the colour `x`, a placed state on the
site of the letter, zero off the colours. -/
def rowLetterState (tag : RightCarryLabel period phasePeriod) (x : ℕ) (y : Fin 1 → Fin q ⊕ Fin q) :
    D.presentation.field.K :=
  if h : x < q then DR.control.conjugate (EvenTableLetters.rowLetterPlaced (DL := DL) (C := C) tag ⟨x, h⟩ y) else 0

variable (D DL DR) in
/-- **The placed costate of a pad of `Bank_R`** (Section 14): the cap of the vacuum of the identity current of
`Bank_R` on the path `a → b`, divided by its field scale. -/
def padCostatePlaced (a b : NativeSourceUnit period phasePeriod) (y : Fin 2 → Fin q ⊕ Fin q) :
    D.presentation.field.K :=
  ((((DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).2.capScale)⁻¹ : D.presentation.field.Kˣ) :
      D.presentation.field.K) *
    (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).2.cap.table Fin.elim0 y

/-- The placed costate of a pad reads the costate of its vacuum against the chart of the pad, divided by the gauge of
the identity cut. -/
theorem padCostatePlaced_read (a b : NativeSourceUnit period phasePeriod) (y : Fin 2 → Fin q ⊕ Fin q) :
    embed (padCostatePlaced D DL DR C a b y) =
      ((DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut.gauge⁻¹ : ℂˣ) *
        ∑ u, star ((DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).2.vacuum u ()) *
          star ((DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut.chart y u) := by
  let v := (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).2
  have h := congrFun (congrFun v.capRead Fin.elim0) y
  rw [Matrix.map_apply] at h
  have live : embed (v.capScale : D.presentation.field.K) ≠ 0 := (map_ne_zero embed).mpr v.capScale.ne_zero
  rw [padCostatePlaced, map_mul, h, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, emptyPacketChart, Matrix.of_apply, Fintype.sum_unique,
    one_mul]
  rw [show (((v.capScale)⁻¹ : D.presentation.field.Kˣ) : D.presentation.field.K) =
    ((v.capScale : D.presentation.field.K))⁻¹ from Units.val_inv_eq_inv_val _, map_inv₀]
  field_simp
  ring

omit [Nonempty (Fin q)] in
/-- The placed reading of the letter `W` of the row strings reads `Λ A^*` against the chart `A` of the letter. -/
theorem rowLetterPlaced_read_rowLetter (x : Fin q) (y : Fin 1 → Fin q ⊕ Fin q) :
    embed (EvenTableLetters.rowLetterPlaced (DL := DL) (C := C) (rowLetter C divides twoPower) x y) =
      (rowReading C * (C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.chartᴴ) x y := by
  rw [EvenTableLetters.rowLetterPlaced, map_sum, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, carryProjector_read DL C (rowLetter C divides twoPower) c y]
  rfl

/-- The gauge of the cut of every pad of `Bank_R` is the gauge of the labels of `Bank_R`. -/
theorem pad_gauge (a b : NativeSourceUnit period phasePeriod) :
    (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut.gauge = DR.labelGauge := by
  rw [DR.rightIdentitySourcePath_cut]
  rfl

/-- A product of three scaled sums is the triple sum of the products. -/
theorem triple_sum_mul {Pp Ll Aa : Type} [Fintype Pp] [Fintype Ll] [Fintype Aa] (f : Pp → ℂ) (g : Ll → ℂ)
    (h : Aa → ℂ) (c₁ c₂ : ℂ) :
    (c₁ * ∑ p, f p) * ((∑ l, g l) * (c₂ * ∑ a, h a)) = c₁ * c₂ * ∑ p, ∑ l, ∑ a, f p * (g l * h a) := by
  have e : (c₁ * ∑ p, f p) * ((∑ l, g l) * (c₂ * ∑ a, h a)) =
      c₁ * c₂ * ((∑ p, f p) * ((∑ l, g l) * ∑ a, h a)) := by ring
  rw [e, Finset.sum_mul_sum, Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

/-- A carry label is determined by its power and its start: the finish is the start shifted by twice the power. -/
theorem rowCarryLabel_eq_of_power_start {a b : RightCarryLabel period phasePeriod} (hp : a.power = b.power)
    (hs : a.start = b.start) : a = b := by
  have hf : a.finish = b.finish := by
    apply Subtype.ext
    apply Fin.ext
    have h2 : a.start.val.val ≡ 2 * a.power.val + b.finish.val.val [MOD period] := by
      rw [hs, hp]
      exact b.property
    exact (Nat.ModEq.add_left_cancel' (2 * a.power.val) (a.property.symm.trans h2)).eq_of_lt_of_lt
      a.finish.val.isLt b.finish.val.isLt
  exact Subtype.ext (Prod.ext hp (Prod.ext hs hf))

omit [Nonempty (Fin q)] in
/-- The letter `W` of the row strings is the carry of power one from its start. -/
theorem rowLetter_eq_carryFrom :
    rowLetter C divides twoPower = carryFrom divides twoPower (rowLetter C divides twoPower).start 1 :=
  rowCarryLabel_eq_of_power_start (Fin.ext rfl) rfl

omit [Nonempty (Fin q)] in
/-- **The own square of the letter `W` of the row strings** (Lemmas 14.13 and 14.21): the row `j` of `Λ` is fixed by the
block `(j, j)` of the left read of the letter and killed by the blocks `(j, i)`, `i ≠ j`. -/
theorem rowLetter_own_rowLetter (j i : Fin q) :
    rowReading C j ᵥ* passageBlock (C.packetAt DL.control (rowLetter C divides twoPower)).val.left.operator j i =
      if i = j then rowReading C i else 0 := by
  rw [rowLetter_eq_carryFrom C divides twoPower]
  exact rowLetter_own C divides twoPower _ j i

variable {C}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The placed string read** (Lemmas 14.13 and 14.21): on the pins of the stored row string of degree `k`, at the
colour
`x`, the product of the placed costates of its pads and of the placed readings of its letters `W`. -/
def rowStringPlaced (x : Fin q) :
    (k : ℕ) → (Fin (E.rowStringChain divides twoPower k).arity → Fin q ⊕ Fin q) → D.presentation.field.K
  | 0 => fun y => padCostatePlaced D DL DR C (rowLetter C divides twoPower).finish (nativeSourceOne C.large) y
  | k + 1 => fun y =>
      padCostatePlaced D DL DR C (nativeSourceOne C.large) (rowLetter C divides twoPower).start
          (fun i => y (Fin.castAdd _ i)) *
        (rowLetterPlaced (DL := DL) (C := C) (rowLetter C divides twoPower) x
            (fun i => y (Fin.natAdd _ (Fin.castAdd _ i))) *
          rowStringPlaced x k (fun i => y (Fin.natAdd _ (Fin.natAdd _ i))))

/-- **The placed string read reads the string read** (Lemmas 14.13 and 14.21): against the chart of the stored
string, up
to the power of the gauge of `Bank_R` given by the number of pads. -/
theorem rowStringPlaced_read (x : Fin q) : ∀ (k : ℕ) (y : Fin (E.rowStringChain divides twoPower k).arity → Fin q ⊕
    Fin q),
    embed (E.rowStringPlaced divides twoPower x k y) =
      ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) ^ (k + 1) *
        ∑ a, E.rowStringRead divides twoPower x k a * star ((E.rowStringChain divides twoPower k).packet.cut.chart y a)
  | 0, y => by
      rw [rowStringPlaced, padCostatePlaced_read, pad_gauge, pow_one]
      rfl
  | k + 1, y => by
      have ih := rowStringPlaced_read x k (fun i => y (Fin.natAdd _ (Fin.natAdd _ i)))
      rw [rowStringPlaced, map_mul, map_mul, padCostatePlaced_read, pad_gauge, rowLetterPlaced_read_rowLetter, ih,
        Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      rw [triple_sum_mul, pow_succ _ (k + 1)]
      change _ = _ * ∑ a : _ × (_ × _), star ((DR.rightIdentitySourcePath DL.control (C.source DL.control)
          (nativeSourceOne C.large) (rowLetter C divides twoPower).start).2.vacuum a.1 ()) *
        (rowReading C x a.2.1 * E.rowStringRead divides twoPower x k a.2.2) *
          star ((DR.rightIdentitySourcePath DL.control (C.source DL.control) (nativeSourceOne C.large)
              (rowLetter C divides twoPower).start).1.cut.chart (fun i => y (Fin.castAdd _ i)) a.1 *
            ((C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.chart
                (fun i => y (Fin.natAdd _ (Fin.castAdd _ i))) a.2.1 *
              (E.rowStringChain divides twoPower k).packet.cut.chart
                (fun i => y (Fin.natAdd _ (Fin.natAdd _ i))) a.2.2))
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      rw [mul_comm (((DR.labelGauge⁻¹ : ℂˣ) : ℂ)) (((DR.labelGauge⁻¹ : ℂˣ) : ℂ) ^ (k + 1))]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul', star_mul']
      ring

/-- **The vector of a row string in the coordinates of the table** (Lemma 14.13 mirrored, Lemma 14.21): at the colour
`x`, the placed string read compressed by the coordinates of the letters of the stored string of degree `k`. -/
def rowStringVec (k x : ℕ) (l : List ℕ) : E.K.K :=
  if h : x < q then
    ∑ y : Fin (E.rowStringChain divides twoPower k).arity → Fin q ⊕ Fin q,
      E.ι (E.rowStringPlaced divides twoPower ⟨x, h⟩ k y) *
        wordEmbed E.fine E.embed (rowStringWord D DL DR C divides twoPower k) l (List.ofFn y)
  else 0

/-- **The vector of a row string reads the costate of the string read** (Section 14): at an assignment of the
stored string, a power of the gauge of `Bank_R` times the conjugate coordinates of the string applied to the string
read. -/
theorem rowStringVec_read (k : ℕ) (x : Fin q)
    (t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower k)) :
    E.K.complexEmbedding (E.rowStringVec divides twoPower k x.val (WordAssign.toList _ t)) =
      ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) ^ (k + 1) * E.rowStringCostate divides twoPower x k t := by
  have iso := (E.rowStringChain divides twoPower k).packet.cut.isometry
  rw [rowStringVec, dite_eq_left x.isLt, map_sum]
  simp only [map_mul, E.ι_emb, (E.rowStringChain divides twoPower k).embedRead, Fin.eta,
    E.rowStringPlaced_read divides twoPower x k]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowStringCostate, Finset.mul_sum, Finset.sum_mul]
  have orth : ∀ a c, ∑ y, star ((E.rowStringChain divides twoPower k).packet.cut.chart y a) *
      (E.rowStringChain divides twoPower k).packet.cut.chart y c = if a = c then 1 else 0 := by
    intro a c
    have h := congrFun (congrFun iso a) c
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  set ch := (E.rowStringChain divides twoPower k).packet.cut.chart with hch
  set co := (E.rowStringChain divides twoPower k).coord with hco
  set R := E.rowStringRead divides twoPower x k with hR
  set G := ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) ^ (k + 1) with hG
  calc ∑ y, ∑ c, ∑ a, G * (R a * star (ch y a)) * (ch y c * star (co t c))
      = ∑ c, ∑ y, ∑ a, G * (R a * star (ch y a)) * (ch y c * star (co t c)) := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ y, G * (R a * star (ch y a)) * (ch y c * star (co t c)) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ y, G * (R a * star (ch y a)) * (ch y c * star (co t c)) := Finset.sum_comm
    _ = ∑ a, ∑ c, G * R a * star (co t c) * ∑ y, star (ch y a) * ch y c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = _ := by
        simp only [orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

/-- **The own square of the costate of a vacuum** (Section 14): the strand `A_L` crosses a pad of
`Bank_R` transparently,
so the costate of the vacuum is fixed by the diagonal blocks of the left passage and killed by the others. -/
theorem padCostate_own {a b : NativeSourceUnit period phasePeriod}
    (j i : Fin q) :
    (fun u => star ((DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).2.vacuum u ())) ᵥ*
        passageBlock (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.left.operator j i =
      if i = j then (fun u => star ((DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).2.vacuum u ()))
      else 0 := by
  let A := (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1
  let v := (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).2
  have herm := (A.left.blocks.hermitian j i).eq
  have tr := congrArg Matrix.conjTranspose (v.transparent j i)
  rw [Matrix.conjTranspose_mul, herm] at tr
  funext u
  have e := congrFun (congrFun tr ()) u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e
  simp only [Matrix.vecMul, dotProduct]
  rw [show (∑ x, star (v.vacuum x ()) * passageBlock A.left.operator j i x u) =
    ∑ x, star (v.vacuum x ()) * passageBlock A.left.operator j i x u from rfl, e]
  by_cases h : i = j
  · subst h
    simp [v]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    simp

/-- **The own square of the string read** (Lemmas 14.13 and 14.21 mirrored): the string read of degree `k` at the colour
`j` is fixed by the block `(j, j)` of the passage of `A_L` through the stored string and killed by the blocks `(j, i)`,
`i ≠ j`. -/
theorem rowString_own : ∀ (k : ℕ) (j i : Fin q),
    E.rowStringRead divides twoPower j k ᵥ*
        passageBlock (packetPassage (E.rowStringChain divides twoPower k).packet false).operator j i =
      if i = j then E.rowStringRead divides twoPower i k else 0
  | 0, j, i => padCostate_own (C := C) j i
  | k + 1, j, i => by
      change productReading (Matrix.of fun (_ : Fin q) u =>
          star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum u ()))
          (productReading (rowReading C) (fun x => E.rowStringRead divides twoPower x k)) j ᵥ*
        passageBlock (packetPassage ((orientedSegment D DL DR C (rowPad D DL DR C divides twoPower)
            false).packet.successive
          DL.control DR.control ((orientedSegment D DL DR C (carryKey D DL DR (rowLetter C divides twoPower))
            false).packet.successive DL.control DR.control
              (E.rowStringChain divides twoPower k).packet)) false).operator j i =
        if i = j then productReading (Matrix.of fun (_ : Fin q) u =>
          star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum u ()))
          (productReading (rowReading C) (fun x => E.rowStringRead divides twoPower x k)) i else 0
      rw [packetPassage_successive, packetPassage_successive]
      exact productReading_own _ _ _ _ (fun j i => padCostate_own (C := C) j i)
        (fun j i => productReading_own _ _ _ _ (fun j i => rowLetter_own_rowLetter C divides twoPower j i)
          (fun j i => rowString_own k j i) j i) j i

/-- **The matched identity of the string read** (Lemma 14.13 mirrored, Lemma 14.21): the string read at the colour
`i` is
fixed by the block `(i, i)` of the passage of `A_L` through the stored string and killed by the blocks `(k, i)`,
`k ≠ i`. -/
theorem rowString_matched (k : ℕ) (j i : Fin q) :
    E.rowStringRead divides twoPower i k ᵥ*
        passageBlock (packetPassage (E.rowStringChain divides twoPower k).packet false).operator j i =
      if j = i then E.rowStringRead divides twoPower i k else 0 := by
  have blocks := (packetPassage (E.rowStringChain divides twoPower k).packet false).blocks
  have fixed := E.rowString_own divides twoPower k i i
  rw [ite_eq_left rfl] at fixed
  conv_lhs => rw [← fixed]
  rw [Matrix.vecMul_vecMul, blocks.columnProduct i i j]
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, fixed]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Matrix.vecMul_zero]

/-- The blocks of a stored row string read in `ℂ` are the transported blocks of the passages of its packet. -/
theorem rowString_wordBlock_read (k : ℕ) (s : Bool) (j i : Fin q)
    (t' t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower k)) :
    E.K.complexEmbedding (wordBlock q (E.pass s) (rowStringWord D DL DR C divides twoPower k) j.val i.val
      (WordAssign.toList _ t') (WordAssign.toList _ t)) =
      ((E.rowStringChain divides twoPower k).coord *
        passageBlock (packetPassage (E.rowStringChain divides twoPower k).packet s).operator j i *
          (E.rowStringChain divides twoPower k).coordᴴ) t' t := by
  rw [← ((E.rowStringChain divides twoPower k).transport s).block j i, passageBlock_letterWordPassage,
    map_wordBlock E.K.complexEmbedding]
  refine wordBlock_congr_blocks (rowStringWord D DL DR C divides twoPower k)
    (fun x _ j' i' hj' hi' a b ha hb => ?_) j.val i.val i.isLt _ _
    (WordAssign.valid_toList _ t') (WordAssign.valid_toList _ t)
  exact (natBlock_passMatrix E s x j' i' a b hj' hi' ha hb).symm

/-- **The matched identity of a row string in the table** (Lemma 14.13 mirrored, Lemma 14.21), in the costate form
of the
entrance: the vector of the string at the colour `i`, read on the output index of the block `(k, i)` of the strand
`A_L`, is fixed when `k = i` and killed otherwise. -/
theorem rowStringVec_matched (deg : ℕ) (i k : Fin q) (y' : List ℕ)
    (valid : Valid E.dim (rowStringWord D DL DR C divides twoPower deg) y') :
    sumOver E.dim (rowStringWord D DL DR C divides twoPower deg) (fun y =>
        E.rowStringVec divides twoPower deg i.val y *
          wordBlock q (E.pass false) (rowStringWord D DL DR C divides twoPower deg) k.val i.val y y') =
      if k = i then E.rowStringVec divides twoPower deg i.val y' else 0 := by
  obtain ⟨t', rfl⟩ := exists_wordAssign_of_valid valid
  apply E.K.complexEmbedding_injective
  rw [map_sumOver E.K.complexEmbedding, sumOver_eq_sum_wordAssign]
  simp only [map_mul, E.rowStringVec_read divides twoPower deg i,
      E.rowString_wordBlock_read divides twoPower deg false k i]
  have m := E.rowString_matched divides twoPower deg k i
  have iso : (E.rowStringChain divides twoPower deg).coordᴴ * (E.rowStringChain divides twoPower deg).coord = 1 :=
    ((E.rowStringChain divides twoPower deg).transport true).iso
  set Y := E.rowStringChain divides twoPower deg
  set P := passageBlock (packetPassage Y.packet false).operator k i
  set g : ℂ := ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) ^ (deg + 1)
  have hv : (fun t => E.rowStringCostate divides twoPower i deg t) =
      E.rowStringRead divides twoPower i deg ᵥ* Y.coordᴴ := by
    funext t
    simp only [rowStringCostate, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have core : ∑ t, g * E.rowStringCostate divides twoPower i deg t * (Y.coord * P * Y.coordᴴ) t t' =
      g * ((E.rowStringRead divides twoPower i deg ᵥ* P) ᵥ* Y.coordᴴ) t' := by
    have vm : ∑ t, E.rowStringCostate divides twoPower i deg t * (Y.coord * P * Y.coordᴴ) t t' =
        ((fun t => E.rowStringCostate divides twoPower i deg t) ᵥ* (Y.coord * P * Y.coordᴴ)) t' := rfl
    rw [show ∑ t, g * E.rowStringCostate divides twoPower i deg t * (Y.coord * P * Y.coordᴴ) t t' =
      g * ∑ t, E.rowStringCostate divides twoPower i deg t * (Y.coord * P * Y.coordᴴ) t t' by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring, vm, hv, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul, ← Matrix.vecMul_vecMul]
  rw [core, m]
  split_ifs with h
  · rw [E.rowStringVec_read divides twoPower deg i]
    simp only [rowStringCostate, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · simp

end EvenTableLetters

end SymPlGH.Record.Direct
