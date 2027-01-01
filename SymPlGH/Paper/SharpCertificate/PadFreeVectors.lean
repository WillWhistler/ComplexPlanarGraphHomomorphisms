module

public import SymPlGH.Paper.SharpCertificate.PadCostates

/-!
# The vectors of the strings without their closing pads

The vector of a stored row string, at every colour, is a product over the letters of the string; its last factor is
the costate of the closing pad `N_R[1 → 1]`, the same for every degree and every colour. The vector of a column string
(the dual of a padded carry) is likewise a product whose first factor, at the flagged closing pad `N_L[1 → 1]`, does
not depend on the degree or the colour. So each vector is the vector of the string without its closing pad times a
fixed vector of the pad (`rowStringVec_split`, `columnVec_split`). The pads are crossed transparently by the strands,
so the vectors without the pad are again matched (`rowVecFree_matched`, `columnVecFree_matched`).

* `rank_one_cross`: a family read as a product with one fixed factor is of rank one in that slot.
* `rowFreeWord`, `rowStringWord_eq_free`, `EvenTableLetters.rowVecFree`, `rowPadVec`, `rowStringVec_split`.
* `columnFreeWord`, `columnWord_eq_free`, `EvenTableLetters.columnVecFree`, `columnPadVec`, `columnVec_split`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

/-- **A family read as a product with one fixed factor is of rank one in that slot**: if every value `V i l p` reads
in `ℂ` as `G i l * h p`, then `V i l p * V i₀ l₀ p₀ = V i l p₀ * V i₀ l₀ p`. -/
theorem rank_one_cross {I K : Type} [Field K] (emb : K →+* ℂ) (V : I → List ℕ → ℕ → K) (G : I → List ℕ → ℂ)
    (h : ℕ → ℂ) (ok : I → List ℕ → ℕ → Prop) (read : ∀ i l p, ok i l p → emb (V i l p) = G i l * h p)
    {i i₀ : I} {l l₀ : List ℕ} {p p₀ : ℕ} (h1 : ok i l p) (h2 : ok i l p₀) (h3 : ok i₀ l₀ p) (h4 : ok i₀ l₀ p₀) :
    V i l p * V i₀ l₀ p₀ = V i l p₀ * V i₀ l₀ p := by
  apply emb.injective
  simp only [map_mul, read _ _ _ h1, read _ _ _ h2, read _ _ _ h3, read _ _ _ h4]
  ring

/-- A conjugate Kronecker coordinate of three factors against a product vector. -/
theorem kron3_sum {A B Z TA TB TZ : Type} [Fintype A] [Fintype B] [Fintype Z] (Ta : Matrix TA A ℂ)
    (Tb : Matrix TB B ℂ) (Tz : Matrix TZ Z ℂ) (fa : A → ℂ) (fb : B → ℂ) (fz : Z → ℂ) (a : TA) (b : TB) (t : TZ) :
    ∑ w : A × (B × Z), star ((Ta ⊗ₖ (Tb ⊗ₖ Tz)) (a, (b, t)) w) * (fa w.1 * (fb w.2.1 * fz w.2.2)) =
      (∑ u, star (Ta a u) * fa u) * ((∑ l, star (Tb b l) * fb l) * ∑ z, star (Tz t z) * fz z) := by
  calc ∑ w : A × (B × Z), star ((Ta ⊗ₖ (Tb ⊗ₖ Tz)) (a, (b, t)) w) * (fa w.1 * (fb w.2.1 * fz w.2.2))
      = ∑ w : A × (B × Z), (star (Ta a w.1) * fa w.1) *
          ((star (Tb b w.2.1) * fb w.2.1) * (star (Tz t w.2.2) * fz w.2.2)) :=
        Finset.sum_congr rfl fun w _ => by
          simp only [Matrix.kroneckerMap_apply, star_mul']
          ring
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]

/-- The block of a word of one letter is the block of the letter. -/
theorem wordBlock_singleLetter_eq {K : Type} [CommRing K] (n : ℕ) (hb : Blocks K) (x : Letter) (j i a' a : ℕ) (hj : j
    < n) :
    wordBlock n hb [x] j i [a'] [a] = hb x j i a' a := by
  simp only [wordBlock]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro k _ hk
    have : j ≠ k.val := fun e => hk (Fin.ext e.symm)
    simp [this]
  · simp

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T) (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

/-- The closing pad `N_R[1 → 1]` of the row strings as a letter. -/
abbrev rowPadLetter : Letter := (tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), false)

/-- **The row string of degree `j` without its closing pad**: `j` times the pad `N_R[1 → 3]` and the letter `W`. -/
def rowFreeWord : ℕ → Word
  | 0 => []
  | j + 1 => (tableLetterIndex D DL DR (rowPad D DL DR C divides twoPower), false) ::
      (tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower)), false) :: rowFreeWord j

theorem rowStringWord_eq_free : ∀ j, rowStringWord D DL DR C divides twoPower j =
    rowFreeWord D DL DR C divides twoPower j ++ [rowPadLetter D DL DR C divides twoPower]
  | 0 => rfl
  | j + 1 => by
      change _ :: _ :: rowStringWord D DL DR C divides twoPower j =
        _ :: _ :: (rowFreeWord D DL DR C divides twoPower j ++ _)
      rw [rowStringWord_eq_free j]

theorem rowFreeWord_length : ∀ j, (rowFreeWord D DL DR C divides twoPower j).length = 2 * j
  | 0 => rfl
  | j + 1 => by
      simp only [rowFreeWord, List.length_cons, rowFreeWord_length j]
      ring

variable {D DL DR C}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "πR" => rowPadLetter D DL DR C divides twoPower
local notation "UR" => rowFreeWord D DL DR C divides twoPower

/-- The row string read of degree `k + 1` at an assignment `(a, b, t)`. -/
theorem rowStringCostate_succ (x : Fin q) (k : ℕ)
    (a : Fin (E.dim (tableLetterIndex D DL DR (rowPad D DL DR C divides twoPower))))
    (b : Fin (E.dim (tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower)))))
    (t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower k)) :
    E.rowStringCostate divides twoPower x (k + 1) (a, (b, t)) =
      (∑ u, star (E.orientedCoord (rowPad D DL DR C divides twoPower) false a u) *
          star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum u ())) *
        ((∑ l, star (E.orientedCoord (carryKey D DL DR (rowLetter C divides twoPower)) false b l) *
            rowReading C x l) * E.rowStringCostate divides twoPower x k t) := by
  have hcoord : (E.rowStringChain divides twoPower (k + 1)).coord =
      E.orientedCoord (rowPad D DL DR C divides twoPower) false ⊗ₖ
        (E.orientedCoord (carryKey D DL DR (rowLetter C divides twoPower)) false ⊗ₖ
          (E.rowStringChain divides twoPower k).coord) := rfl
  have hread : E.rowStringRead divides twoPower x (k + 1) = fun w =>
      star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum w.1 ()) *
        (rowReading C x w.2.1 * E.rowStringRead divides twoPower x k w.2.2) := rfl
  rw [rowStringCostate, rowStringCostate, hcoord, hread]
  exact kron3_sum (A := (entranceTableSegment D DL DR C (rowPad D DL DR C divides twoPower)).Index)
    (B := (entranceTableSegment D DL DR C (carryKey D DL DR (rowLetter C divides twoPower))).Index)
    (Z := (E.rowStringChain divides twoPower k).Index)
    (TA := Fin (E.dim (tableLetterIndex D DL DR (rowPad D DL DR C divides twoPower))))
    (TB := Fin (E.dim (tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower)))))
    (TZ := WordAssign E.dim (rowStringWord D DL DR C divides twoPower k))
    (E.orientedCoord (rowPad D DL DR C divides twoPower) false)
    (E.orientedCoord (carryKey D DL DR (rowLetter C divides twoPower)) false)
    (E.rowStringChain divides twoPower k).coord
    (fun u => star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum u ()))
    (rowReading C x) (E.rowStringRead divides twoPower x k) a b t

/-- The first factor of the row string read: the pad `N_R[1 → 3]` against its vacuum. -/
def rowFirstFactor (a : ℕ) : ℂ :=
  if h : a < E.dim (tableLetterIndex D DL DR (rowPad D DL DR C divides twoPower)) then
    ∑ u, star (E.orientedCoord (rowPad D DL DR C divides twoPower) false ⟨a, h⟩ u) *
      star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum u ())
  else 0

/-- The second factor of the row string read: the letter `W` against the reading of the colour. -/
def rowLetterFactor (x : Fin q) (b : ℕ) : ℂ :=
  if h : b < E.dim (tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower))) then
    ∑ l, star (E.orientedCoord (carryKey D DL DR (rowLetter C divides twoPower)) false ⟨b, h⟩ l) * rowReading C x l
  else 0

/-- The row string read without its closing pad. -/
def rowFreeRead (x : Fin q) : ℕ → List ℕ → ℂ
  | 0, _ => 1
  | k + 1, a :: b :: l => E.rowFirstFactor divides twoPower a * (E.rowLetterFactor divides twoPower x b *
      rowFreeRead x k l)
  | _ + 1, _ => 0

/-- The closing factor of the row string read: the costate of the closing pad. -/
def rowPadRead (p : ℕ) : ℂ :=
  if h : p < E.dim (πR).1 then
    E.rowStringCostate divides twoPower (Classical.arbitrary (Fin q)) 0 (⟨p, h⟩, ())
  else 0

theorem toList_ne_nil_rowString (k : ℕ) (t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower k)) :
    WordAssign.toList _ t ≠ [] := by
  intro h
  have := WordAssign.length_toList _ t
  rw [h, rowStringWord_eq_free] at this
  simp at this

/-- **The row string read splits off its closing pad.** -/
theorem rowStringCostate_split (x : Fin q) :
    ∀ (k : ℕ) (t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower k))
    (l : List ℕ) (p : ℕ), WordAssign.toList _ t = l ++ [p] →
    E.rowStringCostate divides twoPower x k t = E.rowFreeRead divides twoPower x k l * E.rowPadRead divides twoPower p
  | 0, ⟨p', ()⟩, l, p, h => by
      change [p'.val] = l ++ [p] at h
      rcases l with _ | ⟨c, l⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at h
        subst h
        simp only [rowFreeRead, one_mul, rowPadRead, dite_eq_left p'.isLt]
        rfl
      · simp at h
  | k + 1, ⟨a, ⟨b, t⟩⟩, l, p, h => by
      change a.val :: b.val :: WordAssign.toList _ t = l ++ [p] at h
      have ne := E.toList_ne_nil_rowString divides twoPower k t
      rcases l with _ | ⟨c, _ | ⟨e, l⟩⟩
      · simp at h
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact absurd h.2.2 ne
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, h⟩ := h
        rw [rowStringCostate_succ, rowStringCostate_split x k t l p h]
        simp only [rowFreeRead, rowFirstFactor, rowLetterFactor, dite_eq_left a.isLt, dite_eq_left b.isLt]
        ring

omit [Nonempty (Fin q)] in
theorem valid_append_single {dim : ℕ → ℕ} {U : Word} {x : Letter} {l : List ℕ} {p : ℕ}
    (h : Valid dim (U ++ [x]) (l ++ [p])) : Valid dim U l ∧ p < dim x.1 := by
  have hlen : l.length = U.length := by
    have := List.Forall₂.length_eq h
    simp only [List.length_append, List.length_singleton] at this
    omega
  have h1 := Valid.take_append h
  have h2 := Valid.drop_append h
  rw [List.take_left' hlen] at h1
  rw [List.drop_left' hlen] at h2
  refine ⟨h1, ?_⟩
  cases h2 with
  | cons hp _ => exact hp

/-- The vector of the closing pad of the row strings read through its coordinates. -/
theorem rowPadRead_eq (p : Fin (E.dim (πR).1)) :
    E.rowPadRead divides twoPower p.val =
      star (∑ b, (E.padChainR divides twoPower).coord (p, ()) b *
        (padLastR D DL DR C (rowLetter C divides twoPower)).vacuum b ()) := by
  simp only [rowPadRead, dite_eq_left p.isLt, rowStringCostate, rowStringRead, star_sum, star_mul']

/-- The row string vector, read through the string read without the closing pad and the closing factor. -/
theorem rowStringVec_read_split (k : ℕ) (x : Fin q) (l : List ℕ) (p : ℕ)
    (hv : Valid E.dim (rowStringWord D DL DR C divides twoPower k) (l ++ [p])) :
    E.K.complexEmbedding (E.rowStringVec divides twoPower k x.val (l ++ [p])) =
      (((DR.labelGauge⁻¹ : ℂˣ) : ℂ) ^ (k + 1) * E.rowFreeRead divides twoPower x k l) *
        E.rowPadRead divides twoPower p := by
  obtain ⟨t, ht⟩ := exists_wordAssign_of_valid hv
  rw [← ht, E.rowStringVec_read divides twoPower k x t, E.rowStringCostate_split divides twoPower x k t l p ht]
  ring

theorem rowStringVec_zero_colour (x y : Fin q) (l : List ℕ) :
    E.rowStringVec divides twoPower 0 x.val l = E.rowStringVec divides twoPower 0 y.val l := by
  simp only [rowStringVec, dite_eq_left x.isLt, dite_eq_left y.isLt]
  rfl

theorem exists_rowPad_ne_zero : ∃ p : Fin (E.dim (πR).1),
    E.rowPadRead divides twoPower p.val ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_coord_vacuum_ne_zero (E.padChainR divides twoPower).coord
    ((E.padChainR divides twoPower).transport true).iso _ (padLastR D DL DR C (rowLetter C divides twoPower)).norm
  exact ⟨p, by rw [E.rowPadRead_eq]; exact fun h => hp (star_eq_zero.mp h)⟩

/-- A point of the closing pad where its vector does not vanish. -/
def rowPadPoint : Fin (E.dim (πR).1) :=
  Classical.choose (E.exists_rowPad_ne_zero divides twoPower)

local notation "p₀R" => EvenTableLetters.rowPadPoint divides twoPower E

/-- **The vector of the closing pad of the row strings** in the table: the row string vector of degree zero. -/
def rowPadVec (p : ℕ) : E.K.K := E.rowStringVec divides twoPower 0 (Classical.arbitrary (Fin q)).val [p]

theorem rowPadVec_read (p : ℕ) (hp : p < E.dim (πR).1) :
    E.K.complexEmbedding (E.rowPadVec divides twoPower p) =
      ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) * E.rowPadRead divides twoPower p := by
  have h := E.rowStringVec_read_split divides twoPower 0 (Classical.arbitrary (Fin q)) [] p
    (List.Forall₂.cons hp List.Forall₂.nil)
  rw [rowPadVec, List.nil_append] at *
  rw [h]
  simp [rowFreeRead]

theorem rowPadVec_point_ne_zero : E.rowPadVec divides twoPower (p₀R).val ≠ 0 := by
  intro h
  have r := E.rowPadVec_read divides twoPower _ (p₀R).isLt
  rw [h, map_zero] at r
  exact Classical.choose_spec (E.exists_rowPad_ne_zero divides twoPower)
    ((mul_eq_zero.mp r.symm).resolve_left (Units.ne_zero _))

/-- **The vector of the row string of degree `k` without its closing pad.** -/
def rowVecFree (k x : ℕ) (l : List ℕ) : E.K.K :=
  E.rowStringVec divides twoPower k x (l ++ [(p₀R).val]) /
    E.rowPadVec divides twoPower (p₀R).val

/-- **The row string vector is the vector without the closing pad times the vector of the pad.** -/
theorem rowStringVec_split (k x : ℕ) (l : List ℕ) (p : ℕ)
    (hv : Valid E.dim (rowStringWord D DL DR C divides twoPower k) (l ++ [p])) :
    E.rowStringVec divides twoPower k x (l ++ [p]) =
      E.rowVecFree divides twoPower k x l * E.rowPadVec divides twoPower p := by
  have ne := E.rowPadVec_point_ne_zero divides twoPower
  by_cases hx : x < q
  · have hv' := hv
    rw [rowStringWord_eq_free] at hv'
    obtain ⟨hl, hp⟩ := valid_append_single hv'
    have okf : ∀ (k : ℕ) (l : List ℕ) (p : ℕ), Valid E.dim (rowFreeWord D DL DR C divides twoPower k) l →
        p < E.dim (πR).1 →
        Valid E.dim (rowStringWord D DL DR C divides twoPower k) (l ++ [p]) := fun k l p hl hp => by
      rw [rowStringWord_eq_free]
      exact List.rel_append hl (List.Forall₂.cons hp List.Forall₂.nil)
    have cross := rank_one_cross E.K.complexEmbedding
      (fun (i : ℕ × Fin q) l p => E.rowStringVec divides twoPower i.1 i.2.val (l ++ [p]))
      (fun i l => ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) ^ (i.1 + 1) * E.rowFreeRead divides twoPower i.2 i.1 l)
      (E.rowPadRead divides twoPower)
      (fun i l p => Valid E.dim (rowStringWord D DL DR C divides twoPower i.1) (l ++ [p]))
      (fun i l p h => E.rowStringVec_read_split divides twoPower i.1 i.2 l p h)
      (i := (k, ⟨x, hx⟩)) (i₀ := (0, Classical.arbitrary (Fin q))) (l₀ := [])
      (p₀ := (p₀R).val) hv (okf k l _ hl (p₀R).isLt)
      (okf 0 [] p List.Forall₂.nil hp) (okf 0 [] _ List.Forall₂.nil (p₀R).isLt)
    simp only [List.nil_append] at cross
    rw [rowVecFree, div_mul_eq_mul_div, eq_div_iff ne]
    exact cross
  · simp only [rowVecFree, rowStringVec, dite_eq_right hx, zero_div, zero_mul]

/-- **The closing pad of the row strings is transparent** for the strand `A_L`, in the coordinates of the table. -/
theorem rowPadVec_transparent (k m : Fin q) (p' : ℕ) (hp' : p' < E.dim (πR).1) :
    ∑ p : Fin (E.dim (πR).1), E.rowPadVec divides twoPower p.val *
        wordBlock q (E.pass false) [πR] k.val m.val [p.val] [p'] =
      if k = m then E.rowPadVec divides twoPower p' else 0 := by
  have h := E.rowStringVec_matched divides twoPower 0 m k [p'] (List.Forall₂.cons hp' List.Forall₂.nil)
  simp only [E.rowStringVec_zero_colour divides twoPower m (Classical.arbitrary (Fin q))] at h
  exact h

/-- **The row vectors without the closing pad are matched** (Lemma 14.13 mirrored, Lemma 14.15). -/
theorem rowVecFree_matched (deg : ℕ) (i k : Fin q) (y' : List ℕ)
    (valid : Valid E.dim (UR deg) y') :
    sumOver E.dim (UR deg) (fun y =>
        E.rowVecFree divides twoPower deg i.val y *
          wordBlock q (E.pass false) (UR deg) k.val i.val y y') =
      if k = i then E.rowVecFree divides twoPower deg i.val y' else 0 := by
  have ne := E.rowPadVec_point_ne_zero divides twoPower
  have full : ∀ l (p : ℕ), Valid E.dim (UR deg) l → p < E.dim (πR).1 →
      Valid E.dim (rowStringWord D DL DR C divides twoPower deg) (l ++ [p]) := fun l p hl hp => by
    rw [rowStringWord_eq_free]
    exact List.rel_append hl (List.Forall₂.cons hp List.Forall₂.nil)
  have old := E.rowStringVec_matched divides twoPower deg i k (y' ++ [(p₀R).val]) (full y' _ valid (p₀R).isLt)
  rw [E.rowStringVec_split divides twoPower deg i.val y' (p₀R).val (full y' _ valid (p₀R).isLt)] at old
  rw [rowStringWord_eq_free, sumOver_append_word] at old
  have inner : ∀ y, Valid E.dim (UR deg) y →
      sumOver E.dim [πR] (fun y₂ => E.rowStringVec divides twoPower deg i.val (y ++ y₂) *
        wordBlock q (E.pass false) ((UR deg) ++ [πR]) k.val i.val (y ++ y₂) (y' ++ [(p₀R).val])) =
      E.rowVecFree divides twoPower deg i.val y * wordBlock q (E.pass false) (UR deg) k.val i.val y y' *
        E.rowPadVec divides twoPower (p₀R).val := by
    intro y hy
    have hl : y.length = (UR deg).length := (List.Forall₂.length_eq hy).symm
    have hl' : y'.length = (UR deg).length := (List.Forall₂.length_eq valid).symm
    change ∑ p : Fin (E.dim (πR).1), E.rowStringVec divides twoPower deg i.val (y ++ [p.val]) *
        wordBlock q (E.pass false) ((UR deg) ++ [πR]) k.val i.val (y ++ [p.val]) (y' ++ [(p₀R).val]) = _
    calc ∑ p : Fin (E.dim (πR).1), E.rowStringVec divides twoPower deg i.val (y ++ [p.val]) *
          wordBlock q (E.pass false) ((UR deg) ++ [πR]) k.val i.val (y ++ [p.val]) (y' ++ [(p₀R).val])
        = ∑ p : Fin (E.dim (πR).1), ∑ m : Fin q, E.rowVecFree divides twoPower deg i.val y *
            wordBlock q (E.pass false) (UR deg) m.val i.val y y' *
              (E.rowPadVec divides twoPower p.val *
                wordBlock q (E.pass false) [πR] k.val m.val [p.val] [(p₀R).val]) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [E.rowStringVec_split divides twoPower deg i.val y p.val (full y _ hy p.isLt),
            wordBlock_append q (E.pass false) [πR] k.val [p.val] [(p₀R).val] (UR deg) i.val y y' i.isLt hl hl',
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m : Fin q, E.rowVecFree divides twoPower deg i.val y *
            wordBlock q (E.pass false) (UR deg) m.val i.val y y' *
              ∑ p : Fin (E.dim (πR).1), E.rowPadVec divides twoPower p.val *
                wordBlock q (E.pass false) [πR] k.val m.val [p.val] [(p₀R).val] := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by
          simp only [E.rowPadVec_transparent divides twoPower k _ (p₀R).val (p₀R).isLt, mul_ite, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sumOver_congr E.dim (UR deg) inner] at old
  rw [sumOver_mul_right] at old
  by_cases hk : k = i
  · rw [ite_eq_left hk] at old ⊢
    exact mul_right_cancel₀ ne old
  · rw [ite_eq_right hk] at old ⊢
    exact (mul_eq_zero.mp old).resolve_right ne

end EvenTableLetters

end SymPlGH.Record.Direct
