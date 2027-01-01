module

public import SymPlGH.Even.Direct.BankLetterCoordinates
public import SymPlGH.Even.Direct.Even.EvenReplayEntries
public import SymPlGH.Even.Direct.Table.TableBankDecoders
public import SymPlGH.Even.Direct.Table.TableTransportVacuum

/-!
# The cable of the crossing maps a bank current into itself

Lemma 14.13 (the opposite passage of a current is the restriction of
the cable of the crossing through `End(A_s)`, which maps `A_t ⊗ M` onto `M ⊗ A_t`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix Kronecker


section Generic

variable {K : Type} [Field K] [StarRing K] {q : ℕ}

/-- The cable `X ↦ Σ_l s_(l j) X s_(l i)` of a crossing with entries `cr`, at the matrix entry `(u, v)`. -/
def crossingCable (cr : ℕ → ℕ → ℕ → ℕ → K) (j i : ℕ) (Y : Fin q → Fin q → K) (u v : Fin q) : K :=
  ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q, cr u.val l.val j u'.val * Y u' v' * cr v'.val l.val i v.val

/-- **A cable sliding through the chart of a current maps the current into itself** (Lemma 14.13): if the block
`(i, j)` of the cable of the crossing `X` slides through the isometric chart `Jc`, and the coordinates `coord`
of a letter are read from `Jc Bᴴ` (`B` an isometry), then the cable of every coordinate is the sum of its
components along the coordinates. -/
theorem crossingCable_preserves (φ : K →+* ℂ) (inj : Function.Injective φ) (starφ : ∀ z, φ (star z) = star (φ z))
    {d : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (Jc : Matrix (Fin q × Fin q) A ℂ) (jIso : Jcᴴ * Jc = 1) (B : Matrix S A ℂ) (bIso : Bᴴ * B = 1)
    (e : Fin d ≃ S) (coord : ℕ → Fin q → Fin q → K)
    (read : ∀ (a : Fin d) u v, φ (coord a.val u v) = (Jc * Bᴴ) (u, v) (e a))
    (X : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (cr : ℕ → ℕ → ℕ → ℕ → K)
    (crRead : ∀ f c y x : Fin q, φ (cr f.val c.val y.val x.val) = X (f, c) (y, x))
    (Rb : Matrix A A ℂ) (j i : Fin q) (slide : passageBlock (mixedProbePassage X X) i j * Jc = Jc * Rb)
    (t : Fin d) (a b : Fin q) :
    ∑ t' : Fin d, coord t'.val a b * (∑ u : Fin q, ∑ v : Fin q, star (coord t'.val u v) *
        crossingCable cr j.val i.val (coord t.val) u v) = crossingCable cr j.val i.val (coord t.val) a b := by
  apply inj
  set Tm := Jc * Bᴴ
  set Sb := passageBlock (mixedProbePassage X X) i j
  have key : Tm * Tmᴴ * (Sb * Tm) = Sb * Tm := by
    have e1 : Tm * Tmᴴ = Jc * Jcᴴ := by
      simp only [Tm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Bᴴ B, bIso, Matrix.one_mul]
    have e2 : Sb * Tm = Jc * Rb * Bᴴ := by
      simp only [Tm, ← Matrix.mul_assoc, slide]
    rw [e1, e2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jcᴴ Jc, jIso, Matrix.one_mul]
  have hc : ∀ u v, φ (crossingCable cr j.val i.val (coord t.val) u v) = (Sb * Tm) (u, v) (e t) := by
    intro u v
    simp only [crossingCable, map_sum, map_mul, crRead, read, Matrix.mul_apply, Fintype.sum_prod_type, Sb,
      passageBlock, mixedProbePassage_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have ent := congrFun (congrFun key (a, b)) (e t)
  have tt : ∀ x, (Tm * Tmᴴ) (a, b) x = ∑ s, Tm (a, b) s * star (Tm x s) := fun x => by
    simp [Matrix.mul_apply]
  rw [Matrix.mul_apply] at ent
  simp only [tt, Finset.sum_mul] at ent
  rw [hc, ← ent]
  simp only [map_sum, map_mul, starφ, read, hc, Fintype.sum_prod_type, Finset.mul_sum]
  conv_rhs => enter [2, x]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← e.sum_comp (fun s => ∑ x : Fin q, ∑ y : Fin q, Tm (a, b) s * star (Tm (x, y) s) * (Sb * Tm) (x, y) (e t))]
  refine Finset.sum_congr rfl fun t' _ => ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The cable slides through the chart of a current of `Bank_L`** (Lemma 14.13). -/
theorem bankCableSlideL (M : TableBank DL DR false) (z y : Fin q) :
    passageBlock (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)
        (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)) z y *
      L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root =
    L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root *
      passageBlock (restrictProbePassage (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root)
        (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix)
        (checkerboardSourceCrossing (C.source DL.control (nativeSourceOne C.large)).matrix))) z y := by
  let Ms := (show DL.Label from M).selected
  let a := C.source DL.control (nativeSourceOne C.large)
  have jIso := L.carriedAtomProbeChart_isometry Ms.representative Ms.iso Ms.coiso DL.root
  exact (L.checkerboard_mixed_source_restriction DL.control a.hadamard a.hadamard DL.finiteHost
    (leftKrausFactor Ms.representative (L.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos Ms.channel
    (L.carriedCurrent_absorption Ms.representative) _ jIso
    (L.carriedCurrent_fullRank DL.root Ms.representative Ms.iso Ms.coiso).2
    a.placed a.placed DR.control.wire Ms.projector a.scale a.scale DR.control.wireScale Ms.projectorScale
    a.read a.read (MarkedCheckerboardWrapper.table_map_encoderControlWire DR.control) Ms.projectorRead).1 z y

/-- **The cable slides through the chart of a current of `Bank_R`** (Lemma 14.13, the mirror with the inverse
crossing). -/
theorem bankCableSlideR (M : TableBank DL DR true) (z y : Fin q) :
    passageBlock (mixedProbePassage
        (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)
        (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)) z y *
      T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root =
    T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root *
      passageBlock (restrictProbePassage (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root)
        (mixedProbePassage
          (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)
          (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)))
        z y := by
  let Ms := (show DR.Label from M).selected
  let a := (C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control
  have jIso := T.carriedAtomProbeChart_isometry Ms.representative Ms.iso Ms.coiso DR.root
  exact (T.checkerboard_mixed_source_restriction DR.control a.hadamard a.hadamard DR.finiteHost
    (leftKrausFactor Ms.representative (T.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos Ms.channel
    (T.carriedCurrent_absorption Ms.representative) _ jIso
    (T.carriedCurrent_fullRank DR.root Ms.representative Ms.iso Ms.coiso).2
    a.placed a.placed DL.control.wire Ms.projector a.scale a.scale DL.control.wireScale Ms.projectorScale
    a.read a.read (MarkedCheckerboardWrapper.table_map_encoderControlWire DL.control) Ms.projectorRead).1 z y

/-- The entries of the crossing whose cable carries the opposite passage of a current of the bank of the shore `s`:
`s_1` for `Bank_L`, the inverse crossing for `Bank_R` (Lemma 14.13). -/
def bankCrossing : Bool → ℕ → ℕ → ℕ → ℕ → E.K.K
  | false => crossingEntry E.H
  | true => fun f c y x => star (crossingEntry E.H y x f c)

/-- **The opposite blocks of a bank letter are the compressed cable** (Lemma 14.13): `h_(i j)(a', a) =
⟨M_(a'), Σ_l s_(l j) M_a s_(l i)⟩` for the passage of the opposite strand. -/
theorem bankOpposite_cable (s : Bool) (M : TableBank DL DR s) (i j t' t : ℕ) (hi : i < q) (hj : j < q)
    (ht' : t' < E.dim (E.bankN s M)) (ht : t < E.dim (E.bankN s M)) :
    E.pass (!s) (E.bankN s M, false) i j t' t =
      ∑ u : Fin q, ∑ v : Fin q, star (E.bankCoord s M t' u v) *
        crossingCable (E.bankCrossing s) j i (E.bankCoord s M t) u v := by
  cases s
  · rw [Bool.not_false, E.bankOppositeBlockL M i j t' t hi hj ht' ht]; rfl
  · rw [Bool.not_true, E.bankOppositeBlockR M i j t' t hi hj ht' ht]; rfl

/-- **The cable of the crossing maps a bank current into itself** (Lemma 14.13): the cable of every coordinate `M_t` of
the letter of a current of the bank of the shore `s` is the sum of its components along the coordinates, read
through the opposite blocks of the letter. -/
theorem bankCoord_cable (s : Bool) (M : TableBank DL DR s) (t : ℕ) (ht : t < E.dim (E.bankN s M)) (j i : ℕ)
    (hj : j < q) (hi : i < q) (a b : Fin q) :
    ∑ t' : Fin (E.dim (E.bankN s M)), E.bankCoord s M t'.val a b * E.pass (!s) (E.bankN s M, false) i j t'.val t =
      crossingCable (E.bankCrossing s) j i (E.bankCoord s M t) a b := by
  rw [Finset.sum_congr rfl fun t' _ => by rw [E.bankOpposite_cable s M i j t'.val t hi hj t'.isLt ht]]
  cases s
  · exact crossingCable_preserves E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb _
      (L.carriedAtomProbeChart_isometry _ (show DL.Label from M).selected.iso (show DL.Label from M).selected.coiso
        DL.root) (E.bankBL M) (E.bankBL_iso M) (E.coordEquiv (bankKey DL DR false M)) (E.bankCoordL M)
      (fun a u v => E.bankCoordL_read M a u v) _ (crossingEntry E.H)
      (fun f c y x => unitCrossing_map D DL DR C E.ι E.star_emb E.ι_emb (nativeSourceOne C.large) f c y x) _
      ⟨j, hj⟩ ⟨i, hi⟩ (bankCableSlideL (C := C) M ⟨i, hi⟩ ⟨j, hj⟩) ⟨t, ht⟩ a b
  · exact crossingCable_preserves E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb _
      (T.carriedAtomProbeChart_isometry _ (show DR.Label from M).selected.iso (show DR.Label from M).selected.coiso
        DR.root) (E.bankBR M) (E.bankBR_iso M) (E.coordEquiv (bankKey DL DR true M)) (E.bankCoordR M)
      (fun a u v => E.bankCoordR_read M a u v) _ (fun f c y x => star (crossingEntry E.H y x f c))
      (fun f c y x => E.mirrorCrossing_map f c y x) _
      ⟨j, hj⟩ ⟨i, hi⟩ (bankCableSlideR (C := C) M ⟨i, hi⟩ ⟨j, hj⟩) ⟨t, ht⟩ a b

end EvenTableLetters

end SymPlGH.Record.Direct
