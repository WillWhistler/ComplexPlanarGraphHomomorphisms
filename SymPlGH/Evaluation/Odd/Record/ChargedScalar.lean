module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputs

/-!
# The charged datum read with no reference, and the odd record inputs on it

See Section 15.

The value of a closed expression over a record datum depends only on its coupons, cups and caps. The charged datum of
charged data on a resolved frame, read with the one-point reference (`ResolvedChargedData.scalarBase`: the reference
`ℂ` with one sort of one slot, every letter passed literally and read by the identity), keeps the letters, the
coupons, the cups, the caps and the duality of the charged datum, and satisfies the laws of the record datum
(`scalarBase_laws`). Its expansion table is that of the charged datum (`scalarTable`), so the record compilation along
every plane tree program exists over it (`ResolvedChargedData.toInputs`, the inputs of Theorem 15.1 on the charged
datum); the compiled expressions are those of the charged datum, with the same values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- The literal passage of the one-point reference through a letter. -/
def literalPass (R : RecordDatum L) (a : Fin R.letters) :
    Matrix (Fin (R.letterDim a) × Fin 1) (Fin 1 × Fin (R.letterDim a)) L.K :=
  Matrix.of fun p q => if p.1 = q.2 then 1 else 0

/-- **A datum read with the one-point reference**: the letters, the coupons, the cups, the caps, the duality and the
conjugation of `R`, over the reference `L` with one sort of one slot, every letter passed literally and read by the
identity, rooted and read at the unit. -/
abbrev scalarOf (R : RecordDatum L) : RecordDatum L where
  sorts := Unit
  slots _ := 1
  rdim := 1
  mul := fun _ _ => 1
  unit := fun _ => 1
  slotAction := fun _ => 1
  letters := R.letters
  letterDim := R.letterDim
  dual := R.dual
  letterSort := fun _ => ()
  passage := R.literalPass
  reader := fun _ _ => 1
  coupons := R.coupons
  couponIn := R.couponIn
  couponOut := R.couponOut
  coupon := R.coupon
  cup := R.cup
  cap := R.cap
  root := fun _ => 1
  reading := fun _ => 1
  conj := R.conj

variable (R : RecordDatum L)

/-- Any two elements of `Fin 1` are equal. -/
theorem fin_one_eq (i j : Fin 1) : i = j := Subsingleton.elim i j

/-- The literal passage through a word of the datum read with the one-point reference. -/
theorem scalarOf_wordC : ∀ (w : List (Fin R.letters)) (p : WordIdx R.letterDim w) (r r' : Fin 1)
    (x : WordIdx R.letterDim w), wordC R.literalPass w (p, r) (r', x) = if p = x then 1 else 0
  | [], p, r, r', x => by
    show (if r = r' then (1 : L.K) else 0) = if p = x then 1 else 0
    rw [ite_eq_left (fin_one_eq r r'), ite_eq_left (Subsingleton.elim p x)]
  | a :: w, ⟨pa, pw⟩, r, r', ⟨xa, xw⟩ => by
    show ∑ t : Fin 1, (if pa = xa then (1 : L.K) else 0) * wordC R.literalPass w (pw, r) (t, xw) = _
    rw [Fintype.sum_unique]
    rw [scalarOf_wordC w pw r _ xw]
    by_cases h1 : pa = xa <;> by_cases h2 : pw = xw <;> simp [h1, h2]

/-- The literal passage is the identity: entry `1` at `y' = y` and `0` otherwise. -/
theorem literalPass_apply (a : Fin R.letters) (y' : Fin (R.letterDim a)) (v t : Fin 1)
    (y : Fin (R.letterDim a)) : R.literalPass a (y', v) (t, y) = if y' = y then 1 else 0 := rfl

/-- The literal passage through a word, as a matrix. -/
theorem scalarOf_wordC_eq (w : List (Fin R.letters)) :
    wordC R.literalPass w = Matrix.of fun p q => if p.1 = q.2 then 1 else 0 := by
  ext ⟨p, r⟩ ⟨r', x⟩
  rw [scalarOf_wordC, Matrix.of_apply]

/-- The scalar datum has a single permutation. -/
theorem scalarOf_perms_eq (g g' : R.scalarOf.Perms) : g = g' :=
  funext fun _ => Equiv.ext fun _ => fin_one_eq _ _

/-- The identity matrix on `Fin 1` has entry `1`. -/
theorem scalarOf_one_apply (i j : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) L.K) i j = 1 := by
  rw [Matrix.one_apply, ite_eq_left (fin_one_eq i j)]

/-- The adjoint of the identity is the identity. -/
theorem scalarOf_adj_one {m : Type} [Fintype m] [DecidableEq m] :
    R.scalarOf.adj (1 : Matrix m m L.K) = 1 := by
  ext i j
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · exact map_one _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact map_zero _

/-- A sum over `Fin 1` is the value at `0`. -/
theorem sum_fin_one {M : Type} [AddCommMonoid M] (f : Fin 1 → M) : ∑ i, f i = f 0 := Fintype.sum_unique f

/-- A sum over `Fin 1 × Fin 1` is the value at `(0, 0)`. -/
theorem sum_fin_one_prod {M : Type} [AddCommMonoid M] (f : Fin 1 × Fin 1 → M) : ∑ i, f i = f (0, 0) := by
  rw [Fintype.sum_prod_type, sum_fin_one, sum_fin_one]

variable (hc : ∀ z, L.complexEmbedding (R.conj z) = starRingEnd ℂ (L.complexEmbedding z))

include hc in
/-- **The datum read with the one-point reference satisfies the laws of the record datum**: the reference `L` is a
special Frobenius algebra with the trivial slot action, the literal passages and the identity readers satisfy the
passage and reader laws, and the cups and caps are natural for the literal passages. -/
theorem scalarOf_laws : R.scalarOf.Laws where
  conj_embedding := hc
  mul_assoc _ _ _ _ := rfl
  unit_mul i b := by
    simp only [sum_fin_one, mul_one, ite_eq_left (fin_one_eq i b)]
  mul_unit i a := by
    simp only [sum_fin_one, mul_one, ite_eq_left (fin_one_eq i a)]
  special := by
    ext i j
    rw [Matrix.mul_apply, sum_fin_one_prod, Matrix.one_apply, ite_eq_left (fin_one_eq i j)]
    show (1 : L.K) * R.conj 1 = 1
    rw [map_one, mul_one]
  frobenius _ _ _ _ := by
    show ∑ _t : Fin 1, (1 : L.K) * R.conj 1 = ∑ _t : Fin 1, R.conj 1 * 1
    rw [map_one]
  slotAction_one := rfl
  slotAction_mul _ _ := (Matrix.mul_one 1).symm
  slotAction_unitary _ := by
    rw [scalarOf_adj_one, Matrix.mul_one]
  slotAction_mul_hom g i a b := by
    simp only [sum_fin_one, scalarOf_one_apply, mul_one]
  slotAction_unit _ := Matrix.one_mulVec _
  pi_orth g g' := by
    rw [ite_eq_left (R.scalarOf_perms_eq g g')]
    ext i j
    have hpi : ∀ (h : R.scalarOf.Perms) (x : Fin 1) (ab : Fin 1 × Fin 1), R.scalarOf.pi h x ab = 1 := by
      intro h x ab
      show ∑ t : Fin 1, (1 : L.K) * (1 : Matrix (Fin 1) (Fin 1) L.K) t ab.2 = 1
      rw [sum_fin_one, scalarOf_one_apply, mul_one]
    rw [Matrix.mul_apply, sum_fin_one_prod, Matrix.one_apply, ite_eq_left (fin_one_eq i j)]
    show R.scalarOf.pi g i (0, 0) * R.conj (R.scalarOf.pi g' j (0, 0)) = 1
    rw [hpi, hpi, map_one, mul_one]
  pi_complete := by
    ext i j
    have hpi : ∀ (h : R.scalarOf.Perms) (x : Fin 1) (ab : Fin 1 × Fin 1), R.scalarOf.pi h x ab = 1 := by
      intro h x ab
      show ∑ t : Fin 1, (1 : L.K) * (1 : Matrix (Fin 1) (Fin 1) L.K) t ab.2 = 1
      rw [sum_fin_one, scalarOf_one_apply, mul_one]
    have : Unique R.scalarOf.Perms := ⟨⟨1⟩, fun g => R.scalarOf_perms_eq g 1⟩
    rw [Matrix.sum_apply, Fintype.sum_unique, Matrix.mul_apply, sum_fin_one]
    show R.conj (R.scalarOf.pi default 0 i) * R.scalarOf.pi default 0 j = (1 : Matrix (Fin 1 × Fin 1) _ L.K) i j
    rw [hpi, hpi, map_one, mul_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
  passage_unitary_left a := by
    ext ⟨u, y⟩ ⟨u', y'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp [RecordDatum.adj, literalPass_apply, fin_one_eq u u']
    exact if_congr eq_comm rfl rfl
  passage_unitary_right a := by
    ext ⟨y, u⟩ ⟨y', u'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp [RecordDatum.adj, literalPass_apply, fin_one_eq u u']
  passage_mul a y' v x y y'' := by
    simp [literalPass_apply]
  passage_unit a y' v y := by
    simp [literalPass_apply]
  passage_slotAction a g y' v u y := by
    simp [literalPass_apply, scalarOf_one_apply]
  reader_left a i p a₀ b₀ y := by
    obtain ⟨u, z⟩ := p
    simp only [sum_fin_one, mul_one, one_mul, Matrix.one_apply, Prod.mk.injEq, ite_mul, zero_mul]
    rw [Fintype.sum_eq_single z (fun t ht => by simp [ht])]
    simp only [ite_true, fin_one_eq u 0, fin_one_eq b₀ 0, true_and]
  reader_right a i := by
    ext p q
    change ∑ j, (1 : Matrix (Fin 1 × Fin (R.letterDim a)) (Fin 1 × Fin (R.letterDim a)) L.K) p j *
        R.scalarOf.rightAct a j q = ∑ j, R.scalarOf.rightAct a p j *
          ((1 : Matrix (Fin 1 × Fin (R.letterDim a)) (Fin 1 × Fin (R.letterDim a)) L.K) ⊗ₖ
            (1 : Matrix (Fin 1) (Fin 1) L.K)) j q
    rw [Matrix.one_kronecker_one]
    exact (congrFun₂ (Matrix.one_mul (R.scalarOf.rightAct a)) p q).trans
      (congrFun₂ (Matrix.mul_one (R.scalarOf.rightAct a)) p q).symm
  reader_herm a i := R.scalarOf_adj_one
  reader_orth a i j := by
    rw [ite_eq_left (fin_one_eq i j), Matrix.one_mul]
  reader_sum a := sum_fin_one _
  reader_slotAction a i g := by
    rw [Matrix.mul_one, Matrix.one_mul]
  cup_natural a p q := by
    obtain ⟨r, ⟨⟩⟩ := p
    obtain ⟨z, r'⟩ := q
    change ∑ x, wordC R.literalPass [a, R.dual a] (z, r') (r, x) * R.cup a x () =
      ∑ y, R.cup a z y * wordC R.literalPass [] (y, r') (r, ())
    rw [scalarOf_wordC_eq, scalarOf_wordC_eq]
    simp
  cap_natural a p q := by
    obtain ⟨r, z⟩ := p
    obtain ⟨⟨⟩, r'⟩ := q
    change ∑ x, wordC R.literalPass [] ((), r') (r, x) * R.cap a x z =
      ∑ y, R.cap a () y * wordC R.literalPass [R.dual a, a] (y, r') (r, z)
    rw [scalarOf_wordC_eq, scalarOf_wordC_eq]
    simp
  root_central := rfl
  root_idem := by
    funext i
    simp only [RecordDatum.prod, sum_fin_one, mul_one]
  reading_mul z z' _ _ := by
    simp only [RecordDatum.prod, sum_fin_one, one_mul]
  reading_unit := by
    simp only [sum_fin_one, mul_one]
  reading_star z _ := by
    simp only [RecordDatum.star, RecordDatum.leftMul, Matrix.of_apply, sum_fin_one, one_mul, mul_one]
    rw [sum_fin_one]
  reading_root := by
    simp only [sum_fin_one, mul_one]

/-- **The snake identities of the datum read with the one-point reference** are those of the datum. -/
theorem scalarOf_snake (h : R.Snake) : R.scalarOf.Snake := ⟨h.snake_left, h.snake_right⟩

/-- The rotations of the datum read with the one-point reference are those of the datum. -/
theorem scalarOf_bentMatrixAux (hdual : ∀ a, R.dual (R.dual a) = a) {V : List (Fin R.letters)} :
    ∀ (u : List (Fin R.letters)) (M : Matrix (WordIdx R.letterDim V) (WordIdx R.letterDim u) L.K),
      R.scalarOf.bentMatrixAux hdual u M = R.bentMatrixAux hdual u M
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, _ => rfl

/-- The bent matrices of the scalar datum are those of the datum. -/
theorem scalarOf_bentMatrix (hdual : ∀ a, R.dual (R.dual a) = a) :
    R.scalarOf.bentMatrix hdual = R.bentMatrix hdual :=
  funext fun _ => R.scalarOf_bentMatrixAux hdual _ _

/-- The coupons of the datum with rotations read with the one-point reference are those of the datum with
rotations. -/
theorem scalarOf_bendDatum_coupon (hdual : ∀ a, R.dual (R.dual a) = a) :
    (R.scalarOf.bendDatum hdual).coupon = (R.bendDatum hdual).coupon := by
  unfold RecordDatum.bendDatum
  rw [R.scalarOf_bentMatrix hdual]

/-- **The coupon types of the datum with rotations read with the one-point reference** have the matrices of those of
the datum with rotations. -/
theorem scalarOf_bendDatum_signatureMat (hdual : ∀ a, R.dual (R.dual a) = a) :
    (R.scalarOf.bendDatum hdual).signatureMat = (R.bendDatum hdual).signatureMat := by
  unfold RecordDatum.signatureMat
  rw [R.scalarOf_bendDatum_coupon hdual]
  rfl

end RecordDatum

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {reader : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort reader)

/-- **The charged datum read with the one-point reference**: its letters, coupons, cups, caps and duality, over the
reference `L` with one sort of one slot. -/
abbrev scalarBase : RecordDatum X.L :=
  X.base.scalarOf

/-- The charged datum read with the one-point reference satisfies the laws of the record datum. -/
theorem scalarBase_laws : X.scalarBase.Laws :=
  X.base.scalarOf_laws X.hconj

/-- The snake identities of the charged datum read with the one-point reference. -/
theorem scalarBase_snake : X.scalarBase.Snake :=
  X.base.scalarOf_snake (chargedResolvedLift_snake period _ _ X.fields X.block X.invRoot X.seed letterSort Fr Lt
    reader X.h X.e X.L X.f X.conj X.hf)

/-- The involution of the duality of the charged datum read with the one-point reference. -/
theorem scalarBase_dual_dual : ∀ a, X.scalarBase.dual (X.scalarBase.dual a) = a :=
  chargedResolvedLift_dual_dual period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
    X.invRoot X.seed letterSort Fr Lt reader X.h X.e X.L X.f X.conj

/-- **The expansion table of the charged datum, read with the one-point reference**: the same coupons. -/
abbrev scalarTable : ExpansionTable X.scalarBase (recordPresentation D X.ι) (recordPalette D period X.ι) period
    (RingHom.id X.L.K) :=
  { X.table with }

/-- The scalar table satisfies its laws at the root. -/
theorem scalarTable_laws : X.scalarTable.Laws X.root :=
  have h := X.table_laws
  ⟨h.invRoot_mul, h.unitState, h.counit, h.node, h.nodeAdj, h.fieldEffect, h.edgeMap, h.edgeCap, h.leg_isometry,
    h.cap⟩

/-- **The table compilation of the charged datum** (Section 15): along a plane tree program, the record
compilation with a reader on every letter of the charged datum read with the one-point reference, as one of the
charged datum with rotations (the same expressions over the same coupons, cups and caps, with the same values). -/
def tableCompilation
    (C : PlaneTreeProgram (oddContextBits D period X.ι) (oddGraph (D := D) (period := period))) :
    ReadRecordCompilationProgram (period := period) X.ι (X.base.bendDatum X.scalarBase_dual_dual) X.root :=
  let C' := readCompilationProgram_of_planeTree X.ι X.scalarBase X.scalarBase_laws X.scalarBase_snake
    X.scalarBase_dual_dual X.root X.scalarTable X.scalarTable_laws C
  { expr := C'.expr
    value_eq := fun x => (C'.value_eq x).trans (by rw [X.base.scalarOf_bendDatum_signatureMat]; rfl)
    exprProgram := C'.exprProgram
    exprProgram_eq := C'.exprProgram_eq
    shape := C'.shape
    readShape := C'.readShape }

/-- **The record compilation of the charged datum along every plane tree program** (for Lemma 15.17). -/
theorem compile :
    PlaneTreeProgram (oddContextBits D period X.ι) (oddGraph (D := D) (period := period)) →
      Nonempty (ReadRecordCompilationProgram (period := period) X.ι (X.base.bendDatum X.scalarBase_dual_dual)
        X.root) :=
  fun C => ⟨X.tableCompilation C⟩

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
