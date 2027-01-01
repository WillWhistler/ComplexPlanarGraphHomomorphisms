module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyOddGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCouponLawsPar
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutGradeKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedParity
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The records assembly at the cut on balanced blocks of type M with odd matrix units

The components of a map with a code leg at an even opened point are even when the map is (`codeCompOf_even`). At the
cut, in a graded coherent matrix-unit gauge (`CutGaugeMPar`), the parity of a coordinate is the parity of its row
index plus that of its column index plus the parity of its core (`cutCorePar`): the parity of the corner of its tag on
`A`, of its key on the typed `X` and its dual, of the line on a line. Read through the letter columns it is the grading
of the fibre in the gauge, and the projectors of the tags of the typed `X` join coordinates of equal parity, their
components being even. The index slots are encoded disjointly avoiding the index zero (`cutSlotE`), with the
parities of the matrix indices on the slots of the row and column indices and the parity of the key on the
multiplicity slot (`cutSlotPar`). When the keyed blocks have constant parity sums for these parities (`CutKeySums`),
the frames are homogeneous (`homogMat_keyFrL`) and the physical record tables have a typed record evaluation
(`nonempty_faceEntries_cutRecordOdd`), and the records assembly at the cut holds on balanced blocks of type M
(`cut_assembly_odd_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

section CodeEven

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ} (C : CodeFibre Φ D)

/-- The component along an opened point, entrywise: the conjugate of the joining of the opened point with a basis
vector. -/
theorem codeCompMat_apply {X : Word (Option ι)} (a c : J₀) (i : Fin D) (k : Φ.Idx X a c)
    (v : Φ.Idx (.tensor codeLetter X) a c) :
    codeCompMat C a c i k v = star ((Φ.J codeLetter X a c *ᵥ relTensorVec a (C.pv a i) (Pi.single k 1)) v) := by
  have e : (Φ.J codeLetter X a c *ᵥ relTensorVec a (C.pv a i) (Pi.single k 1)) v =
      ∑ k₁, Φ.J codeLetter X a c v ⟨a, (k₁, k)⟩ * C.pv a i k₁ := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single a]
    · simp only [relTensorVec, dite_true, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [hk']
      · simp
    · intro m _ hm
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [relTensorVec, hm, dite_false, mul_zero]
    · simp
  rw [e, star_sum]
  simp only [codeCompMat, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul', mul_comm]

/-- **The component along an even opened point of the output of the code letter and an even word is even.** -/
theorem codeCompMat_even (par : ∀ W a b, Φ.Idx W a b → ZMod 2) {X : Word (Option ι)} (a c : J₀) (i : Fin D)
    (hJ : ∀ (y : Φ.Idx X a c → ℂ) (t : ℂ), gradingOp (par X a c) *ᵥ y = t • y →
      gradingOp (par (.tensor codeLetter X) a c) *ᵥ (Φ.J codeLetter X a c *ᵥ relTensorVec a (C.pv a i) y) =
        t • (Φ.J codeLetter X a c *ᵥ relTensorVec a (C.pv a i) y)) :
    codeCompMat (X := X) C a c i * gradingOp (par (.tensor codeLetter X) a c) =
      gradingOp (par X a c) * codeCompMat (X := X) C a c i := by
  refine Matrix.ext fun k v => ?_
  simp only [gradingOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hy : gradingOp (par X a c) *ᵥ (Pi.single k 1 : Φ.Idx X a c → ℂ) = sgn (par X a c k) • Pi.single k 1 := by
    funext k'
    simp only [gradingOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  have e := congrFun (hJ _ _ hy) v
  simp only [gradingOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at e
  have hs : ∀ z : ZMod 2, star (sgn z) = sgn z := fun z => by
    unfold sgn; split_ifs <;> simp
  rw [codeCompMat_apply]
  have e' := congrArg star e
  rw [star_mul', star_mul', hs, hs] at e'
  rw [mul_comm, e', mul_comm]

/-- **The components of an even map with a code leg along even opened points are even.** -/
theorem codeCompOf_even (par : ∀ W a b, Φ.Idx W a b → ZMod 2) {X Y : Word (Option ι)}
    (f : F.homSpan X (.tensor codeLetter Y)) (a c : J₀) (i : Fin D)
    (hf : Φ.map f a c * gradingOp (par X a c) = gradingOp (par (.tensor codeLetter Y) a c) * Φ.map f a c)
    (hJ : ∀ (y : Φ.Idx Y a c → ℂ) (t : ℂ), gradingOp (par Y a c) *ᵥ y = t • y →
      gradingOp (par (.tensor codeLetter Y) a c) *ᵥ (Φ.J codeLetter Y a c *ᵥ relTensorVec a (C.pv a i) y) =
        t • (Φ.J codeLetter Y a c *ᵥ relTensorVec a (C.pv a i) y)) :
    codeCompOf C f a c i * gradingOp (par X a c) = gradingOp (par Y a c) * codeCompOf C f a c i := by
  have e : codeCompOf C f a c i = codeCompMat (X := Y) C a c i * Φ.map f a c :=
    Matrix.ext fun k x => by simp only [codeCompOf, Matrix.of_apply, Matrix.mul_apply]
  rw [e]
  calc codeCompMat (X := Y) C a c i * Φ.map f a c * gradingOp (par X a c) =
        codeCompMat (X := Y) C a c i * gradingOp (par (.tensor codeLetter Y) a c) * Φ.map f a c := by
        rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc]
    _ = gradingOp (par Y a c) * (codeCompMat (X := Y) C a c i * Φ.map f a c) := by
        rw [codeCompMat_even C par a c i hJ, Matrix.mul_assoc]

end CodeEven

section OddAssembly

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.BPal_QB_etc Notation.KR Notation.BOps
  Notation.PSig_2 Notation.PG_RMat_etc Notation.GG_PΦ

set_option hygiene false in
local notation "PK" =>
  (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR
    (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) PPt PPt
    (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB
      (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) RdF z)
    (fun _ => (0, 0)) cutEdgeKeys cutExchKeys
    (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2))

open scoped Notation.MFr_MTup

/-- On blocks of type M with multiplicity one the corners of `A` carry the square of the size of the blocks. -/
theorem cut_ma [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    (hμ : I.μ = 1) : I.M (cutL .even) = I.B * I.B := by
  rw [I.hMA, hμ, Nat.mul_one]

/-- **The coordinate of a line has the parity of the line** at its left label. -/
theorem cutLineParity_apply [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
    (ℓ : LineLetter Lf.period) (a b : I.J₀) (s : I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a b) :
    I.par _ a b s = cutLineParity I ℓ a := by
  by_cases hb : b = I.lineR ℓ a
  · subst hb
    have hc := I.hlines ℓ a (I.lineR ℓ a)
    simp only [↓reduceIte] at hc
    have hs : Subsingleton (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a (I.lineR ℓ a)) :=
      Fintype.card_le_one_iff_subsingleton.mp hc.le
    have hn : Nonempty (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a (I.lineR ℓ a)) := ⟨s⟩
    have hch : Classical.choice hn = s := Subsingleton.elim _ _
    simp only [cutLineParity, hn, ↓reduceDIte, hch]
  · have hc := I.hlines ℓ a b
    simp only [hb, ↓reduceIte] at hc
    exact absurd (Fintype.card_pos_iff.mpr ⟨s⟩) (by omega)

/-- **The parity of the core of a coordinate at the cut** (Lemma 17.27: a matrix unit has total parity `p_i + p_j +
e` with `e` the multiplicity degree): on `A` the parity `τA` of the corner of its tag, on the typed `X` and its
dual the parity of its key (`keyGrade`), on a line the parity of the line at its left label plus the parities of
the zero index at the two blocks of the core, which the parities of its indices cancel. -/
def cutCorePar [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) {Kx : ℕ}
    (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)
    (x : Fin (physTables T R).letters) (core : (I.J₀ × I.J₀) × I.Gy (PL x) × (I.Blk × I.Blk) × Fin Kx) : ZMod 2 :=
  keyGrade (physRoles T R) (physLetterT T R) multPar x core +
    (if h : x = (physRoles T R).letter .even then
      τA core.1.1 core.1.2 (cast (congrArg (fun y => I.Gy (PL y)) h) core.2.1) else 0) +
    match letterOf (physRoles T R) x with
    | some (.line r d) => cutLineParity I.toCutRecordCore (r, d) core.1.1 + I.upar core.2.2.1.1 0 +
        I.upar core.2.2.1.2 0
    | _ => 0

/-- **The domain of the index slots at the cut**: the coordinates of the other letters, the strands of `A`, the
row and column strands of the typed `X` and the keys of its multiplicity strand. -/
abbrev cutSlotDom [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (Kx : ℕ) : Type :=
  (Σ x : Fin (physTables T R).letters, I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x))) ⊕
    ((Σ x : Fin (physTables T R).letters, I.J₀ × I.Gy (PL x) × Fin I.B) ⊕
      (CutXSlot I.J₀ I.Blk I.B ⊕ (I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx)))

/-- The number of index slots at the cut, the index zero kept free. -/
def cutSlotN [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (Kx : ℕ) : ℕ :=
  Fintype.card (cutSlotDom T I R Kx) + 1

/-- `cutSlotN T I R Kx` is nonzero. -/
instance cutSlotN_neZero [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (Kx : ℕ) : NeZero (cutSlotN T I R Kx) :=
  ⟨Nat.succ_ne_zero _⟩

/-- **The encoding of the index slots at the cut** (Theorem 17.23: two slots for `A`, four for `X`): one embedding
of the slots avoiding the index zero. -/
def cutSlotE [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (Kx : ℕ) :
    cutSlotDom T I R Kx ↪ Fin (cutSlotN T I R Kx) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.succEmb _)

/-- The slot entries at the cut are nonzero. -/
theorem cutSlotE_ne_zero [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (Kx : ℕ) (a : cutSlotDom T I R Kx) :
    cutSlotE T I R Kx a ≠ 0 :=
  Fin.succ_ne_zero _

/-- **The parities of the index slots at the cut** (Lemma 17.19): zero on the coordinates of the other letters, the
parity of the matrix index at its block on the strands of `A` (the row block of the tag) and on the row and column
strands of the typed `X`, the parity of the key on its multiplicity strand. -/
def cutSlotPar [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) {Kx : ℕ}
    (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2) : cutSlotDom T I R Kx → ZMod 2
  | .inl _ => 0
  | .inr (.inl ⟨x, (_, g, r)⟩) => if h : x = (physRoles T R).letter .even then
      I.upar (I.blkOf (cast (congrArg (fun y => I.Gy (PL y)) h) g)).1 r else 0
  | .inr (.inr (.inl (_, i, r))) => I.upar i r
  | .inr (.inr (.inr k)) => multPar k

section Enc

variable [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (Kx : ℕ)

/-- The encoding of the coordinates of the other letters at the cut. -/
def cutEnc (x : Fin (physTables T R).letters) :
    I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x)) ↪ Fin (cutSlotN T I R Kx) :=
  ⟨fun a => cutSlotE T I R Kx (.inl ⟨x, a⟩), fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (Sum.inl.inj ((cutSlotE T I R Kx).injective h))).2⟩

/-- The encoding of the strands of `A` at the cut. -/
def cutEncA (x : Fin (physTables T R).letters) : I.J₀ × I.Gy (PL x) × Fin I.B ↪ Fin (cutSlotN T I R Kx) :=
  ⟨fun a => cutSlotE T I R Kx (.inr (.inl ⟨x, a⟩)), fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj ((cutSlotE T I R Kx).injective h)))).2⟩

/-- The encoding of the row and column strands of the typed `X` at the cut. -/
def cutEncE : CutXSlot I.J₀ I.Blk I.B ↪ Fin (cutSlotN T I R Kx) :=
  ⟨fun a => cutSlotE T I R Kx (.inr (.inr (.inl a))), fun _ _ h =>
    Sum.inl.inj (Sum.inr.inj (Sum.inr.inj ((cutSlotE T I R Kx).injective h)))⟩

/-- The encoding of the keys of the multiplicity strand of the typed `X` at the cut. -/
def cutEncX : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx ↪ Fin (cutSlotN T I R Kx) :=
  ⟨fun a => cutSlotE T I R Kx (.inr (.inr (.inr a))), fun _ _ h =>
    Sum.inr.inj (Sum.inr.inj (Sum.inr.inj ((cutSlotE T I R Kx).injective h)))⟩

end Enc

section Data

variable [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The default tags of the coordinates at the cut: a tag of its family at every coordinate. -/
abbrev cutDfltK : ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → I.Gy y := fun y l l' i =>
  Classical.choice (nonempty_tag I.Tf I.grOf (· = cutL .even) I.TF y l l' i)

/-- **The tags of the coordinates at the cut**: on `A` the tags of the gauge. -/
abbrev cutFamK (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)) :
    ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → I.Gy y :=
  cutFam (physRoles T R) (physLetterT T R) famA (cutDfltK I)

/-- **The numbers of the coordinates at the cut**: on `A` the pair of the row and column indices. -/
abbrev cutMultK (hμ : I.μ = 1) (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B) :
    ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → Fin (I.M y) :=
  multMU (physRoles T R) (physLetterT T R) (cut_ma I hμ) I.hM rowA colA

/-- **A matrix index of the coordinates at the cut**: that of `A` and of the typed `X`, zero on the lines. -/
abbrev cutIdxK (fA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (fX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B) :
    ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → Fin I.B :=
  mergeAX (physRoles T R) (physLetterT T R) fA fX 0

/-- **The blocks of the coordinates at the cut**: on `A` the blocks of the tag. -/
abbrev cutBlkK (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk) :
    ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → I.Blk × I.Blk :=
  mergeAX (physRoles T R) (physLetterT T R) (fun l m c => I.blkOf (famA l m c)) blkX
    (I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0))

/-- **The multiplicity numbers of the coordinates at the cut**: those of the typed `X`. -/
abbrev cutMultXK {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx)
    (m₀ : Fin Kx) : ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → Fin Kx :=
  mergeAX (physRoles T R) (physLetterT T R) (fun _ _ _ => m₀) multX m₀

/-- **The partner tags at the cut.** -/
abbrev cutIotaK : ∀ y, I.Gy y → I.Gy y := cutIota (physRoles T R) (physLetterT T R) (I.ιA (cutL .even))

/-- **The live coordinates at the cut**: all of `A`, the live ones of the typed `X`. -/
abbrev cutLiveK (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool) :
    ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → Bool :=
  mergeAX (physRoles T R) (physLetterT T R) (fun _ _ _ => true) liveX true

/-- **The blocks of a coordinate of `A` at the cut** are the row block of its tag and the row block of the partner tag
(the column block of its tag, `CutRecordCore.hιblk`), in every gauge. -/
theorem cutBlkK_coreA (gg : FibreGauge I.Rg)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (t : Fin (pdim (I.Pp.gauge gg).fibre PL ((physRoles T R).letter .even))) :
    (coreT I.Pp gg (physLetterT T R) (cutFamK I R famA) (cutBlkK I R famA blkX) (cutMultXK I R multX m₀) _ t).2.2.1 =
      ((I.blkOf (coreT I.Pp gg (physLetterT T R) (cutFamK I R famA) (cutBlkK I R famA blkX)
          (cutMultXK I R multX m₀) _ t).2.1).1,
        (I.blkOf (cutIotaK I R (someL (physLetterT T R) ((physRoles T R).letter .even)) (coreT I.Pp gg
          (physLetterT T R) (cutFamK I R famA) (cutBlkK I R famA blkX) (cutMultXK I R multX m₀) _ t).2.1)).1) := by
  obtain ⟨⟨⟨l, m⟩, c⟩, rfl⟩ := (totEquiv (I.Pp.gauge gg).fibre PL ((physRoles T R).letter .even)).surjective t
  rw [coreT_totEquiv]
  simp only [cutBlkK, cutFamK, cutIotaK]
  rw [congrFun (congrFun (congrFun (mergeAX_A (physRoles T R) (physLetterT T R)
      (fun l m c => I.blkOf (famA l m c)) blkX _) l) m) c,
    congrFun (congrFun (congrFun (cutFam_A (physRoles T R) (physLetterT T R) famA (cutDfltK I)) l) m) c,
    cutIota_A (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)), I.hιblk]
  rfl

/-- **The parity of the coordinates at the cut in a gauge** (`cutParT` with `cutCorePar`). -/
abbrev cutGammaK
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hV : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2) :
    ∀ x : Fin (physTables T R).letters,
      Fin (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hV))) PL x) → ZMod 2 :=
  cutParT I.Pp (FibreGauge.ofLetters I.Rg V hV) (physLetterT T R) (cutFamK I R famA) (cutIdxK I R rowA rowX)
    (cutIdxK I R colA colX) (cutBlkK I R famA blkX) (cutMultXK I R multX m₀) I.upar (cutCorePar I R τA multPar)

end Data

section CoreLaws

variable [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) {Kx : ℕ}
  (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)

/-- On `A` the parity of the core is the parity of the corner of the tag. -/
theorem cutCorePar_A (core : (I.J₀ × I.J₀) × I.Gy (PL ((physRoles T R).letter .even)) × (I.Blk × I.Blk) × Fin Kx) :
    cutCorePar I R τA multPar ((physRoles T R).letter .even) core = τA core.1.1 core.1.2 core.2.1 := by
  simp only [cutCorePar, keyGrade, letterOf_letter, dite_true, zero_add, add_zero]
  rfl

/-- On the typed `X` and its dual the parity of the core is the parity of its key. -/
theorem cutCorePar_X (b : Bool)
    (core : (I.J₀ × I.J₀) × I.Gy (PL ((physRoles T R).letter (.odd b))) × (I.Blk × I.Blk) × Fin Kx) :
    cutCorePar I R τA multPar ((physRoles T R).letter (.odd b)) core = multPar (if b then
      (core.1.2, core.1.1, core.2.2.1.swap, core.2.2.2) else (core.1.1, core.1.2, core.2.2.1, core.2.2.2)) := by
  simp only [cutCorePar, keyGrade_odd, letterOf_letter, dite_eq_right (letter_odd_ne_even (physRoles T R) b), add_zero]

/-- On a line the parity of the core is the parity of the line at the left label plus the parities of the zero index
at its blocks. -/
theorem cutCorePar_line (r : Fin Lf.period) (d : Bool)
    (core : (I.J₀ × I.J₀) × I.Gy (PL ((physRoles T R).letter (.line r d))) × (I.Blk × I.Blk) × Fin Kx) :
    cutCorePar I R τA multPar ((physRoles T R).letter (.line r d)) core =
      cutLineParity I.toCutRecordCore (r, d) core.1.1 + I.upar core.2.2.1.1 0 + I.upar core.2.2.1.2 0 := by
  have hne : (physRoles T R).letter (.line r d) ≠ (physRoles T R).letter .even := fun h => by
    have := (physRoles T R).letter_injective h
    simp at this
  simp only [cutCorePar, keyGrade, letterOf_letter, dite_eq_right hne, zero_add]

/-- **A function of the coordinates of `A` and of the typed `X` takes its default value on a line.** -/
theorem mergeAX_line {α : Type} (fA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → α)
    (fX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → α) (d : α) (r : Fin Lf.period)
    (dl : Bool) : mergeAX (physRoles T R) (physLetterT T R) fA fX d (PL ((physRoles T R).letter (.line r dl))) =
      fun _ _ _ => d := by
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  have hn : ∀ y, y ≠ CompiledLetter.line r dl →
      PL ((physRoles T R).letter (.line r dl)) ≠ PL ((physRoles T R).letter y) := fun y hy h =>
    hy ((physRoles T R).letter_injective (hσ (Option.some.inj h))).symm
  unfold mergeAX
  rw [dite_eq_right (hn .even (by simp)), dite_eq_right (hn (.odd true) (by simp)),
    dite_eq_right (hn (.odd false) (by simp))]

end CoreLaws

section GaugeLaws

variable [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {Kx : ℕ} {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx} (m₀ : Fin Kx)
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
    liveX πX)
  (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)

set_option hygiene false in
local notation "FamK" => (cutFamK I R famA)

set_option hygiene false in
local notation "RowK" => (cutIdxK I R rowA rowX)

set_option hygiene false in
local notation "ColK" => (cutIdxK I R colA colX)

set_option hygiene false in
local notation "BlkK" => (cutBlkK I R famA blkX)

set_option hygiene false in
local notation "MultXK" => (cutMultXK I R multX m₀)

open scoped Notation.ΓK

/-- **The parity of the coordinates at the cut is the grading of the fibre in the gauge** (`CutGaugeMPar`): read on
the fibre of a letter at a pair of labels it is the gauge of the grading of the letter. -/
theorem cutGrad_gauge
    (hGP : CutGaugeMPar (physRoles T R) (physLetterT T R)
      (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar)
    (x : Fin (physTables T R).letters) (l m : I.J₀) :
    V (PL x) l m * gradingOp (I.par (.letter (PL x)) l m) * (V (PL x) l m)ᴴ =
      gradingOp fun c => I.upar (BlkK _ l m c).1 (RowK _ l m c) + I.upar (BlkK _ l m c).2 (ColK _ l m c) +
        cutCorePar I R τA multPar x ((l, m), FamK _ l m c, BlkK _ l m c, MultXK _ l m c) := by
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  have e : x = (physRoles T R).letter ((compiledLetterIdx Lf.period).symm x) :=
    ((compiledLetterIdx Lf.period).apply_symm_apply x).symm
  generalize (compiledLetterIdx Lf.period).symm x = y at e
  subst e
  cases y with
  | even =>
    refine (hGP.gradA l m).trans ?_
    congr 1
    funext c
    rw [cutCorePar_A]
    simp only [cutIdxK, cutFamK, cutBlkK]
    rw [congrFun (congrFun (congrFun (mergeAX_A (physRoles T R) (physLetterT T R)
        (fun l m c => I.blkOf (famA l m c)) blkX _) l) m) c,
      congrFun (congrFun (congrFun (mergeAX_A (physRoles T R) (physLetterT T R) rowA rowX 0) l) m) c,
      congrFun (congrFun (congrFun (mergeAX_A (physRoles T R) (physLetterT T R) colA colX 0) l) m) c,
      congrFun (congrFun (congrFun (cutFam_A (physRoles T R) (physLetterT T R) famA (cutDfltK I)) l) m) c]
  | odd b =>
    refine (hGP.gradX b l m).trans ?_
    congr 1
    funext c
    rw [cutCorePar_X]
    simp only [cutIdxK, cutBlkK, cutMultXK]
    rw [congrFun (congrFun (congrFun (mergeAX_X (physRoles T R) (physLetterT T R) rowA rowX 0 hσ b) l) m) c,
      congrFun (congrFun (congrFun (mergeAX_X (physRoles T R) (physLetterT T R) colA colX 0 hσ b) l) m) c,
      congrFun (congrFun (congrFun (mergeAX_X (physRoles T R) (physLetterT T R) (fun l m c => I.blkOf (famA l m c))
        blkX _ hσ b) l) m) c,
      congrFun (congrFun (congrFun (mergeAX_X (physRoles T R) (physLetterT T R) (fun _ _ _ => m₀) multX m₀ hσ b) l)
        m) c]
    cases b <;> rfl
  | line r d =>
    refine (hGP.gradLine (r, d) l m).trans ?_
    congr 1
    funext c
    rw [cutCorePar_line]
    simp only [cutIdxK, mergeAX_line]
    have k : ∀ a b w : ZMod 2, w = a + b + (w + a + b) := by decide
    exact (cutLineParity_apply I.toCutRecordCore (r, d) l m c).trans (k _ _ _)

/-- **The parity of the coordinates at the cut read through the letter columns is the grading of the fibre in the
gauge** (`colBlocks_cutParT`, `cutGrad_gauge`). -/
theorem cutGammaK_colBlocks
    (hGP : CutGaugeMPar (physRoles T R) (physLetterT T R)
      (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar)
    (x : Fin (physTables T R).letters) (a b : I.J₀) :
    (GG).U (.letter (PL x)) a b * gradingOp (I.par (.letter (PL x)) a b) * ((GG).U (.letter (PL x)) a b)ᴴ =
      colBlocks PΦ PL (fun x => gradingOp (ΓK x)) x a b := by
  rw [cutGammaK, colBlocks_cutParT]
  exact cutGrad_gauge I R m₀ τA multPar hGP x a b

/-- **The projectors of the tags of the typed `X` join coordinates of equal parity**: their components are components
of even maps along even opened points (`codeCompOf_even`), even in the gauge, where the grading is the parity of the
coordinates (`cutGrad_gauge`). -/
theorem cutPtX_par
    (hGP : CutGaugeMPar (physRoles T R) (physLetterT T R)
      (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar) :
    ∀ b v s s', PtX ((physRoles T R).letter (.odd b)) v s s' ≠ 0 → ΓK _ s = ΓK _ s' := by
  intro b v s s' h
  rw [physPtX_eq T R BPal I.Pp GG I.C I.toCutPalData.RQl QBl I.e _ (isSortT_odd (physRoles T R) b) v] at h
  obtain ⟨a', c', hs, hs', -⟩ := readerKron_ne_zero PΦ PL _ _ s s' h
  obtain ⟨⟨⟨l, m⟩, i⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter (.odd b))).surjective s
  obtain ⟨⟨⟨d, d'⟩, j⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter (.odd b))).surjective s'
  rw [coordLabels_totEquiv] at hs hs'
  obtain ⟨h1, h2⟩ := Prod.mk.inj hs
  obtain ⟨h3, h4⟩ := Prod.mk.inj hs'
  subst a' c'
  subst d d'
  rw [readerKron_eq_entry PΦ PL _ _ _ _ _ _ (coordLabels_totEquiv PΦ PL _ _ _ i), kronAt_listEndFib,
    letterCol_mul_conj_apply] at h
  have hij := h
  simp only [cutGammaK, cutParT, rowT_totEquiv, colT_totEquiv, coreT_totEquiv]
  rw [codeCompOf_gauge] at hij
  have hev := codeCompOf_even I.C I.par ⟨I.toCutPalData.RQl ((physRoles T R).letter (.odd b)), (QBl _).mem⟩ l m
    (I.e v) (I.hparMap _ l m) (fun y t hy => by
      have := I.hparJ codeLetter _ l m l (I.C.pv l (I.e v)) y 1 t (by rw [one_smul]; exact I.hpvEven l (I.e v)) hy
      rwa [one_mul] at this)
  have hc := conj_comm_of_comm (V (PL ((physRoles T R).letter (.odd b))) l m) _ _ (hGM.unitary _ l m).1 hev
  rw [cutGrad_gauge I R m₀ τA multPar hGP] at hc
  exact even_apply hc hij

/-- **The parity operator of the coordinates at the cut commutes with the projectors of the tags of the gauge**
(`cutParT_comm_gaugePt`, `cutPtX_par`). -/
theorem cutGammaK_comm_gaugePt
    (hGP : CutGaugeMPar (physRoles T R) (physLetterT T R)
      (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar)
    (x : Fin (physTables T R).letters) (v : Fin I.D) :
    gradingOp (ΓK x) * gaugePt (physRoles T R) I.Pp GG (physLetterT T R) FamK I.tagIx PtX x v =
      gaugePt (physRoles T R) I.Pp GG (physLetterT T R) FamK I.tagIx PtX x v * gradingOp (ΓK x) :=
  cutParT_comm_gaugePt (ρ := physRoles T R) (P := I.Pp) (gg := GG) (σ' := physLetterT T R) (fam := FamK)
    (tagIx := I.tagIx) (rowI := RowK) (colI := ColK) (blkX := BlkK) (multX := MultXK) (ptX := PtX) (upar := I.upar)
    (mK := cutCorePar I R τA multPar)
    (cutPtX_par I R m₀ hGM τA multPar hGP) x v

open scoped Notation.MTupK

section Slots

variable (hμ : I.μ = 1) (parI : Fin (cutSlotN T I R Kx) → ZMod 2) (hp0 : parI 0 = 0)
  (hpS : ∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a)

include hpS in
/-- The parity of a strand of `A` is the parity of its matrix index at the row block of its tag. -/
theorem cutSlot_parA (p : I.J₀ × I.Gy (PL ((physRoles T R).letter .even)) × Fin I.B) :
    parI (cutEncA T I R Kx ((physRoles T R).letter .even) p) = I.upar (I.blkOf p.2.1).1 p.2.2 := by
  obtain ⟨l, g, r⟩ := p
  rw [show cutEncA T I R Kx _ (l, g, r) = cutSlotE T I R Kx (.inr (.inl ⟨_, (l, g, r)⟩)) from rfl, hpS]
  simp only [cutSlotPar, dite_true]
  rfl

include hpS in
/-- The parity of the multiplicity strand of a typed `X` is the parity of its key. -/
theorem cutSlot_parX (k : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx) : parI (cutEncX T I R Kx k) = multPar k :=
  hpS (.inr (.inr (.inr k)))

include hp0 in
/-- **The unit strand of a typed `X` is even.** -/
theorem cutSlot_unit (b : Bool) (t : Fin (pdim PΦ PL ((physRoles T R).letter (.odd b)))) :
    parI (tupT PΦ PL (sOf (physRoles T R)) MTupK ((physRoles T R).letter (.odd b)) t
      ⟨if b then 1 else 2, by have := sOf_odd (physRoles T R) b; split <;> omega⟩) = 0 := by
  rw [tupT_cutX_unit (physRoles T R) I.Pp GG (physLetterT T R) (cutFamK I R famA) (cutMultK I R hμ rowA colA)
    (cutEnc T I R Kx) (cutIdxK I R rowA rowX) (cutIdxK I R colA colX) (cutBlkK I R famA blkX) (cutMultXK I R multX m₀)
    (cutEncA T I R Kx) (cutEncE T I R Kx) (cutEncX T I R Kx) (cutIotaK I R) b t
    ⟨if b then 1 else 2, by have := sOf_odd (physRoles T R) b; split <;> omega⟩ (by cases b <;> simp)
    (by cases b <;> simp) (by cases b <;> simp [multIdx])]
  exact hp0

include hpS in
/-- **On a typed `X` the parity of a coordinate is that of its row index plus that of its column index plus that of
its multiplicity strand** (the row and column indices being those of the slots `cutRow`, `cutCol`). -/
theorem cutParT_X (b : Bool) (t : Fin (pdim PΦ PL ((physRoles T R).letter (.odd b)))) :
    ΓK ((physRoles T R).letter (.odd b)) t =
      I.upar (coreT I.Pp GG (physLetterT T R) FamK BlkK MultXK _ t).2.2.1.1 (rowT I.Pp GG (physLetterT T R) RowK _ t) +
        I.upar (coreT I.Pp GG (physLetterT T R) FamK BlkK MultXK _ t).2.2.1.2 (colT I.Pp GG (physLetterT T R) ColK _
          t) +
      parI (tupT PΦ PL (sOf (physRoles T R)) MTupK ((physRoles T R).letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd (physRoles T R) b; split <;> omega⟩) := by
  rw [tupT_cutX_mult (physRoles T R) I.Pp GG (physLetterT T R) (cutFamK I R famA) (cutMultK I R hμ rowA colA)
    (cutEnc T I R Kx) (cutIdxK I R rowA rowX) (cutIdxK I R colA colX) (cutBlkK I R famA blkX) (cutMultXK I R multX m₀)
    (cutEncA T I R Kx) (cutEncE T I R Kx) (cutEncX T I R Kx) (cutIotaK I R) b t
    ⟨if b then 2 else 1, by have := sOf_odd (physRoles T R) b; split <;> omega⟩ (by cases b <;> rfl),
    cutSlot_parX I R multPar parI hpS]
  simp only [cutGammaK, cutParT, cutCorePar_X]
  cases b <;> rfl

end Slots

end GaugeLaws

/-- **The parity sums of the keyed blocks at the cut** (Lemma 17.27; the statement): for the data of a coherent
matrix-unit gauge at the cut, with the frames with matrix indices (`cutFrM`) at the encodings of the index slots
(`cutSlotE`), the parities `parI` of the index slots have the same sum at the positions of every slot letter at all
nonzero entries of each block (`KeySumFacts`), so that the frames are homogeneous (`homogMat_keyFrL`,
`homogMat_keyFrRL`, `homogMat_keyPlainML`). -/
def CutKeySums [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    (hμ : I.μ = 1) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
    (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX)
    (parI : Fin (cutSlotN T I R Kx) → ZMod 2) : Prop :=
  let dflt := cutDfltK I
  let fam := cutFamK I R famA
  let mult := cutMultK I R hμ rowA colA
  let rowI := cutIdxK I R rowA rowX
  let colI := cutIdxK I R colA colX
  let blkXM := cutBlkK I R famA blkX
  let multXM := cutMultXK I R multX m₀
  let ιAM := cutIotaK I R
  let H : GaugeTags (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp GG (physLetterT T R) I.Tf I.grOf
      (· = cutL .even) fam mult I.tagIx :=
    gaugeTagsM (ρ := physRoles T R) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (P := I.Pp)
      (σ' := physLetterT T R) (LB := cutLB T R) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even))
      (tagIx := I.tagIx) (ML := I.mL) (MR := I.mR) (ιg := I.ιA (cutL .even)) (blkOf := I.blkOf) (V := V)
      (famA := famA) (rowA := rowA) (colA := colA) (blkX := blkX) (rowX := rowX) (colX := colX) (multX := multX)
      (liveX := liveX) (πX := πX) (dflt := dflt) (TF := I.TF) (hMA := cut_ma I hμ) (hone := I.hone)
      (hsub := I.hsub) (hM := I.hM) (hGM := hGM)
      (hsortTagged := fun x hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · rfl
        · exact absurd rfl (hX o))
      (htagGrade := fun x v hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · exact I.htagGrade v
        · exact absurd rfl (hX o))
      (hxShift := fun b l l' i => cutTrXL_smul b (I.hxShift b l l' i)) (hlines := I.hlines)
  let hinjA := cutM_hinjA (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  let hinjX := cutM_hinjX (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀)
    (hσ := (compiledLetterIdx Lf.period).symm.injective) (hGM := hGM)
  let enc := cutEnc T I R Kx
  let encA := cutEncA T I R Kx
  let encE := cutEncE T I R Kx
  let encX := cutEncX T I R Kx
  let crd : I.Gl × Fin (cutSlotN T I R Kx) ↪ Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) :=
    (Fintype.equivFin _).toEmbedding
  KeySumFacts crd parI PK MFr MTup

/-- **The typed record evaluation from the inputs at the cut and a graded coherent matrix-unit gauge on the record
field** (Lemmas 17.20 and 17.27): on blocks of type M with multiplicity one on the corners of `A`
(`hμ`), with the matrix units of any parities, when the embedding of the record field reaches the numbers of
`nonempty_faceEntries_cutRecord` and the keyed blocks have constant parity sums at the index slots (`hF`), so that
the frames are homogeneous of their shifts (`keyFrSh`). The parities of the coordinates are those of the gauge
(`CutGaugeMPar`, `cutCorePar`), the projectors of the tags of the typed `X` are even, their components being
components of even maps along even opened points (`codeCompOf_even`), the coupon maps carry the units with the signs
of the parities (`cutCouponUnitLaws`), and the implementers are homogeneous (`CutRecordCore.himplDeg`). -/
theorem nonempty_faceEntries_cutRecordOdd [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hRf : ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z)
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
    (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX)
    (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)
    (hGP : CutGaugeMPar (physRoles T R) (physLetterT T R)
      (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar)
    (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (withReaders (physTables T R).signature).coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (withReaders (physTables T R).signature).input a ∨
        (x :: w) <:+ (withReaders (physTables T R).signature).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := BPal) PL [x] w) l m))
    (hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
        EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m))
    (hGK : ∀ c h (l m : I.J₀), EntriesIn KR
      (I.Rg.map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D), EntriesIn KR
      (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)))
    (hSK : ∀ x, I.rqScale x ∈ RingHom.fieldRange R.L.complexEmbedding)
    (hPK : ∀ x (l m : I.J₀), EntriesIn KR
      (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m))
    (hF : ∀ parI : Fin (cutSlotN T I R Kx) → ZMod 2, parI 0 = 0 →
      (∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a) →
      CutKeySums T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM parI) :
    Nonempty (FaceEntries P) := by
  have : Nonempty I.J₀ := ⟨I.x₀⟩
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  have hK : ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, star z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.star_mem_range R hz
  have hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := BPal) (0 : Mat (BPal).dim X Y) :=
    rReal_zero_cutPalB I.toCutPalData
  -- the data of the coordinates from the gauge
  let dflt := cutDfltK I
  let fam := cutFamK I R famA
  let mult := cutMultK I R hμ rowA colA
  let rowI := cutIdxK I R rowA rowX
  let colI := cutIdxK I R colA colX
  let blkXM := cutBlkK I R famA blkX
  let multXM := cutMultXK I R multX m₀
  let liveI := cutLiveK I R liveX
  let ιAM := cutIotaK I R
  have H : GaugeTags (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp GG (physLetterT T R) I.Tf I.grOf
      (· = cutL .even) fam mult I.tagIx :=
    gaugeTagsM (ρ := physRoles T R) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (P := I.Pp)
      (σ' := physLetterT T R) (LB := cutLB T R) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even))
      (tagIx := I.tagIx) (ML := I.mL) (MR := I.mR) (ιg := I.ιA (cutL .even)) (blkOf := I.blkOf) (V := V)
      (famA := famA) (rowA := rowA) (colA := colA) (blkX := blkX) (rowX := rowX) (colX := colX) (multX := multX)
      (liveX := liveX) (πX := πX) (dflt := dflt) (TF := I.TF) (hMA := cut_ma I hμ) (hone := I.hone)
      (hsub := I.hsub) (hM := I.hM) (hGM := hGM)
      (hsortTagged := fun x hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · rfl
        · exact absurd rfl (hX o))
      (htagGrade := fun x v hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · exact I.htagGrade v
        · exact absurd rfl (hX o))
      (hxShift := fun b l l' i => cutTrXL_smul b (I.hxShift b l l' i)) (hlines := I.hlines)
  -- the index slots at the cut
  have hexM := cutM_hexM (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hinjA := cutM_hinjA (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  have hinjX := cutM_hinjX (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  have hL := cutM_hL (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hR := cutM_hR (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  -- the encodings of the strands, disjoint and avoiding the index zero, and the parities of the index slots
  let enc := cutEnc T I R Kx
  let encA := cutEncA T I R Kx
  let encE := cutEncE T I R Kx
  let encX := cutEncX T I R Kx
  have : Nonempty (I.Gl × Fin (cutSlotN T I R Kx)) := ⟨(1, 0)⟩
  have : NeZero (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) := ⟨Fintype.card_ne_zero⟩
  let crd : I.Gl × Fin (cutSlotN T I R Kx) ↪ Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) :=
    (Fintype.equivFin _).toEmbedding
  obtain ⟨parI, hp0, hpS⟩ := exists_slotPar (cutSlotE T I R Kx) (cutSlotPar I R multPar)
    (cutSlotE_ne_zero T I R Kx)
  let parS : Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) → ZMod 2 := fun s =>
    parI ((Fintype.equivFin (I.Gl × Fin (cutSlotN T I R Kx))).symm s).2
  have hpar : ∀ g j, parS (crd (g, j)) = parI j := fun g j =>
    congrArg (fun p => parI p.2) ((Fintype.equivFin (I.Gl × Fin (cutSlotN T I R Kx))).symm_apply_apply (g, j))
  have hKS : KeySumFacts crd parI PK MFr MTup := hF parI hp0 hpS
  -- the parities of the coordinates
  let Γc := cutGammaK I R V hGM.unitary famA rowA colA rowX colX blkX multX m₀ τA multPar
  have hptX := cutPtX_par I R m₀ hGM τA multPar hGP
  have hpU := cutSlot_unit I R m₀ hGM hμ parI hp0
  have hΓX := cutParT_X I R m₀ hGM τA multPar hμ parI hpS
  have hblkA := cutBlkK_coreA I R GG famA blkX multX m₀
  -- the controlled projectors
  have hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R BPal PΦ PC I.toCutPalData.RQl QBl I.e z = ptAt PΦ PL PPt (List.ofFn z) := fun z =>
    physPj_gauge T R BPal I.Pp GG I.C I.toCutPalData.RQl QBl I.e I.tagTr I.lineR cutTrXL I.Tf I.grOf (· = cutL .even)
      fam mult I.tagIx H (cutRecord_hRQAl T I R) z
  -- the entries of the gauged fibre lie in the range of the embedding
  have hQ : ∀ x b c i, EntriesIn KR (codeCompOf PC ⟨I.RQ x, (QB x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_gauge_entriesIn I.C hK V hGM.unitary hVK _ b c i
      ((congrArg (fun j => EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c j))
        (I.e.apply_symm_apply i)).mp (hQK x b c (I.e.symm i)))
  have hQl : ∀ x b c i, EntriesIn KR (codeCompOf PC ⟨I.toCutPalData.RQl x, (QBl x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_smul_entriesIn PC (inv_mem (hSK x)) ⟨I.RQ x, (QB x).mem⟩ b c i (hQ x b c i)
  have hPGe : ∀ x b c, EntriesIn KR (PG x b c) := fun x b c =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hPK x b c)
  have hUe : ∀ (x : Fin (physTables T R).letters) (b c : I.J₀),
      EntriesIn KR ((PΦ).map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn KR ((PΦ).map ⟨_, mem_unitR' (.letter (PL x))⟩ b c) := fun x b c =>
    ⟨gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hUK x b c).1,
      gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hUK x b c).2⟩
  have hGe : ∀ c h b d, EntriesIn KR ((PΦ).map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ b d) := fun c h b d =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b d (hGK c h b d)
  have hJe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (ofList PL [x]) (ofList PL w) b c) := fun a x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK a.1 x w h b c).2.1
  have hAe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).map (appInv (F := BPal) PL [x] w) b c) := fun a x w h b c =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hJK a.1 x w h b c).2.2
  have hJLe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (.letter (PL x)) (ofList PL w) b c) := fun a x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK a.1 x w h b c).1
  have hJLc : ∀ (k : Fin (physTables T R).signature.coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (physTables T R).signature.input k ∨ (x :: w) <:+ (physTables T R).signature.output k) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (.letter (PL x)) (ofList PL w) b c) := fun k x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK (Fin.castAdd _ k) x w
      (h.imp (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_input_coupon _ k)).mpr h')
        (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_output_coupon _ k)).mpr h')) b c).1
  -- the tag of the tables carrying the rest of the read projections
  let t₀ : Fin I.D := ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩
  refine (nonempty_faceEntries_cutM (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (C₀ := I.C) (O := BOps)
    (RQℓ := I.toCutPalData.RQl) (hRQℓ := QBl) (RQ := I.RQ) (h_rq := QB) (gR := gRZ T R I.Z) (hgR := GB)
    (hzero := hzero) (e := I.e)
    (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf)
    (tagged := (· = cutL .even)) (fam := fam) (mult := mult) (tagIx := I.tagIx) (enc := enc) (H := H) (crd := crd)
    (rowI := rowI) (colI := colI) (blkX := blkXM) (multX := multXM) (liveI := liveI) (encA := encA) (encE := encE)
    (encX := encX)
    (ιA := ιAM) (ML := I.mL) (MR := I.mR) (hexM := ?hexM) (hinjA := ?hinjA) (hinjX := ?hinjX) (hL := ?hL)
    (hR := ?hR) (x₀ := I.x₀) (hO := ?hO) (finite := ?finite) (hL₀ := ?hL₀) (hιA := ?hιA) (hιg := ?hιg)
    (hAdual := ?hAdual) (hXdual := ?hXdual) (hXtr := ?hXtr) (hLdual := ?hLdual) (LB := cutLB T R)
    (hcupM := ?hcupM) (hRQA := ?hRQA) (h_rq_al := ?h_rq_al) (hRQX := ?hRQX) (h_rq_xl := ?h_rq_xl) (hQL := ?hQL)
    (hQR := ?hQR) (hQLl := ?hQLl) (hQRl := ?hQRl) (hAbsQ := ?hAbsQ) (hliveA := ?hliveA)
    (PXf := fun o b c => I.readProjL R (.odd o) b c) (hPXlive := ?hPXlive) (hQPXl := ?hQPXl)
    (htrXL := ?htrXL) (htagIx := ?htagIx) (blkXv := I.blkXv) (h_rq_xblkl := I.toCutRecordCore.h_rq_xblkl)
    (hRQXblk := I.hRQXblk)
    (hmulL := fun o => (I.hmActX o).mulL) (hmulR := fun o => (I.hmActX o).mulR)
    (hcommLR := fun o => (I.hmActX o).commLR) (Im := I.impl) (upar := I.upar)
    (parP := fun y => I.par (.letter y)) (lamL := cutLineParity I.toCutRecordCore) (hU := cutCouponUnitLaws T I R)
    (wIm := I.implDeg) (hIm := I.himplDeg) (Γc := Γc) (hgΓ := ?hgΓ) (hΓt := ?hΓt)
    (frSh := keyFrSh R.L.complexEmbedding crd parS parI PK MFr MTup) (parI := parI)
    (parS := parS) (hpar := hpar) (hpE := fun l j r => hpS (.inr (.inr (.inl (l, j, r)))))
    (blkA := fun g => (I.blkOf g).1) (hblkA := hblkA)
    (hpA := fun l g r => cutSlot_parA I R multPar parI hpS (l, g, r)) (hp0 := hp0) (hpU := hpU) (hΓX := hΓX)
    (hfrL := homogMat_keyFrL R.L.complexEmbedding crd parS parI PK MFr MTup hKS)
    (hfrRL := homogMat_keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd parS parI PK MFr MTup hKS)
    (hplainL := fun sl τ l h => homogMat_keyPlainML R.L.complexEmbedding crd parS parI PK MFr MTup hpar hKS sl τ l h)
    (hBlk := ?hBlk) (hGL := ?hGL)
    (hroot := ?hroot)
    (hCI := ?hCI) (h4C := ?h4C) (w := tableVec RMat (recTagA PΦ (physLetterT T R) RdF PG t₀)) (hf := ?hf)
    (hw := ?hw)
    (htrans10 := ?htrans10) (htrans4 := ?htrans4)).1
  case hexM => exact hexM
  case hinjA => exact hinjA
  case hinjX => exact hinjX
  case hL => exact hL
  case hR => exact hR
  case hO => exact I.hO
  case finite => exact I.toCutPalData.finiteB
  case hL₀ =>
    exact loopAverage_of_labels I.C I.x₀ (ω_rRealB I.toCutPalData) I.Mk I.hMk I.hpass I.y I.qw I.hqw
      I.toCutRecordCore.hdep_b I.hwt
  case hιA => exact cutIota_invol (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.hιA
  case hιg => exact cutIota_grade (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.grOf I.hιg
  case hAdual => exact cutM_hAdual (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  case hXdual => exact cutM_hXdual (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  case hXtr => exact cutTrXL_dual
  case hLdual => exact I.hLdual
  case hcupM =>
    have hc := cutM_hcupM (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf) (tagIx := I.tagIx) (dflt := dflt)
      (m₀ := m₀) (enc := enc) (encA := encA) (encE := encE) (encX := encX) (hσ := hσ) (hGM := hGM) (hιg := I.hιA)
      (hιgr := I.hιg) (mult := mult) (hXtr := cutTrXL_dual)
    intro x l m s' t hs' ht
    exact hc x l m s' t hs' ht
  case hRQA => exact cutRecord_hRQA T I R
  case h_rq_al => exact cutRecord_hRQAl T I R
  case hRQX => exact I.hRQX
  case h_rq_xl => exact fun o v b c hc => I.toCutRecordCore.h_rq_xl o v b c hc
  case hQL => exact fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm
  case hQR => exact fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm
  case hQLl => exact fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm
  case hQRl => exact fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm
  case hAbsQ => exact cutRecord_hAbsQ T I R
  case hliveA => exact cutM_liveA (physRoles T R) (physLetterT T R) liveX
  case hPXlive => exact fun o b c => cutM_projX (Tf := I.Tf) (hσ := hσ) (hGM := hGM) (b := o) (l := b) (m := c)
  case hQPXl => exact fun o v b c => ⟨(I.h_rq_pl _ v b c).2, (I.h_rq_pl _ v b c).1⟩
  case htrXL => exact cutTrXv_smul I.tagTr
  case htagIx => exact I.htagIx
  case hgΓ => exact cutGammaK_colBlocks I R m₀ hGM τA multPar hGP
  case hΓt => exact cutGammaK_comm_gaugePt I R m₀ hGM τA multPar hGP
  case hBlk => exact fun bw => physLegLaw_blockB I.toCutPalData T R bw
  case hGL =>
    exact physGuardLaws_gauge (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (gR := gRZ T R I.Z)
      (hgR := GB) (hzero := hzero) (rdF := RdF) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL)
      (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even)) (fam := fam) (mult := mult) (tagIx := I.tagIx)
      (ptX := PtX) (H := H) (hGRcopy := I.hGRcopy R) (hGRcounit := I.hGRcounit R)
  case hroot =>
    exact physRoot_gauge (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (gR := gRZ T R I.Z)
      (hgR := GB) (hzero := hzero) (rdF := RdF) (H := H) (crd := crd) (Fr := MFr) (tup := MTup) (hFr := rfl)
      (hGRroot := I.hGRroot R)
  case hCI => exact cutRecord_coefInclusion T I R GG hK PPt hPj hQl hQ hUe hGe hJe hAe hJLe
  case h4C => exact fun G => physH4C_gRZB I.toCutPalData T R PΦ G
  case hf => exact cutRecord_tables_entries T I R hRf GG hK hGe hJLc hQ hPGe t₀
  case hw => exact cutRecord_tables_complete T I R GG t₀
  case htrans10 => exact cutRecord_tables_closed T I R GG t₀
  case htrans4 =>
    exact fun E c₁ _ _ _ h => (congrArg (fun M => c₁ * Expr.value (pdim PΦ PL) M E () ())
      (vecMat_tableVec _ (recTagA PΦ (physLetterT T R) RdF PG t₀))).trans h

/-- **A graded coherent matrix-unit gauge at the cut passes between record fields**: its fields involve the record
field only through the letters of the physical record tables. -/
theorem cutGaugeMPar_of_field [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra extra' : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (R' : PhysRecordField P (physCover T extra'))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx)
    (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)
    (h : CutGaugeMPar (physRoles T R') (physLetterT T R')
      (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar) :
    CutGaugeMPar (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar :=
  ⟨h.gradA, h.partnerA, h.gradX, h.gradLine⟩

/-- **The parity sums of the keyed blocks at the cut** (`CutKeySums`) for all the data of a graded coherent
matrix-unit gauge at the cut and all parities of the index slots with the values `cutSlotPar` on the encodings and
zero at the index zero. -/
def CutKeySumsExists : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
    [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 1)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
    (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX)
    (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2),
    CutGaugeMPar (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar →
    ∀ parI : Fin (cutSlotN T I R Kx) → ZMod 2, parI 0 = 0 →
      (∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a) →
      CutKeySums T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM parI

/-- **The records assembly at the cut on balanced blocks of type M from the parity sums of the keyed blocks**
(Lemma 17.27): a first record field carries a graded coherent matrix-unit gauge at the cut
(`exists_cutGaugeMPar_inputs`, the tags of `A` and the cups being even: `CutRecordCore.hTfPar`,
`CutRecordCore.hcupPar`); a record field covering the numbers of `cutNumsR`, with its section taken on the range of
its embedding, carries the gauge (`cutGaugeM_of_field`, `cutGaugeMPar_of_field`) and the entries of the finitely many
tables of the assembly; so the physical record tables have a typed record evaluation
(`nonempty_faceEntries_cutRecordOdd`), with the entries at the face labels. -/
theorem cutAssemblyOddFaceStatement_of_keySums (hF : CutKeySumsExists) :
    CutAssemblyOddFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀) := by
  intro _ T I hμ _
  -- a graded coherent matrix-unit gauge on a first record field
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hσ₁ : Function.Injective (physLetterT T R₁) := (compiledLetterIdx Lf.period).symm.injective
  obtain ⟨V, famA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, τA, multPar, hGM₁, hGP₁⟩ :=
    exists_cutGaugeMPar_inputs T I hμ R₁ hσ₁ I.hTfPar (fun x l m => I.toCutRecordCore.hcupPar R₁ x l m)
  -- the final record field, covering the numbers of the assembly, with its section on the range of its embedding
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T (cutNumsR T I R₁ V) I.htag
    (isAlgebraic_of_mem_cutNumsR T I R₁ V hGM₁.alg)
  obtain ⟨R, hRf⟩ : ∃ R : PhysRecordField P (physCover T (cutNumsR T I R₁ V)),
      ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z :=
    ⟨R₀.withRange, fun z hz => rangeSection_spec R₀.L.complexEmbedding hz⟩
  have hGR : ∀ z ∈ cutNumsR T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.mem_range R (Finset.mem_union_right _ hz)
  have hG : ∀ z ∈ cutNums T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGR z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hGM := cutGaugeM_of_field T I R R₁ V famA rowA colA blkX rowX colX multX liveX πX hGM₁
  have hGP := cutGaugeMPar_of_field T I R R₁ V famA rowA colA blkX rowX colX multX τA multPar hGP₁
  exact nonempty_faceEntries_cutRecordOdd T I hμ R hRf V famA rowA colA blkX rowX colX multX 0 liveX πX hGM τA
    multPar hGP (cutNums_V T I R₁ V hG) (fun a x w h l m => cutNums_J T I R₁ V hG a x w h l m)
    (cutNums_U T I R₁ V hG) (cutNums_C T I R₁ V hG R) (fun x b c v => cutNums_Q T I R₁ V hG x b c v)
    (fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)))))
    (fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        mem_entrySet _ i j⟩⟩⟩)))
    (fun parI h0 hS => hF T I hμ R V famA rowA colA blkX rowX colX multX 0 liveX πX hGM τA multPar hGP parI h0 hS)

/-- **The records assembly at the cut on balanced blocks of type M with odd matrix units, with the entries at the face
labels** (`CutAssemblyOddFaceExists`) from the parity sums of the keyed blocks at the cut (`CutKeySumsExists`). -/
theorem cutAssemblyOddFaceExists (hF : CutKeySumsExists) : CutAssemblyOddFaceExists :=
  cutAssemblyOddFaceStatement_of_keySums hF

/-- **The records assembly at the cut on balanced blocks of type M** (`CutAssemblyOddStatement`) from the parity sums
of the keyed blocks at the cut (`cutAssemblyOddFaceStatement_of_keySums`). -/
theorem cutAssemblyOddStatement_of_keySums (hF : CutKeySumsExists) :
    CutAssemblyOddStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀) := by
  intro _ T I hμ hπ
  exact (cutAssemblyOddFaceStatement_of_keySums hF T I hμ hπ).map FaceEntries.eval

/-- **The records assembly at the cut on balanced blocks of type M with odd matrix units** (`CutAssemblyOddExists`)
from the parity sums of the keyed blocks at the cut (`CutKeySumsExists`). -/
theorem cut_assembly_odd_exists (hF : CutKeySumsExists) : CutAssemblyOddExists :=
  CutAssemblyOddFaceExists.toExists (cutAssemblyOddFaceExists hF)

end OddAssembly

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
