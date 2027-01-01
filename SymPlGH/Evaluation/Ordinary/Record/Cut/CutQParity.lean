module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeGens
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyOdd
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutGradeKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WordGradingKron
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The parity of the coordinates at the cut in a coherent matrix-unit gauge of type Q

See Lemma 17.16.

A letter operator assembled from parity operators of the fibres of a letter is the parity operator of the parities of
the coordinates (`letterBlocksOp_gradingOp`). A diagonal operator with entries `±1` is the parity operator of the signs
of its diagonal (`gradingOp_signRead`).

In a coherent matrix-unit gauge of type Q at the cut with the gradings of the fibre on the carriers, the gauge carries
the grading of the fibre of every letter to a parity operator (`cutQGr_gauge`): on `A` and the typed `X` by the
gradings of the gauge, on a line because its fibre has at most one coordinate at a pair of labels. The parity of the
coordinates (`cutQΓ`) is the sum of the parity of the carriers (`cutQΓc`, whose operator is the grading `gaugePar` of
the gauge) and a correction (`cutQγ`) that is the parity `cutQgl` of the line at the left label of a coordinate of a
line and zero on the other letters (`cutQ_hs`, `cutQ_hγ`, `cutQ_hgl0`); the coordinates of a line join the labels of
its step (`cutQ_hl`), and the parity of the carriers keeps every coordinate (`cutQ_hzc`).

The components of the even controlled projectors at the opened points are even in the gauge (`cutQ_codeComp_even`), so
the reader projectors commute with the parity of the coordinates (`cutQ_hΓP`). On the Kronecker coordinates of a list
the parity of the coordinates is the grading of the fibre of the word of the list (`cutQΓ_kronAt`, the tensor maps being
even), and the families of the coupon atoms (the coupon maps are even) and of the reader atoms (the unitors and the
components of the controlled projectors are even) commute with it (`cutQ_hΨF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.Super (gradingOp sgn)
open Matrix
open scoped Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Parity operators from blocks -/

section Blocks

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **The parity of the Kronecker coordinates of a letter** from parities of the coordinates of its fibres. -/
def gradOfFib (g : ∀ (x : Fin n) (a b : J₀), Φ.Idx (.letter (σ x)) a b → ZMod 2) (x : Fin n)
    (s : Fin (pdim Φ σ x)) : ZMod 2 :=
  g x ((totEquiv Φ σ x).symm s).1.1 ((totEquiv Φ σ x).symm s).1.2 ((totEquiv Φ σ x).symm s).2

/-- The grade of a total coordinate is the grade of its fibre index. -/
theorem gradOfFib_tot (g : ∀ (x : Fin n) (a b : J₀), Φ.Idx (.letter (σ x)) a b → ZMod 2) (x : Fin n) (p : J₀ × J₀)
    (c : Φ.Idx (.letter (σ x)) p.1 p.2) : gradOfFib Φ σ g x (totEquiv Φ σ x ⟨p, c⟩) = g x p.1 p.2 c := by
  have key : ∀ u v : TotW Φ (.letter (σ x)), u = v → g x u.1.1 u.1.2 u.2 = g x v.1.1 v.1.2 v.2 := by
    rintro u _ rfl; rfl
  exact key _ _ (Equiv.symm_apply_apply _ _)

/-- **A letter operator assembled from parity operators of the fibres is the parity operator of the parities of the
coordinates.** -/
theorem letterBlocksOp_gradingOp (g : ∀ (x : Fin n) (a b : J₀), Φ.Idx (.letter (σ x)) a b → ZMod 2) (x : Fin n) :
    letterBlocksOp Φ σ (fun x a b => gradingOp (g x a b)) x = gradingOp (gradOfFib Φ σ g x) := by
  classical
  ext s s'
  obtain ⟨⟨p, c⟩, rfl⟩ := (totEquiv Φ σ x).surjective s
  rw [letterBlocksOp_apply_tot, Finset.sum_eq_single c (fun k _ hk => by
    rw [gradingOp, diagonal_apply_ne _ (Ne.symm hk), zero_mul]) (fun h => absurd (Finset.mem_univ c) h)]
  rw [gradingOp, diagonal_apply_eq, gradingOp, diagonal_apply, gradOfFib_tot]
  by_cases h : totEquiv Φ σ x ⟨p, c⟩ = s'
  · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

/-- **The parity operator of the Kronecker coordinates read through the letter columns** is the parity operator of the
parities of the fibre coordinates. -/
theorem colBlocks_gradOfFib (g : ∀ (x : Fin n) (a b : J₀), Φ.Idx (.letter (σ x)) a b → ZMod 2) (x : Fin n)
    (a b : J₀) : colBlocks Φ σ (fun x => gradingOp (gradOfFib Φ σ g x)) x a b = gradingOp (g x a b) := by
  rw [Ribbon.colBlocks_gradingOp]
  congr 1
  funext i
  exact gradOfFib_tot Φ σ g x (a, b) i

end Blocks

section Signs

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

open Classical in
/-- The signs of the diagonal of an operator. -/
def signRead (M : Matrix α α ℂ) (c : α) : ZMod 2 := if M c c = -1 then 1 else 0

/-- Reading the signs of a grading operator recovers the grading. -/
theorem signRead_eq_of (M : Matrix α α ℂ) (g : α → ZMod 2) (h : M = gradingOp g) : signRead M = g := by
  classical
  subst h
  funext c
  simp only [signRead, gradingOp, diagonal_apply_eq]
  rcases zmod2_zero_or_one (g c) with h | h
  · rw [h]; norm_num [sgn]
  · rw [h]; norm_num [sgn]

/-- **A parity operator is the parity operator of the signs of its diagonal.** -/
theorem gradingOp_signRead (g : α → ZMod 2) : gradingOp (signRead (gradingOp g)) = gradingOp g := by
  rw [signRead_eq_of _ g rfl]

/-- The sign of a bit is `(-1)` to the bit. -/
theorem sgn_fin2 (k : Fin 2) : sgn (if k.val = 0 then 0 else 1) = (-1 : ℂ) ^ k.val := by
  rcases k with ⟨_ | _ | n, hk⟩
  · simp [sgn]
  · simp [sgn]
  · omega

/-- The grading operator of the zero grading is the identity. -/
theorem gradingOp_zero' : gradingOp (fun _ : α => (0 : ZMod 2)) = (1 : Matrix α α ℂ) := by
  ext i j
  rw [gradingOp, diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [sgn]

/-- **An operator on a space with at most one coordinate commutes with every operator.** -/
theorem conj_subsingleton [Subsingleton α] (U M : Matrix α α ℂ) (hU : U * Uᴴ = 1) : U * M * Uᴴ = M := by
  ext i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  have hs : ∀ k : α, k = i := fun k => Subsingleton.elim k i
  have h1 : U i i * star (U i i) = 1 := by
    have := congrFun (congrFun hU i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => absurd (hs k) hk)
      (fun h => absurd (Finset.mem_univ i) h), Matrix.one_apply_eq] at this
    simpa [Matrix.conjTranspose_apply] using this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => absurd (hs k) hk) (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single i (fun k _ hk => absurd (hs k) hk) (fun h => absurd (Finset.mem_univ i) h)]
  calc U i i * M i i * star (U i i) = (U i i * star (U i i)) * M i i := by ring
    _ = M i i := by rw [h1, one_mul]

end Signs

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

section Gauge

variable {K₀ : ℕ}
  (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin K₀}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ} {Mq : QMultCoords K₀}
  (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      Mq)
  (hGrA : ∀ l m, GrA l m = gradingOp (I.par (.letter (cutL .even)) l m))
  (hGrX : ∀ b l m, GrX b l m = gradingOp (I.par (.letter (cutL (.odd b))) l m))
  (Hp : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
  (hpA : ∀ l m, Hp (cutL .even) l m = GrA l m) (hpX : ∀ b l m, Hp (cutL (.odd b)) l m = GrX b l m)
  (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1)

set_option hygiene false in
local notation "PΦ" => (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary)).fibre

/-- **The parity of the coordinates of the fibres of the letters in the gauge**: the signs of the diagonal of the
gauge of the grading of the fibre. -/
def cutQGr (x : Fin (physTables T R).letters) (l m : I.J₀) : I.Rg.Idx (.letter (PL x)) l m → ZMod 2 :=
  signRead (V (PL x) l m * gradingOp (I.par (.letter (PL x)) l m) * (V (PL x) l m)ᴴ)

/-- **The parity of the carriers of the coordinates of the fibres of the letters in the gauge**: the signs of the
diagonal of the gauge of the grading `Hp` of the carriers. -/
def cutQGrC (x : Fin (physTables T R).letters) (l m : I.J₀) : I.Rg.Idx (.letter (PL x)) l m → ZMod 2 :=
  signRead (V (PL x) l m * Hp (PL x) l m * (V (PL x) l m)ᴴ)

/-- The physical letter map is injective. -/
theorem physLetter_injective : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective

include hQ hGrA hGrX in
/-- **The gauge carries the grading of the fibre of every letter to a parity operator** (Section 17, Clifford
summands): on `A` and on the typed `X` and its dual by the gradings of the gauge, on a line since its fibre has at
most one coordinate at a pair of labels. -/
theorem cutQGr_gauge (x : Fin (physTables T R).letters) (l m : I.J₀) :
    V (PL x) l m * gradingOp (I.par (.letter (PL x)) l m) * (V (PL x) l m)ᴴ = gradingOp (cutQGr I R V x l m) := by
  unfold cutQGr
  suffices h : ∃ g, V (PL x) l m * gradingOp (I.par (.letter (PL x)) l m) * (V (PL x) l m)ᴴ = gradingOp g by
    obtain ⟨g, hg⟩ := h
    rw [hg, gradingOp_signRead]
  have e : x = (physRoles T R).letter ((compiledLetterIdx Lf.period).symm x) :=
    ((compiledLetterIdx Lf.period).apply_symm_apply x).symm
  generalize (compiledLetterIdx Lf.period).symm x = y at e
  subst e
  cases y with
  | even =>
    refine ⟨fun c => if (multA l m c).val = 0 then 0 else 1, ?_⟩
    rw [show gradingOp (I.par (.letter (PL ((physRoles T R).letter .even))) l m) = GrA l m from (hGrA l m).symm,
      hQ.parA]
    congr 1
    funext c
    exact (sgn_fin2 _).symm
  | odd b =>
    refine ⟨fun c => if (Mq.bit (multX b l m c)).val = 0 then 0 else 1, ?_⟩
    rw [show gradingOp (I.par (.letter (PL ((physRoles T R).letter (.odd b)))) l m) = GrX b l m from
      (hGrX b l m).symm, hQ.parX]
    congr 1
    funext c
    exact (sgn_fin2 _).symm
  | line r d =>
    refine ⟨I.par _ l m, ?_⟩
    have hc := I.hlines (r, d) l m
    have hsub : Subsingleton (I.Rg.Idx (.letter (PL ((physRoles T R).letter (CompiledLetter.line r d)))) l m) :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        rw [show Fintype.card (I.Rg.Idx (.letter (PL ((physRoles T R).letter (CompiledLetter.line r d)))) l m) = _
          from hc]
        split <;> omega)
    exact conj_subsingleton _ _ (hQ.unitary _ l m).2

omit [NeZero Lf.period] in
/-- Every physical letter is the strand, an odd letter, or a line letter. -/
theorem physLetter_cases (x : Fin (physTables T R).letters) :
    x = (physRoles T R).letter .even ∨ (∃ b, x = (physRoles T R).letter (.odd b)) ∨
      ∃ ℓ : LineLetter Lf.period, x = (physRoles T R).letter (CompiledLetter.ofLine ℓ) := by
  have e : x = (physRoles T R).letter ((compiledLetterIdx Lf.period).symm x) :=
    ((compiledLetterIdx Lf.period).apply_symm_apply x).symm
  generalize (compiledLetterIdx Lf.period).symm x = y at e
  subst e
  cases y with
  | even => exact Or.inl rfl
  | odd b => exact Or.inr (Or.inl ⟨b, rfl⟩)
  | line r d => exact Or.inr (Or.inr ⟨(r, d), rfl⟩)

omit [NeZero Lf.period] in
/-- Line letters with the same physical letter are equal. -/
theorem physLine_inj {ℓ ℓ' : LineLetter Lf.period}
    (h : (physRoles T R).letter (CompiledLetter.ofLine ℓ') = (physRoles T R).letter (CompiledLetter.ofLine ℓ)) :
    ℓ' = ℓ := by
  have e := (physRoles T R).letter_injective h
  obtain ⟨r', d'⟩ := ℓ'
  obtain ⟨r, d⟩ := ℓ
  simp only [CompiledLetter.ofLine, CompiledLetter.line.injEq] at e
  rw [e.1, e.2]

omit [NeZero Lf.period] in
/-- No line letter is the strand letter. -/
theorem physLine_ne_even (ℓ : LineLetter Lf.period) :
    (physRoles T R).letter (CompiledLetter.ofLine ℓ) ≠ (physRoles T R).letter .even := fun h => by
  have := (physRoles T R).letter_injective h
  simp [CompiledLetter.ofLine] at this

omit [NeZero Lf.period] in
/-- No line letter is an odd letter. -/
theorem physLine_ne_odd (ℓ : LineLetter Lf.period) (b : Bool) :
    (physRoles T R).letter (CompiledLetter.ofLine ℓ) ≠ (physRoles T R).letter (.odd b) := fun h => by
  have := (physRoles T R).letter_injective h
  simp [CompiledLetter.ofLine] at this

include hQ hGrA hGrX hpA hpX hpo in
/-- **The gauge carries the grading of the carriers to a parity operator**: the grading of the fibre on `A` and the
typed `X`, the identity on the lines. -/
theorem cutQGrC_gauge (x : Fin (physTables T R).letters) (l m : I.J₀) :
    V (PL x) l m * Hp (PL x) l m * (V (PL x) l m)ᴴ = gradingOp (cutQGrC I R V Hp x l m) := by
  unfold cutQGrC
  suffices h : ∃ g, V (PL x) l m * Hp (PL x) l m * (V (PL x) l m)ᴴ = gradingOp g by
    obtain ⟨g, hg⟩ := h
    rw [hg, gradingOp_signRead]
  rcases physLetter_cases R x with rfl | ⟨b, rfl⟩ | ⟨ℓ, rfl⟩
  · refine ⟨fun c => if (multA l m c).val = 0 then 0 else 1, ?_⟩
    rw [show Hp (PL ((physRoles T R).letter .even)) l m = GrA l m from hpA l m, hQ.parA]
    congr 1
    funext c
    exact (sgn_fin2 _).symm
  · refine ⟨fun c => if (Mq.bit (multX b l m c)).val = 0 then 0 else 1, ?_⟩
    rw [show Hp (PL ((physRoles T R).letter (.odd b))) l m = GrX b l m from hpX b l m, hQ.parX]
    congr 1
    funext c
    exact (sgn_fin2 _).symm
  · refine ⟨fun _ => 0, ?_⟩
    rw [hpo _ (CutGaugeQ.not_isQY _ (physLine_ne_even R ℓ) (fun ⟨b, h⟩ => physLine_ne_odd R ℓ b h)
      (physLetter_injective R)) l m, Matrix.mul_one, (hQ.unitary _ l m).2]
    exact gradingOp_zero'.symm

/-- **The parity of the coordinates at the cut in the gauge.** -/
def cutQΓ : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2 := gradOfFib PΦ PL (cutQGr I R V)

/-- **The parity of the carriers of the coordinates at the cut in the gauge.** -/
def cutQΓc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2 := gradOfFib PΦ PL (cutQGrC I R V Hp)

/-- **The correction of the parity of the coordinates on the lines.** -/
def cutQγ (x : Fin (physTables T R).letters) (s : Fin (pdim PΦ PL x)) : ZMod 2 :=
  cutQΓ I R V hQ x s - cutQΓc I R V hQ Hp x s

open Classical in
/-- **The parity of the lines at their left labels**, zero on the other letters. -/
def cutQgl (x : Fin (physTables T R).letters) (a : I.J₀) : ZMod 2 :=
  if h : ∃ ℓ : LineLetter Lf.period, (physRoles T R).letter (CompiledLetter.ofLine ℓ) = x then
    cutLineParity I h.choose a
  else 0

/-- **The parity of the coordinates is the parity of the carriers plus the correction** (the hypothesis `hs`). -/
theorem cutQ_hs (x : Fin (physTables T R).letters) (t : Fin (pdim PΦ PL x)) :
    cutQΓ I R V hQ x t = cutQΓc I R V hQ Hp x t + cutQγ I R V hQ Hp x t := by
  rw [cutQγ]
  ring

include hGrA hGrX hpA hpX hpo in
/-- **The gauge of the grading of the carriers is the parity operator of the parity of the carriers** (the link of
`CutGaugeQ.gaugePar` with `cutQΓc`). -/
theorem cutQ_gaugePar (x : Fin (physTables T R).letters) :
    hQ.gaugePar PRo PσL Hp x = gradingOp (cutQΓc I R V hQ Hp x) := by
  unfold CutGaugeQ.gaugePar cutQΓc
  rw [← letterBlocksOp_gradingOp]
  congr 1
  funext y a b
  exact cutQGrC_gauge I R V hQ hGrA hGrX Hp hpA hpX hpo y a b

/-- **The parity of the carriers keeps every coordinate** (the hypothesis `hzc`, for any live coordinates). -/
theorem cutQ_hzc {live : ∀ x, Fin (pdim PΦ PL x) → Prop} [∀ x, DecidablePred (live x)]
    (x : Fin (physTables T R).letters) (t : Fin ((liveCoords (fullCoords PΦ PL) live).dim x))
    (s : Fin (pdim PΦ PL x)) (h : gradingOp (cutQΓc I R V hQ Hp x) (liveEmb (fullCoords PΦ PL) live x t) s ≠ 0) :
    ∃ t', liveEmb (fullCoords PΦ PL) live x t' = s := by
  refine ⟨t, ?_⟩
  by_contra hne
  exact h (by rw [gradingOp, diagonal_apply_ne _ hne])

/-- **The correction vanishes off the lines.** -/
theorem cutQ_hgl0 (x : Fin (physTables T R).letters) (h : physLst T R I.lineR x = none) :
    cutQgl I R x = fun _ => 0 := by
  classical
  funext a
  unfold cutQgl
  rw [dite_eq_right_iff]
  rintro ⟨ℓ, rfl⟩
  rw [physLst_line] at h
  exact absurd h (by simp)

/-- **The coordinates of a line join the labels of its step** (the hypothesis `hl`). -/
theorem cutQ_hl (x : Fin (physTables T R).letters) (t : Fin (pdim PΦ PL x)) (π : Equiv.Perm I.J₀)
    (h : physLst T R I.lineR x = some π) :
    (coordLabels PΦ PL x t).2 = π (coordLabels PΦ PL x t).1 := by
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (totEquiv PΦ PL x).surjective t
  rw [coordLabels_totEquiv]
  rcases physLetter_cases R x with rfl | ⟨o, rfl⟩ | ⟨ℓ, rfl⟩
  · rw [physLst_even] at h; exact absurd h (by simp)
  · rw [physLst_sort T R I.lineR (isSortT_odd _ o)] at h; exact absurd h (by simp)
  · rw [physLst_line] at h
    obtain rfl := Option.some.inj h
    have hc := I.hlines ℓ a b
    by_contra hne
    rw [ite_eq_right hne] at hc
    have hp : 0 < Fintype.card (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a b) := Fintype.card_pos_iff.mpr ⟨c⟩
    omega

include hGrA hGrX hpA hpX hpo in
/-- **The correction is the parity of the line at the left label of a coordinate** (the hypothesis `hγ`). -/
theorem cutQ_hγ (x : Fin (physTables T R).letters) (t : Fin (pdim PΦ PL x)) :
    cutQγ I R V hQ Hp x t = cutQgl I R x (coordLabels PΦ PL x t).1 := by
  classical
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := (totEquiv PΦ PL x).surjective t
  rw [coordLabels_totEquiv, cutQγ, cutQΓ, cutQΓc, gradOfFib_tot, gradOfFib_tot]
  rcases physLetter_cases R x with rfl | ⟨o, rfl⟩ | ⟨ℓ, rfl⟩
  · have e : cutQGrC I R V Hp ((physRoles T R).letter .even) a b = cutQGr I R V ((physRoles T R).letter .even) a b := by
      unfold cutQGrC cutQGr
      rw [show Hp (PL ((physRoles T R).letter .even)) a b = GrA a b from hpA a b, hGrA]
      rfl
    have hg : cutQgl I R ((physRoles T R).letter .even) a = 0 := by
      unfold cutQgl
      rw [dite_eq_right_iff]
      rintro ⟨ℓ, h⟩
      exact (physLine_ne_even R ℓ h).elim
    rw [e, sub_self, hg]
  · have e : cutQGrC I R V Hp ((physRoles T R).letter (.odd o)) a b =
        cutQGr I R V ((physRoles T R).letter (.odd o)) a b := by
      unfold cutQGrC cutQGr
      rw [show Hp (PL ((physRoles T R).letter (.odd o))) a b = GrX o a b from hpX o a b, hGrX]
      rfl
    have hg : cutQgl I R ((physRoles T R).letter (.odd o)) a = 0 := by
      unfold cutQgl
      rw [dite_eq_right_iff]
      rintro ⟨ℓ, h⟩
      exact (physLine_ne_odd R ℓ o h).elim
    rw [e, sub_self, hg]
  · have hC : cutQGrC I R V Hp ((physRoles T R).letter (CompiledLetter.ofLine ℓ)) a b = fun _ => 0 := by
      unfold cutQGrC
      refine signRead_eq_of _ _ ?_
      rw [hpo _ (CutGaugeQ.not_isQY _ (physLine_ne_even R ℓ) (fun ⟨o, h⟩ => physLine_ne_odd R ℓ o h)
        (physLetter_injective R)) a b, Matrix.mul_one, (hQ.unitary _ a b).2]
      exact gradingOp_zero'.symm
    have hsub : Subsingleton (I.Rg.Idx (.letter (PL ((physRoles T R).letter (CompiledLetter.ofLine ℓ)))) a b) :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        rw [show Fintype.card (I.Rg.Idx (.letter (PL ((physRoles T R).letter (CompiledLetter.ofLine ℓ)))) a b) = _
          from I.hlines ℓ a b]
        split <;> omega)
    have hG : cutQGr I R V ((physRoles T R).letter (CompiledLetter.ofLine ℓ)) a b = I.par _ a b := by
      unfold cutQGr
      exact signRead_eq_of _ _ (conj_subsingleton _ _ (hQ.unitary _ a b).2)
    have hex : ∃ ℓ' : LineLetter Lf.period, (physRoles T R).letter (CompiledLetter.ofLine ℓ') =
        (physRoles T R).letter (CompiledLetter.ofLine ℓ) := ⟨ℓ, rfl⟩
    have hg : cutQgl I R ((physRoles T R).letter (CompiledLetter.ofLine ℓ)) a = cutLineParity I ℓ a := by
      unfold cutQgl
      rw [dite_eq_left_of_eq_true (eq_true hex), physLine_inj R hex.choose_spec]
    rw [hC, hG, hg, sub_zero]
    exact cutLineParity_apply I ℓ a b c

/-! ## The commutation laws of the parity -/

set_option hygiene false in
local notation "GQ" => (FibreGauge.ofLetters I.Rg V hQ.unitary)

set_option hygiene false in
local notation "PCQ" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C)

include hQ hGrA hGrX in
/-- **The components of an even map with a code leg on a letter at an opened point commute in the gauge with the
parity of the coordinates** (Section 17: the matrix units are even). -/
theorem cutQ_codeComp_even (Rq : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
      (.letter (PL x)) (.tensor codeLetter (.letter (PL x))))
    (hRq : ∀ x, RReal (F := cutPalB I.toCutPalData) (Rq x)) (x : Fin (physTables T R).letters) (l m : I.J₀)
    (i : Fin I.Dp) :
    V (PL x) l m * codeCompOf I.C ⟨Rq x, (hRq x).mem⟩ l m i * (V (PL x) l m)ᴴ * gradingOp (cutQGr I R V x l m) =
      gradingOp (cutQGr I R V x l m) * (V (PL x) l m * codeCompOf I.C ⟨Rq x, (hRq x).mem⟩ l m i * (V (PL x) l m)ᴴ) := by
  have hev := codeCompOf_even I.C I.par ⟨Rq x, (hRq x).mem⟩ l m i (I.hparMap _ l m) (fun y t hy => by
    have := I.hparJ codeLetter _ l m l (I.C.pv l i) y 1 t (by rw [one_smul]; exact I.hpvEven l i) hy
    rwa [one_mul] at this)
  have hc := conj_comm_of_comm (V (PL x) l m) _ _ (hQ.unitary _ l m).1 hev
  rw [cutQGr_gauge I R V hQ hGrA hGrX] at hc
  exact hc

include hGrA hGrX in
/-- **The Kronecker operator of the gauged components of an even map with a code leg on a sort letter joins
coordinates of equal parity.** -/
theorem cutQ_readerKron_par (Rq : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
      (.letter (PL x)) (.tensor codeLetter (.letter (PL x))))
    (hRq : ∀ x, RReal (F := cutPalB I.toCutPalData) (Rq x)) (x : Fin (physTables T R).letters) (i : Fin I.Dp)
    (s s' : Fin (pdim PΦ PL x))
    (h : readerKron PΦ PL x (fun b c => listEndFib PΦ b c (codeCompOf PCQ ⟨Rq x, (hRq x).mem⟩ b c i)) s s' ≠ 0) :
    cutQΓ I R V hQ x s = cutQΓ I R V hQ x s' := by
  obtain ⟨a', c', hs, hs', -⟩ := readerKron_ne_zero PΦ PL _ _ s s' h
  obtain ⟨⟨⟨l, m⟩, j⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s
  obtain ⟨⟨⟨d, d'⟩, k⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s'
  rw [coordLabels_totEquiv] at hs hs'
  obtain ⟨h1, h2⟩ := Prod.mk.inj hs
  obtain ⟨h3, h4⟩ := Prod.mk.inj hs'
  subst a' c'
  subst d d'
  rw [readerKron_eq_entry PΦ PL _ _ _ _ _ _ (coordLabels_totEquiv PΦ PL _ _ _ j), kronAt_listEndFib,
    letterCol_mul_conj_apply, codeCompOf_gauge] at h
  rw [cutQΓ, gradOfFib_tot, gradOfFib_tot]
  exact even_apply (cutQ_codeComp_even I R V hQ hGrA hGrX Rq hRq x l m i) h

include hGrA hGrX in
/-- **The reader projectors at the cut commute with the parity of the coordinates** (the hypothesis `hΓP`). -/
theorem cutQ_hΓP {kt : ℕ} (z : Fin kt → Fin I.D) (x : Fin (physTables T R).letters) (t : ℕ) :
    gradingOp (cutQΓ I R V hQ x) * physPj T R (cutPalB I.toCutPalData) PΦ PCQ I.toCutPalData.RQl
        (RQl_rRealB I.toCutPalData) I.e z x t =
      physPj T R (cutPalB I.toCutPalData) PΦ PCQ I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e z x t *
        gradingOp (cutQΓ I R V hQ x) := by
  classical
  unfold physPj
  split_ifs with hx
  · refine (even_of_apply fun s s' hne => ?_).symm
    have hM : physQc T R (cutPalB I.toCutPalData) PΦ PCQ I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) x
        (tagPointAt (CompiledLetter Lf.period) I.e z fun _ : Fin 1 => t) =
        fun b c => listEndFib PΦ b c (codeCompOf PCQ ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c
          (tagPointAt (CompiledLetter Lf.period) I.e z fun _ : Fin 1 => t).1) :=
      funext fun b => funext fun c => physQc_eq T R (cutPalB I.toCutPalData) I.toCutPalData.RQl
        (RQl_rRealB I.toCutPalData) PΦ PCQ x _ b c
    rw [hM] at hne
    exact cutQ_readerKron_par I R V hQ hGrA hGrX I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) x _ s s' hne
  · rw [Matrix.one_mul, Matrix.mul_one]

include hGrA hGrX in
/-- **The parity of the coordinates at the cut on the Kronecker coordinates of a list is the grading of the fibre of
the word of the list**, read on the fibre at a pair of labels (Lemma 17.16: the tensor maps are even). -/
theorem cutQΓ_kronAt (w : List (Fin (physTables T R).letters)) (a c : I.J₀) :
    (kronAt PΦ PL w a c)ᴴ * posOp w (gradFam (cutQΓ I R V hQ)) * kronAt PΦ PL w a c =
      gradingOp (I.par (ofList PL w) a c) :=
  kronAt_conj_gradFam (cutQΓ I R V hQ) (cutQGr I R V) I.par
    (fun x a b => colBlocks_gradOfFib PΦ PL (cutQGr I R V) x a b)
    (fun x u a c => ofLetters_J_grading I.Pp V hQ.unitary PL I.par _ (J_mul_gradingOp I.par I.hparJ)
      (cutQGr_gauge I R V hQ hGrA hGrX) x u a c)
    I.hparEmpty w a c

/-- A commutation with the gradings of the words carried along equalities of the words. -/
theorem comm_listCast {u v u' v' : List (Fin (physTables T R).letters)} (hu : u = u') (hv : v = v')
    (M : ∀ b c : I.J₀, Matrix ((PΦ).Idx (ofList PL v) b c) ((PΦ).Idx (ofList PL u) b c) ℂ)
    (h : ∀ b c, gradingOp (I.par (ofList PL v) b c) * M b c = M b c * gradingOp (I.par (ofList PL u) b c))
    (b c : I.J₀) :
    gradingOp (I.par (ofList PL v') b c) *
        listCast (X := fun u v => ∀ b c : I.J₀, Matrix ((PΦ).Idx (ofList PL v) b c) ((PΦ).Idx (ofList PL u) b c) ℂ)
          hu hv M b c =
      listCast (X := fun u v => ∀ b c : I.J₀, Matrix ((PΦ).Idx (ofList PL v) b c) ((PΦ).Idx (ofList PL u) b c) ℂ)
          hu hv M b c * gradingOp (I.par (ofList PL u') b c) := by
  subst hu hv
  exact h b c

include hGrA hGrX in
/-- **The family of a reader atom at the cut commutes with the grading of the fibre of its one-letter word**: the
gauge cancels on the unitors, which are even, and the components of the controlled projector are even. -/
theorem cutQ_reader_even (x : Fin (physTables T R).letters) (i : Fin I.Dp) (b d : I.J₀) :
    gradingOp (I.par (ofList PL [x]) b d) *
        listEndFib PΦ b d (codeCompOf PCQ ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d i) =
      listEndFib PΦ b d (codeCompOf PCQ ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d i) *
        gradingOp (I.par (ofList PL [x]) b d) := by
  have hev := codeCompOf_even I.C I.par ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d i (I.hparMap _ b d)
    (fun y t hy => by
      have := I.hparJ codeLetter _ b d b (I.C.pv b i) y 1 t (by rw [one_smul]; exact I.hpvEven b i) hy
      rwa [one_mul] at this)
  have hA := I.hparMap (⟨_, mem_unitR_symm (.letter (PL x))⟩ : (cutPalB I.toCutPalData).homSpan _ _) b d
  have hB := I.hparMap (⟨_, mem_unitR' (.letter (PL x))⟩ : (cutPalB I.toCutPalData).homSpan _ _) b d
  have hU := (hQ.unitary (PL x) b d).1
  have e : listEndFib PΦ b d (codeCompOf PCQ ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d i) =
      I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b d * codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩
        b d i * I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ b d := by
    rw [listEndFib, codeCompOf_gauge]
    show (1 * I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b d * (V (PL x) b d)ᴴ) *
        (V (PL x) b d * codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d i * (V (PL x) b d)ᴴ) *
        (V (PL x) b d * I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ b d * (1 : Matrix _ _ ℂ)ᴴ) = _
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V (PL x) b d)ᴴ (V (PL x) b d), hU, Matrix.one_mul,
      ← Matrix.mul_assoc (V (PL x) b d)ᴴ (V (PL x) b d), hU, Matrix.one_mul]
  rw [e]
  show gradingOp (I.par (.tensor (.letter (PL x)) .empty) b d) * _ = _ * gradingOp (I.par (.tensor (.letter (PL x))
    .empty) b d)
  set A := I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b d with hAdef
  set B := I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ b d with hBdef
  set M := codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d i with hMdef
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hA, Matrix.mul_assoc A (gradingOp _) M, ← hev, ← Matrix.mul_assoc,
    Matrix.mul_assoc (A * M) (gradingOp _) B, ← hB, ← Matrix.mul_assoc]

/-- **The gauge of a map between the words of lists is the map**: the gauge is the identity there. -/
theorem gaugeQ_map_ofList {u v : List (Fin (physTables T R).letters)}
    (f : (cutPalB I.toCutPalData).homSpan (ofList PL u) (ofList PL v)) (b d : I.J₀) :
    (PΦ).map f b d = I.Rg.map f b d := by
  show letterU I.Rg V (ofList PL v) b d * I.Rg.map f b d * (letterU I.Rg V (ofList PL u) b d)ᴴ = _
  rw [letterU_ofList V PL, letterU_ofList V PL, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

include hGrA hGrX in
/-- **The family of every atom at the cut commutes in Kronecker coordinates with the parity operators of the
coordinates of its words** (the hypothesis `hΨF`; Lemma 17.16: the coupon maps and the readers are even). -/
theorem cutQ_hΨF (z : List (Fin I.D)) (a : RefAtom (withReaders (physTables T R).signature)) (b d : I.J₀) :
    (kronAt PΦ PL ((withReaders (physTables T R).signature).output a.1) b d)ᴴ *
        posOp ((withReaders (physTables T R).signature).output a.1) (gradFam (cutQΓ I R V hQ)) *
        kronAt PΦ PL ((withReaders (physTables T R).signature).output a.1) b d *
        physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) PΦ
          (fun x v b c => codeCompOf PCQ ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) z a b d =
      physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) PΦ
          (fun x v b c => codeCompOf PCQ ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) z a b d *
        ((kronAt PΦ PL ((withReaders (physTables T R).signature).input a.1) b d)ᴴ *
          posOp ((withReaders (physTables T R).signature).input a.1) (gradFam (cutQΓ I R V hQ)) *
          kronAt PΦ PL ((withReaders (physTables T R).signature).input a.1) b d) := by
  rw [cutQΓ_kronAt I R V hQ hGrA hGrX, cutQΓ_kronAt I R V hQ hGrA hGrX]
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left k =>
    rw [physFam_coupon T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) PΦ _
      (rReal_zero_cutPalB I.toCutPalData) z k r b d]
    rw [gaugeQ_map_ofList I R V hQ]
    exact (I.hparMap _ b d).symm
  | right x =>
    have hR : physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) PΦ
        (fun x v b c => codeCompOf PCQ ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) z
        (Fin.natAdd (physTables T R).signature.coupons x, r) =
        listCast (X := fun u v => ∀ b c : I.J₀, Matrix ((PΦ).Idx (ofList PL v) b c) ((PΦ).Idx (ofList PL u) b c) ℂ)
          (withReaders_input_reader (physTables T R).signature x).symm
          (withReaders_output_reader (physTables T R).signature x).symm
          (fun b c => listEndFib PΦ b c (codeCompOf PCQ ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c
            (I.e (z.getD r.1.2 0)))) :=
      atomFamOf_reader PΦ PσL _ _ x r
    rw [hR]
    exact comm_listCast I R V hQ _ _ _ (fun b d => cutQ_reader_even I R V hQ hGrA hGrX x _ b d) b d

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
