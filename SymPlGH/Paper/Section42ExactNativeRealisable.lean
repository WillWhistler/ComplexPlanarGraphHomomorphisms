module

public import SymPlGH.Decision.Even.Exist.ReplicaHeadTail

@[expose] public section

attribute [local simp] Function.swap

/-!
# Native maps at the marks are realisable (Section 42, the exactness of Theorem 42.2)

In the even certificate of Theorem 42.2 the tested tensors are native maps between words of the mark letter (the
physical site of the left shore, the kind `0`) and the unit letter. Such a map is realisable at the boundary of two
legs of the left colour wire: read on the marks, it is a linear combination of the tables of gadgets of the replica
with two marks on the neutral channel word.

The native maps between two objects are the maps whose read `B f Aᴴ` in the charts of the two objects lies in the span
of the tables of the gadgets (Section 14). The physical sites and the unit need no compression: their charts are pin
charts, the inclusions of their coordinates as colourings of their cuts (`PinChart`), and so are those of the tensor
products (`pinChart_tensor`). For pin charts the read keeps every entry of the map at the colourings of its
coordinates (`pin_read`), so that a native map between pin-charted objects is itself, entry by entry, a linear
combination of gadget tables (`mem_span_tables_of_hom`).

* `twoMarkTable`, `twoMarkSpan`: the table of a gadget from the empty cut to two marks on the neutral channel word of
  the left shore, read on the two marks, and the span of these tables.
* `unitToMarks_mem_twoMarkSpan`: a member of the native class of the certificate from the unit word to the two mark
  letters, read on the marks, lies in `twoMarkSpan`.
* `markLeg_mem_span`: a member from the mark leg to the mark leg between two unit letters, read on its two marks, is
  a linear combination of the tables of gadgets from one mark to one mark; `twoMarksIn_mem_span`: a member from the
  two mark letters to the unit letter, read on its row `0`, is a linear combination of the tables of gadgets from two
  marks on the neutral channel word to the empty cut.
* `markLeg_le_twoMarkSpan`: the first of these spans lies in the span of the transposed tables of the gadgets with
  two marks on the neutral channel word, by bending the input of a gadget.
* `markEnd_mem_span`, `markEffect_mem_span`: the same for a member from the mark leg to the mark leg, and for a member
  from the two mark letters to the empty word.
* `markLeg_replica_mem`, `twoMarksIn_replica_mem`, `markEnd_replica_mem`, `markEffect_replica_mem`: these statements
  at the replica colours `Fin 4 → Fin q₀` of the mark leg, read at their flat indices; `markEffect_replica_swap_mem`:
  the effect read with its two marks exchanged.

Every statement holds for any colouring `c : ι → Fin q` of the marks; the tables are read at the colours `c m`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.NativeOwner SymPlGH.Decision.Compile
open scoped Matrix Kronecker BigOperators

section Pin

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **A pin chart** (Section 14): the chart of the object is the inclusion of its coordinates as colourings of its
cut, by an injective colouring `col`. -/
def PinChart (Y : NativeObject R) (col : Y.X → (Fin Y.n → Fin l ⊕ Fin r)) : Prop :=
  Function.Injective col ∧ ∀ c x, Y.chart c x = if c = col x then 1 else 0

/-- The unit object has a pin chart. -/
theorem pinChart_unitObj : PinChart (unitObj R) (fun _ => Fin.elim0) := by
  refine ⟨fun _ _ _ => rfl, fun c x => ?_⟩
  rw [if_pos (Subsingleton.elim _ _)]
  rfl

/-- The physical site of a shore has a pin chart: a coordinate is its colour. -/
theorem pinChart_siteObj {side : Bool} {I : Type} [Fintype I] [DecidableEq I] {colour : I ↪ Fin l ⊕ Fin r}
    (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) :
    PinChart (siteObj control) (fun i _ => colour i) :=
  ⟨(singleHostNumbering colour).injective, fun _ _ => rfl⟩

/-- The tensor product of two pin-charted objects has a pin chart: the concatenation of the colourings. -/
theorem pinChart_tensor {Y Z : NativeObject R} {a : Y.X → (Fin Y.n → Fin l ⊕ Fin r)}
    {b : Z.X → (Fin Z.n → Fin l ⊕ Fin r)} (hY : PinChart Y a) (hZ : PinChart Z b) :
    PinChart (Y.tensor Z) (fun p => Fin.append (a p.1) (b p.2)) := by
  refine ⟨fun p p' h => ?_, fun c p => ?_⟩
  · have h1 : a p.1 = a p'.1 := funext fun i => by simpa using congrFun h (Fin.castAdd Z.n i)
    have h2 : b p.2 = b p'.2 := funext fun i => by simpa using congrFun h (Fin.natAdd Y.n i)
    exact Prod.ext (hY.1 h1) (hZ.1 h2)
  · change (Y.chart ⊗ₖ Z.chart) ((Fin.appendEquiv Y.n Z.n).symm c) p = _
    rw [Matrix.kroneckerMap_apply, hY.2, hZ.2]
    have e : (Fin.appendEquiv Y.n Z.n).symm c = (a p.1, b p.2) ↔ c = Fin.append (a p.1) (b p.2) := by
      rw [Equiv.symm_apply_eq]
      rfl
    show _ = if c = Fin.append (a p.1) (b p.2) then 1 else 0
    by_cases hc : c = Fin.append (a p.1) (b p.2)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (e.2 hc)
      rw [if_pos hc, if_pos h1, if_pos h2, mul_one]
    · rw [if_neg hc]
      by_cases h1 : ((Fin.appendEquiv Y.n Z.n).symm c).1 = a p.1
      · have h2 : ¬ ((Fin.appendEquiv Y.n Z.n).symm c).2 = b p.2 := fun h2 => hc (e.1 (Prod.ext h1 h2))
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-- **The read of a map in two pin charts keeps its entries** at the colourings of the coordinates. -/
theorem pin_read {Y Z : NativeObject R} {a : Y.X → (Fin Y.n → Fin l ⊕ Fin r)}
    {b : Z.X → (Fin Z.n → Fin l ⊕ Fin r)} (hY : PinChart Y a) (hZ : PinChart Z b) (f : Matrix Z.X Y.X ℂ)
    (z : Z.X) (y : Y.X) : (Z.chart * f * Y.chartᴴ) (b z) (a y) = f z y := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hY.2, hZ.2, hY.1.eq_iff, hZ.1.eq_iff]
  simp [eq_comm]

/-- **A native map between pin-charted objects is a linear combination of gadget tables**, entry by entry: for any
choice of entries `f (zi α β) (yi α β)`, the matrix of these entries lies in the span of the matrices of the entries of
the tables of the gadgets at the colourings of the same coordinates. -/
theorem mem_span_tables_of_hom {Y Z : NativeObject R} {a : Y.X → (Fin Y.n → Fin l ⊕ Fin r)}
    {b : Z.X → (Fin Z.n → Fin l ⊕ Fin r)} (hY : PinChart Y a) (hZ : PinChart Z b) {f : Matrix Z.X Y.X ℂ}
    (hf : f ∈ Y.Hom Z) {A B : Type} (zi : A → B → Z.X) (yi : A → B → Y.X) :
    (Matrix.of fun α β => f (zi α β) (yi α β)) ∈ Submodule.span ℂ (Set.range
      fun G : MarkedRectangularOperator R Y.word Z.word Y.cur Z.cur =>
        Matrix.of fun α β => P.field.complexEmbedding (G.table (b (zi α β)) (a (yi α β)))) := by
  let Φ : Matrix (Fin Z.n → Fin l ⊕ Fin r) (Fin Y.n → Fin l ⊕ Fin r) ℂ →ₗ[ℂ] Matrix A B ℂ :=
    { toFun := fun M => Matrix.of fun α β => M (b (zi α β)) (a (yi α β))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have e : (Matrix.of fun α β => f (zi α β) (yi α β)) = Φ (Z.chart * f * Y.chartᴴ) := by
    ext α β
    exact (pin_read hY hZ f _ _).symm
  have h := Submodule.mem_map_of_mem (f := Φ) ((mem_hom_iff (Y := Y) (Z := Z)).mp hf)
  rw [nativeSpan, Submodule.map_span, ← Set.range_comp] at h
  rw [e]
  exact h

end Pin

/-! ### The gadgets with two marks -/

section Marks

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {ι : Type}
  (c : ι → Fin q)

local notation "read" => D.presentation.field.complexEmbedding

/-- **The table of a gadget with two marks on the neutral channel word of the left shore**, from the empty cut, read
on the two marks at the colours `c m`, `c m'`. -/
def twoMarkTable (H : MarkedRectangularOperator D.residuePalette (Fin.elim0 : Fin 0 → Bool) (neutralChannelWord false)
    0 0) : Matrix ι ι ℂ :=
  Matrix.of fun m m' => read (H.table (Fin.append (fun _ : Fin 1 => Sum.inl (c m)) (fun _ : Fin 1 => Sum.inl (c m')))
    Fin.elim0)

/-- **The span of the tables of the gadgets with two marks** on the neutral channel word of the left shore. -/
def twoMarkSpan : Submodule ℂ (Matrix ι ι ℂ) :=
  Submodule.span ℂ (Set.range (twoMarkTable D c))

/-- The table of a gadget from one mark to one mark of the left shore, read at the output colour `c m'` and the input
colour `c m`. -/
def markLegTable (H : MarkedRectangularOperator D.residuePalette (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
    0 0) : Matrix ι ι ℂ :=
  Matrix.of fun m m' => read (H.table (fun _ => Sum.inl (c m')) (fun _ => Sum.inl (c m)))

/-- **The table of a gadget from two marks on the neutral channel word of the left shore** to the empty cut, read on
the two marks at the colours `c m`, `c m'`. -/
def twoMarksInTable (H : MarkedRectangularOperator D.residuePalette (neutralChannelWord false) (Fin.elim0 : Fin 0 → Bool)
    0 0) : Matrix ι ι ℂ :=
  Matrix.of fun m m' => read (H.table Fin.elim0
    (Fin.append (fun _ : Fin 1 => Sum.inl (c m)) (fun _ : Fin 1 => Sum.inl (c m'))))

/-- **Bending the input of a gadget from one mark to one mark**: its table read on the marks is the transpose of the
table of a gadget with two marks on the neutral channel word. -/
theorem markLeg_le_twoMarkSpan :
    Submodule.span ℂ (Set.range (markLegTable D c)) ≤
      Submodule.span ℂ (Set.range fun H => (twoMarkTable D c H)ᵀ) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨H, rfl⟩
  refine ⟨H.bendInput.castWordsAndCurrents rfl rfl (funext fun i => i.elim0)
    (funext fun i => by fin_cases i <;> simp [Fin.append, Fin.addCases]), ?_⟩
  ext m m'
  simp only [twoMarkTable, markLegTable, Matrix.of_apply, Matrix.transpose_apply, table_castWordsAndCurrents]
  exact congrArg _ (table_bendInput H (fun _ => Sum.inl (c m)) (fun _ => Sum.inl (c m')))

end Marks

/-! ### The native class of the certificate at the marks -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod} {E : EvenTableLetters D DL DR C}

theorem pinChart_markWord :
    PinChart ((siteObj DL.control).tensor ((siteObj DL.control).tensor (unitObj D.residuePalette)))
      (fun p => Fin.append (fun _ : Fin 1 => Sum.inl p.1) (Fin.append (fun _ : Fin 1 => Sum.inl p.2.1) Fin.elim0)) :=
  pinChart_tensor (pinChart_siteObj DL.control) (pinChart_tensor (pinChart_siteObj DL.control) pinChart_unitObj)

theorem append_marks (m m' : Fin q) :
    (Fin.append (fun _ : Fin 1 => (Sum.inl m : Fin q ⊕ Fin q)) (Fin.append (fun _ : Fin 1 => Sum.inl m') Fin.elim0) :
      Fin 2 → Fin q ⊕ Fin q) = Fin.append (fun _ : Fin 1 => Sum.inl m) (fun _ : Fin 1 => Sum.inl m') := by
  funext i
  fin_cases i <;> rfl

theorem append_markWord :
    (Fin.append (fun _ : Fin 1 => false) (Fin.append (fun _ : Fin 1 => false) (Fin.elim0 : Fin 0 → Bool)) :
      Fin 2 → Bool) = neutralChannelWord false := by
  funext i
  fin_cases i <;> rfl

theorem append_markCur :
    (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent)
      (0 : Fin 0 → D.residuePalette.PortCurrent)) : Fin 2 → D.residuePalette.PortCurrent) = 0 := by
  funext i
  fin_cases i <;> rfl

theorem append_one_nil {α : Type} (y : Fin 1 → α) (e : Fin 0 → α) : (Fin.append y e : Fin 1 → α) = y := by
  funext i
  fin_cases i
  rfl

theorem append_nil_one_nil {α : Type} (y : Fin 1 → α) (e e' e'' : Fin 0 → α) :
    (Fin.append e (Fin.append y (Fin.append e' e'')) : Fin 1 → α) = y := by
  funext i
  fin_cases i
  rfl

namespace RemData

variable (Q : RemData E) (Mi : MirrorData D.residuePalette) {ι : Type} (c : ι → Fin q)

/-- **Native at the marks is realisable** (Section 42, the certificate is exact): a member of the native class of the
certificate from the unit word to the two mark letters, read on the marks, is a linear combination of the tables of
the gadgets of the replica with two marks on the neutral channel word of the left shore. -/
theorem unitToMarks_mem_twoMarkSpan {G : FM}
    (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [] [.kind 0, .kind 0]) :
    (Matrix.of fun m m' : ι => G ((c m : ℕ) * q + c m') 0) ∈ twoMarkSpan D c := by
  obtain ⟨f, hf, rfl⟩ := hG
  have e : (Matrix.of fun m m' : ι => (Q.family (siteKinds DL DR)).flatₗ [] [.kind 0, .kind 0] f
      ((c m : ℕ) * q + c m') 0) = Matrix.of fun m m' : ι => f (c m, (c m', ())) () := by
    ext m m'
    have h1 := (Q.family (siteKinds DL DR)).wordEqv_two (.kind 0) (.kind 0) (c m) (c m') ()
    have h2 := (Q.family (siteKinds DL DR)).wordEqv_nil ()
    simp only [Matrix.of_apply]
    rw [← (Q.family (siteKinds DL DR)).flat_apply f (c m, (c m', ())) ()]
    exact congrArg₂ _ h1.symm h2.symm
  rw [e]
  have h := mem_span_tables_of_hom pinChart_unitObj (pinChart_markWord (DL := DL)) hf (A := ι) (B := ι)
    (fun m m' => (c m, (c m', ()))) (fun _ _ => ())
  refine Submodule.span_mono ?_ h
  rintro _ ⟨H, rfl⟩
  refine ⟨H.castWordsAndCurrents rfl append_markWord rfl append_markCur, ?_⟩
  ext m m'
  simp only [twoMarkTable, Matrix.of_apply, table_castWordsAndCurrents]
  rw [append_marks]

/-- **Native at the mark leg is realisable**: a member of the native class of the certificate from the mark leg to the
mark leg between two unit letters, read on its two marks as `T (m, m') = G (c m') (c m)`, is a linear combination of
the tables of the gadgets of the replica from one mark to one mark of the left shore. -/
theorem markLeg_mem_span {G : FM}
    (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0] [.rem 0, .kind 0, .rem 0]) :
    (Matrix.of fun m m' : ι => G (c m') (c m)) ∈ Submodule.span ℂ (Set.range (markLegTable D c)) := by
  obtain ⟨f, hf, rfl⟩ := hG
  have e : (Matrix.of fun m m' : ι => (Q.family (siteKinds DL DR)).flatₗ [.kind 0] [.rem 0, .kind 0, .rem 0] f
      (c m') (c m)) = Matrix.of fun m m' : ι => f ((), (c m', ((), ()))) (c m, ()) := by
    ext m m'
    have h1 : (((Q.family (siteKinds DL DR)).wordEqv [.rem 0, .kind 0, .rem 0] ((), (c m', ((), ()))) : Fin _) : ℕ) =
        c m' := by
      rw [LetterFamily.wordEqv_cons, LetterFamily.wordEqv_cons, LetterFamily.wordEqv_one]
      have hs : eszL (Q.family (siteKinds DL DR)).sz [ELtr.rem 0] = 1 := rfl
      have h0 : (((Q.family (siteKinds DL DR)).eqv (ELtr.rem 0) () : Fin _) : ℕ) = 0 := rfl
      rw [hs, h0, zero_mul, zero_add, mul_one, add_zero]
      rfl
    have h2 : (((Q.family (siteKinds DL DR)).wordEqv [.kind 0] (c m, ()) : Fin _) : ℕ) = c m :=
      (Q.family (siteKinds DL DR)).wordEqv_one (.kind 0) (c m) ()
    simp only [Matrix.of_apply]
    rw [← (Q.family (siteKinds DL DR)).flat_apply f ((), (c m', ((), ()))) (c m, ())]
    exact congrArg₂ _ h1.symm h2.symm
  rw [e]
  have h := mem_span_tables_of_hom (pinChart_tensor (pinChart_siteObj DL.control) pinChart_unitObj)
    (pinChart_tensor pinChart_unitObj (pinChart_tensor (pinChart_siteObj DL.control)
      (pinChart_tensor pinChart_unitObj pinChart_unitObj))) hf (A := ι) (B := ι)
    (fun _ m' => ((), (c m', ((), ())))) (fun m _ => (c m, ()))
  refine Submodule.span_mono ?_ h
  rintro _ ⟨H, rfl⟩
  refine ⟨H.castWordsAndCurrents (append_one_nil (fun _ => false) Fin.elim0)
    (append_nil_one_nil (fun _ => false) Fin.elim0 Fin.elim0 Fin.elim0)
    (append_one_nil 0 0) (append_nil_one_nil 0 0 0 0), ?_⟩
  ext m m'
  simp only [markLegTable, Matrix.of_apply, table_castWordsAndCurrents]
  exact congrArg _ (congrArg₂ H.table
    (append_nil_one_nil (fun _ => (Sum.inl (c m') : Fin q ⊕ Fin q)) Fin.elim0 Fin.elim0 Fin.elim0).symm
    (append_one_nil (fun _ => (Sum.inl (c m) : Fin q ⊕ Fin q)) Fin.elim0).symm)

/-- **Native at the mark leg, with two marks on the neutral channel word**: a member from the mark leg to the mark leg
between two unit letters, read as `T (m, m') = G (c m') (c m)`, is a linear combination of the transposed tables of
the gadgets with two marks on the neutral channel word of the left shore. -/
theorem markLeg_mem_twoMarkSpan {G : FM}
    (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0] [.rem 0, .kind 0, .rem 0]) :
    (Matrix.of fun m m' : ι => G (c m') (c m)) ∈ Submodule.span ℂ (Set.range fun H => (twoMarkTable D c H)ᵀ) :=
  markLeg_le_twoMarkSpan D c (Q.markLeg_mem_span Mi c hG)

/-- **Native into the unit is realisable**: a member of the native class of the certificate from the two mark letters
to the unit letter, read on its row `0` as `T (m, m') = G 0 (c m * q + c m')`, is a linear combination of the tables
of the gadgets of the replica from two marks on the neutral channel word of the left shore to the empty cut. -/
theorem twoMarksIn_mem_span {G : FM}
    (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0, .kind 0] [.rem 0]) :
    (Matrix.of fun m m' : ι => G 0 ((c m : ℕ) * q + c m')) ∈ Submodule.span ℂ (Set.range (twoMarksInTable D c)) := by
  obtain ⟨f, hf, rfl⟩ := hG
  have e : (Matrix.of fun m m' : ι => (Q.family (siteKinds DL DR)).flatₗ [.kind 0, .kind 0] [.rem 0] f
      0 ((c m : ℕ) * q + c m')) = Matrix.of fun m m' : ι => f ((), ()) (c m, (c m', ())) := by
    ext m m'
    have h1 : (((Q.family (siteKinds DL DR)).wordEqv [.rem 0] ((), ()) : Fin _) : ℕ) = 0 := by
      have := ((Q.family (siteKinds DL DR)).wordEqv [.rem 0] ((), ())).isLt
      simp only [eszL_cons, eszL_nil, LetterFamily.sz] at this
      omega
    have h2 := (Q.family (siteKinds DL DR)).wordEqv_two (.kind 0) (.kind 0) (c m) (c m') ()
    simp only [Matrix.of_apply]
    rw [← (Q.family (siteKinds DL DR)).flat_apply f ((), ()) (c m, (c m', ()))]
    exact congrArg₂ _ h1.symm h2.symm
  rw [e]
  have h := mem_span_tables_of_hom (pinChart_markWord (DL := DL)) (pinChart_tensor pinChart_unitObj pinChart_unitObj)
    hf (A := ι) (B := ι) (fun _ _ => ((), ())) (fun m m' => (c m, (c m', ())))
  refine Submodule.span_mono ?_ h
  rintro _ ⟨H, rfl⟩
  refine ⟨H.castWordsAndCurrents append_markWord (funext fun i => i.elim0) append_markCur
    (funext fun i => i.elim0), ?_⟩
  ext m m'
  simp only [twoMarksInTable, Matrix.of_apply, table_castWordsAndCurrents]
  rw [append_marks]
  congr 2
  funext i
  exact i.elim0

/-- **Native endomorphisms of the mark leg are realisable**: a member of the native class of the certificate from the
mark leg to the mark leg, read on its two marks as `T (m, m') = F (c m') (c m)`, is a linear combination of the tables
of the gadgets of the replica from one mark to one mark of the left shore. -/
theorem markEnd_mem_span {F : FM} (hF : F ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0] [.kind 0]) :
    (Matrix.of fun m m' : ι => F (c m') (c m)) ∈ Submodule.span ℂ (Set.range (markLegTable D c)) := by
  obtain ⟨f, hf, rfl⟩ := hF
  have e : (Matrix.of fun m m' : ι => (Q.family (siteKinds DL DR)).flatₗ [.kind 0] [.kind 0] f (c m') (c m)) =
      Matrix.of fun m m' : ι => f (c m', ()) (c m, ()) := by
    ext m m'
    have h1 : (((Q.family (siteKinds DL DR)).wordEqv [.kind 0] (c m', ()) : Fin _) : ℕ) = c m' :=
      (Q.family (siteKinds DL DR)).wordEqv_one (.kind 0) (c m') ()
    have h2 : (((Q.family (siteKinds DL DR)).wordEqv [.kind 0] (c m, ()) : Fin _) : ℕ) = c m :=
      (Q.family (siteKinds DL DR)).wordEqv_one (.kind 0) (c m) ()
    simp only [Matrix.of_apply]
    rw [← (Q.family (siteKinds DL DR)).flat_apply f (c m', ()) (c m, ())]
    exact congrArg₂ _ h1.symm h2.symm
  rw [e]
  have h := mem_span_tables_of_hom (pinChart_tensor (pinChart_siteObj DL.control) pinChart_unitObj)
    (pinChart_tensor (pinChart_siteObj DL.control) pinChart_unitObj) hf (A := ι) (B := ι)
    (fun _ m' => (c m', ())) (fun m _ => (c m, ()))
  refine Submodule.span_mono ?_ h
  rintro _ ⟨H, rfl⟩
  refine ⟨H.castWordsAndCurrents (append_one_nil (fun _ => false) Fin.elim0)
    (append_one_nil (fun _ => false) Fin.elim0) (append_one_nil 0 0) (append_one_nil 0 0), ?_⟩
  ext m m'
  simp only [markLegTable, Matrix.of_apply, table_castWordsAndCurrents]
  exact congrArg _ (congrArg₂ H.table
    (append_one_nil (fun _ => (Sum.inl (c m') : Fin q ⊕ Fin q)) Fin.elim0).symm
    (append_one_nil (fun _ => (Sum.inl (c m) : Fin q ⊕ Fin q)) Fin.elim0).symm)

/-- A native endomorphism of the mark leg, read as `T (m, m') = F (c m') (c m)`, is a linear combination of the
transposed tables of the gadgets with two marks on the neutral channel word of the left shore. -/
theorem markEnd_mem_twoMarkSpan {F : FM} (hF : F ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0] [.kind 0]) :
    (Matrix.of fun m m' : ι => F (c m') (c m)) ∈ Submodule.span ℂ (Set.range fun H => (twoMarkTable D c H)ᵀ) :=
  markLeg_le_twoMarkSpan D c (Q.markEnd_mem_span Mi c hF)

/-- **Native effects on two marks are realisable**: a member of the native class of the certificate from the two mark
letters to the empty word, read on its row `0` as `T (m, m') = G 0 (c m * q + c m')`, is a linear combination of the
tables of the gadgets of the replica from two marks on the neutral channel word of the left shore to the empty cut. -/
theorem markEffect_mem_span {G : FM} (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0, .kind 0] []) :
    (Matrix.of fun m m' : ι => G 0 ((c m : ℕ) * q + c m')) ∈ Submodule.span ℂ (Set.range (twoMarksInTable D c)) := by
  obtain ⟨f, hf, rfl⟩ := hG
  have e : (Matrix.of fun m m' : ι => (Q.family (siteKinds DL DR)).flatₗ [.kind 0, .kind 0] [] f
      0 ((c m : ℕ) * q + c m')) = Matrix.of fun m m' : ι => f () (c m, (c m', ())) := by
    ext m m'
    have h1 := (Q.family (siteKinds DL DR)).wordEqv_nil ()
    have h2 := (Q.family (siteKinds DL DR)).wordEqv_two (.kind 0) (.kind 0) (c m) (c m') ()
    simp only [Matrix.of_apply]
    rw [← (Q.family (siteKinds DL DR)).flat_apply f () (c m, (c m', ()))]
    exact congrArg₂ _ h1.symm h2.symm
  rw [e]
  have h := mem_span_tables_of_hom (pinChart_markWord (DL := DL)) pinChart_unitObj
    hf (A := ι) (B := ι) (fun _ _ => ()) (fun m m' => (c m, (c m', ())))
  refine Submodule.span_mono ?_ h
  rintro _ ⟨H, rfl⟩
  refine ⟨H.castWordsAndCurrents append_markWord rfl append_markCur rfl, ?_⟩
  ext m m'
  simp only [twoMarksInTable, Matrix.of_apply, table_castWordsAndCurrents]
  rw [append_marks]

/-! ### At the replica colours of the mark leg -/

variable {q₀ : ℕ} (hq : q₀ ^ 4 = q)

/-- **(a) at the replica colours**: a member `G` from the mark leg to the mark leg between two unit letters, read on
the marks as `T (m, m') = G (tix m') (tix m)` with `tix m` the flat index of the four-digit replica colour `m`, is a
linear combination of the (transposed) tables of the gadgets of the replica with two marks on the neutral channel
word. -/
theorem markLeg_replica_mem {G : FM}
    (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0] [.rem 0, .kind 0, .rem 0]) :
    (Matrix.of fun m m' : Fin 4 → Fin q₀ => G (finFunctionFinEquiv m') (finFunctionFinEquiv m)) ∈
      Submodule.span ℂ (Set.range fun H => (twoMarkTable D (replicaColour hq) H)ᵀ) :=
  Q.markLeg_mem_twoMarkSpan Mi (replicaColour hq) hG

/-- **(b) at the replica colours**: a member `H` from the two mark letters to the unit letter, read as
`T (m, m') = H 0 (tix m · q + tix m')`, is a linear combination of the tables of the gadgets of the replica from two
marks on the neutral channel word to the empty cut. -/
theorem twoMarksIn_replica_mem {G : FM}
    (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0, .kind 0] [.rem 0]) :
    (Matrix.of fun m m' : Fin 4 → Fin q₀ => G 0 ((finFunctionFinEquiv m : ℕ) * q + finFunctionFinEquiv m')) ∈
      Submodule.span ℂ (Set.range (twoMarksInTable D (replicaColour hq))) :=
  Q.twoMarksIn_mem_span Mi (replicaColour hq) hG

/-- **A native endomorphism of the mark leg at the replica colours**, read as `T (m, m') = F (idx m') (idx m)` with
`idx m` the flat index of the four-digit replica colour `m`. -/
theorem markEnd_replica_mem {F : FM} (hF : F ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0] [.kind 0]) :
    (Matrix.of fun m m' : Fin 4 → Fin q₀ => F (finFunctionFinEquiv m') (finFunctionFinEquiv m)) ∈
      Submodule.span ℂ (Set.range (markLegTable D (replicaColour hq))) :=
  Q.markEnd_mem_span Mi (replicaColour hq) hF

/-- **A native effect on two marks at the replica colours**, read as `T (m, m') = G 0 (idx m · q + idx m')`. -/
theorem markEffect_replica_mem {G : FM} (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0, .kind 0] []) :
    (Matrix.of fun m m' : Fin 4 → Fin q₀ => G 0 ((finFunctionFinEquiv m : ℕ) * q + finFunctionFinEquiv m')) ∈
      Submodule.span ℂ (Set.range (twoMarksInTable D (replicaColour hq))) :=
  Q.markEffect_mem_span Mi (replicaColour hq) hG

/-- **A native effect on two marks at the replica colours, in the other order**, read as
`T (m, m') = G 0 (idx m' · q + idx m)`: a linear combination of the transposed tables of the gadgets from two marks to
the empty cut. -/
theorem markEffect_replica_swap_mem {G : FM}
    (hG : G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0, .kind 0] []) :
    (Matrix.of fun m m' : Fin 4 → Fin q₀ => G 0 ((finFunctionFinEquiv m' : ℕ) * q + finFunctionFinEquiv m)) ∈
      Submodule.span ℂ (Set.range fun H => (twoMarksInTable D (replicaColour hq) H)ᵀ) := by
  have h := Submodule.mem_map_of_mem
    (f := (Matrix.transposeLinearEquiv (Fin 4 → Fin q₀) (Fin 4 → Fin q₀) ℂ ℂ).toLinearMap)
    (Q.markEffect_replica_mem Mi hq hG)
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

end RemData

end SymPlGH.Decision.Even.Exist
