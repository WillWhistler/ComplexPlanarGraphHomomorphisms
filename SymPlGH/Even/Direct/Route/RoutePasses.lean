module

public import SymPlGH.Even.Direct.CodeUnits
public import SymPlGH.Even.Direct.Even.EvenRouteCoactionBank
public import SymPlGH.Even.Direct.Even.EvenRouteCoactionKinds
public import SymPlGH.Even.Direct.Even.EvenRouteCoactionCarrier
public import SymPlGH.Even.Direct.Even.EvenRouteFullFiniteType
public import SymPlGH.Evaluation.Odd.Record.PaletteMates

/-!
# The passages of the codes through the names of the route datum are members

See Lemma 14.24: between `P` and `σ_X P` the actual restrictions are used, on both rails for every
current, and they preserve COPY and its unit; with Section 14 and Theorem 13.16.

The passage of a code through a name is a member of the palette at the placement of the code and of the name
(`PassMem`, the input `codePass` of the frame parts). A member stays a member when the coordinates of the name move
(`passMem_conj`), and the genuine mate of a member is a member at the genuine mate of the placement of the name, when
the placement of the code is self-dual (`passMem_opposite`: the dual turn of the passage). So a name built from a
carrier has members in its two orientations as soon as the carrier has (`NameCarriers.ofCarrier_passMem`), and the
passages of the codes through the letters of a datum are members when those through its names are
(`EvenDatumCore.codePass_of_names`).

On the route datum the carriers are read by placed crossings: a current of a bank by the restriction of the probe
cable (`bankCarrier_passMem`), a strand by the probe placement (`railCarrier_passMem`), and the carrier `W` of a tag by
the code passages of its packet (`localCarrierW_passMem`); the placements of the local codes are self-dual
(`localCode_selfDual`). The names are placed at the placements of their coactions (`keyPlacement`), so
`keyName_passMem`, `railLName_passMem` and `railRName_passMem` give the passages of the codes through every name.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

/-! ## Members at placements -/

section Generic

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The passage of a code through a name is a member** (Section 13): at the ordered products of the
charts of the placement of the code and of the name, with their shores and currents. -/
def PassMem (codePl : PortPlacement Rp X) (L : PortPlacement Rp Y) (M : Matrix (Y × X) (X × Y) ℂ) : Prop :=
  M ∈ Rp.currentCodeMapBank (Fin.append codePl.shore L.shore) (Fin.append L.shore codePl.shore)
    (Fin.append codePl.current L.current) (Fin.append L.current codePl.current)
    (orderedProductChart codePl.chart L.chart) (orderedProductChart L.chart codePl.chart)

/-- **The ordered product with a moved first chart** is the ordered product moved on its first factor. -/
theorem orderedProductChart_mul_left {n m : ℕ} {Z : Type} [Fintype Z]
    (A : Matrix (Fin n → Fin q ⊕ Fin q) Z ℂ) (B : Matrix (Fin m → Fin q ⊕ Fin q) X ℂ) (V : Matrix Z Y ℂ) :
    orderedProductChart (A * V) B = orderedProductChart A B * (V ⊗ₖ (1 : Matrix X X ℂ)) := by
  unfold orderedProductChart
  rw [show (A * V) ⊗ₖ B = (A ⊗ₖ B) * (V ⊗ₖ (1 : Matrix X X ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]

/-- **A member stays a member when the coordinates of the name move** (Theorem 14.1). -/
theorem passMem_conj {Y' : Type} [Fintype Y'] [DecidableEq Y'] (codePl : PortPlacement Rp X) (L : PortPlacement Rp Y)
    (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) {M : Matrix (Y × X) (X × Y) ℂ}
    (h : PassMem codePl L M) : PassMem codePl (L.conj U iso coiso) (transportCodePassage U M) := by
  show transportCodePassage U M ∈ Rp.currentCodeMapBank (Fin.append codePl.shore L.shore)
    (Fin.append L.shore codePl.shore) (Fin.append codePl.current L.current) (Fin.append L.current codePl.current)
    (orderedProductChart codePl.chart (L.chart * Uᴴ)) (orderedProductChart (L.chart * Uᴴ) codePl.chart)
  rw [orderedProductChart_mul_right, orderedProductChart_mul_left]
  refine (Rp.currentCodeMapBank_rechart (orderedProductChart codePl.chart L.chart)
    (orderedProductChart L.chart codePl.chart) ((1 : Matrix X X ℂ) ⊗ₖ Uᴴ) (Uᴴ ⊗ₖ (1 : Matrix X X ℂ)) _).mpr ?_
  have e : (Uᴴ ⊗ₖ (1 : Matrix X X ℂ)) * transportCodePassage U M * ((1 : Matrix X X ℂ) ⊗ₖ Uᴴ)ᴴ = M := by
    rw [transportCodePassage, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      iso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, iso, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e]
  exact h

private theorem append_rev_cast {α : Type*} {m n : ℕ} (xs : Fin m → α) (ys : Fin n → α) (h : n + m = m + n) :
    (Fin.append xs ys ∘ Fin.rev) ∘ Fin.cast h = Fin.append (ys ∘ Fin.rev) (xs ∘ Fin.rev) := by
  funext j
  simp only [Function.comp_apply, Fin.append_rev, Fin.cast_cast, Fin.cast_eq_self]

private theorem neg_append_rev_cast {m n : ℕ} (xs : Fin m → Rp.PortCurrent) (ys : Fin n → Rp.PortCurrent)
    (h : n + m = m + n) :
    (fun i => -(Fin.append xs ys) i.rev) ∘ Fin.cast h =
      Fin.append (fun i => -ys i.rev) (fun i => -xs i.rev) := by
  funext j
  simp only [Function.comp_apply, Fin.append_rev, Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left, Function.comp_apply]
  · simp only [Fin.append_right, Function.comp_apply]

/-- **The genuine mate of a member is a member at the genuine mate of the name** (Theorem 14.1), when the placement of
the code is self-dual: the dual turn of the passage (`currentCodeMapBank_dualTranspose`) with its cuts regrouped. This
generalizes `currentCodeMapBank_oppositeProbe` from one-site real probes to self-dual probes of any length. -/
theorem passMem_opposite (codePl : PortPlacement Rp X) (L : PortPlacement Rp Y)
    (hword : codePl.shore ∘ Fin.rev = codePl.shore) (hcur : codePl.current = 0)
    (hchart : reverseDualProbeChart codePl.chart = codePl.chart) {M : Matrix (Y × X) (X × Y) ℂ}
    (h : PassMem codePl L M) : PassMem codePl L.mate (oppositeProbePassage M) := by
  have dual := Rp.currentCodeMapBank_dualTranspose h
  have hneg : (fun i => -codePl.current i.rev) = codePl.current := by
    funext i
    rw [hcur]
    simp
  refine Rp.currentCodeMapBank_recastCuts dual (Nat.add_comm codePl.n L.n) (Nat.add_comm L.n codePl.n) ?_ ?_ ?_ ?_
    (Equiv.prodComm X Y) (Equiv.prodComm Y X) ?_ ?_
  · rw [append_rev_cast, hword]
    rfl
  · rw [append_rev_cast, hword]
    rfl
  · rw [neg_append_rev_cast, hneg]
    rfl
  · rw [neg_append_rev_cast, hneg]
    rfl
  · rw [reverseDualProbeChart_orderedProductChart, hchart]
    rfl
  · rw [reverseDualProbeChart_orderedProductChart, hchart]
    rfl

end Generic

/-! ## Names from carriers -/

section Names

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A name from a carrier has members in its two orientations** (Theorem 14.1) when the carrier has at the
placement of the name and the placements of the codes are self-dual: the forward orientation at the moved placement,
the dual orientation, whose carrier is the moved mate, at its genuine mate. -/
theorem NameCarriers.ofCarrier_passMem {n : ℕ} (P : F.Carrier Y) (U : Matrix (Fin n) Y ℂ) (iso : Uᴴ * U = 1)
    (coiso : U * Uᴴ = 1) (s : σ) (ρ : F.Reader P s) (ρ' : F.Reader (CodeFamily.Carrier.mate P) s)
    (line line' : Prop) (facts : line → ReaderLineFacts P s ρ)
    (facts' : line' → ReaderLineFacts (CodeFamily.Carrier.mate P) s ρ')
    (law : CupLawRaw ρ.proj (passageBlock (P.pass s)) ρ'.proj)
    (law' : CupLawRaw ρ'.proj (passageBlock ((CodeFamily.Carrier.mate P).pass s)) ρ.proj)
    (codePl : ∀ t, PortPlacement Rp (F.X t))
    (selfDual : ∀ t, (codePl t).shore ∘ Fin.rev = (codePl t).shore ∧ (codePl t).current = 0 ∧
      reverseDualProbeChart (codePl t).chart = (codePl t).chart)
    (L : PortPlacement Rp Y) (h : ∀ t, PassMem (codePl t) L (P.pass t)) (o : Bool) (t : σ) :
    PassMem (codePl t) (cond o (L.conj U iso coiso).mate (L.conj U iso coiso))
      (((NameCarriers.ofCarrier P U iso coiso s ρ ρ' line line' facts facts' law law').carrier o).pass t) := by
  cases o
  · exact passMem_conj (codePl t) L U iso coiso (h t)
  · rw [Bool.cond_true, PortPlacement.conj_mate]
    exact passMem_conj (codePl t) L.mate (U.map star) (map_star_iso iso) (map_star_coiso coiso)
      (passMem_opposite (codePl t) L (selfDual t).1 (selfDual t).2.1 (selfDual t).2.2 (h t))

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- **The passages of the codes through the letters of a datum are members** (Section 13) when those
through its names are, in both orientations, at the placements of the names and of their genuine mates. -/
theorem EvenDatumCore.codePass_of_names (C : EvenDatumCore K' e names dimOf)
    (codePl : ∀ s, PortPlacement Rp (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Rp (Fin (dimOf names[i])))
    (name : ∀ i o s, PassMem (codePl s) (cond o (pl i).mate (pl i)) ((C.carrier i o).pass s))
    (a : Fin (2 * names.length)) (s : C.sorts) :
    PassMem (codePl s) (C.letterPlacement pl a) ((C.letterCarrier a).pass s) :=
  name (nameOf a) (orientOf a) s

/-- **The passages of the codes through the letters on their typed words** (the input of the frame parts). -/
theorem EvenDatumCore.codePass_word_of_names (C : EvenDatumCore K' e names dimOf)
    (codePl : ∀ s, PortPlacement Rp (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Rp (Fin (dimOf names[i])))
    (name : ∀ i o s, PassMem (codePl s) (cond o (pl i).mate (pl i)) ((C.carrier i o).pass s))
    (a : Fin (2 * names.length)) (s : C.sorts) :
    (C.letterCarrier a).pass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (C.letterPlacement pl a).word))
      (Fin.append (shores (C.letterPlacement pl a).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (C.letterPlacement pl a).word))
      (Fin.append (currents (C.letterPlacement pl a).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (C.letterPlacement pl a).wordChart)
      (orderedProductChart (C.letterPlacement pl a).wordChart (codePl s).wordChart) :=
  PortPlacement.mem_tensorWord _ _ (C.codePass_of_names codePl pl name a s)

end Names

/-! ## The carriers on the local palette -/

section Carriers

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin q ⊕ Fin q)}
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s)
    (E.chart s))
  {Ex : ExactFieldPresentation} (per : ℕ) (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

/-- **The passages of the codes through a current of a bank are members** (Section 13): each is read by
the restriction of the cable of the probe of the code to the carried atom chart of the current. -/
theorem bankCarrier_passMem
    {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
    (Bk : NativeBankShoreData C) (x : Bk.Label) (t : σ) :
    PassMem (ExchangeFamily.localPlacement E per lift keepLift t) (bankCurrentLocalPlacement D Bk per lift keepLift x)
      ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass t) := by
  obtain ⟨s, hs⟩ := bankCarrier_placed D E M edge left right conjK keep finite Bk U x t
  obtain ⟨G, hG⟩ := hs.placement
  have mem : (bankCarrier D E M edge left right conjK keep finite Bk U x).pass t ∈ D.residuePalette.currentCodeMapBank
      (Fin.append (E.word t) (neutralChannelWord side)) (Fin.append (neutralChannelWord side) (E.word t)) 0 0
      (orderedProductChart (E.chart t) (C.physicalCarriedAtomChart x.selected.representative Bk.root))
      (orderedProductChart (C.physicalCarriedAtomChart x.selected.representative Bk.root) (E.chart t)) :=
    ⟨G, s, hs.scaleLive, hG⟩
  have hl := currentCodeMapBank_toLocal per lift keepLift mem
  show _ ∈ (localExt D.residuePalette per lift).currentCodeMapBank (Fin.append (E.word t) (neutralChannelWord side))
    (Fin.append (neutralChannelWord side) (E.word t)) (Fin.append 0 0) (Fin.append 0 0)
    (orderedProductChart (E.chart t) (C.physicalCarriedAtomChart x.selected.representative Bk.root))
    (orderedProductChart (C.physicalCarriedAtomChart x.selected.representative Bk.root) (E.chart t))
  rw [append_zero_currents, append_zero_currents]
  exact hl

/-- **The passages of the codes through a strand are members** (Lemma 14.24): each is the placed probe passage at the
pin chart of the strand. -/
theorem railCarrier_passMem
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding) (t : σ) :
    PassMem (ExchangeFamily.localPlacement E per lift keepLift t) (railPinLocalPlacement D control per lift keepLift)
      ((railCarrier D E M edge left right conjK keep finite control U).pass t) := by
  have mem := railCarrier_pass_mem D E M edge left right conjK keep finite control U t
  rw [append_zero_currents, append_zero_currents] at mem
  have hl := currentCodeMapBank_toLocal per lift keepLift mem
  show _ ∈ (localExt D.residuePalette per lift).currentCodeMapBank (Fin.append (E.word t) (fun _ : Fin 1 => side))
    (Fin.append (fun _ : Fin 1 => side) (E.word t)) (Fin.append 0 0) (Fin.append 0 0)
    (orderedProductChart (E.chart t) (physicalPinChart (singleHostNumbering colour)))
    (orderedProductChart (physicalPinChart (singleHostNumbering colour)) (E.chart t))
  rw [append_zero_currents, append_zero_currents]
  exact hl

/-- **A current or a pad of a bank as a name has members in its two orientations** (Section 13 and Theorem 14.1) at
the moved placement of the current and at its genuine mate, when the placements of the codes are self-dual. -/
theorem bankNameCarriers_passMem
    (selfDual : ∀ t, (ExchangeFamily.localPlacement E per lift keepLift t).shore ∘ Fin.rev =
        (ExchangeFamily.localPlacement E per lift keepLift t).shore ∧
      (ExchangeFamily.localPlacement E per lift keepLift t).current = 0 ∧
      reverseDualProbeChart (ExchangeFamily.localPlacement E per lift keepLift t).chart =
        (ExchangeFamily.localPlacement E per lift keepLift t).chart)
    {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
    (Bk : NativeBankShoreData C) {n : ℕ} (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (pt : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage pt a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s pt)
    (V : Matrix (Fin n) (Fin C.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) (o : Bool) (t : σ) :
    PassMem (ExchangeFamily.localPlacement E per lift keepLift t)
      (cond o ((bankCurrentLocalPlacement D Bk per lift keepLift x).conj V iso coiso).mate
        ((bankCurrentLocalPlacement D Bk per lift keepLift x).conj V iso coiso))
      (((bankNameCarriers D E M edge left right conjK keep finite Bk U x s ψ pt vacuum flips V iso coiso).carrier
        o).pass t) := by
  unfold bankNameCarriers
  exact NameCarriers.ofCarrier_passMem (bankCarrier D E M edge left right conjK keep finite Bk U x) V iso coiso s
    _ _ _ _ _ _ _ _ (fun t => ExchangeFamily.localPlacement E per lift keepLift t) selfDual
    (bankCurrentLocalPlacement D Bk per lift keepLift x)
    (fun t => bankCarrier_passMem D E M edge left right conjK keep finite U per lift keepLift Bk x t) o t

/-- **A physical rail as a name has members in its two orientations** (Section 13 and Lemma 14.37). -/
theorem railNameCarriers_passMem
    (selfDual : ∀ t, (ExchangeFamily.localPlacement E per lift keepLift t).shore ∘ Fin.rev =
        (ExchangeFamily.localPlacement E per lift keepLift t).shore ∧
      (ExchangeFamily.localPlacement E per lift keepLift t).current = 0 ∧
      reverseDualProbeChart (ExchangeFamily.localPlacement E per lift keepLift t).chart =
        (ExchangeFamily.localPlacement E per lift keepLift t).chart)
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    {n : ℕ} (s : σ) (pt : E.X s) (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s pt)
    (V : Matrix (Fin n) I ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) (o : Bool) (t : σ) :
    PassMem (ExchangeFamily.localPlacement E per lift keepLift t)
      (cond o ((railPinLocalPlacement D control per lift keepLift).conj V iso coiso).mate
        ((railPinLocalPlacement D control per lift keepLift).conj V iso coiso))
      (((railNameCarriers D E M edge left right conjK keep finite control U s pt flips V iso coiso).carrier o).pass
        t) := by
  unfold railNameCarriers
  exact NameCarriers.ofCarrier_passMem (railCarrier D E M edge left right conjK keep finite control U) V iso coiso s
    _ _ _ _ _ _ _ _ (fun t => ExchangeFamily.localPlacement E per lift keepLift t) selfDual
    (railPinLocalPlacement D control per lift keepLift)
    (fun t => railCarrier_passMem D E M edge left right conjK keep finite U per lift keepLift control t) o t

end Carriers

/-! ## The names of the route datum -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root =
    balancedCopyScale n)
  {Ex : ExactFieldPresentation} (per : ℕ) (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

include fixed in
/-- **The placements of the local codes are self-dual** (Lemma 14.24): their probes have reversed words and self-dual
charts, and no current. -/
theorem localCode_selfDual (t : LocalCode (ClassVariant D DL DR C)) :
    (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C))
        per lift keepLift t).shore ∘ Fin.rev =
      (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C))
        per lift keepLift t).shore ∧
    (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C))
        per lift keepLift t).current = 0 ∧
    reverseDualProbeChart (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
        (V := ClassVariant D DL DR C)) per lift keepLift t).chart =
      (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C))
        per lift keepLift t).chart :=
  ⟨(localProbeL D DL DR C ex opposite fixes probes fixed t).reversedWord, rfl,
    (localProbeL D DL DR C ex opposite fixes probes fixed t).chartDual⟩

/-- **The passages of the local codes through the carrier `W` of a tag are members** (Lemma 14.24): each is read by the
code passage of the packet of the tag, with the loosened currents of the packet. -/
theorem localCarrierW_passMem (tag : RightCarryLabel period phasePeriod)
    (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
    (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
    (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
    (t : LocalCode (ClassVariant D DL DR C)) :
    PassMem (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
        (V := ClassVariant D DL DR C)) per lift keepLift t)
      (packetLocalPlacement per lift keepLift (C.packetAt DL.control tag).val.cut)
      ((localCarrierW D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag anchorR anchorL
        U).pass t) := by
  have mem := codePass_of_codeLetterRead (packetPlacement (C.packetAt DL.control tag).val.cut)
    (ExchangeFamily.residuePlacement (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) t)
    (Classical.choose (carrierPass_letterReads D DL DR C tag) (LocalCode.forget t)) rfl
  have k := ResiduePalette.currentCodeMapBank_coefficientExtend lift keepLift
    (D.residuePalette.currentCodeMapBank_phaseLoosened per mem)
  rw [loosenCurrent_comp_append, loosenCurrent_comp_append] at k
  have hz : (D.residuePalette.loosenCurrent per ∘ (ExchangeFamily.residuePlacement (variantFamily D DL DR C ex
      opposite fixes probes (V := ClassVariant D DL DR C)) t).current) = 0 :=
    funext fun _ => D.residuePalette.loosenCurrent_zero per
  rw [hz] at k
  exact k

variable {D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed per lift keepLift}
  (E : EvenTableLetters D DL DR C)
  (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
  (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)

variable (D DL DR C per lift keepLift) in
/-- **The placement of the name of a key** (Theorem 14.1 and Lemma 13.23): the packet of the key on
the local palette with
extended coefficients, moved to the coordinates of its letter: the carried atom chart of the label for a current, a pad
or a field current, the cut of the tag for the carrier `W`. -/
def keyPlacement : (k : EntranceTableKey D period phasePeriod DL DR) →
    PortPlacement (localExt D.residuePalette per lift) (Fin (E.dim (tableLetterIndex D DL DR k)))
  | .inl (.inl tag) => (packetLocalPlacement per lift keepLift (C.packetAt DL.control tag).val.cut).conj
      (letterChange E (.inl (.inl tag))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inl (.inr (.inl x)) => (bankCurrentLocalPlacement D DL per lift keepLift x).conj
      (letterChange E (.inl (.inr (.inl x)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inl (.inr (.inr y)) => (bankCurrentLocalPlacement D DR per lift keepLift y).conj
      (letterChange E (.inl (.inr (.inr y)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inl (false, a, b)) => (bankCurrentLocalPlacement D DL per lift keepLift DL.identityBankLabel).conj
      (letterChange E (.inr (.inl (false, a, b)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inl (true, a, b)) => (bankCurrentLocalPlacement D DR per lift keepLift DR.identityBankLabel).conj
      (letterChange E (.inr (.inl (true, a, b)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inr (.inl (x, u))) => (bankCurrentLocalPlacement D DL per lift keepLift x).conj
      (letterChange E (.inr (.inr (.inl (x, u))))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inr (.inr (y, u))) => (bankCurrentLocalPlacement D DR per lift keepLift y).conj
      (letterChange E (.inr (.inr (.inr (y, u))))) (letterChange_iso E _) (letterChange_coiso E _)

include fixed in
/-- **The carrier `W` of a tag as a name has members in its two orientations** (Section 13). -/
theorem localCarrierNameCarriers_passMem (tag : RightCarryLabel period phasePeriod)
    (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
    (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
    (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
    (v : ClassVariant D DL DR C) {n : ℕ} (V : Matrix (Fin n) (carrierFine D DR) ℂ) (iso : Vᴴ * V = 1)
    (coiso : V * Vᴴ = 1) (o : Bool) (t : LocalCode (ClassVariant D DL DR C)) :
    PassMem (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
        (V := ClassVariant D DL DR C)) per lift keepLift t)
      (cond o ((packetLocalPlacement per lift keepLift (C.packetAt DL.control tag).val.cut).conj V iso coiso).mate
        ((packetLocalPlacement per lift keepLift (C.packetAt DL.control tag).val.cut).conj V iso coiso))
      (((localCarrierNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag anchorR
        anchorL U colR colL v V iso coiso).carrier o).pass t) := by
  unfold localCarrierNameCarriers
  exact NameCarriers.ofCarrier_passMem
    (localCarrierW D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag anchorR anchorL U) V iso
    coiso (.inl v) _ _ _ _ _ _ _ _
    (fun t => ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift t)
    (localCode_selfDual D DL DR C ex opposite fixes probes fixed per lift keepLift)
    (packetLocalPlacement per lift keepLift (C.packetAt DL.control tag).val.cut)
    (fun t => localCarrierW_passMem D DL DR C ex opposite fixes probes M edge left right conjK keep finite per lift
      keepLift tag anchorR anchorL U t) o t

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed per lift keepLift) in
/-- **The passages of the local codes through the name of every key are members** (Section 13 and Theorem 14.1), in
its two orientations, at the placement of the name and at its genuine mate. -/
theorem keyName_passMem (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool)
    (t : LocalCode (ClassVariant D DL DR C)) :
    PassMem (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
        (V := ClassVariant D DL DR C)) per lift keepLift t)
      (cond o (keyPlacement D DL DR C per lift keepLift E k).mate (keyPlacement D DL DR C per lift keepLift E k))
      (((keyNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E colR colL
        k).carrier o).pass t) := by
  have sd := localCode_selfDual D DL DR C ex opposite fixes probes fixed per lift keepLift
  rcases k with ((tag | x | y) | ⟨b, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · exact localCarrierNameCarriers_passMem (fixed := fixed) colR colL tag _ _ _ _ _ _ _ o t
  · exact bankNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift sd DL x _ _ _ _ _ _ _
      _ o t
  · exact bankNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift sd DR y _ _ _ _ _ _ _
      _ o t
  · cases b
    · exact bankNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift sd DL
        DL.identityBankLabel _ _ _ _ _ _ _ _ o t
    · exact bankNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift sd DR
        DR.identityBankLabel _ _ _ _ _ _ _ _ o t
  · exact bankNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift sd DL x _ _ _ _ _ _ _
      _ o t
  · exact bankNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift sd DR y _ _ _ _ _ _ _
      _ o t

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed per lift keepLift) in
/-- **The passages of the local codes through the rail `A_L` are members** (Section 13 and Lemma 14.37), in its two
orientations; the host is read at the same placement. -/
theorem railLName_passMem {n : ℕ} (h : n = q) (o : Bool) (t : LocalCode (ClassVariant D DL DR C)) :
    PassMem (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
        (V := ClassVariant D DL DR C)) per lift keepLift t)
      (cond o ((railPinLocalPlacement D DL.control per lift keepLift).conj (physicalChange h) (physicalChange_iso h)
          (physicalChange_coiso h)).mate
        ((railPinLocalPlacement D DL.control per lift keepLift).conj (physicalChange h) (physicalChange_iso h)
          (physicalChange_coiso h)))
      (((railLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed colL
        h).carrier o).pass t) :=
  railNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift
    (localCode_selfDual D DL DR C ex opposite fixes probes fixed per lift keepLift) DL.control _ _ _ _ _ _ o t

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed per lift keepLift) in
/-- **The passages of the local codes through the rail `A_R` are members** (Section 13 and Lemma 14.37). -/
theorem railRName_passMem {n : ℕ} (h : n = q) (o : Bool) (t : LocalCode (ClassVariant D DL DR C)) :
    PassMem (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
        (V := ClassVariant D DL DR C)) per lift keepLift t)
      (cond o ((railPinLocalPlacement D DR.control per lift keepLift).conj (physicalChange h) (physicalChange_iso h)
          (physicalChange_coiso h)).mate
        ((railPinLocalPlacement D DR.control per lift keepLift).conj (physicalChange h) (physicalChange_iso h)
          (physicalChange_coiso h)))
      (((railRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed colR
        h).carrier o).pass t) :=
  railNameCarriers_passMem D _ M edge left right conjK keep finite _ per lift keepLift
    (localCode_selfDual D DL DR C ex opposite fixes probes fixed per lift keepLift) DR.control _ _ _ _ _ _ o t

end Route

end SymPlGH.Record.Direct
