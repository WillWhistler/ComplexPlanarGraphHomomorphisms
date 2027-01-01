module

public import SymPlGH.Even.Support.BankCode
public import SymPlGH.Problem.CurrentTransportBankChart
public import SymPlGH.Problem.FixedBankCurrentProduct
public import SymPlGH.Problem.Native.NativeBankEntryPlacement
public import SymPlGH.Problem.Checkerboard.CheckerboardCurrentSourceCube

/-!
# Transports and products of the currents of a bank shore

Theorem 42.2 (the bank `𝓑_s` of Section 14 is finite, contains `Q` and is closed under duality,
products and the transports of Section 14), Section 14.

A current `X` of a bank is an old word for its own strand: its own passage `F_rᴴ F_l` read from the right, placed by
the marked same-shore passage (`ownOld`), with the source cube of its own and opposite passages at a source
(`ownOld_cube`). The transport of a current `M` through `X` (Section 14) lands in the bank (`shoreTransport`), with
its output label `shoreTr X M` and its unitary matrix `shoreBeta X M` in the bank charts, a native map
`X M → N X` (`shoreBeta_mem`). The product of two currents (Section 14) is the current with the product
representative (`shoreProd`) and the product of the atoms carried to its chart, a native coisometry `X M → X·M`
(`shoreRp_mem`) whose initial projection is the projection onto the matched pairs of atoms (`shoreRp_initial`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Record Matrix NativeObject
  MarkedRectangularOperator
open SymPlGH.Record.Direct (bankAtomPerm bankAtomPerm_spec)
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)
  {oppositeSide : Bool} {oppositeColour : I ↪ Fin l ⊕ Fin r}
  (probe : CheckerboardEncoderControl D.residuePalette oppositeSide oppositeColour
    D.presentation.field.complexEmbedding)
  (src : PlacedCheckerboardSource D.residuePalette side oppositeSide colour oppositeColour
    D.presentation.field.complexEmbedding)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "host" => neutralChannelWord side
local notation "Atom" => Fin C₀.split.blockCount

/-- **The own passage of a bank current** (for Lemma 14.13): `F_rᴴ F_l`, the passage of the strand
through the current. -/
abbrev ownPass (x : B.Label) : Matrix (Atom × I) (I × Atom) ℂ :=
  checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ)
    (C₀.carriedAtomProbeChart x.selected.representative B.root)

/-- **The opposite passage of a bank current at a source** (Section 14): the restriction of the cable of the source
crossing. -/
abbrev oppPass (x : B.Label) : Matrix (Atom × I) (I × Atom) ℂ :=
  restrictProbePassage (C₀.carriedAtomProbeChart x.selected.representative B.root)
    (mixedProbePassage (checkerboardSourceCrossing src.matrix) (checkerboardSourceCrossing src.matrix))

/-- For the carried atom probe chart of a label, the right and left checkerboard current charts at
    scale `√|I|` are isometries, every left image is a right image, and the own pass has
    checkerboard block projections. -/
theorem ownPass_laws (x : B.Label) :
    let J := C₀.carriedAtomProbeChart x.selected.representative B.root
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1 ∧
      (checkerboardCurrentLeftChart scale J)ᴴ * checkerboardCurrentLeftChart scale J = 1 ∧
      (∀ v : I × Atom → ℂ, ∃ u : Atom × I → ℂ,
        checkerboardCurrentRightChart scale J *ᵥ u = checkerboardCurrentLeftChart scale J *ᵥ v) ∧
      CheckerboardBlockProjections (ownPass D B x) := by
  have marked : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  obtain ⟨p, atoms⟩ := C₀.carriedCurrent_atomPermutation_of_channel B.control B.finiteHost B.root marked x.selected
  exact C₀.carriedAtomProbeChart_ownPassage_of_components B.root B.finiteSite x.selected.representative
    x.selected.iso p atoms B.classes B.size B.sizeLive B.sizes B.average x.selected.componentPermutation
    x.selected.components

/-- The own pass of a label is unitary. -/
theorem ownPass_unitary (x : B.Label) : (ownPass D B x)ᴴ * ownPass D B x = 1 ∧ ownPass D B x * (ownPass D B x)ᴴ = 1 := by
  obtain ⟨rIso, lIso, range, -⟩ := ownPass_laws D B x
  exact checkerboardCurrentOppositePassage_unitary _ _ lIso rIso range

/-- The own pass of a label is placed. -/
theorem exists_ownPlaced (x : B.Label) :
    ∃ G : MarkedRectangularOperator pal (Fin.append host (fun _ : Fin 1 => side))
        (Fin.append (fun _ : Fin 1 => side) host) 0 0,
      ∃ s : D.presentation.field.Kˣ, G.table.map emb = emb (s : D.presentation.field.K) •
        (orderedProductChart (physicalPinChart (singleHostNumbering colour))
            (C₀.physicalCarriedAtomChart x.selected.representative B.root) * (ownPass D B x)ᴴ *
          (orderedProductChart (C₀.physicalCarriedAtomChart x.selected.representative B.root)
            (physicalPinChart (singleHostNumbering colour)))ᴴ) :=
  C₀.exists_markedBankOwnPassage B.control x.selected

/-- **A bank current as an old word through its own strand** (Section 14): its chart, its projector as the
wire, the own passage read from the right with its COPY law, placed by the marked same-shore passage. -/
def ownOld (x : B.Label) : NativeOldWordPassage pal side colour emb host Atom where
  chart := C₀.physicalCarriedAtomChart x.selected.representative B.root
  chartIso := by
    change (physicalPinChart (physicalChannelNumbering colour) *
      C₀.carriedAtomProbeChart x.selected.representative B.root)ᴴ *
      (physicalPinChart (physicalChannelNumbering colour) *
        C₀.carriedAtomProbeChart x.selected.representative B.root) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
      physicalPinChart_isometry, Matrix.one_mul,
      C₀.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso B.root]
  wire := x.selected.projector
  wireScale := x.selected.projectorScale
  wireRead := x.selected.projectorRead
  passage := (ownPass D B x)ᴴ
  iso := by rw [Matrix.conjTranspose_conjTranspose]; exact (ownPass_unitary D B x).2
  coiso := by rw [Matrix.conjTranspose_conjTranspose]; exact (ownPass_unitary D B x).1
  copyNatural := by
    obtain ⟨-, -, -, blocks⟩ := ownPass_laws D B x
    exact secondProbeExchange_adjoint_copyNatural (ownPass D B x) (ownPass_unitary D B x).1 (ownPass_unitary D B x).2
      ((matrixPassNatural_copyProduct_iff (ownPass D B x)).2 blocks.rowProduct) blocks.rowSum
  placed := (exists_ownPlaced D B x).choose
  passageScale := (exists_ownPlaced D B x).choose_spec.choose
  passageRead := (exists_ownPlaced D B x).choose_spec.choose_spec

/-- The passage of the old transport is the adjoint of the own pass. -/
theorem ownOld_passage (x : B.Label) : (ownOld D B x).passage = (ownPass D B x)ᴴ := rfl

include probe in
/-- **The source cube of the own and opposite passages of a bank current** (Section 14). -/
theorem ownOld_cube (x : B.Label) :
    OldCarrierSourceCube (ownOld D B x).passage (oppPass D B src x) (checkerboardSourceCrossing src.matrix)
      (checkerboardSourceCrossing src.matrix) := by
  let M := x.selected
  let J := C₀.carriedAtomProbeChart M.representative B.root
  let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
  let F := leftKrausFactor M.representative (C₀.codeAtomMatrix.submatrix Prod.swap id)
  have jIso : Jᴴ * J = 1 := C₀.carriedAtomProbeChart_isometry M.representative M.iso M.coiso B.root
  obtain ⟨slides, -, -, -⟩ := C₀.checkerboard_mixed_source_restriction B.control src.hadamard src.hadamard
    B.finiteHost F Nat.one_pos M.channel (C₀.carriedCurrent_absorption M.representative)
    J jIso (C₀.carriedCurrent_fullRank B.root M.representative M.iso M.coiso).2
    src.placed src.placed probe.wire M.projector src.scale src.scale probe.wireScale M.projectorScale
    src.read src.read (MarkedCheckerboardWrapper.table_map_encoderControlWire probe) M.projectorRead
  obtain ⟨chartRight, -, range, -⟩ := ownPass_laws D B x
  have cube := checkerboard_current_source_cube src.hadamard src.hadamard scale J (oppPass D B src x) (ownPass D B x)
    slides chartRight (checkerboardCurrentOppositePassage_chart scale J chartRight range)
  unfold OldCarrierSourceCube
  rw [ownOld_passage, Matrix.conjTranspose_conjTranspose]
  exact cube

include probe in
/-- A shore transport exists between two labels. -/
theorem exists_shoreTransport (x y : B.Label) :
    Nonempty (NativeWholeCurrentTransport C₀ B.control B.root B.classes y.selected (ownOld D B x)
      (oppPass D B src x) (fun _ => src) (fun _ => src)) := by
  have : Nonempty Atom := ⟨B.root⟩
  exact C₀.exists_nativeWholeCurrentTransport B.control B.typed B.finiteHost B.finiteSite B.root B.line B.classes
    B.size B.sizeLive B.sizes B.average y.selected (ownOld D B x) (oppPass D B src x) (fun _ => src) (fun _ => src)
    (fun _ => ownOld_cube D B probe src x) probe.wire probe.wireScale
    (MarkedCheckerboardWrapper.table_map_encoderControlWire probe)

/-- **The transport of a current `y` through a current `x`** (Section 14). -/
def shoreTransport (x y : B.Label) : NativeWholeCurrentTransport C₀ B.control B.root B.classes y.selected
    (ownOld D B x) (oppPass D B src x) (fun _ => src) (fun _ => src) :=
  Classical.choice (exists_shoreTransport D B probe src x y)

/-- The label of the transported current. -/
def shoreTr (x y : B.Label) : B.Label := (shoreTransport D B probe src x y).outputBankLabel

/-- The transport `β_{x,y} : x y → (shoreTr x y) x` in the bank charts. -/
def shoreBeta (x y : B.Label) : Matrix (Atom × Atom) (Atom × Atom) ℂ :=
  (shoreTransport D B probe src x y).bankTransport

/-- The code atom of the root fixes the all-ones vector. -/
theorem shore_line : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)

/-- **The transport in the bank charts** (Section 14): the restriction of the cable of the own passage of `x`,
a unitary, read by a placed gadget. -/
theorem shoreBeta_laws (x y : B.Label) :
    let K := C₀.carriedAtomProbeChart (shoreTr D B probe src x y).selected.representative B.root
    let J := C₀.carriedAtomProbeChart y.selected.representative B.root
    mixedProbePassage (ownOld D B x).passage (oppositeProbePassage (ownOld D B x).passage) *
        ((1 : Matrix Atom Atom ℂ) ⊗ₖ J) = (K ⊗ₖ (1 : Matrix Atom Atom ℂ)) * shoreBeta D B probe src x y ∧
      (shoreBeta D B probe src x y)ᴴ * shoreBeta D B probe src x y = 1 ∧
      shoreBeta D B probe src x y * (shoreBeta D B probe src x y)ᴴ = 1 ∧
      (shoreTransport D B probe src x y).placed.table.map emb =
        emb ((shoreTransport D B probe src x y).scale : D.presentation.field.K) •
          (orderedProductChart (C₀.physicalCarriedAtomChart (shoreTr D B probe src x y).selected.representative B.root)
              (C₀.physicalCarriedAtomChart x.selected.representative B.root) * shoreBeta D B probe src x y *
            (orderedProductChart (C₀.physicalCarriedAtomChart x.selected.representative B.root)
              (C₀.physicalCarriedAtomChart y.selected.representative B.root))ᴴ) := by
  obtain ⟨-, -, -, -, -, slide, iso, coiso, -, -, read, -⟩ :=
    (shoreTransport D B probe src x y).read_inBankChart (shore_line D B)
  exact ⟨slide, iso, coiso, read⟩

/-- **The transport is native** (Section 14). -/
theorem shoreBeta_mem (x y : B.Label) :
    shoreBeta D B probe src x y ∈ ((shoreLetter D B x).tensor (shoreLetter D B y)).Hom
      ((shoreLetter D B (shoreTr D B probe src x y)).tensor (shoreLetter D B x)) := by
  obtain ⟨-, -, -, read⟩ := shoreBeta_laws D B probe src x y
  set T := shoreTransport D B probe src x y
  refine mem_hom_iff.2 ?_
  show orderedProductChart (B.labelPacketCut (shoreTr D B probe src x y)).chart (B.labelPacketCut x).chart *
      shoreBeta D B probe src x y * (orderedProductChart (B.labelPacketCut x).chart (B.labelPacketCut y).chart)ᴴ ∈
    nativeSpan pal (Fin.append host host) (Fin.append host host) (Fin.append 0 0) (Fin.append 0 0)
  rw [B.labelPacketCut_chart, B.labelPacketCut_chart, B.labelPacketCut_chart, zero_append_currents]
  have live : emb (T.scale : D.presentation.field.K) ≠ 0 := (map_ne_zero _).mpr T.scale.ne_zero
  have e : orderedProductChart (C₀.physicalCarriedAtomChart (shoreTr D B probe src x y).selected.representative
        B.root) (C₀.physicalCarriedAtomChart x.selected.representative B.root) * shoreBeta D B probe src x y *
      (orderedProductChart (C₀.physicalCarriedAtomChart x.selected.representative B.root)
        (C₀.physicalCarriedAtomChart y.selected.representative B.root))ᴴ =
      (emb (T.scale : D.presentation.field.K))⁻¹ • T.placed.table.map emb := by
    rw [read, smul_smul, inv_mul_cancel₀ live, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (table_mem_nativeSpan T.placed)

/-- A placement of the product of two currents exists. -/
theorem exists_productPlacement (x y : B.Label) :
    ∃ Pr : NativeBasedCurrentPlacement C₀ B.root B.classes,
      Pr.representative = x.selected.representative * y.selected.representative :=
  C₀.exists_nativeBasedCurrentProduct B.control B.finiteHost x.selected y.selected (bankAtomPerm B y)
    (bankAtomPerm_spec B y)

/-- **The product current of two currents of a bank** (Section 14): the placement with the product representative. -/
def productPlacement (x y : B.Label) : NativeBasedCurrentPlacement C₀ B.root B.classes :=
  (exists_productPlacement D B x y).choose

/-- The label of the product current. -/
def shoreProd (x y : B.Label) : B.Label := ActualCurrentBank.label (productPlacement D B x y)

/-- **The product coisometry** `R : x y → x·y` (Section 14) in the bank charts: the product of the atoms, carried to the
chart of the label. -/
def shoreRp (x y : B.Label) : Matrix Atom (Atom × Atom) ℂ :=
  ((C₀.carriedAtomProbeChart (shoreProd D B x y).selected.representative B.root)ᴴ *
      C₀.carriedAtomProbeChart (productPlacement D B x y).representative B.root) *
    permutedAtomProduct (bankAtomPerm B y)

/-- The unnormalized physical atom chart is the code atom length times the carried chart. -/
theorem unnormalized_chart (W : Matrix I I ℂ) :
    C₀.unnormalizedPhysicalAtomChart W B.root = C₀.codeAtomLength B.root • C₀.physicalCarriedAtomChart W B.root := by
  simp only [NativeUniformCodeModel.unnormalizedPhysicalAtomChart, Matrix.mul_smul]
  rfl

/-- **The product is native** (Section 14): the marked product of the two currents, read in the bank charts. -/
theorem shoreRp_mem (x y : B.Label) :
    shoreRp D B x y ∈ ((shoreLetter D B x).tensor (shoreLetter D B y)).Hom (shoreLetter D B (shoreProd D B x y)) := by
  set Pr := productPlacement D B x y
  set T := (shoreProd D B x y).selected
  have same : Pr.occupiedRange = T.occupiedRange := (ActualCurrentBank.selected_range (shoreProd D B x y)).symm
  obtain ⟨live, read, -⟩ := C₀.table_map_markedBankCurrentProduct B.control (shore_line D B) x.selected y.selected
    Pr T (exists_productPlacement D B x y).choose_spec same (bankAtomPerm B y) (bankAtomPerm_spec B y)
  set α := C₀.codeAtomLength B.root with hα
  have real : star α = α := Complex.conj_ofReal _
  have αLive : α ≠ 0 := C₀.atomChartLength_live B.root
  rw [unnormalized_chart D B, unnormalized_chart D B, unnormalized_chart D B, orderedProductChart_smul] at read
  set G := C₀.markedBankCurrentProduct B.control x.selected y.selected T
  set sc := emb (((T.projectorScale : D.presentation.field.K) * (B.control.wireScale : D.presentation.field.K) ^ 3 *
      ((x.selected.projectorScale : D.presentation.field.K) * (y.selected.projectorScale : D.presentation.field.K))) /
      ((C₀.split.size B.root : ℕ) : D.presentation.field.K) ^ 2)
  have scLive : sc ≠ 0 := (map_ne_zero _).mpr live
  refine mem_hom_iff.2 ?_
  show (B.labelPacketCut (shoreProd D B x y)).chart * shoreRp D B x y *
      (orderedProductChart (B.labelPacketCut x).chart (B.labelPacketCut y).chart)ᴴ ∈
    nativeSpan pal (Fin.append host host) host (Fin.append 0 0) 0
  rw [B.labelPacketCut_chart, B.labelPacketCut_chart, B.labelPacketCut_chart, zero_append_currents]
  have e : G.table.map emb = (sc * (α * star (α * α))) •
      (C₀.physicalCarriedAtomChart T.representative B.root * shoreRp D B x y *
        (orderedProductChart (C₀.physicalCarriedAtomChart x.selected.representative B.root)
          (C₀.physicalCarriedAtomChart y.selected.representative B.root))ᴴ) := by
    rw [read, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    ring
  have hne : sc * (α * star (α * α)) ≠ 0 := by
    have : star (α * α) ≠ 0 := by
      rw [star_mul', real]
      exact mul_ne_zero αLive αLive
    exact mul_ne_zero scLive (mul_ne_zero αLive this)
  have e' : C₀.physicalCarriedAtomChart T.representative B.root * shoreRp D B x y *
        (orderedProductChart (C₀.physicalCarriedAtomChart x.selected.representative B.root)
          (C₀.physicalCarriedAtomChart y.selected.representative B.root))ᴴ =
      (sc * (α * star (α * α)))⁻¹ • G.table.map emb := by
    rw [e, smul_smul, inv_mul_cancel₀ hne, one_smul]
  change C₀.physicalCarriedAtomChart T.representative B.root * shoreRp D B x y *
        (orderedProductChart (C₀.physicalCarriedAtomChart x.selected.representative B.root)
          (C₀.physicalCarriedAtomChart y.selected.representative B.root))ᴴ ∈ _
  rw [e']
  exact Submodule.smul_mem _ _ (table_mem_nativeSpan G)

/-- **The initial projection of the product** is the projection onto the matched pairs of atoms (Theorem 42.2: the
coisometry `R` of Section 14 has initial projection imposing agreement of the right `Q` action on `X` and
the left one on `M`). -/
theorem shoreRp_initial (x y : B.Label) :
    (shoreRp D B x y)ᴴ * shoreRp D B x y =
      (permutedAtomProduct (bankAtomPerm B y))ᴴ * permutedAtomProduct (bankAtomPerm B y) := by
  set Pr := productPlacement D B x y
  set T := (shoreProd D B x y).selected
  have same : Pr.occupiedRange = T.occupiedRange := (ActualCurrentBank.selected_range (shoreProd D B x y)).symm
  obtain ⟨-, uIso, -⟩ := Pr.chartChange_sameRange T (shore_line D B) same
  set U := (C₀.carriedAtomProbeChart T.representative B.root)ᴴ * C₀.carriedAtomProbeChart Pr.representative B.root
  change (U * permutedAtomProduct (bankAtomPerm B y))ᴴ * (U * permutedAtomProduct (bankAtomPerm B y)) = _
  change Uᴴ * U = 1 at uIso
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, uIso, Matrix.one_mul]

/-- **The three laws of the transports and products of a bank shore** (Theorem 42.2): (i) the transports are natural
for the passage of the code (Section 14); (ii) the left atom reader of the travelling current moves
through a transport, passing the transported current (Section 14); (iii) the initial projection of a
product fixes the matched readers of its two factors (Section 14). -/
structure ShoreMoveLaws (O : ShoreCode D B) : Prop where
  code : ∀ x y, successiveCarrierPassage (O.pass (shoreTr D B probe src x y)) (O.pass x) *
      ((1 : Matrix Atom Atom ℂ) ⊗ₖ shoreBeta D B probe src x y) =
    (shoreBeta D B probe src x y ⊗ₖ (1 : Matrix Atom Atom ℂ)) * successiveCarrierPassage (O.pass x) (O.pass y)
  reader : ∀ x y a, shoreBeta D B probe src x y * (shoreReader D B x a ⊗ₖ (1 : Matrix Atom Atom ℂ)) =
    (∑ g, passageBlock (O.pass (shoreTr D B probe src x y)) g a ⊗ₖ shoreReader D B x g) *
      shoreBeta D B probe src x y
  product : ∀ x y a, (shoreRp D B x y)ᴴ * shoreRp D B x y *
      (∑ z, (shoreReader D B x a * passageBlock (O.pass x) z a) ⊗ₖ shoreReader D B y z) =
    ∑ z, (shoreReader D B x a * passageBlock (O.pass x) z a) ⊗ₖ shoreReader D B y z

namespace ShoreCode

variable {D B probe src} (O : ShoreCode D B)

/-- **The moves of the currents of a bank shore** (Theorem 42.2): the transports and products of the bank. -/
def moves (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) (slots : ℕ)
    (full : Fintype.card Atom = slots + 2) (laws : ShoreMoveLaws D B probe src O) :
    CodeMoves (O.letters finite slots full) where
  tr := shoreTr D B probe src
  beta := shoreBeta D B probe src
  beta_mem := shoreBeta_mem D B probe src
  beta_iso x y := (shoreBeta_laws D B probe src x y).2.1
  beta_coiso x y := (shoreBeta_laws D B probe src x y).2.2.1
  beta_code := laws.code
  beta_reader := laws.reader
  prod := shoreProd D B
  Rp := shoreRp D B
  Rp_mem := shoreRp_mem D B
  Rp_match := laws.product

/-- **Every word of bank currents of a shore is dominated by the opened words of length at most
`r`** (Theorem 42.2): `w ⪯ ⊕_(|v| ≤ r) K v`. -/
theorem dominated (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) (slots : ℕ)
    (full : Fintype.card Atom = slots + 2) (laws : ShoreMoveLaws D B probe src O) (w : List B.Label) :
    Dominated (wordObj (shoreLetter D B) w)
      (fun v : {v : List B.Label // v.length ≤ slots + 2} =>
        (O.placed slots full).regularFrame.tensor (wordObj (shoreLetter D B) v.1)) :=
  (O.moves finite slots full laws).dominated (O.placed slots full).mirrorData w

end ShoreCode

end SymPlGH.Even.Support
