module

public import SymPlGH.Even.Support.CodeMoves
public import SymPlGH.Problem.Native.NativeOwnCodeFactor
public import SymPlGH.Problem.Native.NativeOriginalOwnCodeProbe
public import SymPlGH.Problem.Native.NativeBankRegularReference
public import SymPlGH.Problem.Native.NativeCodePowerPassage
public import SymPlGH.Problem.Native.NativeBankProductPassages
public import SymPlGH.Even.Record.BankExchangeFamily
public import SymPlGH.Even.Direct.BankAtomLines
public import SymPlGH.Even.Direct.CoherentRootFlip

@[expose] public section

attribute [local simp] Function.swap

/-!
# The maximal code of a bank shore as a placed code

Theorem 42.2,
Sections 13 and 14.

The code `Q_s` of a bank shore sits on the original two-site chart of its atoms. Its probe placement through the
strand is the original own passage, whose vacuum row reads the atoms (`exists_originalOwnCodeProbe`); the paid self
exchange `Y` is the restriction of the matrix cable of that probe to the atom chart
(`exists_paidOwnCodeSelfExchange`); the seed of `Y` at the root is placed on the same chart
(`exists_nativeCodeDiagramPlacement_of_neutralWire_withChart`). `ShoreCode` collects these data with their laws
(`exists_shoreCode`), and `ShoreCode.placed` is the resulting placed code, the regular frame of `Q_s` when the code
has at least two atoms.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Record Matrix NativeObject
  MarkedRectangularOperator
open SymPlGH (ordinaryCodeSeed ordinaryCodeSeed_copyRead ordinaryCodeSeed_unitRead ordinaryCodeSeed_vacuumRead)
open SymPlGH.Record.Direct (bankCarrier bankAtomEquiv bankAtomPerm bankAtomPerm_spec bankAtom_natural exchangeCodes)
open SymPlGH.Evaluation.Frames (copyMatrix)
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)

/-- **The maximal code of a bank shore** (Section 14): the probe placement `V` of the code through the
strand, which is the original own passage with the atoms as vacuum row; the self exchange `Y`, the restriction of
the matrix cable of `V` to the atom chart, an involution fixing the copied diagonal; the placement `L` of the seed of
`Y` at the root on the atom chart; and the self half-braid of `Y`. -/
structure ShoreCode where
  V : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side
    (neutralChannelWord side) (C₀.physicalCodeAtomProbeChart B.root)
  passage : V.passage = B.originalOwnCodePassage
  vacuum : ∀ a, passageBlock V.passage B.root a = C₀.split.codeAtom a
  Y : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding (neutralChannelWord side)
    (neutralChannelWord side) (C₀.physicalCodeAtomProbeChart B.root) (C₀.physicalCodeAtomProbeChart B.root)
  restrict : Y.exchangeᴴ = restrictProbePassage (C₀.codeAtomProbeChart B.root) V.matrixPassage
  adj : Y.exchangeᴴ = Y.exchange
  inv : Y.exchange * Y.exchange = 1
  diag : Y.exchange * coordinateCopy (C := Fin C₀.split.blockCount) = coordinateCopy
  L : NativeCodeDiagramPlacement D.residuePalette side 2 D.presentation.field.complexEmbedding
    (ordinaryCodeSeed B.root Y.exchange)
  chart : (L.inclusion 1).submatrix id (Equiv.funUnique (Fin 1) (Fin C₀.split.blockCount)).symm =
    C₀.physicalCodeAtomProbeChart B.root
  braid : ProbeHalfBraid Y.exchange Y.exchange Y.exchange

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "host" => neutralChannelWord side
local notation "Atom" => Fin C₀.split.blockCount
local notation "anchor" => C₀.physicalCodeAtomProbeChart B.root

set_option maxRecDepth 1750 in
/-- **The maximal code of a bank shore exists** (Sections 13 and 14) once the field contains the length of
a code atom and the rays of the words are finite (finite type). -/
theorem exists_shoreCode (root : D.presentation.field.K) (rootRead : emb root = C₀.codeAtomLength B.root)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) :
    Nonempty (ShoreCode D B) := by
  let _ : Nonempty Atom := ⟨B.root⟩
  obtain ⟨V, passage, vacuum⟩ := B.exists_originalOwnCodeProbe root rootRead
  have blocks := checkerboardBlockProjections_of_copyNatural V.passage V.iso V.coiso V.copyNatural V.probeUnit
  have picked (g a : Atom) : passageBlock V.passage g a * C₀.split.codeAtom a =
      if g = B.root then C₀.split.codeAtom a else 0 := by
    rw [← vacuum a, blocks.columnProduct]
    by_cases same : g = B.root <;> simp [same]
  obtain ⟨Y, restrict, adj, inv, diag⟩ := C₀.exists_paidOwnCodeSelfExchange B.root V B.control vacuum picked
    B.finiteHost (finite _ _)
  let S := ordinaryCodeSeed B.root Y.exchange
  have seedCopy := ordinaryCodeSeed_copyRead B.root Y.exchange
  have seedUnit := ordinaryCodeSeed_unitRead B.root Y.exchange
  have seedVacuum := ordinaryCodeSeed_vacuumRead B.root Y.exchange
  have edit : SupportedNeutralOperator (R := pal) (side := side) emb
      (codePairInclusion anchor 2) (codePairInclusion anchor 2) S.exchange := Y.placedOwnCodeExchange
  obtain ⟨L, chart⟩ := C₀.exists_nativeCodeDiagramPlacement_of_neutralWire_withChart B.root S
    seedCopy seedUnit seedVacuum B.line B.typed B.control.complete B.control.wire B.control.wireScale
    B.control.wireScale.ne_zero B.control.readWire edit
  have braid := D.native_own_code_probe_half_braid B.control V Y (finite _ _)
  exact ⟨⟨V, passage, vacuum, Y, restrict, adj, inv, diag, L, chart, braid⟩⟩

namespace ShoreCode

variable {D B} (O : ShoreCode D B)

/-- The seed of the code: the coordinate seed at the root with the self exchange. -/
abbrev seed : CodeDiagramSeed Atom := ordinaryCodeSeed B.root O.Y.exchange

/-- The exchange of the seed is the reindexed self exchange. -/
theorem seed_exchange : O.seed.exchange = O.Y.exchange.submatrix (twoCodeIndex Atom) (twoCodeIndex Atom) := rfl

/-- The self exchange of the seed, read on pairs of atoms, is the self exchange. -/
theorem seed_exchangePassage : O.seed.exchangePassage = O.Y.exchange := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

/-- The self exchange passes the copy (for Corollary 13.8). -/
theorem copyNatural : MatrixPassNatural O.Y.exchange (successiveCablePassage O.Y.exchange O.Y.exchange)
    (coordinateCopy (C := Atom)) := by
  have both := successiveCablePassage_unitary O.Y.exchange O.Y.exchange O.Y.iso O.Y.coiso O.Y.iso O.Y.coiso
  simpa only [Matrix.conjTranspose_conjTranspose] using O.Y.copyLeft.adjoint both.2 O.Y.iso

/-- The exchange of the seed at a constant column is the delta. -/
theorem fixed (c : Atom) (a : Fin 2 → Atom) :
    O.seed.exchange a (fun _ => c) = if a = (fun _ => c) then 1 else 0 := by
  have h := congrFun₂ O.diag (twoCodeIndex Atom a) c
  rw [Matrix.mul_apply] at h
  simp only [coordinateCopy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have eq : (twoCodeIndex Atom a) = (c, c) ↔ a = (fun _ => c) := by
    change _ = twoCodeIndex Atom (fun _ => c) ↔ _
    exact (twoCodeIndex Atom).injective.eq_iff
  change O.Y.exchange (twoCodeIndex Atom a) (c, c) = _
  simpa only [eq] using h

/-- The exchange of the seed squares to one. -/
theorem square : O.seed.exchange * O.seed.exchange = 1 := by
  rw [seed_exchange, Matrix.submatrix_mul_equiv, O.inv, Matrix.submatrix_one_equiv]

/-- The exchange of the seed is hermitian. -/
theorem self : O.seed.exchangeᴴ = O.seed.exchange := by
  rw [seed_exchange, Matrix.conjTranspose_submatrix, O.adj]

/-- The unit flip of the seed exchange, from the unit law of the placed exchange. -/
theorem flip : SatisfiesCopyUnitFlip O.seed.exchange := by
  intro c
  funext y
  rw [Matrix.mulVec, dotProduct]
  have h := O.Y.units.first (y 0) (y 1) c
  have e : (∑ x : Fin 2 → Atom, O.seed.exchange y x * (if x 1 = c then 1 else 0)) =
      ∑ a : Atom, O.Y.exchange (y 0, y 1) (a, c) := by
    rw [← (twoCodeIndex Atom).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.sum_eq_single c]
    · change O.Y.exchange (y 0, y 1) (a, c) * (if c = c then 1 else 0) = _
      simp
    · intro b _ hb
      change O.Y.exchange (y 0, y 1) (a, b) * (if b = c then 1 else 0) = 0
      simp [hb]
    · simp
  rw [e, h]

/-- **The placed code of a bank shore** (Section 13 for one code, Section 14): the seed of the self exchange at
the root on the original atom chart, with the mirror of the bank control; `q = slots + 2` atoms. -/
def placed (slots : ℕ) (full : Fintype.card Atom = slots + 2) : PlacedCode pal where
  side := side
  width := 2
  C := Atom
  S := O.seed
  A := O.L
  square := O.square
  braid := satisfiesAdjacentBraid_of_selfProbeHalfBraid _ O.braid
  self := O.self
  fix := O.fixed
  copy := ordinaryCodeSeed_copyRead B.root _
  unitRead := ordinaryCodeSeed_unitRead B.root _
  natural := satisfiesCopyNaturality_of_selfProbeCopy _ O.copyNatural
  flip := O.flip
  passMagic := by rw [O.seed_exchangePassage]; exact O.Y.block_resolutions.1
  passBraid := by rw [O.seed_exchangePassage]; exact O.braid
  mirror := B.control.mirror
  conj := B.control.conjugate
  edge x y := D.presentation.field.complexEmbedding.injective
    ((B.control.edge x y).trans (B.control.compatible _).symm)
  left k x := D.presentation.field.complexEmbedding.injective
    ((B.control.left k x).trans (B.control.compatible _).symm)
  right k x := D.presentation.field.complexEmbedding.injective
    ((B.control.right k x).trans (B.control.compatible _).symm)
  compatible := B.control.compatible
  slots := slots
  full := full

/-- The copy matrix is the coordinate copy. -/
theorem copyMatrix_eq : copyMatrix Atom = coordinateCopy (C := Atom) := by
  ext ⟨a, b⟩ c
  simp only [copyMatrix, coordinateCopy, Prod.mk.injEq]

/-- **The one-code exchange family of the maximal code** (Section 13): the code on its atom chart, its
placed COPY and identity from the probe placement, and its self exchange. -/
def family : ExchangeFamily pal Unit where
  X _ := Atom
  nonempty _ := ⟨B.root⟩
  len _ := 2
  word _ := host
  chart _ := anchor
  isometry _ := O.V.chartIso
  copy _ := by
    rw [zero_append_currents]
    exact ⟨O.V.copy, O.V.copyScale, O.V.copyLive, O.V.copyRead⟩
  wire _ := ⟨O.V.identity, O.V.identityScale, O.V.identityLive, by
    rw [Matrix.mul_one]; exact O.V.identityRead⟩
  exchange _ _ := O.Y
  opposite _ _ := O.adj.symm
  fixesCopy _ := by rw [copyMatrix_eq]; exact O.diag

/-- The probe placements of the one-code family: the probe of the code. -/
abbrev probes : ∀ s, NativeProbePlacement pal colour emb side ((O.family).word s) ((O.family).chart s) :=
  fun _ => O.V

end ShoreCode

/-- **The object of a bank current** (Section 14): the packet cut of its label. -/
abbrev shoreLetter (x : B.Label) : NativeObject pal := ofCut (B.labelPacketCut x)

/-- **The left atom reader of a bank current** (Lemma 13.23): the diagonal unit of the atom carried by
the left multiplication. -/
abbrev shoreReader (x : B.Label) : Atom → Matrix Atom Atom ℂ :=
  embeddedOperator (diagonalReaderOf (bankAtomEquiv B x (Equiv.refl Atom)))

namespace ShoreCode

variable {D B} (O : ShoreCode D B)

/-- **The passage of the code through a bank current** (Section 13): the restriction of the matrix
cable of the probe to the carried atom chart. -/
abbrev pass (x : B.Label) : Matrix (Atom × Atom) (Atom × Atom) ℂ :=
  restrictProbePassage (C₀.carriedAtomProbeChart x.selected.representative B.root) O.V.matrixPassage


/-- The pass of a label has checkerboard block projections. -/
theorem pass_magic (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite)
    (x : B.Label) : CheckerboardBlockProjections (O.pass x) :=
  (bankCarrier D O.family B.control.mirror B.control.edge B.control.left B.control.right B.control.conjugate
    B.control.compatible finite B O.probes x).magic ()

/-- The pass of a label is natural for the exchange of the seed. -/
theorem pass_exchange (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite)
    (x : B.Label) : MatrixPassNatural (orderedCablePassage (O.pass x) 2) (orderedCablePassage (O.pass x) 2)
      O.seed.exchange :=
  haveI : Nonempty Atom := ⟨B.root⟩
  (B.restrictedProbeHalfBraid D x O.V O.V O.Y (finite _ _)).ordered_exchange_square

/-- The carried atom chart of a current with the identity representative is the atom chart. -/
theorem identity_chart (W : Matrix I I ℂ) (h : W = 1) :
    C₀.carriedAtomProbeChart W B.root = C₀.codeAtomProbeChart B.root := by
  ext ⟨i, j⟩ a
  rw [C₀.carriedAtomProbeChart_entry, h, Matrix.one_mul]
  rfl

/-- The matrix cable of the probe restricts to the self exchange on the atom chart (Section 14 at the code). -/
theorem code_slide (a c : Atom) : passageBlock O.V.matrixPassage a c * C₀.codeAtomProbeChart B.root =
    C₀.codeAtomProbeChart B.root * passageBlock O.Y.exchangeᴴ a c := by
  have : Nonempty Atom := ⟨B.root⟩
  obtain ⟨M, hM⟩ := B.exists_identityBankPlacement
  obtain ⟨slide, -, -⟩ := C₀.bankCurrent_codeRestriction B.control B.finiteHost M O.V
  have h := slide a c
  rw [identity_chart M.representative hM, ← O.restrict] at h
  exact h

/-- **The root passes the self exchange** (Section 13): `Y(e_root ⊗ e_a) = e_a ⊗ e_root`. -/
theorem rootFlips (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) :
    (exchangeCodes D O.family B.control.mirror B.control.edge B.control.left B.control.right
      B.control.conjugate B.control.compatible finite).PointFlips () B.root := by
  have : Nonempty Atom := ⟨B.root⟩
  obtain ⟨-, second⟩ := SymPlGH.Record.Direct.coherentExchange_rootFlip C₀ B O.V O.Y O.code_slide O.restrict
  have key : ∀ (a : Atom) (i : Atom × Atom), O.Y.exchange (B.root, a) i = if i = (a, B.root) then 1 else 0 := by
    intro a i
    have h := congrFun (second a) i
    rw [Matrix.mulVec_single_one] at h
    change O.Y.exchange i (B.root, a) = (Pi.single (a, B.root) 1 : Atom × Atom → ℂ) i at h
    have hadj := congrFun₂ O.adj (B.root, a) i
    change star (O.Y.exchange i (B.root, a)) = _ at hadj
    rw [h] at hadj
    rw [← hadj]
    by_cases e : i = (a, B.root)
    · subst e
      simp
    · simp [e]
  intro t a i
  exact key a i

/-- **The left atom reader is natural for the passage of the code** (Lemma 13.23). -/
theorem reader_natural (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite)
    (x : B.Label) : PassReaderNatural (O.pass x) O.seed.exchangePassage (shoreReader D B x) := by
  have : Nonempty Atom := ⟨B.root⟩
  rw [O.seed_exchangePassage]
  intro a c y
  exact bankAtom_natural D O.family B.control.mirror B.control.edge B.control.left B.control.right
    B.control.conjugate B.control.compatible finite B O.probes x () (Equiv.refl Atom) B.root O.vacuum
    (O.rootFlips finite) () a c y

end ShoreCode

/-- The neutral channel word is constant. -/
theorem host_eq_const : neutralChannelWord side = fun _ : Fin (2 * 1) => side := by
  funext k
  exact fin_append_const (m := 1) (n := 1) side k

/-- A probe placement on equal words and charts. -/
def castProbe {Z : Type} [Fintype Z] [DecidableEq Z] {b : ℕ} {u u' : Fin b → Bool}
    {J J' : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ} (e : u = u') (h : J = J')
    (V : NativeProbePlacement pal colour emb side u J) : NativeProbePlacement pal colour emb side u' J' :=
  e ▸ h ▸ V

/-- Casting a probe keeps its passage. -/
theorem castProbe_passage {Z : Type} [Fintype Z] [DecidableEq Z] {b : ℕ} {u u' : Fin b → Bool}
    {J J' : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ} (e : u = u') (h : J = J')
    (V : NativeProbePlacement pal colour emb side u J) : (castProbe D e h V).passage = V.passage := by
  subst e h
  rfl

namespace ShoreCode

variable {D B} (O : ShoreCode D B)

/-- **The cable of the regular word through a bank current is native** (Section 14): one placed crossing
of a code wire, repeated along the word. -/
theorem cable_mem (slots : ℕ) (full : Fintype.card Atom = slots + 2) (x : B.Label) :
    orderedCablePassage (O.pass x) (slots + 2) ∈
      (((O.placed slots full).codeObj (slots + 2)).tensor (shoreLetter D B x)).Hom
        ((shoreLetter D B x).tensor ((O.placed slots full).codeObj (slots + 2))) := by
  have : Nonempty Atom := ⟨B.root⟩
  let V' : Unit → NativeProbePlacement pal colour emb side (fun _ : Fin (2 * 1) => side)
      ((O.L.inclusion 1).submatrix id (oneCodeIndex Atom).symm) :=
    fun _ => castProbe D host_eq_const O.chart.symm O.V
  have hV' : ∀ u, (V' u).passage = O.V.passage := fun _ => castProbe_passage D _ _ _
  obtain ⟨-, one, -⟩ := D.exists_bankLetterOneCode B x O.L (start := ()) (stop := ()) V'
  have hp : D.bankLetterCodePassage B x O.L (start := ()) (stop := ()) V' = O.pass x := by
    unfold FramedProductData.bankLetterCodePassage
    simp only [hV']
    rfl
  rw [hp] at one
  have h := mem_hom_iff.1
    (mem_hom_of_paidMap (O.L.occupiedReferencePowerPassage O.L (D.bankReference B x) (O.pass x) one (slots + 1)))
  rw [show (D.bankReference B x).cut = B.labelPacketCut x from rfl] at h
  simp only [NativePacketCut.tensor] at h
  exact mem_hom_iff.2 h

end ShoreCode

/-- The ordered product chart is bilinear in scalars. -/
theorem orderedProductChart_smul {n m : ℕ} {X Y : Type} (a b : ℂ) (A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ)
    (A' : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) :
    orderedProductChart (a • A) (b • A') = (a * b) • orderedProductChart A A' := by
  ext w p
  simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The left atom action on a bank current is the product of the code with the current in atom coordinates
(Section 14 with the identity current on the left). -/
theorem readerAction_shoreReader (x : B.Label) :
    readerAction (shoreReader D B x) = (permutedAtomProduct (bankAtomPerm B x)).submatrix id
      (Equiv.prodCongr (Equiv.funUnique (Fin 1) Atom) (Equiv.refl Atom)) := by
  ext y' ⟨c, y⟩
  obtain ⟨c0, rfl⟩ : ∃ c0 : Atom, c = fun _ => c0 := ⟨c 0, funext fun k => by rw [Fin.fin_one_eq_zero k]⟩
  simp only [readerAction, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, permutedAtomProduct, embeddedOperator_diagonalReaderOf, bankAtomEquiv, Equiv.trans_apply,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.funUnique_apply, id]
  by_cases h : y' = y
  · subst h
    by_cases h' : c0 = bankAtomPerm B x y'
    · simp [h']
    · have : ¬ y' = (bankAtomPerm B x).symm c0 := fun e => h' (by rw [e, Equiv.apply_symm_apply])
      simp [h', this]
  · have : ¬ (y' = (bankAtomPerm B x).symm c0 ∧ y = (bankAtomPerm B x).symm c0) :=
      fun e => h (e.1.trans e.2.symm)
    simp [h, this]

/-- The neutral channel word is the side at every index. -/
theorem neutralChannelWord_apply (k : Fin 2) : neutralChannelWord side k = side :=
  fin_append_const (m := 1) (n := 1) side k

/-- Appending two constant functions with the same value gives that value. -/
theorem fin_append_pointwise {α : Type} {m n : ℕ} (c : α) (u : Fin m → α) (v : Fin n → α) (hu : ∀ k, u k = c)
    (hv : ∀ k, v k = c) (k : Fin (m + n)) : Fin.append u v k = c := by
  refine Fin.addCases (motive := fun k => Fin.append u v k = c) (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left]; exact hu i
  · rw [Fin.append_right]; exact hv i

namespace ShoreCode

variable {D B} (O : ShoreCode D B)

/-- **The left action of the code on a bank current is native** (Section 14 with the identity current): the
marked product of the identity current with the current, read on the atom charts. -/
theorem action_mem (slots : ℕ) (full : Fintype.card Atom = slots + 2) (x : B.Label) :
    readerAction (shoreReader D B x) ∈
      (((O.placed slots full).codeObj 1).tensor (shoreLetter D B x)).Hom (shoreLetter D B x) := by
  have : Nonempty Atom := ⟨B.root⟩
  obtain ⟨M₁, hM₁⟩ := B.exists_identityBankPlacement
  have line : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  have product : x.selected.representative = M₁.representative * x.selected.representative := by
    rw [hM₁, Matrix.one_mul]
  obtain ⟨live, read, -⟩ := C₀.table_map_markedBankCurrentProduct B.control line M₁ x.selected x.selected
    x.selected product rfl (bankAtomPerm B x) (bankAtomPerm_spec B x)
  set α := C₀.codeAtomLength B.root with hα
  have real : star α = α := Complex.conj_ofReal _
  have αLive : α ≠ 0 := C₀.atomChartLength_live B.root
  let J := C₀.carriedAtomProbeChart x.selected.representative B.root
  have jIso : Jᴴ * J = 1 := C₀.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso B.root
  let Lx := C₀.physicalCarriedAtomChart x.selected.representative B.root
  let T := permutedAtomProduct (bankAtomPerm B x)
  let A₀ := orderedProductChart anchor Lx
  have unX : C₀.unnormalizedPhysicalAtomChart x.selected.representative B.root = α • Lx := by
    simp only [NativeUniformCodeModel.unnormalizedPhysicalAtomChart, Matrix.mul_smul]
    rfl
  have unM : C₀.unnormalizedPhysicalAtomChart M₁.representative B.root = α • anchor := by
    simp only [NativeUniformCodeModel.unnormalizedPhysicalAtomChart, Matrix.mul_smul,
      identity_chart M₁.representative hM₁]
    rfl
  rw [unX, unM, jIso, Matrix.one_mul, orderedProductChart_smul] at read
  set G := C₀.markedBankCurrentProduct B.control M₁ x.selected x.selected
  set sc := emb (((x.selected.projectorScale : D.presentation.field.K) *
      (B.control.wireScale : D.presentation.field.K) ^ 3 * ((M₁.projectorScale : D.presentation.field.K) *
      (x.selected.projectorScale : D.presentation.field.K))) / ((C₀.split.size B.root : ℕ) : D.presentation.field.K) ^
          2)
    with hsc
  have scLive : sc ≠ 0 := (map_ne_zero _).mpr live
  have hT : Lx * T * A₀ᴴ ∈ nativeSpan pal (Fin.append (neutralChannelWord side) (neutralChannelWord side))
      (neutralChannelWord side) 0 0 := by
    have e : G.table.map emb = (sc * (α * star (α * α))) • (Lx * T * A₀ᴴ) := by
      rw [read, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
      first | refine congrArg (fun t => t • _) ?_ | congr 1
      ring
    have hne : sc * (α * star (α * α)) ≠ 0 := by
      have : star (α * α) ≠ 0 := by
        rw [star_mul', real]
        exact mul_ne_zero αLive αLive
      exact mul_ne_zero scLive (mul_ne_zero αLive this)
    have e' : Lx * T * A₀ᴴ = (sc * (α * star (α * α)))⁻¹ • G.table.map emb := by
      rw [e, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [e']
    exact Submodule.smul_mem _ _ (table_mem_nativeSpan G)
  refine mem_hom_iff.2 ?_
  show (B.labelPacketCut x).chart * readerAction (shoreReader D B x) *
      (orderedProductChart (O.L.inclusion 1) (B.labelPacketCut x).chart)ᴴ ∈
    nativeSpan pal (Fin.append (fun _ : Fin (2 * 1) => side) (neutralChannelWord side)) (neutralChannelWord side)
      (Fin.append (fun _ : Fin (2 * 1) => (0 : D.residuePalette.PortCurrent)) 0) 0
  rw [readerAction_shoreReader, B.labelPacketCut_chart x]
  have hInc : O.L.inclusion 1 = (C₀.physicalCodeAtomProbeChart B.root).submatrix id (Equiv.funUnique (Fin 1) Atom) := by
    ext w c
    have h := congrFun₂ O.chart w (Equiv.funUnique (Fin 1) Atom c)
    simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply] at h
    simp only [Matrix.submatrix_apply, id]
    exact h
  have hA : A₀.submatrix (fun w => w ∘ Fin.cast (rfl : 2 * 1 + 2 = 2 + 2).symm)
      (Equiv.prodCongr (Equiv.funUnique (Fin 1) Atom) (Equiv.refl Atom)) =
      orderedProductChart (O.L.inclusion 1) Lx := by
    rw [hInc]
    ext w ⟨c, y⟩
    rfl
  have hB : Lx.submatrix (fun w => w ∘ Fin.cast (rfl : 2 = 2).symm) (Equiv.refl Atom) = Lx := by
    ext w y
    rfl
  have t₁ : (Fin.append (neutralChannelWord side) (neutralChannelWord side)) ∘ Fin.cast (rfl : 2 * 1 + 2 = 2 + 2) =
      Fin.append (fun _ : Fin (2 * 1) => side) (neutralChannelWord side) := by
    funext k
    simp only [Function.comp_apply]
    rw [fin_append_pointwise side _ _ neutralChannelWord_apply neutralChannelWord_apply,
      fin_append_pointwise side _ _ (fun _ => rfl) neutralChannelWord_apply]
  have t₂ : (neutralChannelWord side) ∘ Fin.cast (rfl : 2 = 2) = neutralChannelWord side := rfl
  have t₃ : (0 : Fin (2 + 2) → D.residuePalette.PortCurrent) ∘ Fin.cast (rfl : 2 * 1 + 2 = 2 + 2) =
      Fin.append (fun _ : Fin (2 * 1) => (0 : D.residuePalette.PortCurrent)) 0 := by
    funext k
    simp only [Function.comp_apply]
    exact (fin_append_pointwise (0 : D.residuePalette.PortCurrent) _ _ (fun _ => rfl) (fun _ => rfl) k).symm
  have t₄ : (0 : Fin 2 → D.residuePalette.PortCurrent) ∘ Fin.cast (rfl : 2 = 2) = 0 := rfl
  have key := mem_nativeSpan_of_recast (rfl : 2 * 1 + 2 = 2 + 2) (rfl : 2 = 2) t₁ t₂ t₃ t₄
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) Atom) (Equiv.refl Atom)) (Equiv.refl Atom) hA hB hT
  exact key

/-- **The bank currents of a shore are letters read by its code** (Lemmas 13.23 and 13.19): the restricted matrix cables
of the probe, magic and natural for the self exchange, with native cables of the
regular word, and the left atom readers, natural for the passages, with native action. -/
def letters (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) (slots : ℕ)
    (full : Fintype.card Atom = slots + 2) : CodeLetters (O.placed slots full) (shoreLetter D B) where
  pass := O.pass
  blocks := O.pass_magic finite
  exchange := O.pass_exchange finite
  cable_mem := O.cable_mem slots full
  reader := shoreReader D B
  reader_herm _ y := diagonalReaderOf_hermitian _ y
  reader_orth _ y y' := diagonalReaderOf_orth _ y y'
  reader_sum _ := diagonalReaderOf_sum _
  reader_natural := O.reader_natural finite
  action_mem := O.action_mem slots full

end ShoreCode

end SymPlGH.Even.Support
