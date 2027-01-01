module

public import SymPlGH.Problem.NativeRight.NativeRightFineCodeGenerators
public import SymPlGH.Problem.NativeRight.NativeRightFineSelfPassage
public import SymPlGH.Problem.Native.NativeOwnCodeFactor

/-!
# The regular bank of the original neutral right class

The original one-site class chart has its own exact diagonal
cable and literal class generators. The uniform unit also
serves as the unused nullary symbol of the seed alphabet.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I J C : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart true R colour emb d J C)
  (control : CheckerboardEncoderControl R true colour emb)

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => true)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "D" => (H * T.neutralChart)
local notation "Δ" => coordinateCopy (C := J)
local notation "α" => balancedCopyScale T.fineWidth

private theorem fineChart_isometry : Dᴴ * D = 1 :=
  physicalChart_isometry (colour := colour) _ T.neutralChart_isometry

omit [DecidableEq I] in
private theorem fineChart_selfDual : reverseDualProbeChart D = D := by
  apply reverseDualProbeChart_oneSite
  intro x y
  rw [Matrix.mul_apply,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases atPin : x = singleHostNumbering colour i <;> by_cases inside : T.fine i = y <;>
    simp [physicalPinChart,neutralChart,phasedClassChart,atPin,inside,star_inv₀,balancedCopyScale_star]

include control in
/-- Read the inverse of a placed crossing with the original right
class cut, keeping the very same projected COPY and identity. -/
theorem exists_originalRightFineProbeAt
    {side : Bool} {hostColour : I ↪ Fin l ⊕ Fin r}
    (hostControl : CheckerboardEncoderControl R side hostColour emb)
    (F : NativeProbeExchange R emb (fun _ : Fin 1 => side) site
      (physicalPinChart (singleHostNumbering hostColour)) D)
    (root : P.field.K) (rootRead : emb root = α) :
    ∃ V : NativeProbePlacement R hostColour emb side site D, V.passage = F.exchangeᴴ := by
  obtain ⟨copy,s,live,read⟩ := T.exists_paidRightFineClassCopy control root rootRead
  let X := F.adjoint hostControl
  exact ⟨{
    chartIso := T.fineChart_isometry
    reversedWord := by funext i; fin_cases i; rfl
    chartDual := T.fineChart_selfDual
    passage := X.exchange
    iso := X.iso
    coiso := X.coiso
    hostUnit := fun g a => by
      funext i
      by_cases same : g = a <;>
        simpa only [Matrix.mulVec,dotProduct,mul_one,passageBlock,same,ite_true,ite_false,Pi.one_apply,
          Pi.zero_apply] using X.units.second i g a
    probeUnit := X.block_projections.rowSum
    copyNatural := X.copyLeft
    identity := T.fineProj
    identityScale := T.fineScale
    identityLive := T.fineLive
    identityRead := T.fineRead
    copy := copy
    copyScale := s
    copyLive := live
    copyRead := read
    placement := X.placement
    placementScale := X.scale
    placementLive := X.scaleLive
    placementRead := X.read }, F.adjoint_exchange hostControl⟩

include control in
/-- The reverse class cable uses its original right host and class cut. -/
theorem exists_originalRightFineProbe (F : NativeProbeExchange R emb site site H D)
    (root : P.field.K) (rootRead : emb root = α) :
    ∃ V : NativeProbePlacement R colour emb true site D, V.passage = F.exchangeᴴ :=
  T.exists_originalRightFineProbeAt control control F root rootRead

omit [DecidableEq I] in
private theorem fine_unit_word (S : CodeDiagramSeed J) (unit : CodeDiagramWord.UnitRead S) :
    codeSiteInclusion D 1 * S.unit * (codeSiteInclusion D 0)ᴴ =
      (Matrix.of fun x (_ : Fin 0 → Colour) => (D *ᵥ 1) x) := by
  let : Unique (CodeWordIndex J 0) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_unique]
  have zero (j : CodeWordIndex J 0) : codeSiteInclusion D 0 y j = 1 := by simp [codeSiteInclusion]
  rw [Matrix.conjTranspose_apply,zero,star_one,mul_one,Matrix.mul_apply,codeSiteInclusion_one]
  simp only [unit,Matrix.of_apply,mul_one,Matrix.submatrix_apply,id_eq]
  exact Fintype.sum_equiv (oneCodeIndex J) _ _ fun _ => by simp

omit [DecidableEq I] in
private theorem fine_product_word (S : CodeDiagramSeed J) (copy : CodeDiagramWord.CopyRead S) :
    codeSiteInclusion D 1 * S.mul * (codeSiteInclusion D 2)ᴴ = D * Δᴴ * (orderedProductChart D D)ᴴ := by
  have normal : S.mul = Δᴴ.submatrix (oneCodeIndex J) (twoCodeIndex J) := by
    ext y x
    obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective x
    rw [show (Fin.appendEquiv 1 1) (l,r) = Fin.append l r from rfl,copy]
    have eq (a b : Fin 1 → J) : a = b ↔ a 0 = b 0 := (oneCodeIndex J).injective.eq_iff.symm
    simp only [eq]
    change (if l 0 = y 0 ∧ r 0 = y 0 then 1 else 0) = Δᴴ (y 0) (l 0,r 0)
    by_cases same : l 0 = y 0 ∧ r 0 = y 0 <;> simp [coordinateCopy,same]
  rw [normal,codeSiteInclusion_one,codeSiteInclusion_two,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

omit [DecidableEq I] in
private theorem fine_exchange_word (X : NativeProbeExchange R emb site site D D) :
    codeSiteInclusion D 2 * X.exchange.submatrix (twoCodeIndex J) (twoCodeIndex J) * (codeSiteInclusion D 2)ᴴ =
      orderedProductChart D D * X.exchange * (orderedProductChart D D)ᴴ := by
  rw [codeSiteInclusion_two,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

include control in
/-- Place the literal right-class alphabet on its original
one-site class projector. Its nullary state is uniform. -/
theorem exists_rightFineCodePlacement
    (X : NativeProbeExchange R emb site site D D)
    (S : CodeDiagramSeed J) (copy : CodeDiagramWord.CopyRead S) (unit : CodeDiagramWord.UnitRead S)
    (vacuum : S.vacuum = S.unit) (exchange : S.exchange = X.exchange.submatrix (twoCodeIndex J) (twoCodeIndex J))
    (typed : ∀ i, shoreSide (colour i) = true)
    (root : P.field.K) (rootRead : emb root = α) :
    ∃ A : NativeCodeDiagramPlacement R true 1 emb S,
      (A.inclusion 1).submatrix id (oneCodeIndex J).symm = D := by
  obtain ⟨G,s,sLive,product⟩ := T.exists_paidRightFineClassProduct control root rootRead
  obtain ⟨U,uLive,unitRead⟩ := T.exists_paidRightFineClassUnit control typed root rootRead
  have w : Fin.append site site = (fun _ : Fin 2 => true) := by funext i; fin_cases i <;> rfl
  let idWord : SupportedNeutralOperator (R := R) (side := true) emb
      (codeSiteInclusion D 1) (codeSiteInclusion D 1) (1 : CodeWordMatrix J 1 1) :=
    ⟨T.fineProj,emb T.fineScale,(map_ne_zero emb).mpr T.fineLive,by
      rw [Matrix.mul_one,codeSiteInclusion_one,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
      exact T.fineRead⟩
  let product_word : SupportedNeutralOperator (R := R) (side := true) emb
      (codeSiteInclusion D 2) (codeSiteInclusion D 1) S.mul :=
    ⟨G.castWordsAndCurrents w rfl rfl rfl,emb s,(map_ne_zero emb).mpr sLive,by
      rw [table_castWordsAndCurrents,fine_product_word T S copy]
      exact product⟩
  let unitWord : SupportedNeutralOperator (R := R) (side := true) emb
      (codeSiteInclusion D 0) (codeSiteInclusion D 1) S.unit :=
    ⟨U.castWordsAndCurrents (funext fun i => i.elim0) rfl rfl rfl,emb root,(map_ne_zero emb).mpr uLive,by
      rw [table_castWordsAndCurrents,fine_unit_word T S unit]
      exact unitRead⟩
  let exchangeWord : SupportedNeutralOperator (R := R) (side := true) emb
      (codeSiteInclusion D 2) (codeSiteInclusion D 2) S.exchange :=
    ⟨X.placement.castWordsAndCurrents w w rfl rfl,emb X.scale,(map_ne_zero emb).mpr X.scaleLive,by
      rw [table_castWordsAndCurrents,exchange,fine_exchange_word]
      exact X.read⟩
  let A := NativeCodeDiagramPlacement.ofOneSiteInclusion D T.fineChart_isometry idWord product_word unitWord
    (vacuum.symm ▸ unitWord) exchangeWord
  refine ⟨A,?_⟩
  change Matrix.submatrix (codeSiteInclusion D 1) id (oneCodeIndex J).symm = D
  rw [codeSiteInclusion_one]
  rfl

end SymPlGH.TwoSorted.NativeCarryChart

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {U I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ Fin l ⊕ Fin r} (F : FramedProductData P R)
  {d : F.residuePalette.PortCurrent}
  (T : NativeCarryChart true F.residuePalette colour F.presentation.field.complexEmbedding d J C)

local notation "pal" => F.residuePalette
local notation "emb" => F.presentation.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => true)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "D" => (H * T.neutralChart)
local notation "Δ" => coordinateCopy (C := J)
local notation "α" => balancedCopyScale T.fineWidth

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype C] [DecidableEq C] in
private def rightFineExchangeRechart {A B : Matrix (Fin 1 → Fin l ⊕ Fin r) J ℂ} (e : A = B)
    (X : NativeProbeExchange pal emb site site A A) : NativeProbeExchange pal emb site site B B := e ▸ X

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype C] [DecidableEq C] in
private theorem rightFineExchangeRechart_matrix {A B : Matrix (Fin 1 → Fin l ⊕ Fin r) J ℂ} (e : A = B)
    (X : NativeProbeExchange pal emb site site A A) : (rightFineExchangeRechart F e X).exchange = X.exchange := by
  subst B
  rfl

set_option maxRecDepth 2100 in
/-- The right class uses the genuine one-site generators and
self passage, and each bank source keeps the corresponding
original paid class probe. -/
theorem exists_originalRightFineRegularBankFactor
    (control : CheckerboardEncoderControl pal true colour emb)
    (original : U → NativeProbeExchange pal emb site site H D) (one : U)
    (point : ∀ y, (original one).exchange *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1)
    (typed : ∀ i, shoreSide (colour i) = true)
    (root : F.presentation.field.K) (rootRead : emb root = α)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays pal word).Finite) :
    ∃ A : NativeRegularBankFactor F true colour U J,
      A.width = 1 ∧ A.shore = true ∧
        HEq ((A.placement.inclusion 1).submatrix id (oneCodeIndex J).symm) D ∧
        CodeDiagramWord.UnitRead A.seed := by
  let _ : Nonempty J := ‹Nonempty I›.map T.fine
  let V u := (T.exists_originalRightFineProbe control (original u) root rootRead).choose
  obtain ⟨X,_,diag⟩ := T.exists_rightNeutralFineSelfPassage control (original one) point (finite _ _)
  have copied : X.exchange * Δ = Δ := by
    ext p j
    have h := congrFun (diag j) p
    rw [Matrix.mulVec_single_one] at h
    rw [Matrix.mul_apply]
    simpa [coordinateCopy,Matrix.col_apply,Pi.single_apply,mul_ite] using h
  have back : X.exchangeᴴ * Δ = Δ := by
    have h := congrArg (X.exchangeᴴ * ·) copied
    rw [← Matrix.mul_assoc,X.iso,Matrix.one_mul] at h
    exact h.symm
  obtain ⟨adj,square,_⟩ := X.selfExchange_of_copiedDiagonal (V one) control back (finite _ _)
  let j := Classical.choice ‹Nonempty J›
  let S₀ := ordinaryCodeSeed j X.exchange
  let S : CodeDiagramSeed J := { S₀ with vacuum := S₀.unit }
  have copyRead : CodeDiagramWord.CopyRead S := ordinaryCodeSeed_copyRead j X.exchange
  have unitRead : CodeDiagramWord.UnitRead S := ordinaryCodeSeed_unitRead j X.exchange
  have exchange : S.exchange = X.exchange.submatrix (twoCodeIndex J) (twoCodeIndex J) := rfl
  obtain ⟨A,chart⟩ := T.exists_rightFineCodePlacement control X S copyRead unitRead rfl exchange typed root rootRead
  have braid := F.native_own_code_probe_half_braid control (V one) X (finite _ _)
  have pair := successiveCablePassage_unitary X.exchange X.exchange X.iso X.coiso X.iso X.coiso
  have natural : MatrixPassNatural X.exchange (successiveCablePassage X.exchange X.exchange) Δ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using X.copyLeft.adjoint pair.2 X.iso
  have fixed (c : J) (a : Fin 2 → J) :
      S.exchange a (fun _ => c) = if a = (fun _ => c) then 1 else 0 := by
    have h := congrFun (diag c) (twoCodeIndex J a)
    rw [Matrix.mulVec_single_one] at h
    have eq : (twoCodeIndex J a) = (c,c) ↔ a = (fun _ => c) := by
      change _ = twoCodeIndex J (fun _ => c) ↔ _
      exact (twoCodeIndex J).injective.eq_iff
    change X.exchange (twoCodeIndex J a) (c,c) = _
    simpa only [Matrix.col_apply,Pi.single_apply,eq] using h
  let G : NativeRegularBankFactor F true colour U J := {
    width := 1
    shore := true
    seed := S
    placement := A
    probes u := chart.symm ▸ V u
    exchange := rightFineExchangeRechart F chart.symm X
    exchangeRead := by rw [rightFineExchangeRechart_matrix,exchange]
    square := by rw [exchange,Matrix.submatrix_mul_equiv,square,Matrix.submatrix_one_equiv]
    braid := satisfiesAdjacentBraid_of_selfProbeHalfBraid _ braid
    adjoint := by rw [exchange,Matrix.conjTranspose_submatrix,adj]
    fixed := fixed
    copyRead := copyRead
    natural := satisfiesCopyNaturality_of_selfProbeCopy _ natural
    finite := finite _ _ }
  exact ⟨G,rfl,rfl,heq_of_eq chart,unitRead⟩

end SymPlGH.TwoSorted.FramedProductData
