module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSupp
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeStab
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The stabiliser of the cell moves the copies of the centre with their slots (Lemma 13.27 and Section 15)

Lemma 13.27 (the slot arrows act on the maps by conjugation with `α_g` and move the copies),
Lemma 13.27 (rule 2, `α_g γ_i = γ_(g_s(i))`).

* `Fine.slotExchange_mulVec_ones`, `Fine.slotExchange_mulVec_cell`: a slot exchange fixes the unit column, and an
  exchange fixing the last two slots fixes every column depending only on the labels at the last two slots;
* `RecordDatum.otwist_rmulO`: the slot twist of a right multiplication is the right multiplication by the moved
  element.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily Equiv
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **A slot exchange fixes the unit column of the tuples.** -/
theorem slotExchange_mulVec_ones (g : SlotPerm (F.slotCount sort)) :
    F.slotExchange sort g *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  have hJ : (F.sectorMat sort)ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext x
    simp [Matrix.mulVec, dotProduct, sectorMat]
  have hJΛ : (F.sectorMat sort)ᴴ * F.sortProjection sort = (F.sectorMat sort)ᴴ := by
    rw [← F.sectorMat_range sort, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]
  rw [slotExchange_eq_exchOn, exchOn, ← hJ, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    F.sectorMat_range sort, F.fρ_slotPerm_sortProjection sort g, ← Matrix.mul_assoc, hJΛ,
    ← Matrix.mulVec_mulVec, F.fusedExchange_unit n]

/-- **A slot exchange fixing the last two slots fixes the columns depending only on the labels there.** -/
theorem slotExchange_mulVec_cell (g : SlotPerm (F.slotCount sort))
    (hπ : ∀ j : Fin 2, slotPerm sort g (Fin.natAdd n j) = Fin.natAdd n j) (r : F.Tup (lastTwo sort) → ℂ) :
    F.slotExchange sort g *ᵥ (fun x => r (cellTup F sort x)) = fun x => r (cellTup F sort x) := by
  obtain ⟨X, hX⟩ := fρ_cellFix F n (slotPerm sort g) hπ
  have hS : ∀ x x₁ : F.Tup sort, F.slotExchange sort g x x₁ * r (cellTup F sort x₁) =
      F.slotExchange sort g x x₁ * r (cellTup F sort x) := by
    intro x x₁
    have e : F.slotExchange sort g x x₁ = (open Classical in
        if EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x) (F.sectorEmb sort x₁) then
          X (F.sectorEmb sort x ∘ Fin.castAdd 2) (F.sectorEmb sort x₁ ∘ Fin.castAdd 2) else 0) := by
      rw [slotExchange_eq_exchOn, exchOn_apply, hX, localizeMatrix_apply]
      rfl
    classical
    by_cases ho : EqualOffPorts (Fin.castAddEmb 2) (F.sectorEmb sort x) (F.sectorEmb sort x₁)
    · rw [cellTup_eq_of_off F ho]
    · rw [e]
      simp [ho]
  funext x
  have h1 := congrFun (slotExchange_mulVec_ones F sort g) x
  simp only [Matrix.mulVec, dotProduct] at h1 ⊢
  rw [Finset.sum_congr rfl fun x₁ _ => hS x x₁, ← Finset.sum_mul]
  simp only [mul_one] at h1
  rw [h1, one_mul]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The slot twist of a right multiplication is the right multiplication by the moved element.** -/
theorem otwist_rmulO (g : R.Perms) (k : R.Reg → L.K) :
    otwist laws g (rmulO laws k) = rmulO laws (R.slotAction g *ᵥ k) := by
  unfold otwist slotTwist
  rw [atUnit_rmulO, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have e : R.slotAction g * R.rightMul k * R.slotAction g⁻¹ = R.rightMul (R.slotAction g *ᵥ k) := by
    have h : R.slotAction g * R.rightMul k = R.rightMul (R.slotAction g *ᵥ k) * R.slotAction g :=
      R.slotAction_rightMul laws g k
    rw [h, Matrix.mul_assoc, ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one, Matrix.mul_one]
  rw [e]
  rfl

end RecordDatum

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY

/-- **The compressed slot action of a permutation fixing the last two slots fixes the stacked compressed range
vectors.** -/
theorem alpha_centreColVec (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hcell : ∀ j : Fin 2, slotPerm Y.O.sort g₀ (Fin.natAdd Y.O.n j) = Fin.natAdd Y.O.n j) (a : K.codeR.H)
    (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) :
    Y.O.res.α g₀ * centreColVec Y K a z = centreColVec Y K a z := by
  have hl : (Y.O.res.ι)ᴴ * S.outer.slotExchange Y.O.sort g₀ = Y.O.res.α g₀ * (Y.O.res.ι)ᴴ := by
    rw [Y.O.res.α_def, Matrix.mul_assoc, Matrix.mul_assoc, Fine.slotExchange_range Y.O.res g₀, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Y.O.res.iso, Matrix.one_mul]
  have hd : S.outer.slotExchange Y.O.sort g₀ *
      (Matrix.of fun τ (_ : Unit) => K.rangeIso (Fine.cellTup S.outer Y.O.sort τ, z) a) =
      Matrix.of fun τ (_ : Unit) => K.rangeIso (Fine.cellTup S.outer Y.O.sort τ, z) a := by
    ext τ u
    have e := congrFun (Fine.slotExchange_mulVec_cell S.outer Y.O.sort g₀ hcell (fun t => K.rangeIso (t, z) a)) τ
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] using e
  unfold centreColVec
  rw [← Matrix.mul_assoc, ← hl, Matrix.mul_assoc, hd]

set_option maxHeartbeats 1400000 in
/-- **The bundle columns are fixed by the conjugation with the compressed slot action of a permutation fixing the
last two slots.** -/
theorem kronConj_centreCol (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hcell : ∀ j : Fin 2, slotPerm Y.O.sort g₀ (Fin.natAdd Y.O.n j) = Fin.natAdd Y.O.n j) (a : K.codeR.H) :
    Fine.kronConj (Y.O.res.α g₀) (centreCol Y K a) = centreCol Y K a := by
  have hu : ((Y.O.res.α g₀)ᴴ)ᴴ * (Y.O.res.α g₀)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact Y.O.res.α_unitary g₀
  have hu' : (Y.O.res.α g₀)ᴴ * ((Y.O.res.α g₀)ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact Fine.slotAct_adj_mul Y.O.res g₀
  have hmul : (Y.O.res.α g₀)ᴴ * S.outer.compMulOf Y.O.sort Y.O.res.ι =
      S.outer.compMulOf Y.O.sort Y.O.res.ι * ((Y.O.res.α g₀)ᴴ ⊗ₖ (Y.O.res.α g₀)ᴴ) :=
    Fine.adj_mul_of_mul (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
  unfold Fine.kronConj centreCol
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hc := Fine.frobRight_conj hu hu' hmul (centreColVec Y K a z)
  rw [Matrix.conjTranspose_conjTranspose] at hc
  rw [hc, alpha_centreColVec Y K g₀ hcell a z]

/-- **The stabiliser of the cell fixes the realized bundle columns** (Lemma 13.27 and Section 15). -/
theorem otwist_realMat_centreCol (k : (Rn).Perms)
    (hkL : k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL)
    (hkR : k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR)
    (a : K.codeR.H) (hcol : MatOverL X.L (centreCol Y K a)) :
    RecordDatum.otwist (RLaws) k (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a) hcol) =
      realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a) hcol := by
  obtain ⟨g₀, hg₀⟩ := slotPerm_surjective Y.O.sort
    (FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))
    (FrameChain.sort_oldSlotMove S.outer N.G N.mixed Cd Y.O (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))
  have hcell : ∀ j : Fin 2, slotPerm Y.O.sort g₀ (Fin.natAdd Y.O.n j) = Fin.natAdd Y.O.n j := by
    intro j
    rw [hg₀]
    fin_cases j
    · have e : Fin.natAdd Y.O.n (0 : Fin 2) = S.outer.slotAt Y.O.sort false Y.lastSlotL := by
        rw [show S.outer.slotAt Y.O.sort false Y.lastSlotL = Fin.castSucc (Fin.last Y.O.n) from Y.lastSlotL_spec]
        exact Fin.ext (by simp)
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact oldSlotMove_cellFrameSlot Y N R' X E k false Y.lastSlotL hkL
    · have e : Fin.natAdd Y.O.n (1 : Fin 2) = S.outer.slotAt Y.O.sort true Y.lastSlotR := by
        rw [show S.outer.slotAt Y.O.sort true Y.lastSlotR = Fin.last (Y.O.n + 1) from Y.lastSlotR_spec]
        exact Fin.ext (by simp)
      simp only [Fin.mk_one, Fin.isValue]
      rw [e]
      exact oldSlotMove_cellFrameSlot Y N R' X E k true Y.lastSlotR hkR
  have hB : (R'.α (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))ᴴ *
      R'.α (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k) = 1 := by
    rw [R'.conjTranspose_α, ← R'.α_mul, inv_mul_cancel, R'.α_one]
  exact RecordDatum.otwist_recordWordRealizeAtL_fix (RLaws) (Cfc) (realize_hm N R' X E) _ _ hK
    (oldUnitCol_overL Y N R' X hO) k (A' := R'.α (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))
    (fun i j => ResolvedChargedData.ExtendedReaders.emb_slot (X := X) k i j) hB (R'.α_unitary _)
    (R'.α_mul_compMul _) (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
    (FrameChain.slotAct_frameChainOf S.outer N.G N.mixed Cd Y.O R'
      (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k) g₀ hg₀) (centreCol_leftLin Y K a)
    (kronConj_centreCol Y K g₀ hcell a) _

/-- **The slot action moves the lifted images of the coordinates of the centre with their slots** (Lemma 13.27,
rule 2). -/
theorem slotAction_centreImageL (hF : CentreCopyField Y N R' K zs hZ X) (k : (Rn).Perms)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : K.codeR.H) :
    (Rn).slotAction k *ᵥ (fun t => (hF.image i h t).choose) = fun t => (hF.image (k (Sum.inr zs) i) h t).choose := by
  funext t
  apply X.L.complexEmbedding.injective
  rw [(hF.image (k (Sum.inr zs) i) h t).choose_spec]
  have e := congrFun (R'.α_mulVec_copyImage k (Sum.inr zs) i (cast (centreH_eq Y N K zs hZ).symm h)) t
  have hs : ∀ x, X.L.complexEmbedding ((Rn).slotAction k t x) = R'.toSlotFrame.α k t x := fun x =>
    ResolvedChargedData.ExtendedReaders.emb_slot (X := X) k t x
  have hc : ∀ x, X.L.complexEmbedding (hF.image i h x).choose = centreImage Y N R' K zs hZ i h x := fun x =>
    (hF.image i h x).choose_spec
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hs]
  calc ∑ x, R'.toSlotFrame.α k t x * X.L.complexEmbedding (hF.image i h x).choose
      = ∑ x, R'.toSlotFrame.α k t x * centreImage Y N R' K zs hZ i h x :=
        Finset.sum_congr rfl fun x _ => by rw [hc x]
    _ = _ := e

set_option maxHeartbeats 480000 in
/-- **The stabiliser of the cell moves the copies of the centre with their slots** (Lemma 13.27): for a slot
permutation fixing the frame slots of the last two slots of the opening, `α_k c_i = c_(k i)`. -/
theorem otwist_centreCopy (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (k : (Rn).Perms)
    (hkL : k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL)
    (hkR : k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR) :
    RecordDatum.otwist (RLaws) k (centreCopy E hK hO hF root i) = centreCopy E hK hO hF root (k (Sum.inr zs) i) := by
  unfold centreCopy
  rw [RecordDatum.otwist_smul, RecordDatum.otwist_finset_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [RecordDatum.otwist_finset_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [RecordDatum.otwist_smul, RecordDatum.otwist_ocomp (RLaws) k (leftLinear_realMat Y N R' X E hK hO _),
    otwist_realMat_centreCol Y N R' K X E hK hO k hkL hkR h', RecordDatum.otwist_rmulO,
    slotAction_centreImageL Y N R' K zs hZ X E hF k i h]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
