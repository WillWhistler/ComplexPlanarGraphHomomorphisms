module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyHom
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyPresentList
public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitCopyRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarriedIdWord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy of the presentation lies in the range of the realization of the copy word (Section 15)

See Section 15.

* `copyHomMat_eq_unitCopyHom`: **the matrix of maps of the factors at their pairs is the map of the factors at their
  pairs side by side** of the frame chain, with the maps `α_x`-conjugates of the transports;
* `kronConj_cellTransport_leftLin`, `kronConj_cellTransport_right`: the `α_x`-conjugate of the transport of an actual
  map is left-linear and natural for the right actions through the passages of the old frame;
* `copyHomMat_id_nil`: with no factor the matrix is `1`;
* `cellCopy_presentFix`: **the transport of the identity of the word of the new points at their pairs fixes the copy of
  the presentation** (the premise `hP` of `cellCopy_rangeFix`), when the reading at the cell of the identity of each
  cell word fixes the reading there of the isometry of its code: the identities are carried to every pair
  (`carriedAt_id_word`), the matrix of the identities at the pairs is the map of the factors side by side, which is
  left-linear and fixes the unit copies (`unitCopyHom_fix`, `cellTransport_id_unitCopyOne`), hence the copy of the
  presentation (`copyPresentExpr_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY
  Notation.FAlphY

/-! ### The maps of the factors at their pairs side by side -/

section Pairs

variable {τ : Type}

/-- **The position pairs of a list of factors**, numbered along the list of their codes. -/
def listPairs : (ps : List (τ × PositionPair S.outer Y.O)) → Fin (ps.map Prod.fst).length → PositionPair S.outer Y.O
  | [] => fun i => i.elim0
  | p :: ps => Fin.cons p.2 (listPairs ps)

/-- The pair at position `i` of the list of pairs is the second component of the `i`-th entry. -/
theorem listPairs_apply (ps : List (τ × PositionPair S.outer Y.O)) (i : Fin (ps.map Prod.fst).length) :
    listPairs Y ps i = (ps.get ⟨i, by simpa using i.isLt⟩).2 := by
  induction ps with
  | nil => exact i.elim0
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih j

variable (Sw : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
  (g : ∀ t, @Quiver.Hom (Detectors.Alpha.AWords (LObjY)) _ (Sw t) (Sw t))

/-- **The matrix of the maps of the factors at their pairs is the map of the factors at their pairs side by side**,
the maps the `α_x`-conjugates of the transports of `g t`. -/
theorem copyHomMat_eq_unitCopyHom (ps : List (τ × PositionPair S.outer Y.O)) :
    copyHomMat Y Sw g ps = FrameChain.unitCopyHom S.outer Y.O (PcY) (fun t => (CBaseY) (Sw t))
      (fun t x => kronConj (Y.O.res.α (cellExch Y x)) ((CTY) (g t))) (copyHomMat Y Sw g []) (ps.map Prod.fst)
      (listPairs Y ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show copyHomMatCons Y Sw g p ps (copyHomMat Y Sw g ps) = _
    rw [ih]
    rfl

end Pairs

/-! ### The conjugated transports -/

section Conj

/-- **The `α_x`-conjugate of the transport of an actual map is left-linear.** -/
theorem kronConj_cellTransport_leftLin (x : PositionPair S.outer Y.O) {U W : Detectors.Alpha.AWords (LObjY)}
    {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (kronConj (Y.O.res.α (cellExch Y x)) ((CTY) g)) :=
  Fine.leftLin_kronConj (alpha_cellExch_adj_mul Y x) (Y.O.res.α_unitary (cellExch Y x))
    (Fine.slotAct_mul_hom Y.O.res (cellExch Y x)) (realNat_leftLin Y hg)

/-- **The `α_x`-conjugate of the transport of a map is natural for the right actions of the points through the
passages of the old frame.** -/
theorem kronConj_cellTransport_right (x : PositionPair S.outer Y.O) {U W : Detectors.Alpha.AWords (LObjY)}
    (g : U ⟶ W) (b : Fin Y.O.k) :
    kronConj (Y.O.res.α (cellExch Y x)) ((CTY) g) * Fine.ptRight (S.outer.compMulOf Y.O.sort Y.O.res.ι)
        (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι) b =
      Fine.ptRight (S.outer.compMulOf Y.O.sort Y.O.res.ι)
        (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) W)) Y.O.sort Y.O.res.ι) b *
        kronConj (Y.O.res.α (cellExch Y x)) ((CTY) g) := by
  have hA := alpha_cellExch_adj_mul Y x
  have hA' := Y.O.res.α_unitary (cellExch Y x)
  have hAm := Fine.slotAct_mul_hom Y.O.res (cellExch Y x)
  have hpt : ∀ {Wd : Type} [Fintype Wd] [DecidableEq Wd] (c : Matrix (Wd × Fin Y.O.k) (Fin Y.O.k × Wd) ℂ),
      Fine.ptRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) c b =
        openedRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) Y.O.res.unitCol c
          (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) (Fine.ptCol b)) := by
    intro Wd _ _ c
    unfold Fine.ptRight openedRight
    rw [Fine.leftAction_unit Y.O.res.specialDaggerFrobenius (Fine.ptCol b)]
  have hT : (Y.O.res.α (cellExch Y x))ᴴ * frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) (Fine.ptCol b) *
      Y.O.res.α (cellExch Y x) = frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι)
        ((Y.O.res.α (cellExch Y x))ᴴ * Fine.ptCol b) := by
    rw [Fine.adj_mul_leftAction hA hA' hAm, Matrix.mul_assoc, hA, Matrix.mul_one]
  have hmem : (Y.O.res.α (cellExch Y x))ᴴ * frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι)
      (Fine.ptCol b) * Y.O.res.α (cellExch Y x) ∈
      regularAlg (S.outer.compMulOf Y.O.sort Y.O.res.ι) Y.O.res.specialDaggerFrobenius := by
    rw [hT]
    exact frobeniusLeftAction_intertwines _ _ Y.O.res.specialDaggerFrobenius.assoc
  rw [hpt, hpt]
  exact Fine.kronConj_comm_openedRight hA hA' hAm (Fine.slotAct_unit Y.O.res (cellExch Y x))
    (Fine.slotAct_pass Y.O.res _ (cellExch Y x)) (Fine.slotAct_pass Y.O.res _ (cellExch Y x))
    (cellTransport_right_old Y g ⟨_, hmem⟩)

end Conj

/-! ### The copy of the presentation -/

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
  {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **With no factor the matrix of the maps of the factors is `1`.** -/
theorem copyHomMat_id_nil :
    copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) [] =
      (1 : Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) []))
        (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) [])) ℂ) := by
  have h : copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw [])) = 1 :=
    (congrArg (copyTransportE Y) (((FAlphY).realize_id _).trans
      ((FAlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _)
        (copyCellWord Y Sw []) (by exact trivial)))).trans
      (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _))
  rw [copyHomMat_nil, h, Matrix.submatrix_one_equiv]

/-- The map of the factors at their pairs side by side, along an equality of the lists of codes. -/
theorem unitCopyHom_cast {ts ts' : List N.τ} (h : ts = ts')
    (A : ∀ t, PositionPair S.outer Y.O → Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (Sw t)))
      (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (Sw t))) ℂ)
    (A₀ : Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) []))
      (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) [])) ℂ)
    (xs : Fin ts.length → PositionPair S.outer Y.O) (xs' : Fin ts'.length → PositionPair S.outer Y.O)
    (hx : ∀ i, xs (Fin.cast (congrArg List.length h).symm i) = xs' i) :
    (FrameChain.unitCopyHom S.outer Y.O (PcY) (fun t => (CBaseY) (Sw t)) A A₀ ts xs).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun l => Fine.wordTy (YB)
          (regroupWord (fun t => (CBaseY) (Sw t)) l)) h)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun l => Fine.wordTy (YB)
          (regroupWord (fun t => (CBaseY) (Sw t)) l)) h)).symm) =
      FrameChain.unitCopyHom S.outer Y.O (PcY) (fun t => (CBaseY) (Sw t)) A A₀ ts' xs' := by
  subst h
  have e : xs = xs' := funext hx
  subst e
  rfl

/-- **The position pairs of the new points in the order of the new word are the pairs at their places.** -/
theorem listPairs_newPairs (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (i : Fin (FrameChain.newSorts S.outer N.G N.mixed Cd).length) :
    listPairs Y (newPairs Y N c) (Fin.cast (congrArg List.length (newPairs_fst Y N c)).symm i) =
      c (FrameChain.newPlaces S.outer N.G N.mixed Cd i) := by
  rw [listPairs_apply]
  unfold newPairs FrameChain.newPlaces
  rw [List.get_ofFn]
  exact congrArg (fun j => c (FrameChain.newPoint S.outer N.G N.mixed Cd j)) (Fin.ext rfl)

/-- **The transport of the identity of the word of the new points at their pairs fixes the copy of the
presentation** (Lemmas 15.16 and 15.17; the premise `hP` of `cellCopy_rangeFix`): when the reading at the cell of the
identity of the cell word of each new code fixes the reading there of the isometry of the code. -/
theorem cellCopy_presentFix (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hf : ∀ t, (CRY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) *
        FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t) =
      FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t)) :
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) *
        FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c =
      FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c := by
  have hcar : ∀ (t : N.τ) (x : PositionPair S.outer Y.O),
      CarriedAt Y x (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) (𝟙 (copyWordAt Y x (Sw t))) :=
    fun t x => carriedAt_id_word Y x (Sw t)
  have hA₀ := copyHomMat_id_nil Y N Sw
  have hfix := FrameChain.unitCopyHom_fix S.outer N.G N.mixed Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
    (fun t x => kronConj (Y.O.res.α (cellExch Y x))
      ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))))
    (copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) [])
    (fun t x => kronConj_cellTransport_leftLin Y x ((EActY).id_mem _))
    (fun t x b => kronConj_cellTransport_right Y x _ b)
    (fun t x => cellTransport_id_unitCopyOne Y N.G N.mixed emb Sw eI t x (hf t))
    (by rw [hA₀]; intro a; rw [Matrix.one_mul, Matrix.mul_one])
    (fun xs => by rw [hA₀, Matrix.one_mul]) (FrameChain.newSorts S.outer N.G N.mixed Cd)
    (fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i))
  have hH := (congrArg (fun M => M.submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (newPairs_wordTy Y N Sw c)).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (newPairs_wordTy Y N Sw c)).symm))
      (copyHomMat_eq_unitCopyHom Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
        (newPairs Y N c))).trans
    (unitCopyHom_cast Y N Sw (newPairs_fst Y N c) _ _ _ _ (listPairs_newPairs Y N c))
  have hcopy := cellCopy_copyHom Y N Sw (fun t x => 𝟙 (copyWordAt Y x (Sw t)))
    (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) hcar c
  have h1 := hcopy.trans hH
  have h2 := FrameChain.copyPresentExpr_fix S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c
    hfix.2 hfix.1
  have h3 : FrameChain.unitCopyHom S.outer Y.O (PcY) (fun t => (CBaseY) (Sw t))
      (fun t x => kronConj (Y.O.res.α (cellExch Y x))
        ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))))
      (copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) [])
      (FrameChain.newSorts S.outer N.G N.mixed Cd) (fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i)) *
        FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c =
      FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c := by
    unfold FrameChain.copyPresent
    exact h2
  have h4 := (congrArg (fun M => M * FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb
    (fun t => (CBaseY) (Sw t)) eI c) h1).trans h3
  exact cellCopy_presentFix_of Y N Sw eI emb c
    (copyHom Y Sw (fun t x => 𝟙 (copyWordAt Y x (Sw t))) (newPairs Y N c)) h4

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
