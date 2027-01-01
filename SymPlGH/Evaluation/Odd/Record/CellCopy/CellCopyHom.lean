module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyLiftRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The maps of the factors carried to their pairs, and the range fix of the transported identity (Section 15)

Lemma 15.17,
Lemma 15.16 (the presentation of the regular frame over the old slots with the pairs).

* `copyTransport_comp_id`, `copyTransport_id_mul`, `copyTransport_id_mul_submatrix`: **the transport of the identity
  of a word absorbs the transport of a map into the word** (through the maps of the opened category);
* `copyHom`, `copyHomMat`, `copyHom_transport`: for maps `hc t x` of the cell words of the codes carried to the pairs
  (`CarriedAt x (g t) (hc t x)`), the tensor product of the maps of a list of factors at their pairs, and **its
  transport on the coordinates of the cell words of the factors side by side**: the right rule of the
  `α_x`-conjugate of the transport of `g t` of the first factor after the left rule of the rest;
* `cellCopy_presentFix_of`, `cellCopy_copyHom`, `cellCopy_rangeFix_of_hom`: **the premise `hP` of `cellCopy_rangeFix`
  from a map of the copy word fixing the copy of the presentation**, and the range fix of the transported identity
  when the matrix `copyHomMat` of the maps `g t` at the pairs `c` fixes the copy of the presentation.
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
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.PPY_cellPin

/-! ### The transport of the identity absorbs the transport of a map into the word -/

/-- The composite with the identity of the target, on the maps of the opened category. -/
theorem copyTransport_comp_id {U W : CopyWords Y} (h : U ⟶ W) :
    copyTransport Y (h ≫ @CategoryStruct.id (CopyWords Y) _ W) = copyTransport Y h :=
  congrArg (fun k => copyTransportE Y ((Detectors.Alpha.Realized.realize _) k))
    (show (h ≫ @CategoryStruct.id (CopyWords Y) _ W).hom = h.hom from Category.comp_id h.hom)

/-- **The transport of the identity absorbs the transport of a map into the word.** -/
theorem copyTransport_id_mul {U W : CopyWords Y} (h : U ⟶ W) :
    copyTransport Y (@CategoryStruct.id (CopyWords Y) _ W) * copyTransport Y h = copyTransport Y h :=
  (copyTransport_comp Y h (@CategoryStruct.id (CopyWords Y) _ W)).symm.trans (copyTransport_comp_id Y h)

/-- The transport of the identity absorbs the transport of a map into the word, read through bijections of the
coordinates. -/
theorem copyTransport_id_mul_submatrix {U W : CopyWords Y} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (eW : I ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y W))
    (eU : J ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y U)) (h : U ⟶ W) :
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ W)).submatrix eW eW * (copyTransport Y h).submatrix eW eU =
      (copyTransport Y h).submatrix eW eU :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).trans (congrArg (fun M => M.submatrix eW eU) (copyTransport_id_mul Y h))

section Copies

open SymPlGH.Evaluation.Odd.Codes

variable {τ : Type} (Sw : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
  (hc : ∀ (t : τ) (x : PPY), copyWordAt Y x (Sw t) ⟶ copyWordAt Y x (Sw t))

/-- The tensor product of the map `hc t x` of a first factor at its pair with a map of the word of the others. -/
def copyHomCons (p : τ × PPY) (ps : List (τ × PPY))
    (h : @Quiver.Hom (CopyWords Y) _ (copyCellWord Y Sw ps) (copyCellWord Y Sw ps)) :
    @Quiver.Hom (CopyWords Y) _ (copyCellWord Y Sw (p :: ps)) (copyCellWord Y Sw (p :: ps)) :=
  hc p.1 p.2 ⊗ₘ h

/-- **The tensor product of maps of the factors carried to their pairs**: on a list of codes at position pairs, the
map `hc t x` of each factor `t` at its pair `x`, side by side. -/
def copyHom (ps : List (τ × PPY)) :
    @Quiver.Hom (CopyWords Y) _ (copyCellWord Y Sw ps) (copyCellWord Y Sw ps) :=
  List.rec (motive := fun ps => @Quiver.Hom (CopyWords Y) _ (copyCellWord Y Sw ps) (copyCellWord Y Sw ps))
    (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw [])) (fun p ps h => copyHomCons Y Sw hc p ps h) ps

variable (g : ∀ t, @Quiver.Hom (Detectors.Alpha.AWords (LObjY)) _ (Sw t) (Sw t))

/-- The matrix of a first factor `t` at its pair `x` beside a matrix of the others: the right rule of the
`α_x`-conjugate of the transport of `g t` after the left rule, through the compressed passage of the base word of the
factor, of the matrix of the others. -/
def copyHomMatCons (p : τ × PPY) (ps : List (τ × PPY))
    (G : Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst)))
      (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst))) ℂ) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ((p :: ps).map Prod.fst)))
      (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ((p :: ps).map Prod.fst))) ℂ :=
  rtensorMat (kronConj (Y.O.res.α (cellExch Y p.2)) ((CTY) (g p.1)))
      (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst))) *
    ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw p.1))) Y.O.sort Y.O.res.ι) G

/-- **The matrix of the maps of the factors at their pairs** on the coordinates of the cell words of the factors side
by side: for a first factor `copyHomMatCons`, for no factor the transport of the identity of the empty word. -/
def copyHomMat (ps : List (τ × PPY)) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst)))
      (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst))) ℂ :=
  List.rec (motive := fun ps => Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
      (ps.map Prod.fst))) (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst))) ℂ)
    ((copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw []))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw []).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw []).symm))
    (fun p ps G => copyHomMatCons Y Sw g p ps G) ps

/-- The carried map of the empty list is the identity. -/
theorem copyHom_nil : copyHom Y Sw hc [] = @CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw []) := rfl


/-- The matrix of the carried map of the empty list is the transported identity. -/
theorem copyHomMat_nil : copyHomMat Y Sw g [] = (copyTransport Y (@CategoryStruct.id (CopyWords Y) _
    (copyCellWord Y Sw []))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw []).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw []).symm) := by
  delta copyHomMat
  exact rfl


/-- **The transport of the maps of the factors carried to their pairs** (Section 15): on the coordinates
`copyWordEquiv` of the cell words of the factors side by side, it is `copyHomMat`. -/
theorem copyHom_transport (hcar : ∀ t x, CarriedAt Y x (g t) (hc t x)) : ∀ ps : List (τ × PPY),
    (copyTransport Y (copyHom Y Sw hc ps)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw ps).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw ps).symm) = copyHomMat Y Sw g ps
  | [] => (congrArg (fun h : @Quiver.Hom (CopyWords Y) _ (copyCellWord Y Sw []) (copyCellWord Y Sw []) =>
      (copyTransport Y h).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw []).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyWordEquiv Y Sw []).symm)) (copyHom_nil Y Sw hc)).trans
      (copyHomMat_nil Y Sw g).symm
  | p :: ps => by
    have e := carriedAt_tensor_cons Y (c := p.2) (U := Sw p.1) (W := Sw p.1) (g := g p.1) (h := hc p.1 p.2)
      (A := copyCellWord Y Sw ps) (B := copyCellWord Y Sw ps) (copyHom Y Sw hc ps) (copyWordEquiv Y Sw ps)
      (copyWordEquiv Y Sw ps) (hcar p.1 p.2)
    exact e.trans (congrArg (fun G => rtensorMat (kronConj (Y.O.res.α (cellExch Y p.2)) ((CTY) (g p.1)))
      (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst))) *
        ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw p.1))) Y.O.sort Y.O.res.ι) G)
      (copyHom_transport hcar ps))

end Copies

/-- A matrix fixing a matrix it absorbs fixes what that matrix fixes: `A H = H` and `H X = X` give `A X = X`. -/
theorem mul_fix_of_absorb {A B : Type} [Fintype A] (Am Hm : Matrix A A ℂ) (Xm : Matrix A B ℂ) (hA : Am * Hm = Hm)
    (hH : Hm * Xm = Xm) : Am * Xm = Xm := by
  rw [← hH, ← Matrix.mul_assoc, hA]

/-- A matrix read through the coordinates of a composite of bijections is read through the first, then the second. -/
theorem submatrix_prodCongr_trans {K₀ W₁ W₂ W₃ : Type} (M : Matrix (K₀ × W₁) (K₀ × W₁) ℂ) (e₁ : W₁ ≃ W₂)
    (e₂ : W₂ ≃ W₃) :
    M.submatrix ((Equiv.refl K₀).prodCongr (e₁.trans e₂).symm) ((Equiv.refl K₀).prodCongr (e₁.trans e₂).symm) =
      (M.submatrix ((Equiv.refl K₀).prodCongr e₁.symm) ((Equiv.refl K₀).prodCongr e₁.symm)).submatrix
        ((Equiv.refl K₀).prodCongr e₂.symm) ((Equiv.refl K₀).prodCongr e₂.symm) :=
  rfl

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
  {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The premise `hP` of `cellCopy_rangeFix` from a map of the copy word**: the transport of the identity of the
word of the new points at their pairs fixes the copy of the presentation when the transport of some map of that word,
read on the coordinates of the cell word, does. -/
theorem cellCopy_presentFix_of (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (h : @Quiver.Hom (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c)) (copyCellWord Y Sw (newPairs Y N c)))
    (hfix : (copyTransport Y h).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) *
        FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c =
      FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c) :
    (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) *
        FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c =
      FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c :=
  mul_fix_of_absorb _ _ _ (copyTransport_id_mul_submatrix Y
    ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) h) hfix

/-- The coordinates of the cell word of the factors at the pairs `c` are those of the cell word of the new points. -/
theorem newPairs_wordTy (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ((newPairs Y N c).map Prod.fst)) =
      Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))) :=
  congrArg (fun l => Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) l)) (newPairs_fst Y N c)

/-- **The transport of the maps of the factors at the pairs `c`, on the coordinates of the cell word of the new
points**, is `copyHomMat` read through the identification of the two cell words. -/
theorem cellCopy_copyHom (hc : ∀ (t : N.τ) (x : PPY), copyWordAt Y x (Sw t) ⟶ copyWordAt Y x (Sw t))
    (g : ∀ t, @Quiver.Hom (Detectors.Alpha.AWords (LObjY)) _ (Sw t) (Sw t))
    (hcar : ∀ t x, CarriedAt Y x (g t) (hc t x)) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    (copyTransport Y (copyHom Y Sw hc (newPairs Y N c))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) =
      (copyHomMat Y Sw g (newPairs Y N c)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (newPairs_wordTy Y N Sw c)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (newPairs_wordTy Y N Sw c)).symm) :=
  (submatrix_prodCongr_trans (copyTransport Y (copyHom Y Sw hc (newPairs Y N c))) (copyWordEquiv Y Sw (newPairs Y N c))
    (Equiv.cast (newPairs_wordTy Y N Sw c))).trans
    (congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (newPairs_wordTy Y N Sw c)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (newPairs_wordTy Y N Sw c)).symm))
      (copyHom_transport Y Sw hc g hcar (newPairs Y N c)))

end Frame


end RNatCell

end SymPlGH.Evaluation.Odd.Record
