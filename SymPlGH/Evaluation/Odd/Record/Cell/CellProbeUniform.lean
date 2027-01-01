module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarriedIdWord
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyHom
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeSlotSpan
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotUniformConj
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The transports of the identities of the words of the new points at their pairs form uniform families
(Lemmas 13.27, 15.16 and 15.17)

Lemma 15.17 (the transported `X^c` at the position pair `c`), Lemmas 13.27 and 15.16.

* `carriedId_uniform`: **when the transport of the identity of a word at the cell reads only the slots of the cell,
  its conjugates by the slot exchanges of the pairs `c j` form a uniform family** (`slotSpan_conj_uniform`);
* `copyHom_id`: the tensor product of the identities of the factors at their pairs is the identity;
* `copyHomMat_id_uniform`: on a list of codes at the pairs `c j` of points `j`, the matrix of the identities read on
  the coordinates of the cell words of the codes is a uniform family;
* `cellCopy_id_uniform`: **the transports of the identity of the word of the new points at their pairs `c`, read on
  the coordinates of the cell word of the new points, form a uniform family**, when the transport of the identity of
  each cell word reads only the slots of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.CBaseY Notation.LObjY Notation.PcY Notation.FObjY_cellPin Notation.CTY Notation.FAlphY
  Notation.PPY_cellPin Notation.SSY

/-- The slot exchange of a pair carries the pair of the cell to it. -/
theorem carriesPair_cellExch (c : PositionPair S.outer Y.O) :
    CarriesPair Y.O (cellExch Y c) (cellPair₀ Y) c :=
  ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_left _ _⟩

/-- **The conjugates by the slot exchanges of the pairs `c j` of the transport of the identity of a word whose
transport at the cell reads only the slots of the cell form a uniform family.** -/
theorem carriedId_uniform {J : Type} [Fintype J] [DecidableEq J] (j : J)
    (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
    (hU : (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ U) ∈ SSY U) :
    (fun c : J → PositionPair S.outer Y.O => kronConj (Y.O.res.α (cellExch Y (c j)))
      ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ U))) ∈
      UniformSpan S.outer Y.O J (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) :=
  slotSpan_conj_uniform Y.O (cellPair₀ Y) j (fun c => cellExch Y (c j)) (fun c => carriesPair_cellExch Y (c j)) hU

section Copies

variable {τ : Type} (Sw : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- **The tensor product of the identities of the factors at their pairs is the identity of their word.** -/
theorem copyHom_id (ps : List (τ × PPY)) :
    copyHom Y Sw (fun t x => 𝟙 (copyWordAt Y x (Sw t))) ps =
      @CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact (congrArg (copyHomCons Y Sw (fun t x => 𝟙 (copyWordAt Y x (Sw t))) p ps) ih).trans
      (MonoidalCategory.id_tensorHom_id (C := CopyWords Y) _ _)

/-- The matrix of the identities of no factors is the identity. -/
theorem copyHomMat_nil_one :
    copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) [] =
      (1 : Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) []))
        (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) [])) ℂ) := by
  have h : copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw ([] : List (τ × PPY)))) = 1 :=
    (congrArg (copyTransportE Y) (((FAlphY).realize_id _).trans
      ((FAlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _)
        (copyCellWord Y Sw ([] : List (τ × PPY))) (by exact trivial)))).trans
      (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _))
  rw [copyHomMat_nil, h, Matrix.submatrix_one_equiv]

/-- The codes of a list of points at their pairs `c` are the codes of the list. -/
theorem mapPairs_wordTy {J : Type} (ws : List (τ × J)) (c : J → PositionPair S.outer Y.O) :
    Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
        ((ws.map fun p => ((p.1, c p.2) : τ × PPY)).map Prod.fst)) =
      Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ws.map Prod.fst)) := by
  rw [List.map_map]
  rfl

/-- The matrix of the maps of the factors read through a cast of the coordinates depends only on the list. -/
theorem copyHomMat_cast (g : ∀ t, @Quiver.Hom (Detectors.Alpha.AWords (LObjY)) _ (Sw t) (Sw t))
    {ps ps' : List (τ × PPY)} (e : ps = ps') {T T₁ : Type}
    (h : Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst)) = T)
    (h₁ : Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps'.map Prod.fst)) = T₁) (h₂ : T₁ = T) :
    (copyHomMat Y Sw g ps).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h).symm) =
      ((copyHomMat Y Sw g ps').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h₁).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h₁).symm)).submatrix
        (Prod.map id (Equiv.cast h₂).symm) (Prod.map id (Equiv.cast h₂).symm) := by
  subst e
  subst h₂
  subst h
  rfl

/-- **On a list of codes at the pairs `π c j` of points `j`, the matrix of the identities of the factors, read on the
coordinates of the cell words of the codes, is a uniform family in `c`**, when the slot-exchange conjugate of the
transport at the cell of each factor is. -/
theorem copyHomMat_id_uniform_of {K J : Type} [Fintype K] [DecidableEq K]
    (π : (K → PositionPair S.outer Y.O) → J → PositionPair S.outer Y.O) (ws : List (τ × J))
    (hU : ∀ p ∈ ws, (fun c : K → PositionPair S.outer Y.O => kronConj (Y.O.res.α (cellExch Y (π c p.2)))
      ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw p.1)))) ∈
        UniformSpan S.outer Y.O K (Fine.wordTy (YB) ((CBaseY) (Sw p.1))) (Fine.wordTy (YB) ((CBaseY) (Sw p.1)))) :
    (fun c : K → PositionPair S.outer Y.O =>
      (copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
        (ws.map fun p => ((p.1, π c p.2) : τ × PPY))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm)) ∈
      UniformSpan S.outer Y.O K (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ws.map Prod.fst)))
        (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ws.map Prod.fst))) := by
  induction ws with
  | nil =>
    have e : (fun c : K → PositionPair S.outer Y.O =>
        (copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
          (([] : List (τ × J)).map fun p => ((p.1, π c p.2) : τ × PPY))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw [] (π c))).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw [] (π c))).symm)) =
        fun _ => (1 : Matrix (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) []))
          (Fin Y.O.k × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) [])) ℂ) := by
      funext c
      exact (congrArg (fun M => M.submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw [] (π c))).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw [] (π c))).symm))
        (copyHomMat_nil_one Y Sw)).trans (Matrix.submatrix_one_equiv _)
    rw [e]
    exact uniform_one
  | cons p ws ih =>
    have ih' := ih (fun p' hp' => hU p' (List.mem_cons_of_mem _ hp'))
    have hp := hU p List.mem_cons_self
    have e : (fun c : K → PositionPair S.outer Y.O =>
        (copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
          ((p :: ws).map fun p => ((p.1, π c p.2) : τ × PPY))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw (p :: ws) (π c))).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw (p :: ws) (π c))).symm)) =
        fun c => rtensorMat (kronConj (Y.O.res.α (cellExch Y (π c p.2)))
            ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw p.1))))
            (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ws.map Prod.fst))) *
          ltensorMat (Y.O.pass (Fine.wordCar (PcY) ((CBaseY) (Sw p.1))))
          ((copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
            (ws.map fun p => ((p.1, π c p.2) : τ × PPY))).submatrix
            ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm)
            ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm)) := by
      funext c
      have hf : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw (p :: ws) (π c))).symm) =
          ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw p.1)))).prodCongr
            (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm)) :=
        funext fun x => Prod.ext rfl (cast_prod_words rfl (mapPairs_wordTy Y Sw ws (π c)).symm _ x.2)
      have r1 := rtensorMat_reindex_of (e₂ := Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw p.1))))
        (e₃ := Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw p.1))))
        (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm
        (G := kronConj (Y.O.res.α (cellExch Y (π c p.2)))
          ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw p.1)))) rfl
      have r2 := ltensorMat_reindex_of (Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw p.1))))
        (e₂ := (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm)
        (e₃ := (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm)
        (Y.O.pass (Fine.wordCar (PcY) ((CBaseY) (Sw p.1))))
        (G := copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
          (ws.map fun p => ((p.1, π c p.2) : τ × PPY))) rfl
      have m := Matrix.submatrix_mul_equiv
        (rtensorMat (kronConj (Y.O.res.α (cellExch Y (π c p.2)))
            ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw p.1))))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
            ((ws.map fun p => ((p.1, π c p.2) : τ × PPY)).map Prod.fst))))
        (ltensorMat (Y.O.pass (Fine.wordCar (PcY) ((CBaseY) (Sw p.1))))
          (copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
            (ws.map fun p => ((p.1, π c p.2) : τ × PPY))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw p.1)))).prodCongr
            (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw p.1)))).prodCongr
            (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw p.1)))).prodCongr
            (Equiv.cast (mapPairs_wordTy Y Sw ws (π c))).symm))
      rw [hf]
      exact m.symm.trans (congrArg₂ (· * ·) r1 r2)
    rw [e]
    exact UniformSpan.mul (UniformSpan.rtensor _ hp) (UniformSpan.ltensor _ ih')

end Copies

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- The new points, each with its code. -/
abbrev newPointList : List (N.τ × (Σ t, Cd.X (Sum.inr t))) :=
  List.ofFn fun i => ((FrameChain.newPoint S.outer N.G N.mixed Cd i).1, FrameChain.newPoint S.outer N.G N.mixed Cd i)

/-- The new points at their pairs `c` are the list of the new points with each point replaced by its pair. -/
theorem newPairs_eq_map (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    newPairs Y N c = (newPointList N (Cd := Cd)).map fun p => ((p.1, c p.2) : N.τ × PPY) := by
  unfold newPairs
  rw [List.map_ofFn]
  rfl

/-- The codes of the list of the new points are the new sorts. -/
theorem newPointList_wordTy :
    Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ((newPointList N (Cd := Cd)).map Prod.fst)) =
      Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))) := by
  rw [List.map_ofFn]
  rfl

/-- **The transports of the identity of the word of the new points at the pairs `(cB, cD)`, read on the coordinates of
the cell word of the new points, form a uniform family in the pairs `cD` of the points outside `P`**
(Lemmas 13.27, 15.16 and 15.17), when the cell word of each point of `P` has the identity as its transport at the cell
and the transport at the cell of the cell word of each other point reads only the slots of the cell. -/
theorem cellCopy_id_uniform_sorted (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb]
    (cB : {a // Pb a} → PositionPair S.outer Y.O)
    (hB : ∀ a, Pb a → (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw a.1)) = 1)
    (hU : ∀ a, ¬ Pb a → (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw a.1)) ∈ SSY (Sw a.1)) :
    (fun cD : {a // ¬ Pb a} → PositionPair S.outer Y.O =>
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _
          (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD))))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm)) ∈
      UniformSpan S.outer Y.O {a // ¬ Pb a}
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) := by
  have hp : ∀ p ∈ newPointList N (Cd := Cd), (fun cD : {a // ¬ Pb a} → PositionPair S.outer Y.O =>
      kronConj (Y.O.res.α (cellExch Y (sortedJoin S.outer Y.O Pb cB cD p.2)))
        ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw p.1)))) ∈
      UniformSpan S.outer Y.O {a // ¬ Pb a} (Fine.wordTy (YB) ((CBaseY) (Sw p.1)))
        (Fine.wordTy (YB) ((CBaseY) (Sw p.1))) := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    by_cases h : Pb (FrameChain.newPoint S.outer N.G N.mixed Cd i)
    · have e : (fun cD : {a // ¬ Pb a} → PositionPair S.outer Y.O =>
          kronConj (Y.O.res.α (cellExch Y (sortedJoin S.outer Y.O Pb cB cD
            (FrameChain.newPoint S.outer N.G N.mixed Cd i))))
            ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _
              (Sw (FrameChain.newPoint S.outer N.G N.mixed Cd i).1)))) = fun _ => 1 := by
        funext cD
        rw [hB _ h]
        exact kronConj_one (Y.O.res.α_unitary _)
      rw [e]
      exact uniform_one
    · have e : (fun cD : {a // ¬ Pb a} → PositionPair S.outer Y.O =>
          kronConj (Y.O.res.α (cellExch Y (sortedJoin S.outer Y.O Pb cB cD
            (FrameChain.newPoint S.outer N.G N.mixed Cd i))))
            ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _
              (Sw (FrameChain.newPoint S.outer N.G N.mixed Cd i).1)))) =
          fun cD => kronConj (Y.O.res.α (cellExch Y (cD ⟨FrameChain.newPoint S.outer N.G N.mixed Cd i, h⟩)))
            ((CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _
              (Sw (FrameChain.newPoint S.outer N.G N.mixed Cd i).1))) := by
        funext cD
        simp only [sortedJoin, h, ↓reduceDIte]
      rw [e]
      exact carriedId_uniform Y (J := {a // ¬ Pb a}) ⟨FrameChain.newPoint S.outer N.G N.mixed Cd i, h⟩
        (Sw (FrameChain.newPoint S.outer N.G N.mixed Cd i).1) (hU _ h)
  have hu := UniformSpan.submatrix (copyHomMat_id_uniform_of Y Sw (sortedJoin S.outer Y.O Pb cB)
    (newPointList N (Cd := Cd)) hp)
    (Equiv.cast (newPointList_wordTy Y N Sw)).symm (Equiv.cast (newPointList_wordTy Y N Sw)).symm
  have e : (fun cD : {a // ¬ Pb a} → PositionPair S.outer Y.O =>
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _
          (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD))))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm)) =
      fun cD => ((copyHomMat Y Sw (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
        ((newPointList N (Cd := Cd)).map fun p => ((p.1, sortedJoin S.outer Y.O Pb cB cD p.2) : N.τ × PPY))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw (newPointList N (Cd := Cd))
          (sortedJoin S.outer Y.O Pb cB cD))).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (mapPairs_wordTy Y Sw (newPointList N (Cd := Cd))
          (sortedJoin S.outer Y.O Pb cB cD))).symm)
        ).submatrix (Prod.map id (Equiv.cast (newPointList_wordTy Y N Sw)).symm)
          (Prod.map id (Equiv.cast (newPointList_wordTy Y N Sw)).symm) := by
    funext cD
    have h1 := congrArg (fun h : @Quiver.Hom (CopyWords Y) _
        (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))
        (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD))) => (copyTransport Y h).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm))
      (copyHom_id Y Sw (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)))
    have h2 := cellCopy_copyHom Y N Sw (fun t x => 𝟙 (copyWordAt Y x (Sw t)))
      (fun t => @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t))
      (fun t x => carriedAt_id_word Y x (Sw t)) (sortedJoin S.outer Y.O Pb cB cD)
    exact h1.symm.trans (h2.trans (copyHomMat_cast Y Sw _
      (newPairs_eq_map Y N (sortedJoin S.outer Y.O Pb cB cD)) _ _ _))
  rw [e]
  exact hu

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
