module

public import SymPlGH.Paper.Section14PlusRotChainAdapter
public import SymPlGH.Paper.Section14PlusReaderLawsAtPlus
public import SymPlGH.Paper.Section14PlusRotLocalSim
public import SymPlGH.Paper.Section14RecordTableLedgerKit
public import SymPlGH.Paper.Section14PlusRotRegroupPorts
public import SymPlGH.Paper.Section14PlusDiscFamilyCarryCap
public import SymPlGH.Paper.Section14PlusRotRunShapes
public import SymPlGH.Paper.Section14PlusRotPortValue

/-!
# The hypotheses of the chains of the sides at the expansion (Lemma 14.36, with Lemma 14.43)

At the kit of the expansion the hypotheses `RotSideHyps` of the chain of a side hold at every map of a rotated form:

* `listOne`: an inclusion or its adjoint at a wire spelled as a dual current is that of a bank wire in its own
  orientation, whose inclusion and adjoint with the list `1` are free, and the list `1` is kept at every lift;
* `mate`: the readers of a current and of its dual have the same slots and the cap is diagonal (Lemma 14.23);
* `trans_perm`, `trans_leftComm`, `cup_leftComm`: the transport tables and cups have no occurrence;
* `pieces`, `val`, `bimod`, `cup_perm`, `legs`: the facts of the catalogue, the values of the datum, the reader laws, the
  permutations of the bank currents and the legs of the discs.

The values of the blocks of the ports (`port`, `port0`) are those of the bent transports past the ports
(`plusRotPort`, `plusRotPort0`). With them the step of the simulation at a map of a rotated form holds at the
valuations `RotStartA` of the list `1`, from the regrouping of its disc (`nodeSimStepCI'_rotMap_plus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

attribute [local instance] PTData.grp

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the kit. -/
local notation "𝐂ₖ" => plusCatalogue X B V
/-- The data of the summed terms of the expansion at the kit. -/
local notation "𝐃ₖ" => plusPTData X (routeTyping X) (kitExtra X B V)
/-- The record datum of the expansion at the kit. -/
local notation "𝐑ₖ" => plusRD X (routeTyping X) (kitExtra X B V)
/-- The list `1`. -/
local notation "𝟏ₖ" => textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1

set_option maxHeartbeats 4000000 in
/-- **The field `listOne` at the kit.** -/
theorem plusRotSide_listOne : ∀ (s : Bool) (c : Letter) (N : ℕ)
    (k : Fin (𝐑ₖ).signature.coupons), (𝐂ₖ).wl c = [(N, true)] →
    ((𝐂ₖ).inclusion s c = some k ∨ (𝐂ₖ).inclusionAdj s c = some k) →
    ∀ ρ : (𝐃ₖ).H,
      (𝐃ₖ).den ρ (Expr.coupon k)
          (fun j => if j = 0 then some ((𝐃ₖ).occMove ρ
            (𝟏ₖ)) else none) =
        (𝐃ₖ).den ρ (Expr.coupon k) noCodes := by
  intro s c N k hw hk ρ
  have hs : ((𝐂ₖ).inclusion s c).isSome ∨ ((𝐂ₖ).inclusionAdj s c).isSome :=
    hk.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)
  obtain ⟨hc, hb⟩ := bankWireOwn_kit X B V hw hs
  simp only [plusPTData_occMove_one X (routeTyping X) (kitExtra X B V) ρ]
  rw [hc] at hk
  have e : plusPartTerm X (routeTyping X) (kitExtra X B V) ρ (Expr.coupon k)
        (fun j => if j = 0 then some (𝟏ₖ) else none) =
      plusPartTerm X (routeTyping X) (kitExtra X B V) ρ (Expr.coupon k) (fun _ => none) := by
    rcases hk with h | h
    · exact plusPartTerm_inclusion_one X B V ρ s c.1 h
    · obtain ⟨k₀, h₀⟩ := Option.isSome_iff_exists.mp (plusCatalogue_inclusion_isSome X B V s hb)
      exact plusPartTerm_inclusionAdj_one X B V ρ s c.1 h₀ h
  exact congrArg (atUnit ((plusTDatum X (routeTyping X) (kitExtra X B V)).regAlgebra
    (plusTD_laws X (routeTyping X) (kitExtra X B V)))) e

/-- **The field `trans_perm` at the kit**: a transport table has no occurrence. -/
theorem plusRotSide_trans_perm (ws : WordProgram) : ∀ (a : ℕ × Bool) (M : ℕ)
    (u v : List (Fin (𝐑ₖ).letters)) (e : Expr (𝐑ₖ).signature u v) (ps : List ℕ),
    (𝐂ₖ).bank M → CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((𝐂ₖ).plusProgram ws)
      (.table (𝐂ₖ).transLabel
        ((𝐂ₖ).transAddr ws a.1 a.2 (M, false) true, false)
        ((𝐂ₖ).transAddr ws a.1 a.2 ((𝐂ₖ).trW
          (portWordAt ((𝐂ₖ).plusProgram ws) a) M, false) false, false)) = some (⟨u, v, e⟩, ps) →
      wordPerm (𝐃ₖ).σ u =
        wordPerm (𝐃ₖ).σ v :=
  fun _ _ u v e ps _ h => plus_uTc_of_occFree _ rfl u v e ps h

/-- **The field `trans_leftComm` at the kit**: a transport table has no occurrence. -/
theorem plusRotSide_trans_leftComm (ws : WordProgram) : ∀ (a : ℕ × Bool) (M : ℕ)
    (u v : List (Fin (𝐑ₖ).letters)) (e : Expr (𝐑ₖ).signature u v) (ps : List ℕ),
    (𝐂ₖ).bank M → CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((𝐂ₖ).plusProgram ws)
      (.table (𝐂ₖ).transLabel
        ((𝐂ₖ).transAddr ws a.1 a.2 (M, false) true, false)
        ((𝐂ₖ).transAddr ws a.1 a.2 ((𝐂ₖ).trW
          (portWordAt ((𝐂ₖ).plusProgram ws) a) M, false) false, false)) = some (⟨u, v, e⟩, ps) →
      ∀ ρ : (𝐃ₖ).H,
        DenLeftComm (𝐃ₖ).laws
          ((𝐃ₖ).den ρ e noCodes) := by
  intro _ _ u v e ps _ h ρ
  have e' := plus_den_noCodes_of_occFree _ rfl h ρ
  change DenLeftComm _ ((𝐃ₖ).den ρ e fun _ => none)
  rw [e']
  exact denLeftComm_one_kron _ _

/-- **The field `cup_leftComm` at the kit**: a cup has no occurrence. -/
theorem plusRotSide_cup_leftComm (ws : WordProgram) : ∀ M, (𝐂ₖ).bank M →
    ∀ (u v : List (Fin (𝐑ₖ).letters)) (e : Expr (𝐑ₖ).signature u v) (ps : List ℕ),
    CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((𝐂ₖ).plusProgram ws)
      (.cup ((𝐂ₖ).leafAddr ws (M, false), false)) = some (⟨u, v, e⟩, ps) →
      ∀ ρ : (𝐃ₖ).H,
        DenLeftComm (𝐃ₖ).laws
          ((𝐃ₖ).den ρ e noCodes) := by
  intro _ _ u v e ps h ρ
  have e' := plus_den_noCodes_of_occFree _ rfl h ρ
  change DenLeftComm _ ((𝐃ₖ).den ρ e fun _ => none)
  rw [e']
  exact denLeftComm_one_kron _ _

set_option maxHeartbeats 4000000 in
/-- **The field `val` at the kit**: the values of the datum are those of the data of the summed terms. -/
theorem plusRotSide_val : ∀ {u v : List (Fin (𝐑ₖ).letters)}
    (e e' : Expr (𝐑ₖ).signature u v),
    Expr.value (𝐑ₖ).letterDim (𝐑ₖ).signatureMat e =
        Expr.value (𝐑ₖ).letterDim (𝐑ₖ).signatureMat e' →
      Expr.value (𝐃ₖ).dim
          (𝐃ₖ).mat e =
        Expr.value (𝐃ₖ).dim
          (𝐃ₖ).mat e' :=
  fun _ _ h => h

/-- The codes of a reader before the cap on the letter, slot `y` at the reader (the coordinate `4`). -/
theorem plusCapReadT_codes (N : ℕ) (y : Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V))))
    (ρ : (𝐃ₖ).H) :
    ((((CodedE.idW (Dt := 𝐃ₖ) [plusLo X (routeTyping X) (kitExtra X B V) (N, true)]).tensor
      (CodedE.rdC (plusLo X (routeTyping X) (kitExtra X B V) (N, false)) (some y))).comp
        (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false)))).c ρ) =
      fun m => if m = 4 then some y else none := by
  funext m
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [CodedE.comp, CodedE.tensor, CodedE.idW, CodedE.free, CodedE.rdC, nodeCodes, noCodes, Expr.arity]

/-- The codes of a reader before the cap on the dual letter, slot `y` at the reader (the coordinate `3`). -/
theorem plusCapReadD_codes (N : ℕ) (y : Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V))))
    (ρ : (𝐃ₖ).H) :
    ((((CodedE.rdC (Dt := 𝐃ₖ) (plusLo X (routeTyping X) (kitExtra X B V) (N, true)) (some y)).tensor
      (CodedE.idW [plusLo X (routeTyping X) (kitExtra X B V) (N, false)])).comp
        (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false)))).c ρ) =
      fun m => if m = 3 then some y else none := by
  funext m
  rcases m with _ | _ | _ | _ | m <;>
    simp [CodedE.comp, CodedE.tensor, CodedE.idW, CodedE.free, CodedE.rdC, nodeCodes, noCodes, Expr.arity]

set_option maxHeartbeats 4000000 in
/-- **A reader before a cap on the letter or on the dual letter, with the same prescribed code**, has the same summed
term: the readers of the two orientations have the same slots and the cap is diagonal (Lemma 14.23). -/
theorem plusCapRead_den (N : ℕ) (o : Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V)))))
    (ρ : (𝐃ₖ).H) :
    (((CodedE.idW (Dt := 𝐃ₖ) [plusLo X (routeTyping X) (kitExtra X B V) (N, true)]).tensor
      (CodedE.rdC (plusLo X (routeTyping X) (kitExtra X B V) (N, false)) o)).comp
        (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false)))).den ρ =
    (((CodedE.rdC (Dt := 𝐃ₖ) (plusLo X (routeTyping X) (kitExtra X B V) (N, true)) o).tensor
      (CodedE.idW [plusLo X (routeTyping X) (kitExtra X B V) (N, false)])).comp
        (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false)))).den ρ := by
  rcases o with _ | y
  · have h1 := CodedE.Alike.comp (CodedE.Alike.tensor
      (CodedE.Alike.refl (CodedE.idW (Dt := 𝐃ₖ) [plusLo X (routeTyping X) (kitExtra X B V) (N, true)]))
      (rdC_none_alike (Dt := 𝐃ₖ) (plusLo X (routeTyping X) (kitExtra X B V) (N, false))))
      (CodedE.Alike.refl (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false))))
    have h2 := CodedE.Alike.comp (CodedE.Alike.tensor
      (rdC_none_alike (Dt := 𝐃ₖ) (plusLo X (routeTyping X) (kitExtra X B V) (N, true)))
      (CodedE.Alike.refl (CodedE.idW (Dt := 𝐃ₖ) [plusLo X (routeTyping X) (kitExtra X B V) (N, false)])))
      (CodedE.Alike.refl (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false))))
    exact CodedE.den_eq_of_alike (h1.trans h2.symm) ρ
  by_cases hy : ∃ j : Fin ((𝐑ₖ).readerCount (plusLo X (routeTyping X) (kitExtra X B V) (N, false))),
      Expr.readerLetter (plusReaders_le X (routeTyping X) (kitExtra X B V)) j = y
  · obtain ⟨j, rfl⟩ := hy
    let i : Fin ((𝐑ₖ).readerCount (plusLo X (routeTyping X) (kitExtra X B V) (N, true))) :=
      finCongr (plusCap_readerCount X (routeTyping X) (kitExtra X B V) (N, false)) j
    have hij : i.val = j.val := rfl
    have hi : Expr.readerLetter (plusReaders_le X (routeTyping X) (kitExtra X B V)) i =
        Expr.readerLetter (plusReaders_le X (routeTyping X) (kitExtra X B V)) j := Fin.ext hij
    unfold CodedE.den
    rw [plusCapReadT_codes, plusCapReadD_codes, ← hi]
    exact congrArg (atUnit ((plusTDatum X (routeTyping X) (kitExtra X B V)).regAlgebra
      (plusTD_laws X (routeTyping X) (kitExtra X B V))))
      (partTerm_cap_of_typed (plusTD_laws X (routeTyping X) (kitExtra X B V))
        (plusTypedImage X (routeTyping X) (kitExtra X B V))
        (fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
        (plusTwist X (routeTyping X) (kitExtra X B V)) (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)))
        (plusReaders_le X (routeTyping X) (kitExtra X B V)) (plusPartDen_complete X (routeTyping X) (kitExtra X B V))
        (plusTwist_laws X (routeTyping X) (kitExtra X B V)).one ρ
        (plusLo X (routeTyping X) (kitExtra X B V) (N, true)) (plusLo X (routeTyping X) (kitExtra X B V) (N, false))
        (plusRK X (routeTyping X) (kitExtra X B V) (N, false))
        (untwisted_plusRK X (routeTyping X) (kitExtra X B V) (N, false))
        (plusRK_capKills X (routeTyping X) (kitExtra X B V) (N, false) ρ) i j hij)
  · have hy' : ∀ i : Fin ((𝐑ₖ).readerCount (plusLo X (routeTyping X) (kitExtra X B V) (N, true))),
        Expr.readerLetter (plusReaders_le X (routeTyping X) (kitExtra X B V)) i ≠ y := by
      intro i hi
      exact hy ⟨finCongr (plusCap_readerCount X (routeTyping X) (kitExtra X B V) (N, false)).symm i,
        (Fin.ext rfl : Expr.readerLetter (plusReaders_le X (routeTyping X) (kitExtra X B V))
          (finCongr (plusCap_readerCount X (routeTyping X) (kitExtra X B V) (N, false)).symm i) =
          Expr.readerLetter (plusReaders_le X (routeTyping X) (kitExtra X B V)) i).trans hi⟩
    have hy'' : ∀ i : Fin ((𝐃ₖ).readers (plusLo X (routeTyping X) (kitExtra X B V) (N, false))),
        Expr.readerLetter (𝐃ₖ).hr i ≠ y := fun i h => hy ⟨i, h⟩
    have h0 : ∀ ρ', (CodedE.rdC (Dt := 𝐃ₖ) (plusLo X (routeTyping X) (kitExtra X B V) (N, false)) (some y)).den ρ' = 0 :=
      fun ρ' => partDen_read_of_not_slot (Dt := 𝐃ₖ) ρ' _ _ y rfl hy''
    have h0' : ∀ ρ', (CodedE.rdC (Dt := 𝐃ₖ) (plusLo X (routeTyping X) (kitExtra X B V) (N, true)) (some y)).den ρ' = 0 :=
      fun ρ' => partDen_read_of_not_slot (Dt := 𝐃ₖ) ρ' _ _ y rfl hy'
    rw [CodedE.den_comp, CodedE.den_comp, CodedE.den_tensor, CodedE.den_tensor, h0, h0']
    congr 1
    ext p q
    simp [denTensor]

set_option maxHeartbeats 4000000 in
/-- **The field `mate` at the kit.** -/
theorem plusRotSide_mate (ws : WordProgram) : ∀ N, (𝐂ₖ).bank N →
    ∀ (ρ : (𝐃ₖ).H) (α : PlusVarKey → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V)))))
      (κ : PlusVarKey),
      (𝐃ₖ).denC (plusX X (routeTyping X) (kitExtra X B V)) ((𝐂ₖ).plusProgram ws) ρ (capReadT (𝐂ₖ) ws N) α [κ] =
        (𝐃ₖ).denC (plusX X (routeTyping X) (kitExtra X B V)) ((𝐂ₖ).plusProgram ws) ρ (capReadD (𝐂ₖ) ws N) α [κ] := by
  intro N hN ρ α κ
  have hNf : (N, false) ∈ (𝐂ₖ).letters := ((plusCatalogue_bankClosed X B V) [] N hN).2
  have hNt : (N, true) ∈ (𝐂ₖ).letters := by simpa using (𝐂ₖ).letters_dual _ hNf
  have hw : portWordAt ((𝐂ₖ).plusProgram ws) ((𝐂ₖ).leafAddr ws (N, false), false) = [(N, false)] := by
    simp [portWordAt, (𝐂ₖ).word_leafAddr ws _ hNf]
  have hx : CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ((𝐂ₖ).plusProgram ws)
      (.cap ((𝐂ₖ).leafAddr ws (N, false), false)) =
        some (⟨_, _, plusRK X (routeTyping X) (kitExtra X B V) (N, false)⟩, []) := by
    simp only [CExpr.expandVars]
    simp
    rw [hw]
    exact ⟨_, plusX_cap_eq _ _ _ _, rfl, HEq.rfl⟩
  have hcap := codesA_free (Dt := 𝐃ₖ) (X := plusX X (routeTyping X) (kitExtra X B V))
    (ws := (𝐂ₖ).plusProgram ws) α hx
  have hT : CodesA (Dt := 𝐃ₖ) (X := plusX X (routeTyping X) (kitExtra X B V)) (ws := (𝐂ₖ).plusProgram ws)
      (capReadT (𝐂ₖ) ws N) α (([] ++ [κ]) ++ [])
      (((CodedE.idW (Dt := 𝐃ₖ) [plusLo X (routeTyping X) (kitExtra X B V) (N, true)]).tensor
        (CodedE.rdC (plusLo X (routeTyping X) (kitExtra X B V) (N, false)) (α κ))).comp
          (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false)))) :=
    ((codesA_leaf_mk (𝐂ₖ) ws hNt α).tensor (codesA_read _ α κ)).comp hcap
  have hD : CodesA (Dt := 𝐃ₖ) (X := plusX X (routeTyping X) (kitExtra X B V)) (ws := (𝐂ₖ).plusProgram ws)
      (capReadD (𝐂ₖ) ws N) α (([κ] ++ []) ++ [])
      (((CodedE.rdC (Dt := 𝐃ₖ) (plusLo X (routeTyping X) (kitExtra X B V) (N, true)) (α κ)).tensor
        (CodedE.idW [plusLo X (routeTyping X) (kitExtra X B V) (N, false)])).comp
          (CodedE.free (Dt := 𝐃ₖ) (plusRK X (routeTyping X) (kitExtra X B V) (N, false)))) :=
    ((codesA_read _ α κ).tensor (codesA_leaf_mk (𝐂ₖ) ws hNf α)).comp hcap
  have e1 := denC_of_codesA hT ρ
  have e2 := denC_of_codesA hD ρ
  simp only [List.nil_append, List.append_nil] at e1 e2
  rw [e1, e2, plusCapRead_den]

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option maxHeartbeats 4000000 in
/-- **The hypotheses of the chains of the sides at the expansion** (`RotSideHyps`), at every map of a rotated form of
a record, at the legs of its discs, the data of the summed terms of the expansion, the list `1` and the dimensions of
the table. -/
theorem rotSideHyps_plus (K : RecordKit) (r : Record) {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) :
    RotSideHyps (concreteCat X) r.program (Record.discLeg (concreteCat X) K r)
      (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 1)
      (routeTable X (routeTyping X)).alphabet.dim i where
  legs := rotSideHyps_legs (concreteCat X) K r hi
  listOne := plusRotSide_listOne X (routeBlocks X) (routeBanks X)
  mate := plusRotSide_mate X (routeBlocks X) (routeBanks X) r.program
  bimod := plusPTData_readerLaws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  trans_perm := plusRotSide_trans_perm X (routeBlocks X) (routeBanks X) r.program
  trans_leftComm := plusRotSide_trans_leftComm X (routeBlocks X) (routeBanks X) r.program
  cup_perm := fun _ hM => plus_cup_perm X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) hM
  cup_leftComm := plusRotSide_cup_leftComm X (routeBlocks X) (routeBanks X) r.program
  pieces := pieceHyps_kit X (routeBlocks X) (routeBanks X) r.program
  val := plusRotSide_val X (routeBlocks X) (routeBanks X)
  port := plusRotPort X r.program _ (legsRead_discLeg X K r) i
  port0 := plusRotPort0 X r.program _ (legsRead_discLeg X K r) i

/-- **The maps `β⁻¹` of the record kit go from the wire and the string to the string and a wire.** -/
theorem recordKit_rotShape (m : ℕ) : ∀ (W : Word) (w : ℕ), ∃ x y,
    ((recordKit X m).transport W w true).src = x :: W ∧ ((recordKit X m).transport W w true).tgt = W ++ [y] := by
  intro W w
  show ∃ x y, (recordTransport X W w true).src = x :: W ∧ (recordTransport X W w true).tgt = W ++ [y]
  unfold recordTransport
  by_cases hw : w ∈ bankWires X
  · simp only [hw, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩
  · simp only [hw, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The step of the simulation at a map of a rotated form at the expansion** (`NodeSimStepCI'`, Lemma 14.36 with
Lemma 14.43), at the valuations `RotStartA` of the list `1`, the legs of the discs of the record and the counters
`seamCtrA`, `seamCtrI` of the seams, from the regrouping of the disc of the node (`hRG`). -/
theorem nodeSimStepCI'_rotMap_plus (K : RecordKit) (r : Record) (G : List ℕ) (cands : Bool → List Letter)
    (legT : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hrs : r.RotSides)
    (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (hRG : ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
      (dk : List PlusVarKey) (c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
      rotMapDisc' (concreteCat X) r.program (Record.discLeg (concreteCat X) K r) cands K (r.exprLegs K) (some dJ)
        i tR tL j k = some Δ' →
      rotMapRegrouped (concreteCat X) r.program (Record.discLeg (concreteCat X) K r) cands K (r.exprLegs K)
        (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (flatten (concreteCat X) r.program (Δ'.term (plusKinds (concreteCat X) r.program))) α
            (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) K r) K (r.exprLegs K)
              seamCtrA seamCtrI i tR tL j k dk) =
          (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ c α
            (rotRegroupedKeys (concreteCat X) r.program (Record.discLeg (concreteCat X) K r) K (r.exprLegs K)
              seamCtrA seamCtrI i tR tL j k dk)) :
    NodeSimStepCI' (concreteCat X) K r.program (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
      (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (RotStartA (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 1)) legT
      (Record.discLeg (concreteCat X) K r) (r.exprLegs K) G cands
      (rotTextKeys (concreteCat X) r.program (r.exprLegs K))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) K r) K (r.exprLegs K) seamCtrA seamCtrI)
      i (.rotMap tR tL j k) :=
  nodeSimStepCI'_rotMap_of (concreteCat X) K r (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
    (RotStartA (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 1)) (recordKit_fold X) G cands legT
    seamCtrA seamCtrI hi hRG
    (rotSide_wire (concreteCat X) K hrs hne hrot)
    (rotStart_hchain (plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
      (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 1) cands (recordKit_fold X).trW_nil
      (recordKit_fold X).trW_append (plusCatalogue_bankClosed X (routeBlocks X) (routeBanks X)) seamCtrA seamCtrI
      (rotSideHyps_plus X K r hi))
    (rotStartA_nonempty _)
    (rotStartA_hA X (routeBlocks X) (routeBanks X) K r cands hi
      (fun _ _ _ _ _ hn => rotNodeAt_ports_ne_nil (concreteCat X) K hrs hne hn))

end SymPlGH.Paper.Section14Record
