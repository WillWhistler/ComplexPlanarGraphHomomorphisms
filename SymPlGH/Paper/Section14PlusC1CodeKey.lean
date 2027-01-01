module

public import SymPlGH.Paper.Section14PlusRotOneCodes
public import SymPlGH.Paper.Section14PlusTextDiscHrel
public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Paper.Section14PlusC1PresProg
public import SymPlGH.Paper.Section14PlusC1LabNames

/-!
# The codes of the variables of a local tensor read off the label of its key (proof of Lemma 14.36)

At a place of the name component of a key with names holding the pair index `2 v + 1` of a variable `v` of `T`, the
code read off the label of the key (`c1CodeF`) is the code of `v` (`c1CodeF_plusPairLab`). Along the bridge read through
the keys, with the slots of the chosen blocks of the code of `1` at the variables of the disc with no key of `T`, the
code of the tuple of the disc at a variable is the code of `T` at the variable with its key, and the code of `1` at a
variable with no key (`plusCodes_runBridge'_fill`): the code at the pair index `2 (κ' v) + 1`, with `κ' v` the variable
of `T` with the key of `v` and `|ps|` without one (`c1VarIdxT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))

/-! ## The code read off the label at the pair index of a variable -/

/-- **The code read off the label of a key with names at the place of the pair index `2 v + 1`** is the code of the
variable `v` at the tuple, for the extended names `hidR`. -/
theorem c1CodeF_plusPairLab (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (k : PlusPairKey X) (hj : k.2.length ≤ M) (P0 : ℕ) (jsT : List ℕ) {n : ℕ} (J : Fin n) (vT : ℕ)
    (hpos : k.2[P0 + jsT.idxOf (J : ℕ)]? = some (2 * vT + 1)) (z : PlusTextTuple X r t) :
    c1CodeF X r₁ r₂ k.2.length P0 jsT (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) k z) J =
      plusRootAtom X r t z vT := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hpos
  unfold c1CodeF
  rw [c1PairNames_getD_plusPairLab X r t words hK hM h12 k hj _ z hlt, he, hidR_var]

/-! ## The codes of the tuple of the disc along the bridge read through the keys -/

section Run

variable {X}

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r
/-- The keys of the disc of the node `root`. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root

/-- **The variable of `T` with the key of a variable of the disc**: at the variable `v` of the disc with the keys `kD`,
the place of its key among the keys `kT` of `T` when that is a variable of `T` (one of `nT`), `nT` otherwise. -/
def c1VarIdxT (kT kD : List PlusVarKey) (nT v : ℕ) : ℕ :=
  match kD[v]? with
  | some key => if kT.idxOf key < nT then kT.idxOf key else nT
  | none => nT

/-- The variable of `T` with the key of a variable of the disc is the variable read through the keys. -/
theorem c1VarIdxT_eq (kT kD : List PlusVarKey) {psT psD : List ℕ} (v : Fin psD.length) :
    c1VarIdxT kT kD psT.length v = ((keyVarMap (psT := psT) kT kD v).map Fin.val).getD psT.length := by
  unfold c1VarIdxT keyVarMap
  cases kD[v.val]? with
  | none => rfl
  | some key =>
      simp only
      split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
/-- **The code of the tuple of the disc at a variable is the code of `T` at the variable with its key**, the code of
`1` at a variable with no key (the code beyond the variables of `T`), at every tuple of `Inv` of `T`, along the
bridge read through the keys with the slots of the chosen blocks of the code of `1` at the variables with no key,
where the keyed variables have one kind index or corresponding readers and the code of `1` has a block at the
variables with no key. -/
theorem plusCodes_runBridge'_fill (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (s₁ : Fin 𝐝) (ok : plusTextTupleOf t.hE → Prop)
    (hpair : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨ ReaderPairOK t.hE tD.hE 𝐤𝐓 𝐤𝐃 v v')
    (hβ : ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
      ((𝐂𝐋).kindBlocks (textLabelCode 𝐓𝐃)
        ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
        (textLabelCode 𝐓𝐃 1)).isSome)
    (words : List GroupWordNode) {z : plusTextTupleOf t.hE}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z)
    (v : Fin tD.ps.length) :
    plusCodes (runWs X Cp r) tD.hE ((plusRunBridge' cands rotT rotD root t tD
        (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok).tuple z) v =
      plusRootAtom X r t z (c1VarIdxT 𝐤𝐓 𝐤𝐃 t.ps.length v) := by
  have hlab := plusRunBridge'_labMaps cands rotT rotD root t tD
    (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok hpair
    (fun z' _ _ v' _ => plusFillTuple_blocks tD.hE _ s₁ v')
  rw [c1VarIdxT_eq]
  cases hv : keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v with
  | some v' =>
      simp only [Option.map_some, Option.getD_some]
      rw [plusRootAtom_eq X r t z v'.isLt]
      exact PlusTextBridge.plusCodes_tuple _ hlab hz (v := v) (v' := v') hv
  | none =>
      simp only [Option.map_none, Option.getD_none]
      rw [plusRootAtom_default X r t z (le_refl _)]
      obtain ⟨cz, hcz⟩ := plusLab_isSome (runWs X Cp r) t.hE words hz
      obtain ⟨cz', hcz', -⟩ := hlab z cz hcz
      have hn := (plusLab_eq_some_iff (runWs X Cp r) tD.hE _ cz').mp hcz'
      have hcodes : plusCodes (runWs X Cp r) tD.hE ((plusRunBridge' cands rotT rotD root t tD
          (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok).tuple z) = cz' := by
        unfold plusCodes; rw [hcz']; rfl
      rw [hcodes]
      have hb : SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) ((plusRunBridge' cands rotT rotD root t tD
          (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok).tuple z) v =
          SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE)
            (plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) v := by
        funext a
        have hι : (plusRunBridge' cands rotT rotD root t tD
            (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok).ι
              (finSigmaFinEquiv ⟨v, a⟩) = none := by
          show keyPosMap t.hE tD.hE 𝐤𝐓 𝐤𝐃 _ = none
          unfold keyPosMap
          rw [Equiv.symm_apply_apply]
          simp only
          rw [hv]
        exact PlusTextBridge.tuple_of_none _ z hι
      obtain ⟨b, hb1⟩ := Option.isSome_iff_exists.mp (hβ v hv)
      have hfill : SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE)
          (plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) v = b := by
        unfold plusFillTuple
        exact (blocksOf_chosenTuple _ _ _ v).trans (chosenBlock_of_some _ _ _ rfl hb1)
      have h1 : (𝐂𝐋).kindBlocks (textLabelCode 𝐓𝐃)
          ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
          (cz' v) = some b := by
        rw [← hfill, ← hb]; exact hn v
      exact (𝐂𝐋).atomBlock_injective (textLabelCode 𝐓𝐃) _ _ _ _ h1 hb1

set_option maxHeartbeats 4000000 in
/-- **Related variables have one code at a tuple of `Inv` and at its tuple of the disc** (the input `hcodes` of
`plusTurnName_witOnN`), along the bridge read through the keys with the slots of the chosen blocks of the code of `1`,
where the keyed variables have one kind index or corresponding readers and the code of `1` has a block at the
variables with no key. -/
theorem plusRunBridge'_fill_hcodes (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (s₁ : Fin 𝐝) (ok : plusTextTupleOf t.hE → Prop)
    (hpair : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨ ReaderPairOK t.hE tD.hE 𝐤𝐓 𝐤𝐃 v v')
    (hβ : ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
      ((𝐂𝐋).kindBlocks (textLabelCode 𝐓𝐃)
        ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
        (textLabelCode 𝐓𝐃 1)).isSome)
    (words : List GroupWordNode) {z : plusTextTupleOf t.hE}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z) :
    ∀ vD vT, plusKappaRel X (plusRunBridge' cands rotT rotD root t tD
        (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok) vD vT →
      slotVal (List.ofFn (plusCodes (runWs X Cp r) tD.hE ((plusRunBridge' cands rotT rotD root t tD
        (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok).tuple z))) vD =
      slotVal (List.ofFn (plusCodes (runWs X Cp r) t.hE z)) vT := by
  intro vD vT ⟨hvD, e⟩
  obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp e
  have hc := plusCodes_runBridge'_fill cands rotT rotD root t tD s₁ ok hpair hβ words hz ⟨vD, hvD⟩
  have hv'' : keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 ⟨vD, hvD⟩ = some v' := hv'
  rw [c1VarIdxT_eq 𝐤𝐓 𝐤𝐃 (psT := t.ps) ⟨vD, hvD⟩, hv'', Option.map_some, Option.getD_some,
    plusRootAtom_eq X r t z v'.isLt] at hc
  unfold slotVal
  rw [List.getElem?_eq_getElem (by simpa using hvD), List.getElem?_eq_getElem (by simp),
    List.getElem_ofFn, List.getElem_ofFn]
  simp only [Option.map_some, Option.getD_some]
  rw [hc]

end Run

end SymPlGH.Paper.Section14Record
