module

public import SymPlGH.Paper.Section14PlusTextDiscBridge
public import SymPlGH.Paper.Section14DiscHiddenFidelity
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowDetermine
public import SymPlGH.Even.Direct.WordCoordsVars
public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.Route.RouteTypedLinks

/-!
# The bridge from the expansion to the disc of its root: the reductions of E2 (Lemma 14.36)

The parts of `PlusTextBridge.E2` that follow from the shape of the bridge alone.

* `PlusTextBridge.lab_of_blocks`: **the labels** are carried when the block of `D` at a variable read off `T` decodes
  to the code moved by `B.πc` of every code of the block of `T` at that variable, and the block of `D` at every other
  variable decodes to some code;
* `PlusTextBridge.withVars`, `PlusTextBridge.vars_withVars`: the coordinates completed by the coordinates of the
  variables read through `κ`, which carry the coordinates of the variables;
* `PlusTextBridge.forced_of_surjective`, `PlusTextBridge.forced_of_determined`: **the forced names**, when every
  position of `T` is read at a position of `D`, or when the tuples of the support of the table of `T` are determined
  by their slots at the positions read;
* `PlusTextBridge.names_of_fix`: **the names of the runs** at the keyed variables, when `B.πc` fixes the code of `1`;
  `PlusTextBridge.root_of_lab`: **the root** from the labels;
* `plusTextHidOf_var`: **the name of the runs at the coordinate of a variable** is the code of `1`: the turn
  coordinates avoid the variables;
* `PlusTextBridge.invSupport_of_e1`: **`Inv`** of `D` at the tuples of the support of `T`, from E1;
* `PlusTextBridge.e2_of_parts`: E2 from these parts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}

/-- **The coordinates of the variables of a closed text are distinct.** -/
theorem plusText_ps_get_inj {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) {a b : Fin ps.length}
    (h : ps.get a = ps.get b) : a = b :=
  (List.Nodup.get_inj_iff ((CExpr.expandVars_spec (plusX X R ex) ws c hE).1.imp ne_of_lt)).mp h

/-- **The name of the runs at the coordinate of a variable of a closed text is the code of `1`**: the turn coordinates
sit inside the expansions of the word nodes, apart from the variables. -/
theorem plusTextHidOf_var {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (z : plusTextTupleOf hE) {p : ℕ}
    (hp : p ∈ ps) : plusTextHidOf ws hE z p = textLabelCode (plusTDatum X R ex) 1 := by
  have hnw : p ∉ wordCoords ws (plusX X R ex) (plusWp X R ex ws) c := fun hw =>
    disjoint_vars_wordCoords ws (fun J hJ _ _ h' q hq => readSlots_lt _ q (by
      have e : plusWp X R ex ws J = readSlots _ :=
        turnCoords_eq_readSlots (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) J hJ h'
      rwa [e] at hq)) c hE p hp hw
  have hlen : (plusDiscTurns ws hE z).length ≤ (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c).length := by
    rw [length_plusDiscTurns]
    split_ifs
    · exact le_refl _
    · exact Nat.zero_le _
  unfold plusTextHidOf plusHiddenName
  rw [List.idxOf_eq_length hnw, List.getElem?_eq_none hlen]
  rfl

namespace PlusTextBridge

/-! ## The labels -/

/-- **The labels are carried blockwise**: if at every variable `v` of `D` read off the variable `v'` of `T` the block
of `B.tuple z` at `v` decodes to the code moved by `B.πc v` of every code to which the block of `z` at `v'` decodes,
and at every variable of `D` not read off `T` the block of `B.tuple z` decodes to some code whenever `z` names labels,
then the labels named at the variables are carried. -/
theorem lab_of_blocks (B : PlusTextBridge hT hD)
    (hread : ∀ (z : plusTextTupleOf hT) (c : Fin (textLabelCount (plusTDatum X R ex))) (v : Fin psD.length)
      (v' : Fin psT.length), B.κ v = some v' →
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c =
          some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ET
            (CExpr.selectOf (plusX X R ex) wsT hT)) z v') →
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (B.πc v c) =
          some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
            (CExpr.selectOf (plusX X R ex) wsD hD)) (B.tuple z) v))
    (hother : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
      PlusNames wsT hT z cz → ∀ v : Fin psD.length, B.κ v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
              (CExpr.selectOf (plusX X R ex) wsD hD)) (B.tuple z) v)) :
    B.LabMaps := by
  intro z cz hcz
  have hn : PlusNames wsT hT z cz := (plusLab_eq_some_iff wsT hT z cz).mp hcz
  let cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex)) := fun v =>
    match hv : B.κ v with
    | some v' => B.πc v (cz v')
    | none => Classical.choose (hother z cz hn v hv)
  have hcz' : ∀ v v', B.κ v = some v' → cz' v = B.πc v (cz v') := by
    intro v v' hv
    simp only [cz']
    split
    · rename_i v'' h
      rw [hv] at h
      cases h
      rfl
    · rename_i h
      rw [hv] at h
      cases h
  refine ⟨cz', (plusLab_eq_some_iff wsD hD (B.tuple z) cz').mpr fun v => ?_, hcz'⟩
  cases hv : B.κ v with
  | some v' =>
      rw [hcz' v v' hv]
      exact hread z (cz v') v v' hv (hn v')
  | none =>
      have e : cz' v = Classical.choose (hother z cz hn v hv) := by
        simp only [cz']
        split
        · rename_i v'' h
          rw [hv] at h
          cases h
        · rfl
      rw [e]
      exact Classical.choose_spec (hother z cz hn v hv)

/-- **On `Inv` of `T` the codes of `D` at a variable read off `T` are the codes of `T` there, moved by `B.πc`**,
under the labels. -/
theorem plusCodes_tuple (B : PlusTextBridge hT hD) (hlab : B.LabMaps) {words : List GroupWordNode}
    {z : plusTextTupleOf hT} (hz : plusInv (le_refl _) (plusX X R ex) wsT hT words z) {v : Fin psD.length}
    {v' : Fin psT.length} (hv : B.κ v = some v') :
    plusCodes wsD hD (B.tuple z) v = B.πc v (plusCodes wsT hT z v') := by
  obtain ⟨cz, hcz⟩ := plusLab_isSome wsT hT words hz
  obtain ⟨cz', hcz', hagree⟩ := hlab z cz hcz
  unfold plusCodes
  rw [hcz, hcz']
  exact hagree v v' hv

/-! ## The coordinates of the variables -/

/-- **The coordinates completed at the variables**: at the coordinate of a variable of `D` the coordinate of the
variable of `T` read there through `κ` (none where there is none), at every other coordinate the coordinate `c₀`. -/
def withVars (κ : Fin psD.length → Option (Fin psT.length)) (c₀ : ℕ → Option ℕ) (j' : ℕ) : Option ℕ :=
  if h : ∃ v : Fin psD.length, psD.get v = j' then (κ (Classical.choose h)).map psT.get else c₀ j'

include hD in
theorem withVars_var (κ : Fin psD.length → Option (Fin psT.length)) (c₀ : ℕ → Option ℕ) (v : Fin psD.length) :
    withVars (psT := psT) (psD := psD) κ c₀ (psD.get v) = (κ v).map psT.get := by
  unfold withVars
  have h : ∃ w : Fin psD.length, psD.get w = psD.get v := ⟨v, rfl⟩
  rw [dif_pos h, plusText_ps_get_inj hD (Classical.choose_spec h)]

theorem withVars_other (κ : Fin psD.length → Option (Fin psT.length)) (c₀ : ℕ → Option ℕ) {j' : ℕ}
    (h : ¬ ∃ v : Fin psD.length, psD.get v = j') : withVars (psT := psT) (psD := psD) κ c₀ j' = c₀ j' := by
  unfold withVars
  rw [dif_neg h]

/-- **The coordinates of the variables are carried** by the coordinates completed at the variables. -/
theorem vars_withVars (B : PlusTextBridge hT hD) {c₀ : ℕ → Option ℕ}
    (hc : B.coord = withVars (psT := psT) (psD := psD) B.κ c₀) : B.VarCoords := by
  intro v v' hv
  rw [hc, withVars_var (hD := hD), hv]
  rfl

/-- At the coordinates completed at the variables, a variable of `D` at a coordinate with a coordinate of `T` is read
off `T`. -/
theorem kappa_of_withVars (B : PlusTextBridge hT hD) {c₀ : ℕ → Option ℕ}
    (hc : B.coord = withVars (psT := psT) (psD := psD) B.κ c₀) {v : Fin psD.length} {j : ℕ}
    (h : B.coord (psD.get v) = some j) : ∃ v', B.κ v = some v' := by
  rw [hc, withVars_var (hD := hD)] at h
  cases hv : B.κ v with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v' => exact ⟨v', rfl⟩

/-! ## The forced names -/

/-- At a position of `D` read off `T`, two tuples of `T` with the same tuple of `D` have the same slot. -/
theorem eq_of_tuple_eq (B : PlusTextBridge hT hD) {z z' : plusTextTupleOf hT} (he : B.tuple z = B.tuple z')
    {k : Fin (plusTextArityOf hD)} {j : Fin (plusTextArityOf hT)} (hk : B.ι k = some j) : z j = z' j := by
  have := congrFun he k
  rw [B.tuple_of_some z hk, B.tuple_of_some z' hk] at this
  exact (B.π k).injective this

/-- **The forced names, every position of `T` read**: when every position of `T` is read at a position of `D`, a
tuple of `T` is its tuple of `D` read back. -/
theorem forced_of_surjective (B : PlusTextBridge hT hD)
    (hsurj : ∀ j : Fin (plusTextArityOf hT), ∃ k, B.ι k = some j) : B.Forced := by
  intro z z' _ _ he
  funext j
  obtain ⟨k, hk⟩ := hsurj j
  exact B.eq_of_tuple_eq he hk

/-- **The forced names, determined tuples**: when two tuples of the support of the table of `T` agreeing at the
positions read at `D` agree, a tuple of the support is determined by its tuple of `D`. -/
theorem forced_of_determined (B : PlusTextBridge hT hD)
    (hdet : ∀ z z' : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → plusLiftedTable wsT hT z' ≠ 0 →
        (∀ k j, B.ι k = some j → z j = z' j) → z = z') :
    B.Forced := by
  intro z z' hz hz' he
  exact hdet z z' hz hz' fun k j hk => B.eq_of_tuple_eq he hk

/-! ## The names of the runs and the root -/

/-- **The names of the runs at the keyed variables are carried** when `B.πc` fixes the code of `1` there: at the
coordinate of a variable both names are the code of `1`. -/
theorem names_of_fix (B : PlusTextBridge hT hD) (words : List GroupWordNode)
    (hfix : ∀ v v', B.κ v = some v' →
      B.πc v (textLabelCode (plusTDatum X R ex) 1) = textLabelCode (plusTDatum X R ex) 1) :
    B.NamesMap words := by
  intro z _ v v' hv
  rw [plusTextHidOf_var hD _ (List.get_mem psD v), plusTextHidOf_var hT _ (List.get_mem psT v'), hfix v v' hv]

/-- **The root is carried**, from the labels: at the coordinate of a variable the prescribed label of the root is the
code named there. -/
theorem root_of_lab (B : PlusTextBridge hT hD) {words : List GroupWordNode} (hlab : B.LabMaps) :
    B.RootMap words := by
  intro z hz v v' hv
  have hD1 : ∃ w : Fin psD.length, psD.get w = psD.get v := ⟨v, rfl⟩
  have hT1 : ∃ u : Fin psT.length, psT.get u = psT.get v' := ⟨v', rfl⟩
  unfold plusRootPres
  rw [dif_pos hD1, dif_pos hT1, plusText_ps_get_inj hD (Classical.choose_spec hD1),
    plusText_ps_get_inj hT (Classical.choose_spec hT1)]
  exact congrArg some (B.plusCodes_tuple hlab hz hv)

/-! ## `Inv` on the support -/

/-- **`Inv` of `D` at the tuple of every tuple of the support of the table of `T`**, from E1: the tuple of `D` lies in
the support of the table of `D`, which lies in `Inv` of `D`. -/
theorem invSupport_of_e1 (B : PlusTextBridge hT hD) {words : List GroupWordNode} (h1 : B.E1 words) :
    ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 →
      plusInv (le_refl _) (plusX X R ex) wsD hD words (B.tuple z) :=
  fun z hz => plusLiftedTable_support_inv wsD hD words _ ((h1.suppIff z).mp hz).2.2

/-- **E2 from its parts**: `Inv`, the forced names, the labels and the coordinates of the variables, when `B.πc`
fixes the code of `1` at the keyed variables. -/
theorem e2_of_parts (B : PlusTextBridge hT hD) {words : List GroupWordNode} (hinv : B.InvMaps words)
    (hforced : B.Forced) (hlab : B.LabMaps) (hvars : B.VarCoords)
    (hfix : ∀ v v', B.κ v = some v' →
      B.πc v (textLabelCode (plusTDatum X R ex) 1) = textLabelCode (plusTDatum X R ex) 1) :
    B.E2 words :=
  ⟨hinv, hforced, hlab, hvars, B.names_of_fix words hfix, B.root_of_lab hlab⟩

end PlusTextBridge

end SymPlGH.Paper.Section14Record
