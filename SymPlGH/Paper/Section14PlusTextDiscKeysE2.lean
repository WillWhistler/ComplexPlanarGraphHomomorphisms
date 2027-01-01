module

public import SymPlGH.Paper.Section14PlusTextDiscKeys
public import SymPlGH.Paper.Section14PlusTextDiscBridgeE2
public import SymPlGH.Even.Direct.Route.RouteVisitPositions

/-!
# The bridge read through the keys: the labels, the coordinates and the root (Lemma 14.36)

For the bridge `keyBridge` read through the keys of the variables of two closed texts:

* `keyPosMap_of_var`, `keyBridge_tuple_blocks`: at a variable of `D` with the key of a variable of `T` of the same
  width, the block of `B.tuple z` is the block of `z` at that variable; `keyBridge_tuple_blocks_none`: at a variable
  of `D` with no such key, the block of the slots `fill z`;
* `keyBridge_vars`: **the coordinates of the variables** are carried;
* `keyBridge_lab`: **the labels** are carried when variables with the same key have the same kind at the lifts and the
  block of `fill z` at every other variable of `D` decodes to a code whenever `z` names labels;
* `keyBridge_names`: **the names of the runs** are carried when `permC` fixes the code of `1`;
* `keyBridge_root`: **the root** from the labels; `keyCompat_of_kind`: at an untwisted keyed pair with the same kind
  the blocks and codes move together;
* `keyVarMap_width`, `keyBridge_eq_of_tuple`: a tuple of `T` is determined by its tuple of `D` and its blocks at the
  variables of `T` with no key of `D`; `keyBridge_forced_support`: on the support of the table of `T`, when the blocks
  there at the variables with no key of `D` are determined by the others; `keyBridge_forced_of_named`: the same from
  the names forced by the run;
* `keyBridge_e2`: E2 from `Inv` and the forced names.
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
  {keysT keysD : List PlusVarKey} {fill : plusTextTupleOf hT → plusTextTupleOf hD}
  {named : plusTextTupleOf hT → Prop}
  {perm : Fin (plusTextArityOf hD) → Equiv.Perm (Fin (plusTDatum X R ex).slotWidth)}
  {permC : Fin psD.length → Equiv.Perm (Fin (textLabelCount (plusTDatum X R ex)))}

/-- The kind at the lifts of a variable of a closed text is its kind at its coordinate. -/
theorem plusText_liftKindAt_select {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (v : Fin ps.length) :
    (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE v) = (𝐓𝐋𝐔).kindAt 1 E (ps.get v) := by
  rw [← CExpr.selectOf_apply (plusX X R ex) ws hE v]
  exact (kindAt_val_eq_liftKindAt (𝐓𝐋𝐔) 1 E _).symm

/-- Blocks of equal kinds with the same slots decode to the same codes. -/
theorem kindBlocks_congr_of_eq {κ₁ κ₂ : Fin ((plusTDatum X R ex).letters + 1)} (hκ : κ₁ = κ₂)
    {b₁ : Fin ((𝐂𝐋).kindWidth κ₁) → Fin (plusTDatum X R ex).slotWidth}
    {b₂ : Fin ((𝐂𝐋).kindWidth κ₂) → Fin (plusTDatum X R ex).slotWidth}
    (hb : ∀ i : Fin ((𝐂𝐋).kindWidth κ₁), b₁ i = b₂ (Fin.cast (by rw [hκ]) i))
    {c : Fin (textLabelCount (plusTDatum X R ex))}
    (h : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex)) κ₂ c = some b₂) :
    (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex)) κ₁ c = some b₁ := by
  subst hκ
  have : b₁ = b₂ := funext fun i => hb i
  rw [this]
  exact h

/-- **The position of `T` read at a position of `D` in the block of a variable with a key of `T`**: the same offset in
the block of the variable of `T`, when it lies in that block. -/
theorem keyPosMap_of_var {v : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v') (i : Fin (plusVarWidth hD v))
    (hi : i.val < plusVarWidth hT v') :
    keyPosMap hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩) = some (finSigmaFinEquiv ⟨v', ⟨i.val, hi⟩⟩) := by
  unfold keyPosMap
  simp only [Equiv.symm_apply_apply]
  split
  · rename_i w h
    rw [hv] at h
    cases h
    have e : (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨v, i⟩ : Σ j, Fin (plusVarWidth hD j)))).2.val = i.val :=
      congrArg (fun p : (Σ j, Fin (plusVarWidth hD j)) => p.2.val) (Equiv.symm_apply_apply _ _)
    rw [dif_pos (by rw [e]; exact hi)]
    simp only [e]
  · rename_i h
    rw [hv] at h
    cases h

/-- **No position of `T` is read in the block of a variable of `D` with no key of `T`.** -/
theorem keyPosMap_of_none {v : Fin psD.length} (hv : keyVarMap (psT := psT) keysT keysD v = none)
    (i : Fin (plusVarWidth hD v)) : keyPosMap hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩) = none := by
  unfold keyPosMap
  simp only [Equiv.symm_apply_apply]
  split
  · rename_i w h
    rw [hv] at h
    cases h
  · rfl

/-- **The variable of `T` with the key of a variable of `D` carries that key**, when the keys of `T` list at least
its variables. -/
theorem keyVarMap_key (hlen : psT.length ≤ keysT.length) {v : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v') :
    ∃ k, keysD[v.val]? = some k ∧ keysT[v'.val]? = some k := by
  unfold keyVarMap at hv
  split at hv
  · rename_i k hk
    split_ifs at hv with h
    cases hv
    have hlt : keysT.idxOf k < keysT.length := lt_of_lt_of_le h hlen
    exact ⟨k, hk, by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]⟩
  · cases hv

/-- **Variables with the same key have the same kind**, when a key fixes the kind of its variable in both texts. -/
theorem keyVarMap_kind (hlen : psT.length ≤ keysT.length) {kindOf : PlusVarKey → LabShape (plusTDatum X R ex).letters}
    (hkT : ∀ (v : Fin psT.length) k, keysT[v.val]? = some k → (𝐓𝐋𝐔).kindAt 1 ET (psT.get v) = kindOf k)
    (hkD : ∀ (v : Fin psD.length) k, keysD[v.val]? = some k → (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = kindOf k) :
    ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = (𝐓𝐋𝐔).kindAt 1 ET (psT.get v') := by
  intro v v' hv
  obtain ⟨k, hD', hT'⟩ := keyVarMap_key hlen hv
  rw [hkD v k hD', hkT v' k hT']

namespace PlusTextBridge

/-- **The block of the tuple of `D` at a variable with a key of `T`** is the block of `z` at the variable of `T`,
moved by `perm`, when the widths agree. -/
theorem keyBridge_tuple_blocks (z : plusTextTupleOf hT) {v : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v') (hw : plusVarWidth hD v = plusVarWidth hT v')
    (i : Fin (plusVarWidth hD v)) :
    (keyBridge hT hD keysT keysD perm permC fill named).tuple z (finSigmaFinEquiv ⟨v, i⟩) =
      perm (finSigmaFinEquiv ⟨v, i⟩) (z (finSigmaFinEquiv ⟨v', Fin.cast hw i⟩)) :=
  (keyBridge hT hD keysT keysD perm permC fill named).tuple_of_some z (keyPosMap_of_var hv i (hw ▸ i.isLt))

/-- **The block of the tuple of `D` at a variable with no key of `T`** is the block of the slots `fill z`. -/
theorem keyBridge_tuple_blocks_none (z : plusTextTupleOf hT) {v : Fin psD.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = none) (i : Fin (plusVarWidth hD v)) :
    (keyBridge hT hD keysT keysD perm permC fill named).tuple z (finSigmaFinEquiv ⟨v, i⟩) =
      fill z (finSigmaFinEquiv ⟨v, i⟩) :=
  (keyBridge hT hD keysT keysD perm permC fill named).tuple_of_none z (keyPosMap_of_none hv i)

/-- The coordinates of the bridge read through the keys are the coordinates completed at the variables. -/
theorem keyBridge_coord :
    (keyBridge hT hD keysT keysD perm permC fill named).coord =
      withVars (psT := psT) (psD := psD) (keyBridge hT hD keysT keysD perm permC fill named).κ (fun _ => none) := rfl

/-- **The coordinates of the variables are carried** by the bridge read through the keys. -/
theorem keyBridge_vars : (keyBridge hT hD keysT keysD perm permC fill named).VarCoords :=
  (keyBridge hT hD keysT keysD perm permC fill named).vars_withVars keyBridge_coord

/-- **The names of the runs are carried by the bridge read through the keys**, when `permC` fixes the code of `1` at
the keyed variables. -/
theorem keyBridge_names (words : List GroupWordNode)
    (hfix : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      permC v (textLabelCode (plusTDatum X R ex) 1) = textLabelCode (plusTDatum X R ex) 1) :
    (keyBridge hT hD keysT keysD perm permC fill named).NamesMap words :=
  (keyBridge hT hD keysT keysD perm permC fill named).names_of_fix words hfix

/-- **Variables with the same key have the same width**, when they have the same kind. -/
theorem keyVarMap_width
    (hkind : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = (𝐓𝐋𝐔).kindAt 1 ET (psT.get v'))
    {v : Fin psD.length} {v' : Fin psT.length} (hv : keyVarMap (psT := psT) keysT keysD v = some v') :
    plusVarWidth hD v = plusVarWidth hT v' := by
  change (𝐂𝐋).kindWidth _ = (𝐂𝐋).kindWidth _
  rw [plusText_liftKindAt_select, plusText_liftKindAt_select, hkind v v' hv]

/-- **A tuple of `T` is determined by its tuple of `D` and its blocks at the variables of `T` with no key of `D`**,
when variables with the same key have the same width. -/
theorem keyBridge_eq_of_tuple
    (hwidth : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' → plusVarWidth hD v = plusVarWidth hT v')
    {z z' : plusTextTupleOf hT}
    (he : (keyBridge hT hD keysT keysD perm permC fill named).tuple z =
      (keyBridge hT hD keysT keysD perm permC fill named).tuple z')
    (hrest : ∀ v' : Fin psT.length, (∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v ≠ some v') →
      ∀ i : Fin (plusVarWidth hT v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) :
    z = z' := by
  funext j
  obtain ⟨⟨v', i⟩, rfl⟩ : ∃ p, finSigmaFinEquiv p = j := ⟨finSigmaFinEquiv.symm j, Equiv.apply_symm_apply _ _⟩
  by_cases hk : ∃ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = some v'
  · obtain ⟨v, hv⟩ := hk
    have hw := hwidth v v' hv
    have h1 := congrFun he (finSigmaFinEquiv ⟨v, Fin.cast hw.symm i⟩)
    rw [keyBridge_tuple_blocks z hv hw, keyBridge_tuple_blocks z' hv hw] at h1
    exact (perm _).injective h1
  · exact hrest v' (fun v hv => hk ⟨v, hv⟩) i

/-- **The forced names on the support**: if on the support of the table of `T` the blocks at the variables of `T` with
no key of `D` are determined by the blocks at the variables with a key, then on the support a tuple of `T` is
determined by its tuple of `D`. -/
theorem keyBridge_forced_support
    (hwidth : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' → plusVarWidth hD v = plusVarWidth hT v')
    (hdet : ∀ z z' : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → plusLiftedTable wsT hT z' ≠ 0 →
      (∀ (v : Fin psD.length) (v' : Fin psT.length), keyVarMap (psT := psT) keysT keysD v = some v' →
        ∀ i : Fin (plusVarWidth hT v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) →
      ∀ v' : Fin psT.length, (∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v ≠ some v') →
        ∀ i : Fin (plusVarWidth hT v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) :
    (keyBridge hT hD keysT keysD perm permC fill named).Forced := by
  intro z z' hz hz' he
  refine keyBridge_eq_of_tuple hwidth he (hdet z z' hz hz' fun v v' hv i => ?_)
  have hw := hwidth v v' hv
  have h1 := congrFun he (finSigmaFinEquiv ⟨v, Fin.cast hw.symm i⟩)
  rw [keyBridge_tuple_blocks z hv hw, keyBridge_tuple_blocks z' hv hw] at h1
  exact (perm _).injective h1

/-- **The forced names from the names forced by the run**: if every tuple of the support of the table of `T` carries
the forced names (`named`), and two tuples carrying them that agree at the variables of `T` with a key of `D` agree at
the other variables, then on the support a tuple of `T` is determined by its tuple of `D`. -/
theorem keyBridge_forced_of_named
    (hwidth : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' → plusVarWidth hD v = plusVarWidth hT v')
    (hsupp : ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → named z)
    (hdet : ∀ z z' : plusTextTupleOf hT, named z → named z' →
      (∀ (v : Fin psD.length) (v' : Fin psT.length), keyVarMap (psT := psT) keysT keysD v = some v' →
        ∀ i : Fin (plusVarWidth hT v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) →
      ∀ v' : Fin psT.length, (∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v ≠ some v') →
        ∀ i : Fin (plusVarWidth hT v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) :
    (keyBridge hT hD keysT keysD perm permC fill named).Forced :=
  keyBridge_forced_support hwidth fun z z' hz hz' => hdet z z' (hsupp z hz) (hsupp z' hz')

/-- **The labels are carried by the bridge read through the keys**, when at the keyed variables `perm` and `permC`
move the blocks and their codes together (`hcompat`) and the block of `fill z` at every variable of `D` with no key of
`T` decodes to a code whenever `z` names labels. -/
theorem keyBridge_lab
    (hwidth : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' → plusVarWidth hD v = plusVarWidth hT v')
    (hcompat : ∀ (v : Fin psD.length) (v' : Fin psT.length) (hv : keyVarMap (psT := psT) keysT keysD v = some v')
      (c : Fin (textLabelCount (plusTDatum X R ex)))
      (b : Fin (plusVarWidth hT v') → Fin (plusTDatum X R ex).slotWidth),
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c = some b →
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (permC v c) =
          some (fun i => perm (finSigmaFinEquiv ⟨v, i⟩) (b (Fin.cast (hwidth v v' hv) i))))
    (hfill : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
      PlusNames wsT hT z cz → ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
              (CExpr.selectOf (plusX X R ex) wsD hD)) (fill z) v)) :
    (keyBridge hT hD keysT keysD perm permC fill named).LabMaps := by
  refine (keyBridge hT hD keysT keysD perm permC fill named).lab_of_blocks ?_ ?_
  · intro z c v v' hv h
    refine (hcompat v v' hv c _ h).trans (congrArg some (funext fun i => ?_))
    exact (keyBridge_tuple_blocks z hv (hwidth v v' hv) i).symm
  · intro z cz hn v hv
    obtain ⟨c, hc⟩ := hfill z cz hn v hv
    refine ⟨c, ?_⟩
    rw [hc]
    congr 1
    funext i
    exact (keyBridge_tuple_blocks_none z hv i).symm

/-- **At a keyed pair with the same kind where `perm` and `permC` are the identity, the blocks and codes move
together.** -/
theorem keyCompat_of_kind {v : Fin psD.length} {v' : Fin psT.length}
    (hk : (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = (𝐓𝐋𝐔).kindAt 1 ET (psT.get v'))
    (hw : plusVarWidth hD v = plusVarWidth hT v')
    (hp : ∀ i, perm (finSigmaFinEquiv ⟨v, i⟩) = 1) (hpc : permC v = 1)
    (c : Fin (textLabelCount (plusTDatum X R ex)))
    (b : Fin (plusVarWidth hT v') → Fin (plusTDatum X R ex).slotWidth)
    (h : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c = some b) :
    (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (permC v c) =
      some (fun i => perm (finSigmaFinEquiv ⟨v, i⟩) (b (Fin.cast hw i))) := by
  have hκ : ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex =
      ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex := by
    rw [plusText_liftKindAt_select, plusText_liftKindAt_select, hk]
  rw [hpc]
  refine kindBlocks_congr_of_eq hκ (fun i => ?_) h
  exact (congrArg (fun f : Equiv.Perm (Fin (plusTDatum X R ex).slotWidth) => f (b (Fin.cast hw i))) (hp i)).trans rfl

/-- **The root is carried by the bridge read through the keys**, from the labels. -/
theorem keyBridge_root {words : List GroupWordNode}
    (hlab : (keyBridge hT hD keysT keysD perm permC fill named).LabMaps) :
    (keyBridge hT hD keysT keysD perm permC fill named).RootMap words :=
  (keyBridge hT hD keysT keysD perm permC fill named).root_of_lab hlab

/-- **E2 for the bridge read through the keys** from `Inv` and the forced names, when variables with the same key have
the same width, `perm` and `permC` move the blocks and their codes together, `permC` fixes the code of `1` at the
keyed variables, and the slots `fill z` decode at the variables of `D` with no key of `T`. -/
theorem keyBridge_e2 {words : List GroupWordNode}
    (hinv : (keyBridge hT hD keysT keysD perm permC fill named).InvMaps words)
    (hforced : (keyBridge hT hD keysT keysD perm permC fill named).Forced)
    (hwidth : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' → plusVarWidth hD v = plusVarWidth hT v')
    (hcompat : ∀ (v : Fin psD.length) (v' : Fin psT.length) (hv : keyVarMap (psT := psT) keysT keysD v = some v')
      (c : Fin (textLabelCount (plusTDatum X R ex)))
      (b : Fin (plusVarWidth hT v') → Fin (plusTDatum X R ex).slotWidth),
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c = some b →
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (permC v c) =
          some (fun i => perm (finSigmaFinEquiv ⟨v, i⟩) (b (Fin.cast (hwidth v v' hv) i))))
    (hfill : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
      PlusNames wsT hT z cz → ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
              (CExpr.selectOf (plusX X R ex) wsD hD)) (fill z) v))
    (hfix : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      permC v (textLabelCode (plusTDatum X R ex) 1) = textLabelCode (plusTDatum X R ex) 1) :
    (keyBridge hT hD keysT keysD perm permC fill named).E2 words :=
  ⟨hinv, hforced, keyBridge_lab hwidth hcompat hfill, keyBridge_vars, keyBridge_names words hfix,
    keyBridge_root (keyBridge_lab hwidth hcompat hfill)⟩

end PlusTextBridge

end SymPlGH.Paper.Section14Record
