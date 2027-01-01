module

public import SymPlGH.Paper.Section14PlusTextDiscRootData
public import SymPlGH.Paper.Section14PlusPartialSimBody

/-!
# The data of the root at keyed local tensors whose label is the list `1` (proof of Lemma 14.36)

A keyed pair of local tensors of the two closed texts may sit at different lifts of their nodes: the equality tensor
of two legs of a detached tree (Lemma 14.43, 'Trees') sits past the string of the tree in the expansion and past
colour wires only in the disc. Its label on the support is the list `1`, which every lift keeps. So the valuation at
the root reads both labels the same when at every keyed pair of local tensors either the two lifts agree or the label
is the list `1` on the named tuples of the two supports.

* `unmoveAt_code_one`: the list `1` moved back to the lift `1` is the list `1`;
* `rootVal_of_right'`, `keyCodesL_rootVal_right'`: the valuation at the root when keys of the second text repeat;
* `PlusRelD`, `KeyRootOK'`: the keys of `T` list its variables once each; a key of `D` repeats only where no variable of
  `T` has it and the labels of `D` there are the list `1`; a keyed pair has the same kind index or is a pair of
  corresponding readers; and at a local tensor the two lifts agree or the label is the list `1` on the supports;
* `keyBridgeL_rootData'`, `keyBridgeL_supp_rootData'`, `keyBridgeL_back_rootData'`, `keyBridgeL_pre'`,
  `keyBridgeL_e1'`: the data of the root and E1 for the bridge read through the keys;
* `plusRunBridge'_e1'`: the same for the bridge from the closed text of the expansion to the closed text of the disc of
  the root of the family with seams.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

/-! ## The valuation at the root with repeated keys of the second text -/

section GenericDup

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d}

/-- The valuation at the root at a key of the second text that is no key of the first: the label of some variable of
the second text with that key, moved back. -/
theorem rootVal_of_right' {ET ED : Expr S [] []} {psT psD : List ℕ} {kT kD : List PlusVarKey}
    {cz : Fin psT.length → Fin d} {cz' : Fin psD.length → Fin d} {w : Fin psD.length} {key : PlusVarKey}
    (hnot : ¬ ∃ w' : Fin psT.length, kT[w'.val]? = some key) (hk : kD[w.val]? = some key) :
    ∃ w0 : Fin psD.length, kD[w0.val]? = some key ∧
      rootVal Dt ET ED psT psD kT kD cz cz' key = some (Dt.unmoveAt ED (psD.get w0) (cz' w0)) := by
  have h : ∃ w' : Fin psD.length, kD[w'.val]? = some key := ⟨w, hk⟩
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold rootVal
  rw [dite_eq_right hnot, dite_eq_left h]

/-- **The codes of the valuation at the root on the second text** are its labels on the coordinates of its
variables, when at a key of both texts the two labels moved back to the lift `1` agree, and two variables of the
second text with a key of no variable of the first read the same label moved back. -/
theorem keyCodesL_rootVal_right' (hinv : Dt.OccMoveInv) {ET ED : Expr S [] []} {psT psD : List ℕ}
    {kT kD : List PlusVarKey} (cz : Fin psT.length → Fin d) (cz' : Fin psD.length → Fin d)
    (hps : ∀ a b : Fin psD.length, psD.get a = psD.get b → a = b) (hlen : psD.length ≤ kD.length)
    (hinjT : KeysInj kT psT.length)
    (hagree : ∀ (w : Fin psD.length) (w' : Fin psT.length) (key : PlusVarKey), kD[w.val]? = some key →
      kT[w'.val]? = some key → Dt.unmoveAt ET (psT.get w') (cz w') = Dt.unmoveAt ED (psD.get w) (cz' w))
    (hdup : ∀ (w w0 : Fin psD.length) (key : PlusVarKey), kD[w.val]? = some key → kD[w0.val]? = some key →
      (¬ ∃ w' : Fin psT.length, kT[w'.val]? = some key) →
        Dt.unmoveAt ED (psD.get w0) (cz' w0) = Dt.unmoveAt ED (psD.get w) (cz' w))
    {N : ℕ} (sel : Fin psD.length ↪ Fin N) (hsel : ∀ w, (sel w).val = psD.get w) :
    (letI := Dt.grp; Dt.keyCodesL 1 ED (rootVal Dt ET ED psT psD kT kD cz cz') kD psD) = selCodes sel cz' := by
  refine keyCodesL_eq_selCodes hinv ED kD cz' _ hps (fun w => ?_) sel hsel
  have hk : kD[w.val]? = some kD[w.val] := List.getElem?_eq_getElem (lt_of_lt_of_le w.isLt hlen)
  rw [hk, Option.bind_some]
  by_cases hT : ∃ w' : Fin psT.length, kT[w'.val]? = some kD[w.val]
  · obtain ⟨w', hw'⟩ := hT
    rw [rootVal_of_left hinjT hw', hagree w w' _ hk hw']
  · obtain ⟨w0, hw0, he⟩ := rootVal_of_right' (Dt := Dt) (cz := cz) (cz' := cz') hT hk
    rw [he, hdup w w0 _ hk hw0 hT]

end GenericDup

section Plus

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


/-- **The list `1` moved back to the lift `1` is the list `1`**, at every coordinate. -/
theorem unmoveAt_code_one {u v} (e : Expr (plusRD X R ex).signature u v)
    (j : ℕ) :
    (plusPTData X R ex).unmoveAt e j (textLabelCode (plusTDatum X R ex) 1) = textLabelCode (plusTDatum X R ex) 1 := by
  unfold PTData.unmoveAt
  split_ifs
  · exact plusPTData_occMove_one X R ex _
  · rfl

section Keyed

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}


/-- **The tuples of `D` where the labels of the disc are read**: the tuples of the tuples of the support of `T`, and
the tuples of the support of `D`. -/
def PlusRelD (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop) (y : plusTextTupleOf hD) :
    Prop :=
  (∃ z, plusLiftedTable wsT hT z ≠ 0 ∧ (keyBridgeL hT hD keysT keysD fill ok).tuple z = y) ∨
    plusLiftedTable wsD hD y ≠ 0

/-- **The keys of the two texts for the data of the root, at labels `1`**, for the bridge read through the keys with the
slots `fill` and the condition `ok`: the keys of `T` list its variables once each; the keys of `D` list its variables,
two variables of `D` with the same key being the same, or reading a key of no variable of `T` with the list `1` at both
on the named tuples where the labels of the disc are read (`PlusRelD`); a keyed pair has the same kind index or is a
pair of corresponding readers (`ReaderPairOK`); and at a keyed pair sitting at a local tensor, either the lifts of the
two nodes agree or the label there is the list `1` at every named tuple of the support of `T` and at every named tuple
of the support of `D`. -/
structure KeyRootOK' (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop) : Prop where
  lenT : psT.length ≤ keysT.length
  lenD : psD.length ≤ keysD.length
  injT : KeysInj keysT psT.length
  injD : ∀ a b : Fin psD.length, keysD[a.val]? = keysD[b.val]? → a = b ∨
    ((¬ ∃ w' : Fin psT.length, keysT[w'.val]? = keysD[a.val]?) ∧
      ∀ (y : plusTextTupleOf hD) (cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))),
        PlusRelD hT hD keysT keysD fill ok y → PlusNames wsD hD y cz' →
          cz' a = textLabelCode (plusTDatum X R ex) 1 ∧ cz' b = textLabelCode (plusTDatum X R ex) 1)
  pair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
    (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v'
  lift : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' → (Expr.coordCoupon ED (psD.get v)).isSome →
    coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v) = coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v') ∨
      ((∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
          plusLiftedTable wsT hT z ≠ 0 → PlusNames wsT hT z cz → cz v' = textLabelCode (plusTDatum X R ex) 1) ∧
        (∀ (y : plusTextTupleOf hD) (cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))),
          plusLiftedTable wsD hD y ≠ 0 → PlusNames wsD hD y cz' → cz' v = textLabelCode (plusTDatum X R ex) 1))

/-- The keys of the data of the root with agreeing lifts are keys at labels `1`. -/
theorem KeyRootOK.toNat (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) : KeyRootOK' hT hD keysT keysD fill ok :=
  ⟨H.lenT, H.lenD, H.injT, fun a b h => Or.inl (Fin.ext (H.injD _ _ a.isLt b.isLt h)), H.pair,
    fun v v' hv hc => Or.inl (H.lift v v' hv hc)⟩

/-- Two variables of `D` with the same key, at keys at labels `1`, read the same label moved back to the lift `1` at
a named tuple where the labels of the disc are read, when no variable of `T` has that key. -/
theorem keyRoot_dup_unmove (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) {y : plusTextTupleOf hD}
    {cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))} (hy : PlusRelD hT hD keysT keysD fill ok y)
    (hz' : PlusNames wsD hD y cz') (w w0 : Fin psD.length) (key : PlusVarKey) (hk : keysD[w.val]? = some key)
    (hk0 : keysD[w0.val]? = some key) :
    (plusPTData X R ex).unmoveAt ED (psD.get w0) (cz' w0) = (plusPTData X R ex).unmoveAt ED (psD.get w) (cz' w) := by
  rcases H.injD w w0 (hk.trans hk0.symm) with rfl | ⟨-, h⟩
  · rfl
  · obtain ⟨h1, h2⟩ := h y cz' hy hz'
    rw [h1, h2, unmoveAt_code_one, unmoveAt_code_one]

/-- **At a key of both texts the labels moved back to the lift `1` agree**, at a tuple of the support of `T` or
whose tuple lies in the support of `D`. -/
theorem keyRoot_unmove_eq' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) {z : plusTextTupleOf hT}
    {cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))}
    {cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))} (hz : PlusNames wsT hT z cz)
    (hz' : PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz')
    (hsup : plusLiftedTable wsT hT z ≠ 0 ∨ plusLiftedTable wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) ≠ 0)
    (w : Fin psD.length) (w' : Fin psT.length) (key : PlusVarKey) (hkD : keysD[w.val]? = some key)
    (hkT : keysT[w'.val]? = some key) :
    (plusPTData X R ex).unmoveAt ET (psT.get w') (cz w') = (plusPTData X R ex).unmoveAt ED (psD.get w) (cz' w) := by
  have hv := keyVarMap_of_keys H.injT hkD hkT
  have hp := H.pair w w' hv
  have heq : cz' w = cz w' := keyBridgeL_label_eq fill ok hz hz' hv hp
  have hc := coordCoupon_isSome_of_pair hp
  by_cases hcD : (Expr.coordCoupon ED (psD.get w)).isSome
  · rcases H.lift w w' hv hcD with hl | ⟨h1, h2⟩
    · rw [heq]
      unfold PTData.unmoveAt
      have hcT : (Expr.coordCoupon ET (psT.get w')).isSome := hc ▸ hcD
      rw [ite_eq_left hcT, ite_eq_left hcD]
      show (plusPTData X R ex).occMove
          ((coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get w'))⁻¹ : Equiv.Perm (ClassVariant D DL DR C)) (cz w') =
        (plusPTData X R ex).occMove
          ((coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get w))⁻¹ : Equiv.Perm (ClassVariant D DL DR C)) (cz w')
      rw [hl]
    · have h1' : cz w' = textLabelCode (plusTDatum X R ex) 1 := by
        rcases hsup with hs | hs
        · exact h1 z cz hs hz
        · rw [← heq]
          exact h2 _ cz' hs hz'
      rw [heq, h1', unmoveAt_code_one, unmoveAt_code_one]
  · rw [heq]
    unfold PTData.unmoveAt
    have hcT : ¬ (Expr.coordCoupon ET (psT.get w')).isSome := hc ▸ hcD
    rw [ite_eq_right hcT, ite_eq_right hcD]

/-- **The data of the root at a tuple** for the bridge read through the keys, at keys at labels `1`: at a tuple of `T`
naming the labels `cz` whose tuple of `D` names the labels `cz'`, lying in the support of `T` or whose tuple lies in
the support of `D`, when the valuation at the root read off them lies in `A`. -/
theorem keyBridgeL_rootData' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))}
    {z : plusTextTupleOf hT} {cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))}
    {cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))} (hz : PlusNames wsT hT z cz)
    (hz' : PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz')
    (hsup : plusLiftedTable wsT hT z ≠ 0 ∨ plusLiftedTable wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) ≠ 0)
    (hA : rootVal (plusPTData X R ex) ET ED psT psD keysT keysD cz cz' ∈ A) :
    RootData (keyBridgeL hT hD keysT keysD fill ok) A keysT keysD z :=
  ⟨cz, cz', _, hz, hz', hA,
    keyCodesL_rootVal_left plusPTData_occMoveInv cz cz' (fun _ _ h => plusText_ps_get_inj hT h) H.lenT H.injT _
      (fun w => CExpr.selectOf_apply _ _ hT w),
    keyCodesL_rootVal_right' plusPTData_occMoveInv cz cz' (fun _ _ h => plusText_ps_get_inj hD h) H.lenD H.injT
      (keyRoot_unmove_eq' fill ok H hz hz' hsup)
      (fun w w0 key hk hk0 _ => keyRoot_dup_unmove fill ok H
        (hsup.elim (fun h => Or.inl ⟨z, h, rfl⟩) Or.inr) hz' w w0 key hk hk0) _
      (fun w => CExpr.selectOf_apply _ _ hD w)⟩

/-- The labels of the tuple of `D` at a tuple of `T` naming labels, at keys at labels `1`, when the slots `fill z`
decode at the variables of `D` with no key of `T`. -/
theorem keyBridgeL_names_tuple' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok)
    (hfill : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
      PlusNames wsT hT z cz → ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
              (CExpr.selectOf (plusX X R ex) wsD hD)) (fill z) v))
    {z : plusTextTupleOf hT} {cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))}
    (hz : PlusNames wsT hT z cz) :
    ∃ cz', PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz' := by
  have hlab : (keyBridgeL hT hD keysT keysD fill ok).LabMaps :=
    PlusTextBridge.keyBridge_lab (fun v v' hv => plusVarWidth_of_pair (H.pair v v' hv))
      (fun v v' hv c b h => keyBridgeL_compat_pair hv (H.pair v v' hv) c b h) hfill
  obtain ⟨cz', hcz', -⟩ := hlab z cz ((plusLab_eq_some_iff wsT hT z cz).mpr hz)
  exact ⟨cz', (plusLab_eq_some_iff wsD hD _ cz').mp hcz'⟩

/-- **The data of the root on the support of `T`** (`hsupp` of `e1_of_rootSim`) at keys at labels `1`. -/
theorem keyBridgeL_supp_rootData' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))}
    (hok : ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → ok z)
    (hfill : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
      PlusNames wsT hT z cz → ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
              (CExpr.selectOf (plusX X R ex) wsD hD)) (fill z) v))
    (hA : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex)))
      (cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))), plusLiftedTable wsT hT z ≠ 0 →
      PlusNames wsT hT z cz → PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz' →
        rootVal (plusPTData X R ex) ET ED psT psD keysT keysD cz cz' ∈ A) :
    ∀ z, plusLiftedTable wsT hT z ≠ 0 →
      (keyBridgeL hT hD keysT keysD fill ok).ok z ∧ RootData (keyBridgeL hT hD keysT keysD fill ok) A keysT keysD z := by
  intro z hz
  obtain ⟨cz, hcz⟩ : ∃ cz, PlusNames wsT hT z cz := by
    by_contra hn
    exact hz (plusLiftedTable_eq_zero_of_not hT z hn)
  obtain ⟨cz', hcz'⟩ := keyBridgeL_names_tuple' fill ok H hfill hcz
  exact ⟨hok z hz, keyBridgeL_rootData' fill ok H hcz hcz' (Or.inl hz) (hA z cz cz' hz hcz hcz')⟩

/-- **The data of the root at the tuples of `Inv` with the forced names whose tuple lies in the support of `D`**
(`hback` of `e1_of_rootSim`) at keys at labels `1`. -/
theorem keyBridgeL_back_rootData' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) (words : List GroupWordNode)
    {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))}
    (hA : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex)))
      (cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))),
      plusInv (le_refl _) (plusX X R ex) wsT hT words z → ok z →
      plusLiftedTable wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) ≠ 0 →
      PlusNames wsT hT z cz → PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz' →
        rootVal (plusPTData X R ex) ET ED psT psD keysT keysD cz cz' ∈ A) :
    ∀ z, plusInv (le_refl _) (plusX X R ex) wsT hT words z → (keyBridgeL hT hD keysT keysD fill ok).ok z →
      plusLiftedTable wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) ≠ 0 →
        RootData (keyBridgeL hT hD keysT keysD fill ok) A keysT keysD z := by
  intro z hi hok hd
  obtain ⟨cz, hcz⟩ := plusLab_isSome wsT hT words hi
  have hn := (plusLab_eq_some_iff wsT hT z cz).mp hcz
  obtain ⟨cz', hcz'⟩ : ∃ cz', PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz' := by
    by_contra hn'
    exact hd (plusLiftedTable_eq_zero_of_not hD _ hn')
  exact keyBridgeL_rootData' fill ok H hn hcz' (Or.inr hd) (hA z cz cz' hi hok hd hn hcz')

/-- Two variables of `D` reading the same variable of `T` are the same, at keys at labels `1`. -/
theorem keyVarMap_inj' {fill : plusTextTupleOf hT → plusTextTupleOf hD} {ok : plusTextTupleOf hT → Prop}
    (H : KeyRootOK' hT hD keysT keysD fill ok) {v w : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v') (hw : keyVarMap (psT := psT) keysT keysD w = some v') :
    v = w := by
  obtain ⟨k1, h1D, h1T⟩ := keyVarMap_key H.lenT hv
  obtain ⟨k2, h2D, h2T⟩ := keyVarMap_key H.lenT hw
  rw [h1T] at h2T
  cases h2T
  rcases H.injD v w (h1D.trans h2D.symm) with h | ⟨hn, -⟩
  · exact h
  · exact absurd ⟨_, h1T.trans h1D.symm⟩ hn

/-- **At a position of `D` read off `T`, the tuple of `D` of the tuple read back is the given tuple.** -/
theorem keyBridgeL_tuple_keyPull' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) (y : plusTextTupleOf hD) (rest : plusTextTupleOf hT)
    {k : Fin (plusTextArityOf hD)} {j : Fin (plusTextArityOf hT)}
    (hk : (keyBridgeL hT hD keysT keysD fill ok).ι k = some j) :
    (keyBridgeL hT hD keysT keysD fill ok).tuple (keyPull hT hD keysT keysD y rest) k = y k := by
  rw [keyBridgeL_tuple_reader hT hD keysT keysD fill ok _ hk]
  obtain ⟨⟨v, i⟩, rfl⟩ : ∃ p, finSigmaFinEquiv p = k := ⟨finSigmaFinEquiv.symm k, Equiv.apply_symm_apply _ _⟩
  change keyPosMap hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩) = some j at hk
  cases hv : keyVarMap (psT := psT) keysT keysD v with
  | none => rw [keyPosMap_of_none hv i] at hk; cases hk
  | some v' =>
    by_cases hi : i.val < plusVarWidth hT v'
    · rw [keyPosMap_of_var hv i hi] at hk
      cases hk
      unfold keyPull
      have e : (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨v', ⟨i.val, hi⟩⟩ :
          Σ j, Fin (plusVarWidth hT j)))) = ⟨v', ⟨i.val, hi⟩⟩ := Equiv.symm_apply_apply _ _
      have hex : ∃ w : Fin psD.length, keyVarMap (psT := psT) keysT keysD w =
          some (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨v', ⟨i.val, hi⟩⟩ : Σ j, Fin (plusVarWidth hT j)))).1 ∧
          (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨v', ⟨i.val, hi⟩⟩ :
            Σ j, Fin (plusVarWidth hT j)))).2.val < plusVarWidth hD w := by
        rw [e]
        exact ⟨v, hv, i.isLt⟩
      rw [dite_eq_left hex]
      have key : ∀ (w : Fin psD.length) (m : ℕ) (hw : m < plusVarWidth hD w), w = v → m = i.val →
          (keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨w, ⟨m, hw⟩⟩))⁻¹
            (y (finSigmaFinEquiv ⟨w, ⟨m, hw⟩⟩)) =
          (keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩))⁻¹ (y (finSigmaFinEquiv ⟨v, i⟩)) := by
        rintro w m hw rfl rfl
        rfl
      have hc1 : keyVarMap (psT := psT) keysT keysD hex.choose = some v' :=
        hex.choose_spec.1.trans (congrArg (fun p : (Σ j, Fin (plusVarWidth hT j)) => some p.1) e)
      rw [key _ _ _ (keyVarMap_inj' H hc1 hv) (by rw [e])]
      exact Equiv.apply_symm_apply _ _
    · exfalso
      unfold keyPosMap at hk
      have e : (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨v, i⟩ : Σ j, Fin (plusVarWidth hD j)))) = ⟨v, i⟩ :=
        Equiv.symm_apply_apply _ _
      rw [e] at hk
      dsimp only at hk
      rw [hv] at hk
      dsimp only at hk
      rw [dite_eq_right hi] at hk
      cases hk

/-- **Every tuple of the support of `D` is the tuple of a tuple of `Inv` with the forced names** (`hpre` of
`e1_of_rootSim`) for the bridge read through the keys, when every tuple of the support of `D` read back, with suitable
slots at the positions of `T` that `D` does not read, lies in `Inv`, carries the forced names, and gives the tuple of
`D` at the positions of `D` that read no position of `T` through `fill`. -/
theorem keyBridgeL_pre' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) (words : List GroupWordNode)
    (hrest : ∀ y : plusTextTupleOf hD, plusLiftedTable wsD hD y ≠ 0 → ∃ rest : plusTextTupleOf hT,
      plusInv (le_refl _) (plusX X R ex) wsT hT words (keyPull hT hD keysT keysD y rest) ∧
        ok (keyPull hT hD keysT keysD y rest) ∧
        ∀ k, (keyBridgeL hT hD keysT keysD fill ok).ι k = none → fill (keyPull hT hD keysT keysD y rest) k = y k) :
    ∀ y, plusLiftedTable wsD hD y ≠ 0 → ∃ z, plusInv (le_refl _) (plusX X R ex) wsT hT words z ∧
      (keyBridgeL hT hD keysT keysD fill ok).ok z ∧ y = (keyBridgeL hT hD keysT keysD fill ok).tuple z := by
  intro y hy
  obtain ⟨rest, hi, hok, hf⟩ := hrest y hy
  refine ⟨keyPull hT hD keysT keysD y rest, hi, hok, funext fun k => ?_⟩
  cases hk : (keyBridgeL hT hD keysT keysD fill ok).ι k with
  | none => rw [PlusTextBridge.tuple_of_none _ _ hk]; exact (hf k hk).symm
  | some j => rw [keyBridgeL_tuple_keyPull' fill ok H y rest hk]

/-- **E1 for the bridge read through the keys from the root clause of the simulation**, with the keys of the data of
the root, the forced names on the support, the slots `fill z` at the variables of `D` with no key of `T`, the
valuations at the root in `A`, and the tuples of the support of `D` read back. -/
theorem keyBridgeL_e1' (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (H : KeyRootOK' hT hD keysT keysD fill ok) (words : List GroupWordNode)
    {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))}
    (hsim : RootSim A keysT keysD ET ED psT psD)
    (hok : ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → ok z)
    (hfill : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
      PlusNames wsT hT z cz → ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
              (CExpr.selectOf (plusX X R ex) wsD hD)) (fill z) v))
    (hA : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex)))
      (cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))),
      PlusNames wsT hT z cz → PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz' →
        rootVal (plusPTData X R ex) ET ED psT psD keysT keysD cz cz' ∈ A)
    (hrest : ∀ y : plusTextTupleOf hD, plusLiftedTable wsD hD y ≠ 0 → ∃ rest : plusTextTupleOf hT,
      plusInv (le_refl _) (plusX X R ex) wsT hT words (keyPull hT hD keysT keysD y rest) ∧
        ok (keyPull hT hD keysT keysD y rest) ∧
        ∀ k, (keyBridgeL hT hD keysT keysD fill ok).ι k = none → fill (keyPull hT hD keysT keysD y rest) k = y k) :
    (keyBridgeL hT hD keysT keysD fill ok).E1 words :=
  e1_of_rootSim _ words hsim
    (keyBridgeL_supp_rootData' fill ok H hok hfill fun z cz cz' _ => hA z cz cz')
    (keyBridgeL_back_rootData' fill ok H words fun z cz cz' _ _ _ => hA z cz cz')
    (keyBridgeL_pre' fill ok H words hrest)


end Keyed

end Plus

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- **E1 for the bridge from the closed text of the expansion to the closed text of the disc of the root of the family
with seams**, from the root clause of the simulation (`RootSim`), the keys of the data of the root (`KeyRootOK'`), the
forced names on the support, the slots `fill z` at the variables of the disc with no key of the expansion, the
valuations at the root in `A`, and the tuples of the support of the disc read back. -/
theorem plusRunBridge'_e1' (cands : Bool → List Letter) (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop) (words : List GroupWordNode) (H : KeyRootOK' t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) fill ok)
    {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))}
    (hsim : RootSim A (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) t.E tD.E t.ps tD.ps)
    (hok : ∀ z : plusTextTupleOf t.hE, plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 → ok z)
    (hfill : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) v = none →
        ∃ c, (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (hA : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
      (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) t.hE z cz →
      PlusNames (runWs X Cp r) tD.hE ((plusRunBridge' cands rotT rotD root t tD fill ok).tuple z) cz' →
        rootVal (plusPTData X (routeTyping X) (concExtra X)) t.E tD.E t.ps tD.ps (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) cz cz' ∈ A)
    (hrest : ∀ y : plusTextTupleOf tD.hE, plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 →
      ∃ rest : plusTextTupleOf t.hE,
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words
          (keyPull t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) y rest) ∧
        ok (keyPull t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) y rest) ∧
        ∀ k, (plusRunBridge' cands rotT rotD root t tD fill ok).ι k = none →
          fill (keyPull t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) y rest) k = y k) :
    (plusRunBridge' cands rotT rotD root t tD fill ok).E1 words :=
  keyBridgeL_e1' fill ok H words hsim hok hfill hA hrest

end Run

end SymPlGH.Paper.Section14Record
