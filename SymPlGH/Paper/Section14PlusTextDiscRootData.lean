module

public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Paper.Section14PlusTextDiscLiftsE2

/-!
# The data of the root for the bridge read through the keys (proof of Lemma 14.36)

The comparison at the root (`RootData`, `e1_of_rootSim`) needs, at a tuple of `T` naming the labels `cz` whose tuple
of `D` names the labels `cz'`, a valuation of the keys reading both families at the root lift. It is the valuation at
the lift `1`: at the key of a variable, its label moved back from the lift of its node at an occurrence.

* `PTData.unmoveAt`, `PTData.OccMoveInv`, `plusPTData_occMoveInv`: the code at the lift `1` of a code read at a
  coordinate; the lifts of the expansion move the codes of the lists invertibly;
* `rootVal`, `keyCodesL_rootVal_left`, `keyCodesL_rootVal_right`: **the valuation of the keys at the root** read off
  the labels of the two texts, whose codes at the root lift are those labels on the coordinates of the variables;
* `KeyRootOK`: the keys list the variables once each, and a keyed pair has the same kind index or is a pair of
  corresponding readers, at the same lift of its node when it sits at a coupon;
* `keyBridgeL_label_eq`, `keyBridgeL_rootData`: at a keyed pair the labels agree; **the data of the root** at a tuple
  for the bridge read through the keys with the permutations of the lifts;
* `keyBridgeL_supp_rootData`, `keyBridgeL_back_rootData`, `keyPull`, `keyBridgeL_pre`: the three data hypotheses of
  `e1_of_rootSim`; `keyBridgeL_e1`: E1 from the root clause of the simulation;
* `plusRunBridge'_rootData`, `plusRunBridge'_e1`: the same for the bridge from the closed text of the expansion to the
  closed text of the disc of the root of the family with seams.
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

/-! ## The valuation at the root -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d)

/-- **The code at the lift `1` of a code read at the coordinate `j`**: at an occurrence moved back from the lift of its
node (at the root lift `1`), at a reader as it is. -/
def PTData.unmoveAt {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) (x : Fin d) : Fin d :=
  letI := Dt.grp
  if (Expr.coordCoupon e j).isSome then Dt.occMove (coordLift Dt.σ 1 e j)⁻¹ x else x

/-- **The lifts move the codes invertibly**: the move by `l` undoes the move by `l⁻¹`. -/
def PTData.OccMoveInv : Prop :=
  letI := Dt.grp
  ∀ (l : Dt.H) (x : Fin d), Dt.occMove l (Dt.occMove l⁻¹ x) = x

/-- **A list of keys names the first `m` variables once each.** -/
def KeysInj (ks : List PlusVarKey) (m : ℕ) : Prop :=
  ∀ a b : ℕ, a < m → b < m → ks[a]? = ks[b]? → a = b

/-- **The valuation of the keys at the root** read off the labels `cz` of a text with the keys `kT` at the coordinates
`psT` and the labels `cz'` of a text with the keys `kD` at the coordinates `psD`: at the key of a variable of the first
text its label moved back to the lift `1`, else at the key of a variable of the second its label moved back, else
nothing. -/
def rootVal (ET ED : Expr S [] []) (psT psD : List ℕ) (kT kD : List PlusVarKey) (cz : Fin psT.length → Fin d)
    (cz' : Fin psD.length → Fin d) : PlusVarKey → Option (Fin d) := fun key =>
  if h : ∃ v : Fin psT.length, kT[v.val]? = some key then some (Dt.unmoveAt ET (psT.get h.choose) (cz h.choose))
  else if h' : ∃ v : Fin psD.length, kD[v.val]? = some key then
    some (Dt.unmoveAt ED (psD.get h'.choose) (cz' h'.choose))
  else none

variable {Dt}

theorem occMove_unmoveAt (hinv : Dt.OccMoveInv) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) (x : Fin d) :
    (letI := Dt.grp
     if (Expr.coordCoupon e j).isSome then Dt.occMove (coordLift Dt.σ 1 e j) (Dt.unmoveAt e j x)
      else Dt.unmoveAt e j x) = x := by
  unfold PTData.unmoveAt
  split_ifs
  · exact hinv _ x
  · rfl

/-- **The codes at the root lift of a valuation reading the codes `c` moved back**: when at every variable the key
carries the code of the variable moved back to the lift `1`, the codes of the valuation at the root lift are the codes
`c` on the coordinates of the variables. -/
theorem keyCodesL_eq_selCodes (hinv : Dt.OccMoveInv) (e : Expr S [] []) {ps : List ℕ} (ks : List PlusVarKey)
    (c : Fin ps.length → Fin d) (α : PlusVarKey → Option (Fin d))
    (hps : ∀ a b : Fin ps.length, ps.get a = ps.get b → a = b)
    (hα : ∀ w : Fin ps.length, (ks[w.val]?).bind α = some (Dt.unmoveAt e (ps.get w) (c w)))
    {N : ℕ} (sel : Fin ps.length ↪ Fin N) (hsel : ∀ w, (sel w).val = ps.get w) :
    (letI := Dt.grp; Dt.keyCodesL 1 e α ks ps) = selCodes sel c := by
  funext j
  unfold PTData.keyCodesL selCodes
  by_cases h1 : ∃ m : ℕ, ps[m]? = some j
  · rw [dite_eq_left h1]
    obtain ⟨hm, hmj⟩ := List.getElem?_eq_some_iff.mp h1.choose_spec
    have hj : ps.get ⟨h1.choose, hm⟩ = j := hmj
    have h2 : ∃ i, (sel i).val = j := ⟨⟨h1.choose, hm⟩, (hsel _).trans hmj⟩
    rw [dite_eq_left h2]
    have hi : h2.choose = ⟨h1.choose, hm⟩ := hps _ _ (((hsel _).symm.trans h2.choose_spec).trans hj.symm)
    rw [hi, hα ⟨h1.choose, hm⟩, Option.map_some]
    refine congrArg some ?_
    have := occMove_unmoveAt hinv e (ps.get ⟨h1.choose, hm⟩) (c ⟨h1.choose, hm⟩)
    revert this
    generalize ps.get ⟨h1.choose, hm⟩ = j' at hj ⊢
    subst hj
    exact fun h => h
  · have h2 : ¬ ∃ i, (sel i).val = j := by
      rintro ⟨i, hi⟩
      exact h1 ⟨i.val, by rw [← hi, hsel i]; exact (List.getElem?_eq_getElem i.isLt)⟩
    rw [dite_eq_right h1, dite_eq_right h2]

/-- The valuation at the root at the key of a variable of the first text. -/
theorem rootVal_of_left {ET ED : Expr S [] []} {psT psD : List ℕ} {kT kD : List PlusVarKey}
    {cz : Fin psT.length → Fin d} {cz' : Fin psD.length → Fin d} (hinj : KeysInj kT psT.length)
    {w : Fin psT.length} {key : PlusVarKey} (hk : kT[w.val]? = some key) :
    rootVal Dt ET ED psT psD kT kD cz cz' key = some (Dt.unmoveAt ET (psT.get w) (cz w)) := by
  have h : ∃ w' : Fin psT.length, kT[w'.val]? = some key := ⟨w, hk⟩
  unfold rootVal
  rw [dite_eq_left h]
  have e : h.choose = w := Fin.ext (hinj _ _ h.choose.isLt w.isLt (h.choose_spec.trans hk.symm))
  rw [e]

/-- The valuation at the root at the key of a variable of the second text that is no key of the first. -/
theorem rootVal_of_right {ET ED : Expr S [] []} {psT psD : List ℕ} {kT kD : List PlusVarKey}
    {cz : Fin psT.length → Fin d} {cz' : Fin psD.length → Fin d} (hinj : KeysInj kD psD.length)
    {w : Fin psD.length} {key : PlusVarKey} (hnot : ¬ ∃ w' : Fin psT.length, kT[w'.val]? = some key)
    (hk : kD[w.val]? = some key) :
    rootVal Dt ET ED psT psD kT kD cz cz' key = some (Dt.unmoveAt ED (psD.get w) (cz' w)) := by
  have h : ∃ w' : Fin psD.length, kD[w'.val]? = some key := ⟨w, hk⟩
  unfold rootVal
  rw [dite_eq_right hnot, dite_eq_left h]
  have e : h.choose = w := Fin.ext (hinj _ _ h.choose.isLt w.isLt (h.choose_spec.trans hk.symm))
  rw [e]

/-- **The codes of the valuation at the root on the first text** are its labels on the coordinates of its
variables. -/
theorem keyCodesL_rootVal_left (hinv : Dt.OccMoveInv) {ET ED : Expr S [] []} {psT psD : List ℕ}
    {kT kD : List PlusVarKey} (cz : Fin psT.length → Fin d) (cz' : Fin psD.length → Fin d)
    (hps : ∀ a b : Fin psT.length, psT.get a = psT.get b → a = b) (hlen : psT.length ≤ kT.length)
    (hinj : KeysInj kT psT.length) {N : ℕ} (sel : Fin psT.length ↪ Fin N) (hsel : ∀ w, (sel w).val = psT.get w) :
    (letI := Dt.grp; Dt.keyCodesL 1 ET (rootVal Dt ET ED psT psD kT kD cz cz') kT psT) = selCodes sel cz := by
  refine keyCodesL_eq_selCodes hinv ET kT cz _ hps (fun w => ?_) sel hsel
  have hk : kT[w.val]? = some kT[w.val] := List.getElem?_eq_getElem (lt_of_lt_of_le w.isLt hlen)
  rw [hk, Option.bind_some, rootVal_of_left hinj hk]

/-- **The codes of the valuation at the root on the second text** are its labels on the coordinates of its
variables, when at a key of both texts the two labels moved back to the lift `1` agree. -/
theorem keyCodesL_rootVal_right (hinv : Dt.OccMoveInv) {ET ED : Expr S [] []} {psT psD : List ℕ}
    {kT kD : List PlusVarKey} (cz : Fin psT.length → Fin d) (cz' : Fin psD.length → Fin d)
    (hps : ∀ a b : Fin psD.length, psD.get a = psD.get b → a = b) (hlen : psD.length ≤ kD.length)
    (hinjT : KeysInj kT psT.length) (hinjD : KeysInj kD psD.length)
    (hagree : ∀ (w : Fin psD.length) (w' : Fin psT.length) (key : PlusVarKey), kD[w.val]? = some key →
      kT[w'.val]? = some key → Dt.unmoveAt ET (psT.get w') (cz w') = Dt.unmoveAt ED (psD.get w) (cz' w))
    {N : ℕ} (sel : Fin psD.length ↪ Fin N) (hsel : ∀ w, (sel w).val = psD.get w) :
    (letI := Dt.grp; Dt.keyCodesL 1 ED (rootVal Dt ET ED psT psD kT kD cz cz') kD psD) = selCodes sel cz' := by
  refine keyCodesL_eq_selCodes hinv ED kD cz' _ hps (fun w => ?_) sel hsel
  have hk : kD[w.val]? = some kD[w.val] := List.getElem?_eq_getElem (lt_of_lt_of_le w.isLt hlen)
  rw [hk, Option.bind_some]
  by_cases hT : ∃ w' : Fin psT.length, kT[w'.val]? = some kD[w.val]
  · obtain ⟨w', hw'⟩ := hT
    rw [rootVal_of_left hinjT hw', hagree w w' _ hk hw']
  · rw [rootVal_of_right hinjD hT hk]

end Generic

/-! ## Positions in a list of keys -/

theorem idxOf_le_of_getElem? {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (i : ℕ) {a : α}, l[i]? = some a → l.idxOf a ≤ i
  | [], _, _, h => by simp at h
  | b :: l, 0, a, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
  | b :: l, i + 1, a, h => by
      rw [List.idxOf_cons]
      split
      · exact Nat.zero_le _
      · simp only [List.getElem?_cons_succ] at h
        exact Nat.succ_le_succ (idxOf_le_of_getElem? l i h)

/-! ## The lifts of the expansion move the codes invertibly -/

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

/-- The action of the lifts on the lists composes. -/
theorem plusAct_mul' (u v : Equiv.Perm (ClassVariant D DL DR C)) (g : (plusTDatum X R ex).Perms) :
    plusAct X R ex (u * v) g = plusAct X R ex u (plusAct X R ex v g) :=
  copySlotConj_comp _ _ u v g

/-- The identity lift acts trivially on the lists. -/
theorem plusAct_one' (g : (plusTDatum X R ex).Perms) : plusAct X R ex 1 g = g :=
  copySlotConj_one _ _ g

/-- The move of the code of a list by a lift is the code of the moved list. -/
theorem plusPTData_occMove_code (l : Equiv.Perm (ClassVariant D DL DR C)) (g : (plusTDatum X R ex).Perms) :
    (plusPTData X R ex).occMove l (textLabelCode (plusTDatum X R ex) g) =
      textLabelCode (plusTDatum X R ex) (plusAct X R ex l g) := by
  have h1 : ∃ g', textLabelCode (plusTDatum X R ex) g' = textLabelCode (plusTDatum X R ex) g := ⟨g, rfl⟩
  simp only [plusPTData]
  rw [dite_eq_left h1]
  exact congrArg (fun g' => textLabelCode (plusTDatum X R ex) (plusAct X R ex l g'))
    ((textLabelCode (plusTDatum X R ex)).injective h1.choose_spec)

/-- The move of a code of no list is trivial. -/
theorem plusPTData_occMove_other (l : Equiv.Perm (ClassVariant D DL DR C))
    {x : Fin (textLabelCount (plusTDatum X R ex))} (h : ¬ ∃ g, textLabelCode (plusTDatum X R ex) g = x) :
    (plusPTData X R ex).occMove l x = x := by
  simp only [plusPTData]
  rw [dite_eq_right h]

/-- **The lifts of the expansion move the codes invertibly.** -/
theorem plusPTData_occMoveInv : (plusPTData X R ex).OccMoveInv := by
  intro (l : Equiv.Perm (ClassVariant D DL DR C)) x
  change (plusPTData X R ex).occMove l
    ((plusPTData X R ex).occMove (l⁻¹ : Equiv.Perm (ClassVariant D DL DR C)) x) = x
  by_cases h : ∃ g, textLabelCode (plusTDatum X R ex) g = x
  · obtain ⟨g, rfl⟩ := h
    rw [plusPTData_occMove_code, plusPTData_occMove_code, ← plusAct_mul', mul_inv_cancel, plusAct_one']
  · rw [plusPTData_occMove_other _ h, plusPTData_occMove_other _ h]

/-! ## The data of the root for the bridge read through the keys -/

section Keyed

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

/-- **A variable of `D` whose key is the key of a variable of `T` reads that variable**, when the keys of `T` name
its variables once each. -/
theorem keyVarMap_of_keys (hinj : KeysInj keysT psT.length) {v : Fin psD.length} {v' : Fin psT.length}
    {key : PlusVarKey} (hkD : keysD[v.val]? = some key) (hkT : keysT[v'.val]? = some key) :
    keyVarMap (psT := psT) keysT keysD v = some v' := by
  have hle := idxOf_le_of_getElem? keysT v'.val hkT
  have hlt : keysT.idxOf key < psT.length := lt_of_le_of_lt hle v'.isLt
  have hlt' : keysT.idxOf key < keysT.length := lt_of_le_of_lt hle (List.getElem?_eq_some_iff.mp hkT).1
  unfold keyVarMap
  rw [hkD]
  dsimp only
  rw [dite_eq_left hlt]
  refine congrArg some (Fin.ext (hinj _ _ hlt v'.isLt ?_))
  rw [List.getElem?_eq_getElem hlt', List.getElem_idxOf hlt', hkT]

/-- **A variable of a closed text whose kind index is a list sits at a coupon.** -/
theorem plusText_coordCoupon_of_perm {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (v : Fin ps.length)
    (h : (Expr.kindIdx E)[ps.get v]? = some 0) : (Expr.coordCoupon E (ps.get v)).isSome := by
  have kD := kindAt_of_kindIdx (𝐓𝐋𝐔) h
  have hperm : (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE v) = .perm := by
    rw [plusText_liftKindAt_select, kD]
    rfl
  set f := Fintype.equivFin ((𝐓𝐋𝐔).OccVar E (CExpr.selectOf (plusX X R ex) ws hE)) ⟨v, hperm⟩ with hf
  have hidx : (𝐓𝐋𝐔).occIdx E (CExpr.selectOf (plusX X R ex) ws hE) f = v := by
    unfold LiftedLetters.occIdx
    rw [hf, Equiv.symm_apply_apply]
  have hcc := coordCoupon_occIdx (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws g hg) hE f
  rw [hidx, CExpr.selectOf_apply] at hcc
  rw [hcc]
  rfl

/-- **A keyed pair with the same kind index or of corresponding readers sits at coupons at both texts or at
neither.** -/
theorem coordCoupon_isSome_of_pair {v : Fin psD.length} {v' : Fin psT.length}
    (hpair : (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v') :
    (Expr.coordCoupon ED (psD.get v)).isSome = (Expr.coordCoupon ET (psT.get v')).isSome := by
  rcases hpair with htp | ⟨aD, aT, hd, ht, -⟩
  · obtain ⟨t, ht⟩ := exists_kindIdx hT v'
    have hd : (Expr.kindIdx ED)[psD.get v]? = some t := htp.trans ht
    revert hd ht
    refine Fin.cases ?_ (fun a => ?_) t
    · intro ht hd
      rw [plusText_coordCoupon_of_perm hD v hd, plusText_coordCoupon_of_perm hT v' ht]
    · intro ht hd
      rw [coordCoupon_of_kindIdx_reader ED _ a hd, coordCoupon_of_kindIdx_reader ET _ a ht]
  · rw [coordCoupon_of_kindIdx_reader ED _ aD hd, coordCoupon_of_kindIdx_reader ET _ aT ht]

/-- **At a keyed pair with the same kind index or of corresponding readers, the label named by the tuple of `D` is
the label named by the tuple of `T`.** -/
theorem keyBridgeL_label_eq (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    {z : plusTextTupleOf hT} {cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))}
    {cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))} (hz : PlusNames wsT hT z cz)
    (hz' : PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz') {v : Fin psD.length}
    {v' : Fin psT.length} (hv : keyVarMap (psT := psT) keysT keysD v = some v')
    (hpair : (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v') :
    cz' v = cz v' := by
  have h1 := keyBridgeL_compat_pair hv hpair (cz v') _ (hz v')
  have h2 : (fun i => keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩)
      (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ET
        (CExpr.selectOf (plusX X R ex) wsT hT)) z v' (Fin.cast (plusVarWidth_of_pair hpair) i))) =
      SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
        (CExpr.selectOf (plusX X R ex) wsD hD)) ((keyBridgeL hT hD keysT keysD fill ok).tuple z) v :=
    funext fun i => (PlusTextBridge.keyBridge_tuple_blocks z hv (plusVarWidth_of_pair hpair) i).symm
  exact (𝐂𝐋).atomBlock_injective (textLabelCode (plusTDatum X R ex)) _ _ _ _ (hz' v) (h1.trans (congrArg some h2))

/-- **The keys of the two texts for the data of the root**: they list the variables, once each, and a keyed pair has
the same kind index or is a pair of corresponding readers (`ReaderPairOK`), at the same lift of its node when it sits
at a coupon. -/
structure KeyRootOK (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey) :
    Prop where
  lenT : psT.length ≤ keysT.length
  lenD : psD.length ≤ keysD.length
  injT : KeysInj keysT psT.length
  injD : KeysInj keysD psD.length
  pair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
    (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v'
  lift : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' → (Expr.coordCoupon ED (psD.get v)).isSome →
    coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v) = coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v')

/-- **At a key of both texts the labels moved back to the lift `1` agree.** -/
theorem keyRoot_unmove_eq (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) {z : plusTextTupleOf hT}
    {cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))}
    {cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))} (hz : PlusNames wsT hT z cz)
    (hz' : PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz') (w : Fin psD.length)
    (w' : Fin psT.length) (key : PlusVarKey) (hkD : keysD[w.val]? = some key) (hkT : keysT[w'.val]? = some key) :
    (plusPTData X R ex).unmoveAt ET (psT.get w') (cz w') = (plusPTData X R ex).unmoveAt ED (psD.get w) (cz' w) := by
  have hv := keyVarMap_of_keys H.injT hkD hkT
  have hp := H.pair w w' hv
  rw [keyBridgeL_label_eq fill ok hz hz' hv hp]
  have hc := coordCoupon_isSome_of_pair hp
  unfold PTData.unmoveAt
  by_cases hcD : (Expr.coordCoupon ED (psD.get w)).isSome
  · have hcT : (Expr.coordCoupon ET (psT.get w')).isSome := hc ▸ hcD
    rw [ite_eq_left hcT, ite_eq_left hcD]
    show (plusPTData X R ex).occMove
        ((coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get w'))⁻¹ : Equiv.Perm (ClassVariant D DL DR C)) (cz w') =
      (plusPTData X R ex).occMove
        ((coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get w))⁻¹ : Equiv.Perm (ClassVariant D DL DR C)) (cz w')
    rw [H.lift w w' hv hcD]
  · have hcT : ¬ (Expr.coordCoupon ET (psT.get w')).isSome := hc ▸ hcD
    rw [ite_eq_right hcT, ite_eq_right hcD]

/-- **The data of the root at a tuple for the bridge read through the keys with the permutations of the lifts**: at a
tuple of `T` naming the labels `cz` whose tuple of `D` names the labels `cz'`, when the valuation at the root read off
them lies in `A`. -/
theorem keyBridgeL_rootData (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))}
    {z : plusTextTupleOf hT} {cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))}
    {cz' : Fin psD.length → Fin (textLabelCount (plusTDatum X R ex))} (hz : PlusNames wsT hT z cz)
    (hz' : PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) cz')
    (hA : rootVal (plusPTData X R ex) ET ED psT psD keysT keysD cz cz' ∈ A) :
    RootData (keyBridgeL hT hD keysT keysD fill ok) A keysT keysD z :=
  ⟨cz, cz', _, hz, hz', hA,
    keyCodesL_rootVal_left plusPTData_occMoveInv cz cz' (fun _ _ h => plusText_ps_get_inj hT h) H.lenT H.injT _
      (fun w => CExpr.selectOf_apply _ _ hT w),
    keyCodesL_rootVal_right plusPTData_occMoveInv cz cz' (fun _ _ h => plusText_ps_get_inj hD h) H.lenD H.injT H.injD
      (keyRoot_unmove_eq H fill ok hz hz') _ (fun w => CExpr.selectOf_apply _ _ hD w)⟩

/-! ## The three data hypotheses of the comparison at the root -/

/-- The labels of the tuple of `D` at a tuple of `T` naming labels, for the bridge read through the keys, when the
slots `fill z` decode at the variables of `D` with no key of `T`. -/
theorem keyBridgeL_names_tuple (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop)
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

/-- **The data of the root on the support of `T`** (`hsupp` of `e1_of_rootSim`) for the bridge read through the keys:
every tuple of the support carries the forced names and has the data of the root, when the support carries the forced
names, the slots `fill z` decode at the variables of `D` with no key of `T`, and the valuations at the root of the
labels of the tuples of the support lie in `A`. -/
theorem keyBridgeL_supp_rootData (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))}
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
  obtain ⟨cz', hcz'⟩ := keyBridgeL_names_tuple H fill ok hfill hcz
  exact ⟨hok z hz, keyBridgeL_rootData H fill ok hcz hcz' (hA z cz cz' hz hcz hcz')⟩

/-- **The data of the root at the tuples of `Inv` with the forced names whose tuple lies in the support of `D`**
(`hback` of `e1_of_rootSim`) for the bridge read through the keys, when the valuations at the root of their labels
lie in `A`. -/
theorem keyBridgeL_back_rootData (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) (words : List GroupWordNode)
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
  exact keyBridgeL_rootData H fill ok hn hcz' (hA z cz cz' hi hok hd hn hcz')

/-- **The tuple of `T` read back from a tuple of `D`**: at a position of `T` read at a position of `D` (the same
offset in the block of the variable of `D` with its key) the slot of the tuple of `D` there moved back by the
permutation of the lifts, the slot of `rest` elsewhere. -/
def keyPull (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (y : plusTextTupleOf hD) (rest : plusTextTupleOf hT) : plusTextTupleOf hT := fun j =>
  if h : ∃ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = some (finSigmaFinEquiv.symm j).1 ∧
      (finSigmaFinEquiv.symm j).2.val < plusVarWidth hD v then
    (keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨h.choose, ⟨(finSigmaFinEquiv.symm j).2.val, h.choose_spec.2⟩⟩))⁻¹
      (y (finSigmaFinEquiv ⟨h.choose, ⟨(finSigmaFinEquiv.symm j).2.val, h.choose_spec.2⟩⟩))
  else rest j

/-- Two variables of `D` reading the same variable of `T` are the same, when the keys name the variables once each. -/
theorem keyVarMap_inj (H : KeyRootOK hT hD keysT keysD) {v w : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v') (hw : keyVarMap (psT := psT) keysT keysD w = some v') :
    v = w := by
  obtain ⟨k1, h1D, h1T⟩ := keyVarMap_key H.lenT hv
  obtain ⟨k2, h2D, h2T⟩ := keyVarMap_key H.lenT hw
  rw [h1T] at h2T
  cases h2T
  exact Fin.ext (H.injD _ _ v.isLt w.isLt (h1D.trans h2D.symm))

/-- **At a position of `D` read off `T`, the tuple of `D` of the tuple read back is the given tuple.** -/
theorem keyBridgeL_tuple_keyPull (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) (y : plusTextTupleOf hD) (rest : plusTextTupleOf hT)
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
      rw [key _ _ _ (keyVarMap_inj H hc1 hv) (by rw [e])]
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
theorem keyBridgeL_pre (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) (words : List GroupWordNode)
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
  | some j => rw [keyBridgeL_tuple_keyPull H fill ok y rest hk]

/-- **E1 for the bridge read through the keys from the root clause of the simulation**, with the keys of the data of
the root, the forced names on the support, the slots `fill z` at the variables of `D` with no key of `T`, the
valuations at the root in `A`, and the tuples of the support of `D` read back. -/
theorem keyBridgeL_e1 (H : KeyRootOK hT hD keysT keysD) (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (ok : plusTextTupleOf hT → Prop) (words : List GroupWordNode)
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
    (keyBridgeL_supp_rootData H fill ok hok hfill fun z cz cz' _ => hA z cz cz')
    (keyBridgeL_back_rootData H fill ok words fun z cz cz' _ _ _ => hA z cz cz')
    (keyBridgeL_pre H fill ok words hrest)

end Keyed

end Plus

/-! ## At the family of discs with seams -/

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

/-- **The data of the root for the bridge from the closed text of the expansion to the closed text of the disc of the
root of the family with seams**, at a tuple naming the labels `cz` whose tuple names the labels `cz'`, when the
valuation at the root read off them lies in `A`. -/
theorem plusRunBridge'_rootData (cands : Bool → List Letter) (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop) (H : KeyRootOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root))
    {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))}
    {z : plusTextTupleOf t.hE}
    {cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))}
    {cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))}
    (hz : PlusNames (runWs X Cp r) t.hE z cz)
    (hz' : PlusNames (runWs X Cp r) tD.hE ((plusRunBridge' cands rotT rotD root t tD fill ok).tuple z) cz')
    (hA : rootVal (plusPTData X (routeTyping X) (concExtra X)) t.E tD.E t.ps tD.ps (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) cz cz' ∈ A) :
    RootData (plusRunBridge' cands rotT rotD root t tD fill ok) A (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) z :=
  keyBridgeL_rootData H fill ok hz hz' hA

/-- **E1 for the bridge from the closed text of the expansion to the closed text of the disc of the root of the family
with seams**, from the root clause of the simulation (`RootSim`), the keys of the data of the root (`KeyRootOK`), the
forced names on the support, the slots `fill z` at the variables of the disc with no key of the expansion, the
valuations at the root in `A`, and the tuples of the support of the disc read back. -/
theorem plusRunBridge'_e1 (cands : Bool → List Letter) (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop) (words : List GroupWordNode) (H : KeyRootOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root))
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
  keyBridgeL_e1 H fill ok words hsim hok hfill hA hrest

end Run

end SymPlGH.Paper.Section14Record
