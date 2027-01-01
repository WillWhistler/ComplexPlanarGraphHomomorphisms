module

public import SymPlGH.Paper.Section14RecordKitFormOpsRoute
public import SymPlGH.Paper.Section14RecordKitRotation
public import SymPlGH.Paper.Section14RecordKitGatherReal
public import SymPlGH.Paper.Section14RecordKitCorrespondGatherKey
public import SymPlGH.Paper.Section14RecordKitCorrespondCoupons

/-!
# The operations of the kit on base-vector forms at the matrix of the datum (proof of Lemma 14.23, `Boxes`)

The kit of the record at the matrix of the datum carries the operations of the rules for base-vector forms
(`routeFormOps : KitFormOps`):

* the base vector of a bank wire type is the fixed tensor of the vacuum of its bank (`recordKit_baseFixed`), and the
  number `1` on the empty string is a fixed tensor (`recordKit_unit`);
* the rotation fields are those of `Section14RecordKitRotation`;
* the gather map of four optional bank wire types is the fixed tensor of the normalization of their vacua, read on the
  bank wire types (`gatherR`, `gatherL`, `gatherTag`); it sends the two gathered base vectors to the constant of the
  normalization times the four (`gather_sends'`), commutes with the passages of both colours (`gather_natural'`) and
  is a map of the system (`recordKit_gather_gen`, from `isRealisableMap_gatherExpr`).

Proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-! ## The base vectors -/

theorem le_foldr_keyLabel : ∀ (l : List CouponKey), ∀ k ∈ l, keyLabel k ≤ l.foldr (fun k m => max (keyLabel k) m) 0
  | [], _, h => absurd h List.not_mem_nil
  | k' :: l, k, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (le_foldr_keyLabel l k h) (le_max_right _ _)

variable {X}

/-- The occurrence key of the vacuum of a bank is a key of the route catalogue. -/
theorem vacKey_mem {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    CouponKey.occ ω [] [((routeExtraction X).vacLetter ω, true)] ∈
      (routeKeyData X (routeTyping X)).keys (T := routeTable X (routeTyping X)) := by
  have hold := (𝕋).vacuaOld s ω hω
  refine (mem_keys_occ (κ := routeKeyData X (routeTyping X))).2 ⟨Or.inl hold, ?_⟩
  unfold routeTypes
  rw [if_pos hold]
  exact List.mem_singleton.2 (couponType_vac hω).symm

theorem vac_lt_entBase {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) : ω < entBase X := by
  have := le_foldr_keyLabel _ _ (vacKey_mem hω)
  unfold entBase
  exact Nat.lt_succ_of_le this

variable (r : ℕ)

/-- **The base vector of a bank wire type is the fixed tensor of the vacuum of its bank** at the valid index lists. -/
theorem recordKit_baseFixed {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (o i : List ℕ)
    (vo : Valid (recordKit X r).A.dim [(recordKit X r).wire b] o) (vi : Valid (recordKit X r).A.dim [] i) :
    ((recordKit X r).fixedVal ((routeBanks X).vacOf b) [] [(recordKit X r).wire b]).f o i =
      ((recordKit X r).base b).f o i := by
  obtain ⟨hω, -⟩ := bankWire_digits hb
  have hlt := vac_lt_entBase hω
  have hg : gatherOf X ((routeBanks X).vacOf b) = none := by
    unfold gatherOf
    rw [if_neg (by omega), if_neg (by unfold unitTag; omega)]
  have hent : entRecipe X ((routeBanks X).vacOf b) = none := by
    unfold entRecipe
    rw [if_neg (by omega)]
  have hwl : expandW (routeBlocks X).wl [(b, false)] =
      [((routeExtraction X).vacLetter ((routeBanks X).vacOf b), true)] := by
    show wholeWord (routeBlocks X).wl (b, false) ++ [] = _
    rw [List.append_nil]
    exact (routeBanks X).bankWord s b hb
  have hkey : CouponKey.occ ((routeBanks X).vacOf b) (expandW (routeBlocks X).wl [])
      (expandW (routeBlocks X).wl [(b, false)]) ∈
      (routeKeyData X (routeTyping X)).keys (T := routeTable X (routeTyping X)) := by
    rw [hwl]
    exact vacKey_mem hω
  cases vi
  show (recordKit X r).A.coupon _ [] [(b, false)] o [] = _
  rw [recordAlphabet_coupon_occ X r _ [] [(b, false)] hg hent hkey vo List.Forall₂.nil]
  have vo' : Valid (kit (routeBlocks X)).dim [(b, false)] o := by rwa [recordKit_dim] at vo
  obtain ⟨a, rfl, -⟩ := SymPlGH.Paper.Section14RecordKit.valid_single vo'
  rw [alphabet_coupon_old ((𝕋).vacuaOld s _ hω), hwl]
  show _ = (if ([] : List ℕ) = [] then (routeBanks X).vac (b, false) a else 0)
  rw [if_pos rfl]
  simp [KitBanks.vac, expandI, expandW, wholeIdx, (routeBanks X).bankWord s b hb, dimsOf, unflat_single]

/-! ## The gather maps on bank wire types -/

variable (X)

/-- The vacuum of an optional bank wire type. -/
def vacOpt (o : Option ℕ) : Option ℕ := o.map (routeBanks X).vacOf

/-- The gathered bank wire type of the right side. -/
def gatherR (R₁ L₁ R₂ L₂ : Option ℕ) : Option ℕ :=
  (gatherVacR X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂)).map (bankBlock true)

/-- The gathered bank wire type of the left side. -/
def gatherL (R₁ L₁ R₂ L₂ : Option ℕ) : Option ℕ :=
  (gatherVacL X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂)).map (bankBlock false)

/-- The label of the gather map of four optional bank wire types. -/
def gatherTag (R₁ L₁ R₂ L₂ : Option ℕ) : ℕ := entGatherTag X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂)

/-- The constant of the gather map of four optional bank wire types. -/
def gatherC (R₁ L₁ R₂ L₂ : Option ℕ) : ℂ :=
  (routeLetters X).K.complexEmbedding (gatherScale X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂))

/-- The index of the inverse constant of the gather map. -/
def gatherConst (R₁ L₁ R₂ L₂ : Option ℕ) : ℕ :=
  gatherIdx X (gatherScale X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂))

variable {X}

theorem vacOpt_vacua {s : Bool} {o : Option ℕ} (h : OptBank (routeBank X) s o) :
    ∀ ω ∈ vacOpt X o, ω ∈ (𝕋).vacua s := by
  cases o with
  | none => intro ω hω; cases hω
  | some b =>
      intro ω hω
      cases hω
      exact (bankWire_digits (h b rfl)).1

theorem baseWordOf_bank {R L : Option ℕ} (hR : OptBank (routeBank X) true R) (hL : OptBank (routeBank X) false L) :
    (recordKit X r).baseWordOf R L = bankWord true (vacOpt X R) ++ bankWord false (vacOpt X L) := by
  have e : ∀ (s : Bool) (o : Option ℕ), OptBank (routeBank X) s o →
      o.toList.map (recordKit X r).wire = bankWord s (vacOpt X o) := by
    intro s o h
    cases o with
    | none => rfl
    | some b =>
        show [(b, false)] = [(bankBlock s ((routeBanks X).vacOf b), false)]
        rw [← (bankWire_digits (h b rfl)).2]
  unfold RecordKit.baseWordOf
  rw [e true R hR, e false L hL]

theorem baseWordOf_map (oR oL : Option ℕ) :
    (recordKit X r).baseWordOf (oR.map (bankBlock true)) (oL.map (bankBlock false)) =
      bankWord true oR ++ bankWord false oL := by
  cases oR <;> cases oL <;> rfl

theorem baseOf_src (R L : Option ℕ) : ((recordKit X r).baseOf R L).src = [] := by
  cases R <;> cases L <;> rfl

theorem baseOf_tgt (R L : Option ℕ) : ((recordKit X r).baseOf R L).tgt = (recordKit X r).baseWordOf R L := by
  cases R <;> cases L <;> rfl

/-- The base vectors of two optional wires, at a valid index list, are the product of the base vectors. -/
theorem baseOf_f (R L : Option ℕ) (m : List ℕ)
    (vm : Valid (kit (routeBlocks X)).dim ((recordKit X r).baseWordOf R L) m) :
    ((recordKit X r).baseOf R L).f m [] = vacProd (routeBanks X).vac ((recordKit X r).baseWordOf R L) m := by
  cases R with
  | none =>
    cases L with
    | none =>
        cases vm
        simp [RecordKit.baseOf, RecordKit.baseWordOf, NVal.tensor, NVal.unit, vacProd]
    | some b =>
        obtain ⟨a, rfl, -⟩ := SymPlGH.Paper.Section14RecordKit.valid_single vm
        simp [RecordKit.baseOf, NVal.tensor, NVal.unit, vacProd, recordKit, RecordKit.baseWordOf]
  | some b =>
    cases L with
    | none =>
        obtain ⟨a, rfl, -⟩ := SymPlGH.Paper.Section14RecordKit.valid_single vm
        simp [RecordKit.baseOf, NVal.tensor, NVal.unit, vacProd, recordKit, RecordKit.baseWordOf]
    | some c =>
        rcases vm with _ | ⟨_, vm⟩
        rcases vm with _ | ⟨_, vm⟩
        cases vm
        simp [RecordKit.baseOf, NVal.tensor, NVal.unit, vacProd, recordKit, RecordKit.baseWordOf]

variable (X) in
/-- The gathered bank wire types are of their banks. -/
theorem gather_bank (R₁ L₁ R₂ L₂ : Option ℕ) (h₁ : OptBank (routeBank X) true R₁)
    (h₂ : OptBank (routeBank X) false L₁) (h₃ : OptBank (routeBank X) true R₂) (h₄ : OptBank (routeBank X) false L₂) :
    OptBank (routeBank X) true (gatherR X R₁ L₁ R₂ L₂) ∧ OptBank (routeBank X) false (gatherL X R₁ L₁ R₂ L₂) := by
  obtain ⟨-, hR, hL, -, -⟩ := recordKit_gather X 0 _ _ _ _ (vacOpt_vacua h₁) (vacOpt_vacua h₂) (vacOpt_vacua h₃)
    (vacOpt_vacua h₄)
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨ω, hω, rfl⟩ := Option.mem_map.1 hb
    exact List.mem_map_of_mem (hR ω hω)
  · obtain ⟨ω, hω, rfl⟩ := Option.mem_map.1 hb
    exact List.mem_map_of_mem (hL ω hω)

variable (X) in
/-- **The gather map of four optional vacua is a map of the system** at the kit (`genMap`): the fixed tensor at its
label is, on the bank wire types, the map of the normalization, realisable and natural for both passages. -/
theorem recordKit_gather_gen (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    genMap (routeBlocks X)
      (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂))
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂))
      ((recordKit X r).A.coupon (entGatherTag X oR₁ oL₁ oR₂ oL₂)
        (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂))
        ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂))) := by
  set E := routeExtraction X
  have fits := E.fuseFits_more (ws := []) (rs := []) (rows := []) (by simp) (by simp)
  set F := E.fuseAddrsOf [] E.vacLetters [] []
  set ws := gatherWords X
  set fs := gatherFactors oR₁ oL₁ oR₂ oL₂
  have ok : ReplayTable.FoldedExtraction.FactorsOK (𝕋) fs := by
    intro p hp
    simp only [fs, gatherFactors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact fun ω e => hR₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hR₂ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₂ ω (Option.mem_def.mpr e)
  obtain ⟨G, ⟨den, natG⟩, feed⟩ := E.nfeeds_vnormE fits fs ok
  have okF := E.factorOK_vnormF fits fs ok
  set oR := (E.vnormF F ws fs).1
  set oL := (E.vnormF F ws fs).2
  have hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true := fun ω h => okF.1 ω (Option.mem_def.mp h)
  have hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false := fun ω h => okF.2 ω (Option.mem_def.mp h)
  have vacs : ∀ o ∈ ([oR, oL] : List (Option ℕ)), ∀ ω ∈ o, ∃ s, ω ∈ (𝕋).vacua s := by
    intro o ho ω hω
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨true, hR ω hω⟩
    · exact ⟨false, hL ω hω⟩
  have vacs₄ : ∀ o ∈ fs.map Prod.fst, ∀ ω ∈ o, ∃ s, ω ∈ (𝕋).vacua s := by
    intro o ho ω hω
    simp only [fs, gatherFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨true, hR₁ ω hω⟩
    · exact ⟨false, hL₁ ω hω⟩
    · exact ⟨true, hR₂ ω hω⟩
    · exact ⟨false, hL₂ ω hω⟩
  have wIn : E.vacW oR ++ E.vacW oL = baseWord X (oR.toList ++ oL.toList) := by
    have := vlistW_eq_baseWord (X := X) [oR, oL]
    simpa [ReplayTable.FoldedExtraction.vlistW] using this
  have lOut : ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) =
      (fs.map Prod.fst).flatMap Option.toList := by
    simp [fs, gatherFactors, List.append_assoc]
  have wOut : E.vlistW (fs.map Prod.fst) =
      baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) := by
    rw [vlistW_eq_baseWord, lOut]
  have lIn : oR.toList ++ oL.toList = ([oR, oL] : List (Option ℕ)).flatMap Option.toList := by simp
  have bIn : (routeBanks X).BankWord (bankWord true oR ++ bankWord false oL) :=
    bankWord_append (bankWord_bank hR) (bankWord_bank hL)
  have bOut : (routeBanks X).BankWord
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) :=
    bankWord_append (bankWord_append (bankWord_bank hR₁) (bankWord_bank hL₁))
      (bankWord_append (bankWord_bank hR₂) (bankWord_bank hL₂))
  have vIn : (bankWord true oR ++ bankWord false oL).map (fun N => (routeBanks X).vacOf N.1) =
      oR.toList ++ oL.toList := by
    rw [List.map_append, bankWord_vacs, bankWord_vacs]
  have vOut : ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)).map
      (fun N => (routeBanks X).vacOf N.1) = (oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList) := by
    rw [List.map_append, List.map_append, List.map_append, bankWord_vacs, bankWord_vacs, bankWord_vacs,
      bankWord_vacs]
  have eIn : expandW (routeBlocks X).wl (bankWord true oR ++ bankWord false oL) = E.vacW oR ++ E.vacW oL := by
    rw [(routeBanks X).expandW_bank bIn, vIn, wIn]
  have eOut : expandW (routeBlocks X).wl
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) =
      E.vlistW (fs.map Prod.fst) := by
    rw [(routeBanks X).expandW_bank bOut, vOut, wOut]
  have hw : ((gatherExpr X oR₁ oL₁ oR₂ oL₂).src (gatherWords X), (gatherExpr X oR₁ oL₁ oR₂ oL₂).tgt (gatherWords X)) =
      (expandW (routeBlocks X).wl (bankWord true oR ++ bankWord false oL),
        expandW (routeBlocks X).wl ((bankWord true oR₁ ++ bankWord false oL₁) ++
          (bankWord true oR₂ ++ bankWord false oL₂))) := by
    rw [eIn, eOut, ← den.1, ← den.2.1]
    rfl
  have oldIn := baseWord_old (X := X) (vs := oR.toList ++ oL.toList) (by
    intro ω hω
    rcases List.mem_append.mp hω with h | h
    · exact ⟨true, hR ω (Option.mem_toList.mp h)⟩
    · exact ⟨false, hL ω (Option.mem_toList.mp h)⟩)
  have oldOut := baseWord_old (X := X) (vs := (oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) (by
    rw [lOut]
    intro ω hω
    obtain ⟨o, ho, hωo⟩ := List.mem_flatMap.mp hω
    exact vacs₄ o ho ω (Option.mem_toList.mp hωo))
  have hc : ∀ y x, Valid (kit (routeBlocks X)).dim
        ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) y →
      Valid (kit (routeBlocks X)).dim (bankWord true oR ++ bankWord false oL) x →
      (recordKit X r).A.coupon (entGatherTag X oR₁ oL₁ oR₂ oL₂) (bankWord true oR ++ bankWord false oL)
        ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) y x =
        (routeLetters X).K.complexEmbedding (G y x) := by
    intro y x vy vx
    rw [recordAlphabet_coupon_gather X r (mem_optVacua hR₁) (mem_optVacua hL₁) (mem_optVacua hR₂)
      (mem_optVacua hL₂) _ _ hw (valid_record X r vy) (valid_record X r vx), expandI_old, expandI_old,
      (routeBanks X).expandI_bank bOut vy, (routeBanks X).expandI_bank bIn vx]
    congr 1
    have vy' := valid_expandI (dimE := (𝕋).alphabet.dim) (wl := (routeBlocks X).wl) (valid_record X r vy)
    have vx' := valid_expandI (dimE := (𝕋).alphabet.dim) (wl := (routeBlocks X).wl) (valid_record X r vx)
    rw [expandI_old, (routeBanks X).expandI_bank bOut vy, eOut] at vy'
    rw [expandI_old, (routeBanks X).expandI_bank bIn vx, eIn] at vx'
    exact den.2.2.1 y x vy' vx'

  refine ⟨1, G, ⟨?_, fun s => ?_⟩, fun y x vy vx => ?_⟩
  · rw [eIn, eOut]
    have RE := isRealisableMap_gatherExpr X oR₁ oL₁ oR₂ oL₂ hR₁ hL₁ hR₂ hL₂
    have e1 : (gatherExpr X oR₁ oL₁ oR₂ oL₂).src (gatherWords X) = E.vacW oR ++ E.vacW oL := den.1
    have e2 : (gatherExpr X oR₁ oL₁ oR₂ oL₂).tgt (gatherWords X) = E.vlistW (fs.map Prod.fst) := den.2.1
    rw [e1, e2] at RE
    exact RE.congr_valid fun o i vo vi => den.2.2.1 o i vo vi
  · rw [eIn, eOut]
    exact isNaturalMap_old_of_alphabet (by rw [wIn]; exact oldIn) (by rw [wOut]; exact oldOut)
      (natG _ (mem_strandPasses (X := X) s))
  · rw [(routeBanks X).expandI_bank bOut vy, (routeBanks X).expandI_bank bIn vx, one_mul]
    exact hc y x vy vx

variable (X) in
/-- **The gathering law at the bank wire types** (the shape of `formSound_juxt`). -/
theorem gather_sends' (R₁ L₁ R₂ L₂ : Option ℕ) (h₁ : OptBank (routeBank X) true R₁)
    (h₂ : OptBank (routeBank X) false L₁) (h₃ : OptBank (routeBank X) true R₂) (h₄ : OptBank (routeBank X) false L₂) :
    SendsM (recordKit X r).A.dim ((recordKit X r).fixedVal (gatherTag X R₁ L₁ R₂ L₂)
        ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
        ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂))
      ((recordKit X r).baseOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
      (NVal.smul (gatherC X R₁ L₁ R₂ L₂) (((recordKit X r).baseOf R₁ L₁).tensor ((recordKit X r).baseOf R₂ L₂))) := by
  obtain ⟨-, -, -, -, hs⟩ := recordKit_gather X r _ _ _ _ (vacOpt_vacua h₁) (vacOpt_vacua h₂) (vacOpt_vacua h₃)
    (vacOpt_vacua h₄)
  intro o i vo vi
  rw [baseOf_src] at vi
  cases vi
  rw [recordKit_dim] at vo ⊢
  have vo₁ := vo.take_append
  have vo₂ := vo.drop_append
  show sumOver (kit (routeBlocks X)).dim ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
      (fun m => (recordKit X r).A.coupon (gatherTag X R₁ L₁ R₂ L₂)
        ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
        ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂) o m *
        ((recordKit X r).baseOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂)).f m []) =
    gatherC X R₁ L₁ R₂ L₂ * (((recordKit X r).baseOf R₁ L₁).f (o.take ((recordKit X r).baseOf R₁ L₁).tgt.length)
      (([] : List ℕ).take ((recordKit X r).baseOf R₁ L₁).src.length) *
      ((recordKit X r).baseOf R₂ L₂).f (o.drop ((recordKit X r).baseOf R₁ L₁).tgt.length)
        (([] : List ℕ).drop ((recordKit X r).baseOf R₁ L₁).src.length))
  rw [sumOver_congr _ _ fun m vm => by rw [baseOf_f r _ _ m vm], baseOf_tgt, List.take_nil, List.drop_nil,
    baseOf_f r R₁ L₁ _ vo₁, baseOf_f r R₂ L₂ _ vo₂,
    ← vacProd_append _ _ _ o (by rw [valid_length vo]; simp [RecordKit.fixedVal])]
  have eg : (recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂) =
      bankWord true (gatherVacR X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂)) ++
        bankWord false (gatherVacL X (vacOpt X R₁) (vacOpt X L₁) (vacOpt X R₂) (vacOpt X L₂)) :=
    baseWordOf_map r _ _
  rw [eg, baseWordOf_bank r h₁ h₂, baseWordOf_bank r h₃ h₄] at vo ⊢
  exact hs o vo

variable (X) in
/-- **The gather map commutes with the passages of both colours** at the bank wire types. -/
theorem gather_natural' (R₁ L₁ R₂ L₂ : Option ℕ) (h₁ : OptBank (routeBank X) true R₁)
    (h₂ : OptBank (routeBank X) false L₁) (h₃ : OptBank (routeBank X) true R₂) (h₄ : OptBank (routeBank X) false L₂) :
    NaturalVal (kit (routeBlocks X)) ((recordKit X r).fixedVal (gatherTag X R₁ L₁ R₂ L₂)
      ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
      ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂)) := by
  obtain ⟨-, -, -, hn, -⟩ := recordKit_gather X r _ _ _ _ (vacOpt_vacua h₁) (vacOpt_vacua h₂) (vacOpt_vacua h₃)
    (vacOpt_vacua h₄)
  intro s
  show IsNaturalMap _ _ _ ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
    ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂)
    ((recordKit X r).A.coupon (gatherTag X R₁ L₁ R₂ L₂)
      ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
      ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂))
  rw [show (recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂) = _ from baseWordOf_map r _ _,
    baseWordOf_bank r h₁ h₂, baseWordOf_bank r h₃ h₄]
  exact hn s

variable (X) in
/-- **The gather map is a map of the system** at the bank wire types. -/
theorem gather_gen' (R₁ L₁ R₂ L₂ : Option ℕ) (h₁ : OptBank (routeBank X) true R₁)
    (h₂ : OptBank (routeBank X) false L₁) (h₃ : OptBank (routeBank X) true R₂) (h₄ : OptBank (routeBank X) false L₂) :
    routeGen X ((recordKit X r).fixedVal (gatherTag X R₁ L₁ R₂ L₂)
      ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
      ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂)) := by
  show genMap (routeBlocks X) ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
    ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂)
    ((recordKit X r).A.coupon (gatherTag X R₁ L₁ R₂ L₂)
      ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
      ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂))
  rw [show (recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂) = _ from baseWordOf_map r _ _,
    baseWordOf_bank r h₁ h₂, baseWordOf_bank r h₃ h₄]
  exact recordKit_gather_gen X r _ _ _ _ (vacOpt_vacua h₁) (vacOpt_vacua h₂) (vacOpt_vacua h₃) (vacOpt_vacua h₄)

variable (X) in
theorem gatherC_ne (R₁ L₁ R₂ L₂ : Option ℕ) (h₁ : OptBank (routeBank X) true R₁)
    (h₂ : OptBank (routeBank X) false L₁) (h₃ : OptBank (routeBank X) true R₂) (h₄ : OptBank (routeBank X) false L₂) :
    gatherC X R₁ L₁ R₂ L₂ ≠ 0 := by
  obtain ⟨hne, -⟩ := recordKit_gather X 0 _ _ _ _ (vacOpt_vacua h₁) (vacOpt_vacua h₂) (vacOpt_vacua h₃)
    (vacOpt_vacua h₄)
  exact fun h => hne ((map_eq_zero_iff _ (routeLetters X).K.complexEmbedding.injective).1 h)

variable (X) in
theorem gather_const' (R₁ L₁ R₂ L₂ : Option ℕ) (h₁ : OptBank (routeBank X) true R₁)
    (h₂ : OptBank (routeBank X) false L₁) (h₃ : OptBank (routeBank X) true R₂) (h₄ : OptBank (routeBank X) false L₂) :
    (recordKit X r).const (gatherConst X R₁ L₁ R₂ L₂) = (gatherC X R₁ L₁ R₂ L₂)⁻¹ :=
  recordConst_gather X r (mem_gatherScales X (mem_optVacua (vacOpt_vacua h₁)) (mem_optVacua (vacOpt_vacua h₂))
    (mem_optVacua (vacOpt_vacua h₃)) (mem_optVacua (vacOpt_vacua h₄)))

/-! ## The operations of the kit -/

variable (X) in
/-- **The gathering of a single bank wire type** keeps it, with the constant `1`: the normalization of one factor is
the factor itself, with the scale `1`. -/
theorem gather_one' (s : Bool) (b : ℕ) (hb : routeBank X s b) :
    gatherR X (holdR s b) (holdL s b) none none = holdR s b ∧
      gatherL X (holdR s b) (holdL s b) none none = holdL s b ∧
      gatherC X (holdR s b) (holdL s b) none none = 1 := by
  obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hb
  have hv : (routeBanks X).vacOf (bankBlock s ω) = ω := (bankBlock_digits s ω).2.1
  cases s <;>
    simp [gatherR, gatherL, gatherC, gatherVacR, gatherVacL, gatherScale, vacOpt, holdR, holdL, hv,
      ReplayTable.FoldedExtraction.vnormF, ReplayTable.FoldedExtraction.vprependF,
      ReplayTable.FoldedExtraction.vjoinF, ReplayTable.FoldedExtraction.crossF,
      ReplayTable.FoldedExtraction.vnormScale, ReplayTable.FoldedExtraction.vprependScale,
      ReplayTable.FoldedExtraction.vjoinScale, ReplayTable.FoldedExtraction.tauScale]

variable (X) in
/-- **The operations of the kit on base-vector forms at the matrix of the datum** (proof of Lemma 14.23, `Boxes`). -/
def routeFormOps : KitFormOps (recordKit X r) (kit (routeBlocks X)) (routeBlocks X).letters (routeBank X)
    (routeGen X) where
  base_src _ _ _ := rfl
  base_tgt _ _ _ := rfl
  baseTag b := (routeBanks X).vacOf b
  base_fixed _ _ hb o i vo vi := recordKit_baseFixed r hb o i vo vi
  unitTag := unitTag X
  unit_fixed := recordKit_unit X r
  qConst := qIdx X
  q_const := recordConst_q X r
  arity_pos := by show 1 ≤ 6; omega
  arity_six := by show 6 ≤ 6; omega
  rotWire := rotWire X
  rotInv := rotInv
  rotC := rotC X
  rotConst := rotConst X
  rotWire_bank _ _ _ hb _ := rotWire_bank hb _
  rotC_ne s Q b _ _ := rotC_ne s Q b
  rot_src _ _ _ hb _ := rotWire_src r hb _
  rot_tgt _ _ _ hb _ := rotWire_tgt r hb _
  rot_sends _ _ _ hb _ := rotWire_sends r hb _
  rot_natural _ _ _ hb _ := rotWire_natural r hb _
  rot_gen _ _ _ hb _ := rotWire_gen r hb _
  rot_const R L Q _ _ _ := rotConst_eq r R L Q
  gatherR := gatherR X
  gatherL := gatherL X
  gatherTag := gatherTag X
  gatherC := gatherC X
  gatherConst := gatherConst X
  gather_bankR R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄ := (gather_bank X R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄).1
  gather_bankL R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄ := (gather_bank X R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄).2
  gatherC_ne := gatherC_ne X
  gather_const := gather_const' X r
  gather_sends := gather_sends' X r
  gather_natural := gather_natural' X r
  gather_gen := gather_gen' X r
  gather_one := gather_one' X

end Route

end SymPlGH.Paper.Section14RecordKit
