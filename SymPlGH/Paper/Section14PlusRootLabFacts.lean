module

public import SymPlGH.Paper.Section14PlusColourCoords
public import SymPlGH.Paper.Section14DiscRoot
public import SymPlGH.Paper.Section14DiscHiddenFidelity

/-!
# The labelling of the root of `D⁺` reads the labels of the tuple and is consistent (proof of Lemma 14.36, the root)

The labelling of the root at a tuple (`plusRootLab`) is the completion of the labels it prescribes (`fillL`):

* `plusRootLab_agrees`: on `Inv` it reads, at the coordinates of the variables of the text, the labels named by the
  tuple: a reader label is a slot of its letter (`plusCodes_readsRange`) and an occurrence label is the code of a list
  (the blocks of the kind of a slot permutation, `kindBlocks_perm`);
* `plusRootLab_consistent_of`: it is consistent at the root lift as soon as some consistent labelling reads the labels
  of the tuple at the variables: the labels of the coupons natural at their lifts are then the code of `1`
  (`encode_couponLifts_of_liftConsistent`), so the completion carries `1` there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

/-! ## Generic facts -/

section Generic

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ) {d : ℕ}
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **A consistent labelling carries the code of `1` at every coupon natural at its lift.** -/
theorem encode_couponLifts_of_liftConsistent :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ →
      ∀ t ∈ Expr.couponLifts σ ρ e, R.LiftNatural laws dim σ P mat B t.2.2 t.2.1 →
        (Expr.encode code hr e ℓ)[t.1]? = some (code 1)
  | ρ, _, _, .coupon k, g, hc, t, ht, hn => by
      simp only [Expr.couponLifts, List.mem_singleton] at ht
      subst ht
      change [code g][0]? = some (code 1)
      rw [hc hn]
      rfl
  | _, _, _, .id _, _, _, t, ht, _ => by simp [Expr.couponLifts] at ht
  | _, _, _, .read _, _, _, t, ht, _ => by simp [Expr.couponLifts] at ht
  | ρ, _, _, .comp f g, ℓ, hc, t, ht, hn => by
      simp only [Expr.couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have hb := (Expr.couponLifts_spec σ ρ f t' ht').1
        have ih := encode_couponLifts_of_liftConsistent ρ f ℓ.2.1 hc.1 t' ht' hn
        dsimp only
        simp only [Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hb)]
        exact ih
      · have ih := encode_couponLifts_of_liftConsistent ρ g ℓ.2.2 hc.2.1 t' ht' hn
        dsimp only
        conv_lhs => rw [show t'.1 + (1 + Expr.arity f) = (t'.1 + Expr.arity f) + 1 by omega]
        simp only [Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
          Nat.add_sub_cancel]
        exact ih
  | ρ, _, _, .tensor (v' := v') f g, ℓ, hc, t, ht, hn => by
      simp only [Expr.couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have hb := (Expr.couponLifts_spec σ (leftLift σ v' ρ) f t' ht').1
        have ih := encode_couponLifts_of_liftConsistent (leftLift σ v' ρ) f ℓ.2.1 hc.1 t' ht' hn
        dsimp only
        simp only [Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hb)]
        exact ih
      · have ih := encode_couponLifts_of_liftConsistent ρ g ℓ.2.2 hc.2.1 t' ht' hn
        dsimp only
        conv_lhs => rw [show t'.1 + (1 + Expr.arity f) = (t'.1 + Expr.arity f) + 1 by omega]
        simp only [Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
          Nat.add_sub_cancel]
        exact ih

end Generic

section Kinds

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H)

/-- **A label of the kind index of a slot permutation has the kind of a slot permutation at every lift.** -/
theorem liftKinds_perm_of_kindIdx : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (p : ℕ),
    (Expr.kindIdx e)[p]? = some 0 → (T.liftKinds ρ e)[p]? = some .perm
  | _, _, _, .coupon _, p, h => by
      rcases p with _ | p
      · rfl
      · simp [Expr.kindIdx] at h
  | _, _, _, .id _, p, h => by
      rcases p with _ | p
      · rfl
      · simp [Expr.kindIdx] at h
  | ρ, _, _, .read c, p, h => by
      rcases p with _ | _ | p
      · rfl
      · simp only [Expr.kindIdx, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h (Fin.succ_ne_zero c)
      · simp [Expr.kindIdx] at h
  | ρ, _, _, .comp f g, p, h => by
      rcases p with _ | p
      · rfl
      · simp only [Expr.kindIdx] at h
        simp only [LiftedLetters.liftKinds]
        by_cases hp : p < (Expr.kindIdx f).length
        · rw [List.getElem?_cons_succ, List.getElem?_append_left hp] at h
          rw [List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; exact hp)]
          exact liftKinds_perm_of_kindIdx ρ f p h
        · rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; omega),
            T.length_liftKinds, ← Expr.length_kindIdx]
          exact liftKinds_perm_of_kindIdx ρ g _ h
  | ρ, _, _, .tensor (v' := v') f g, p, h => by
      rcases p with _ | p
      · rfl
      · simp only [Expr.kindIdx] at h
        simp only [LiftedLetters.liftKinds]
        by_cases hp : p < (Expr.kindIdx f).length
        · rw [List.getElem?_cons_succ, List.getElem?_append_left hp] at h
          rw [List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; exact hp)]
          exact liftKinds_perm_of_kindIdx _ f p h
        · rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; omega),
            T.length_liftKinds, ← Expr.length_kindIdx]
          exact liftKinds_perm_of_kindIdx ρ g _ h

/-- The kind at a label of the kind index of a slot permutation is a slot permutation. -/
theorem kindAt_perm_of_kindIdx (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (p : ℕ)
    (h : (Expr.kindIdx e)[p]? = some 0) : T.kindAt ρ e p = .perm := by
  unfold LiftedLetters.kindAt
  rw [List.getD_eq_getElem?_getD, liftKinds_perm_of_kindIdx T ρ e p h]
  rfl

end Kinds

/-! ## The labelling of the root -/

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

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
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

/-- The codes named by a tuple naming labels are those labels. -/
theorem plusCodes_of_lab {z : 𝒵} {cz : Fin ps.length → Fin 𝐝} (h : plusLab ws hE z = some cz) :
    plusCodes ws hE z = cz := by
  unfold plusCodes
  rw [h]
  rfl

/-- **The labelling of the root is consistent at the root lift as soon as some consistent labelling reads the labels
of the tuple at the variables of the text.** -/
theorem plusRootLab_consistent_of (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝)
    (hid : 𝒵 → ℕ → Fin 𝐝) (z : 𝒵) (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E)
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (plusAct X R ex)
      (𝐫𝐝) 1 E ℓ)
    (hy : Agrees (𝐜𝐨𝐝𝐞) hr E ℓ ps (List.ofFn (plusCodes ws hE z))) :
    (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (plusAct X R ex)
      (𝐫𝐝) 1 E (plusRootLab ws hE hid z) := by
  refine (plusTDatum X R ex).liftConsistent_fillL (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (plusAct X R ex)
    (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusRootPres ws hE hid z) 1 E fun t ht hn => ?_
  obtain ⟨-, hk0⟩ := Expr.couponLifts_spec (𝐓𝐋𝐔).σ 1 E t ht
  by_cases hi : t.1 ∈ ps
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi
    have h1 := encode_couponLifts_of_liftConsistent (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (plusAct X R ex)
      (𝐫𝐝) (𝐜𝐨𝐝𝐞) hr 1 E ℓ hc t ht hn
    have h2 := (List.forall₂_iff_get.mp hy).2 j.val j.isLt (by simp)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h2
    have h2' : (Expr.encode (𝐜𝐨𝐝𝐞) hr E ℓ)[t.1]? = some (plusCodes ws hE z j) := by
      rw [← hj]; simpa using h2
    have e := Option.some.inj (h1.symm.trans h2')
    rw [← hj, plusRootPres_sel hid z j, ← e]
    simp [decMember_code]
  · have hk := kindAt_perm_of_kindIdx (𝐓𝐋𝐔) 1 E t.1 hk0
    rw [plusRootPres_perm hid z (by rwa [exists_get_iff_mem]) hk]
    rfl

/-- **On `Inv` the labelling of the root reads the labels named by the tuple at the variables of the text.** -/
theorem plusRootLab_agrees (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝) (words : List GroupWordNode)
    (hid : 𝒵 → ℕ → Fin 𝐝) {z : 𝒵} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    Agrees (𝐜𝐨𝐝𝐞) hr E (plusRootLab ws hE hid z) ps (List.ofFn (plusCodes ws hE z)) := by
  have hlk : (CExpr.varKinds c).length = ps.length := CExpr.length_varKinds (plusX X R ex) ws c hE
  have hkv := SymPlGH.Record.Direct.kindIdx_vars (plusX X R ex) ws c hE
  have hRR := plusCodes_readsRange hz
  have hN := plusCodes_names (words := words) (ws := ws) (hE := hE) hz
  refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  have hjk : j < (CExpr.varKinds c).length := by rw [hlk]; exact hj
  have hka : (Expr.kindIdx E)[ps[j]]? = some (kindCode (CExpr.varKinds c)[j]) :=
    (List.forall₂_iff_get.mp hkv).2 j hjk hj
  have hpres : plusRootPres ws hE hid z ps[j] = some (plusCodes ws hE z ⟨j, hj⟩) := by
    have := plusRootPres_sel (ws := ws) (hE := hE) hid z ⟨j, hj⟩
    rwa [List.get_eq_getElem] at this
  cases hv : (CExpr.varKinds c)[j] with
  | none =>
      rw [hv] at hka
      -- the occurrence sits at a coupon of the expansion
      have hlo : j < (CExpr.occLifts (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) 1 c).length := by
        rw [CExpr.length_occLifts]; exact hjk
      have hs := (CExpr.occLifts_isSome (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) 1 c j _
        (List.getElem?_eq_getElem hlo)).mp (by rw [List.getElem?_eq_getElem hjk, hv])
      obtain ⟨⟨k', ρ'⟩, ho⟩ := Option.isSome_iff_exists.mp hs
      have ho' : (CExpr.occLifts (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) 1 c)[j]? = some (some (k', ρ')) := by
        rw [List.getElem?_eq_getElem hlo, ho]
      obtain ⟨p, hp, hcp⟩ := occLifts_couponLifts (𝐓𝐋𝐔).σ (plusX X R ex) ws
        (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
        (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg) c hE 1 j k' ρ' ho'
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hp
      subst hp
      have hc' := getElem?_encode_fillL_coupon (𝐓𝐋𝐔).σ (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusAct X R ex) hr
        (plusRootPres ws hE hid z) 1 E _ hcp
      dsimp only at hc'
      change (Expr.encode (𝐜𝐨𝐝𝐞) hr E (plusRootLab ws hE hid z))[ps[j]]? = _
      unfold plusRootLab
      rw [hc', hpres]
      -- the label of an occurrence is the code of a list
      have hsel : ((CExpr.selectOf (plusX X R ex) ws hE ⟨j, hj⟩ : Fin _) : ℕ) = ps[j] := by
        rw [CExpr.selectOf_apply, List.get_eq_getElem]
      have hkind : (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE ⟨j, hj⟩) = .perm := by
        rw [← kindAt_val_eq_liftKindAt, hsel]
        exact kindAt_perm_of_kindIdx (𝐓𝐋𝐔) 1 E _ hka
      have hκ : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE ⟨j, hj⟩)).kindIndex =
          .perm := by
        rw [LiftedLetters.kindShape_kindIndex_liftKindAt, hkind]
      obtain ⟨g, -, hg, -⟩ := LiftedLetters.kindBlocks_perm (plusTD_laws X R ex) (le_refl _) (𝐜𝐨𝐝𝐞) hκ (hN ⟨j, hj⟩)
      rw [hg]
      simp [decMember_code]
  | some a =>
      rw [hv] at hka
      change (Expr.encode (𝐜𝐨𝐝𝐞) hr E (plusRootLab ws hE hid z))[ps[j]]? = _
      unfold plusRootLab
      rw [getElem?_encode_fillL_reader (𝐓𝐋𝐔).σ (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusAct X R ex) hr
        (plusRootPres ws hE hid z) 1 E _ a hka, hpres]
      have hlt := hRR.2 j a (by rw [List.getElem?_eq_getElem hjk, hv])
      rw [List.getElem?_ofFn] at hlt
      simp only [hj, Option.map_some, Option.getD_some] at hlt
      have hlt' : (plusCodes ws hE z ⟨j, hj⟩).val < (plusRD X R ex).readerCount a := by
        simpa using hlt
      simp only [Option.map_some, Option.getD_some, decSlot, hlt', ↓reduceDIte, Option.some.injEq]
      exact Fin.ext rfl

end Plus

end SymPlGH.Paper.Section14Record
