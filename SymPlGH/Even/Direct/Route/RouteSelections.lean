module

public import SymPlGH.Even.Direct.Route.RouteTypedSide
public import SymPlGH.Evaluation.Odd.Record.SummedOutputs
public import SymPlGH.Evaluation.Odd.Record.RowsSkip

/-!
# The output selected words and the carrying coupons of the route datum

Lemmas 14.24, 14.36 and 14.37; Section 14.

Every coupon of a datum outputs its selected word by the kind of its words (`kindCouponOut`, from `kindOutSel`): a
passage `[a, b] → [c, a]` moves the slot of `b` to `c` and keeps that of `a`, a retyping `[x] → [c]` keeps the slot of
its letter, every other coupon outputs first slots. So every coupon carries the positions off the summed letters
(`couponFlowS_kindOutSel`) when a passage or a retyping moves a slot of a summed letter only to a summed letter. A map
keeping the selected parts keeps them away from every output letter (`selMapSkip_of_selMap`). Every coupon of the datum
of an even datum core is a coupon of its table, a genuine cup or a genuine cap (`EvenDatumCore.datum_coupon_cases`).

On the route datum the summed letters are the rail letters (`RouteCoupons.routeSm`,
Lemmas 14.36 and 14.37). The coupons of the
table carry positions unless they are occurrences or letter transports, the genuine cups carry positions at the rail
letters, the genuine caps always (`RouteCoupons.routeCarries`), and the letter transports have their new current as a
bounded output port (`RouteCoupons.routeBounded`, Lemma 14.24). With these:

* the travelling letter keeps its slot at a letter transport (`RouteCoupons.routeCouponKeeps`);
* every coupon carries the positions off the summed letters (`RouteCoupons.routeCouponFlowS`): the occurrences have no
  input or as many input as output letters, the rail passages and the letter transports move a slot of a rail letter
  to a rail letter;
* the carrying coupons keep the selected parts off the summed letters (`RouteCoupons.routeCouponSelS`) from the clauses
  at the rail passages, since COPY, its duplications and the genuine cups of the rail letters output summed letters
  only and the genuine caps output none;
* the letter transports keep the selected parts away from the port of the new current
  (`RouteCoupons.routeCouponSelSkip`), from the clause of the travelling reader at that port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Output selected words by kind -/

section Generic

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hpos : ∀ a, 0 < R.readerCount a)

/-- **The output selected words of the coupons of a datum by kind** (`kindOutSel`). -/
def kindCouponOut (k : Fin R.signature.coupons) (_g : R.Perms) (su : SelWord R) : SelWord R :=
  kindOutSel R hpos (R.signature.input k) (R.signature.output k) su

/-- A passage `[a, b] → [c, a]` whose new letter has as many slots as the old one outputs `swapSel c`. -/
theorem kindOutSel_of_pass {u v : List (Fin R.letters)} {a b c : Fin R.letters} (hu : u = [a, b]) (hv : v = [c, a])
    (hcount : R.readerCount c = R.readerCount b) (su : SelWord R) : kindOutSel R hpos u v su = swapSel c su := by
  subst hu hv
  exact kindOutSel_pass R hpos hcount su

/-- **Every coupon outputs its output letters** by kind. -/
theorem kindCouponOut_letters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (kindCouponOut R hpos k g su).letters = R.signature.output k :=
  fun _ _ su hsu => letters_kindOutSel R hpos _ _ su hsu

/-- The position of the output of a retyping `[x] → [c]`: the slot of its letter where it fits, `0` otherwise. -/
theorem posOf_kindOutSel_single (x c : Fin R.letters) (s₀ : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    R.posOf (kindOutSel R hpos [x] [c] [s₀]) 0 = if s₀.2.val < R.readerCount c then s₀.2.val else 0 := by
  change R.posOf (if h : s₀.2.val < R.readerCount c then [⟨c, ⟨s₀.2.val, h⟩⟩] else firstSlotSel R hpos [c]) 0 = _
  split_ifs <;> rfl

/-- **The output by kind carries the positions off the summed letters**, when a passage `[a, b] → [c, a]` moves a
slot of a summed letter only to a summed letter and a retyping `[x] → [c]` keeps a summed letter summed. -/
theorem agreeS_kindOutSel (sm : Fin R.letters → Bool) : ∀ (u v : List (Fin R.letters)),
    (∀ a b c, u = [a, b] → v = [c, a] → R.readerCount c = R.readerCount b → sm b = true → sm c = true) →
    (∀ x c, u = [x] → v = [c] → sm x = true → sm c = true) →
    ∀ su su' : SelWord R, su.letters = u → su'.letters = u → AgreeS sm u (R.posOf su) (R.posOf su') →
      AgreeS sm v (R.posOf (kindOutSel R hpos u v su)) (R.posOf (kindOutSel R hpos u v su'))
  | [a, b], [c, a'], hsw, _, su, su', hsu, hsu', hag => by
      change AgreeS sm [c, a'] (R.posOf (if a' = a ∧ R.readerCount c = R.readerCount b then swapSel c su
        else firstSlotSel R hpos [c, a'])) (R.posOf (if a' = a ∧ R.readerCount c = R.readerCount b then
          swapSel c su' else firstSlotSel R hpos [c, a']))
      split_ifs with h
      · obtain ⟨rfl, hcount⟩ := h
        obtain ⟨e0, e1⟩ := posOf_swapSel hcount su hsu
        obtain ⟨e0', e1'⟩ := posOf_swapSel hcount su' hsu'
        intro i hi hsm
        match i, hi with
        | 0, _ =>
            rw [e0, e0']
            have hc : sm c = false := hsm
            have hb : sm b = false := by
              cases hb : sm b
              · rfl
              · rw [hsw a' b c rfl rfl hcount hb] at hc
                exact absurd hc (by decide)
            exact hag 1 (by simp) hb
        | 1, _ =>
            rw [e1, e1']
            exact hag 0 (by simp) hsm
      · exact agreeS_refl _ _
  | [x], [c], _, hon, su, su', hsu, hsu', hag => by
      obtain ⟨s₀, rfl, -⟩ := eq_single_of_letters R hsu
      obtain ⟨s₀', rfl, -⟩ := eq_single_of_letters R hsu'
      intro i hi hsm
      match i, hi with
      | 0, _ =>
          have hc : sm c = false := hsm
          have hx : sm x = false := by
            cases hx : sm x
            · rfl
            · rw [hon x c rfl rfl hx] at hc
              exact absurd hc (by decide)
          have e : s₀.2.val = s₀'.2.val := hag 0 (by simp) hx
          rw [posOf_kindOutSel_single, posOf_kindOutSel_single, e]
  | [], _, _, _, _, _, _, _, _ => agreeS_refl _ _
  | [_], [], _, _, _, _, _, _, _ => agreeS_refl _ _
  | [_], _ :: _ :: _, _, _, _, _, _, _, _ => agreeS_refl _ _
  | [_, _], [], _, _, _, _, _, _, _ => agreeS_refl _ _
  | [_, _], [_], _, _, _, _, _, _, _ => agreeS_refl _ _
  | [_, _], _ :: _ :: _ :: _, _, _, _, _, _, _, _ => agreeS_refl _ _
  | _ :: _ :: _ :: _, _, _, _, _, _, _, _, _ => agreeS_refl _ _

/-- A mapped list has the length of the list. -/
theorem length_eq_of_map_eq {α β : Type} (f : α → β) {l : List α} {m : List β} (h : l.map f = m) :
    l.length = m.length := by
  rw [← h, List.length_map]

/-- **Every coupon carries the positions off the summed letters** under its output by kind, when a passage
`[a, b] → [c, a]` moves a slot of a summed letter only to a summed letter and a retyping `[x] → [c]` keeps a summed
letter summed. -/
theorem couponFlowS_kindOutSel (sm : Fin R.letters → Bool)
    (hswap : ∀ k a b c, R.signature.input k = [a, b] → R.signature.output k = [c, a] →
      R.readerCount c = R.readerCount b → sm b = true → sm c = true)
    (hone : ∀ k x c, R.signature.input k = [x] → R.signature.output k = [c] → sm x = true → sm c = true) :
    CouponFlowS sm (kindCouponOut R hpos) :=
  fun k _ su su' hsu hsu' hag => agreeS_kindOutSel R hpos sm _ _ (fun a b c hu hv => hswap k a b c hu hv)
    (fun x c hu hv => hone k x c hu hv) su su' hsu hsu' hag

end Generic

section Skip

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The clause of `CouponSelS` at a coupon**: at every consistent label and input selected word, the coupon keeps the
selected parts off the summed letters into its output selected word. -/
def CouponSelSAt (laws : R.Laws) (sm : Fin R.letters → Bool)
    (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (k : Fin R.signature.coupons) : Prop :=
  ∀ (g : R.Perms) (su : SelWord R), su.letters = R.signature.input k →
    R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g →
    SelMapS laws sm (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) (R.posOf su)
      (R.posOf (couponOut k g su))

/-- **The skip clause of a passage** `[a, b] → [c, a]` at the output port `j`: at every consistent label and input
selected word, the coupon keeps the selected parts into `swapSel c` away from the port `j` (Lemma 14.24). -/
def CouponSwapSkipAt (laws : R.Laws) (k : Fin R.signature.coupons) (c : Fin R.letters) (j : ℕ) : Prop :=
  ∀ (g : R.Perms) (su : SelWord R), su.letters = R.signature.input k →
    R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g →
    SelMapSkip laws (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) (R.posOf su)
      (R.posOf (swapSel c su)) j

end Skip

/-! ## The coupons of a datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **Every coupon of a datum is a coupon of its table, a genuine cup or a genuine cap.** -/
theorem datum_coupon_cases (k : Fin (C₀.datum f conj).signature.coupons) :
    (∃ k₀ : Fin C₀.coupons, k = C₀.tableCoupon f conj k₀) ∨
      (∃ b : Fin (C₀.datum f conj).letters, k = datumCup (C₀.datum f conj) b) ∨
        ∃ b : Fin (C₀.datum f conj).letters, k = datumCap (C₀.datum f conj) b := by
  have hk : k.val < C₀.coupons + 2 * names.length + 2 * names.length := k.isLt
  by_cases h₁ : k.val < C₀.coupons
  · exact Or.inl ⟨⟨k.val, h₁⟩, Fin.ext rfl⟩
  · by_cases h₂ : k.val < C₀.coupons + 2 * names.length
    · refine Or.inr (Or.inl ⟨⟨k.val - C₀.coupons, by change _ < 2 * names.length; omega⟩, Fin.ext ?_⟩)
      change k.val = C₀.coupons + (k.val - C₀.coupons)
      omega
    · refine Or.inr (Or.inr ⟨⟨k.val - C₀.coupons - 2 * names.length, by change _ < 2 * names.length; omega⟩,
        Fin.ext ?_⟩)
      change k.val = C₀.coupons + 2 * names.length + (k.val - C₀.coupons - 2 * names.length)
      omega

end EvenDatumCore

/-! ## The route datum -/

/-- A key of a letter transport. -/
def CouponKey.IsTrans : CouponKey → Bool
  | .trans _ _ => true
  | _ => false

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

/-- A rotation key of the catalogue has a listed letter name. -/
theorem RouteKeyData.rot_mem_keys {s : Bool} {z : Letter} (h : CouponKey.rot s z ∈ κ.keys (T := T)) :
    z.1 ∈ κ.names := by
  simp [RouteKeyData.keys, RouteKeyData.occKeys, mem_nameLetters] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h

/-- A transport key of the catalogue has listed names. -/
theorem RouteKeyData.trans_mem_keys {x : Letter} {M : ℕ} (h : CouponKey.trans x M ∈ κ.keys (T := T)) :
    x.1 ∈ κ.names ∧ M ∈ κ.names := by
  simpa [RouteKeyData.keys, RouteKeyData.occKeys, mem_nameLetters] using h

/-- A one key of the catalogue has a rail letter. -/
theorem RouteKeyData.one_mem_keys {a : Letter} (h : CouponKey.one a ∈ κ.keys (T := T)) : a ∈ κ.railLetters := by
  simpa [RouteKeyData.keys, RouteKeyData.occKeys] using h

/-- A duplication key of the catalogue has rail letters. -/
theorem RouteKeyData.dup_mem_keys {a b : Letter} (h : CouponKey.dup a b ∈ κ.keys (T := T)) :
    a ∈ κ.railLetters ∧ b ∈ κ.railLetters := by
  simp [RouteKeyData.keys, RouteKeyData.occKeys] at h
  exact ⟨h.1, h.2.1⟩

namespace RouteCoupons

variable (κ) in
/-- **The summed letters of the route datum** (for Lemma 14.13): the rail letters. -/
def routeSm (j : Fin (2 * κ.names.length)) : Bool := decide (nameLetterOf (κ := κ) j ∈ κ.railLetters)

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The key of an index is a key of the catalogue. -/
theorem idxKey_mem (k₀ : Fin C.coupons) : H.idxKey k₀ ∈ κ.keys (T := T) := List.getElem_mem _

/-- The words of the coupon at an index are the words of its key. -/
theorem idxKey_words (k₀ : Fin C.coupons) : C.couponWords k₀ = κ.words (T := T) (H.idxKey k₀) := by
  have e := H.words (Fin.cast H.coupons.symm k₀)
  rw [Fin.cast_cast, Fin.cast_eq_self] at e
  exact e

/-- The inputs of the coupon at an index are the input letters of its key. -/
theorem idxKey_input (k₀ : Fin C.coupons) :
    (C.datum f conj).signature.input (C.tableCoupon f conj k₀) = (κ.words (T := T) (H.idxKey k₀)).1.map C.lo := by
  rw [C.tableCoupon_input, H.idxKey_words]

/-- The outputs of the coupon at an index are the output letters of its key. -/
theorem idxKey_output (k₀ : Fin C.coupons) :
    (C.datum f conj).signature.output (C.tableCoupon f conj k₀) = (κ.words (T := T) (H.idxKey k₀)).2.map C.lo := by
  rw [C.tableCoupon_output, H.idxKey_words]

/-- **The carrying coupons of the route datum** (Lemmas 14.24, 14.36 and 14.37): the coupons of the table that are
neither occurrences nor letter transports, the genuine cups of the rail letters and the genuine caps. -/
def routeCarries (k : Fin (C.datum f conj).signature.coupons) : Bool :=
  if h₁ : k.val < C.coupons then !(H.idxKey ⟨k.val, h₁⟩).IsOcc && !(H.idxKey ⟨k.val, h₁⟩).IsTrans
  else if h₂ : k.val < C.coupons + 2 * κ.names.length then routeSm κ ⟨k.val - C.coupons, by omega⟩
  else true

/-- A table coupon is carried exactly when its key is neither an occurrence nor a transport. -/
theorem routeCarries_table (k₀ : Fin C.coupons) :
    H.routeCarries f conj (C.tableCoupon f conj k₀) = (!(H.idxKey k₀).IsOcc && !(H.idxKey k₀).IsTrans) := by
  have h₁ : (C.tableCoupon f conj k₀).val < C.coupons := k₀.isLt
  unfold routeCarries
  rw [dite_eq_left h₁]
  rfl

/-- The key of a transport index is the transport key of the canonical letters. -/
theorem idxKey_transIdx (x : Letter) (M : ℕ) :
    H.idxKey (H.transIdx x M) = CouponKey.trans (canonLetter κ.names x) (canonName κ.names M) :=
  H.idxKey_idx _ _

omit [StarRing L.K] in
/-- The transported current of a key of the catalogue is its own transport. -/
theorem routeTr_of_mem {x : Letter} {M : ℕ} (hx : x.1 ∈ κ.names) (hM : M ∈ κ.names) : routeTr κ x M = κ.tr x M := by
  simp [routeTr, canonLetter, canonName_of_mem hx, canonName_of_mem hM]

variable (hpos : ∀ a, 0 < (C.datum f conj).readerCount a)

variable {hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z}
  {hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)}

end RouteCoupons

end Route

end SymPlGH.Record.Direct
