module

public import SymPlGH.Even.Direct.Route.RouteCopyKeys
public import SymPlGH.Even.Direct.Route.RouteIndices

/-!
# Every coupon of the datum of the route reads zero or is a bank member

Section 13 (the coupons of the probe bank are actual), Theorem 14.1 and Lemma 14.37.

A coupon whose words consist of old letters and whose entries are a nonzero multiple of the compression of an actual
gadget between their physical words is a bank member at the charts of its words (`EvenDatumCore.couponMem_compress`).
Over the datum of the route catalogue, every coupon reads zero or is a bank member (`RouteCoupons.memCoupon_route`):
the old occurrences by `ActualFor.coupons`, the rail passages through old letters by `ActualLetter.crossing`, COPY on
the rail letters by the placed gadgets of the unit state and of the duplication of a strand, the letter transports
through old letters from their placed gadgets (Section 14), and, as named hypotheses, the
occurrences of the further labels
(the decoders and corners at their listed words) as bank members, and the passages of the dual rails from the right
and the rail passages and transports through the physical letters as reading zero or bank members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

/-- **The table coupon of an old label is the old coupon.** -/
theorem ReplayTable.alphabet_coupon_old {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {l : ℕ}
    (hl : l ∈ T.oldLabels) : T.alphabet.coupon l = T.old.coupon l := by
  have h1 : l ≠ T.strip false := fun e => (T.stripDistinct.2 false).2.2.2 (e ▸ hl)
  have h2 : l ≠ T.strip true := fun e => (T.stripDistinct.2 true).2.2.2 (e ▸ hl)
  have h3 : l ≠ T.L.copy := fun e => T.physicalLabels.1 (e ▸ hl)
  have h4 : l ≠ T.L.cornerP := fun e => T.physicalLabels.2.1 (e ▸ hl)
  have h5 : l ≠ T.L.cornerQ := fun e => T.physicalLabels.2.2 (e ▸ hl)
  funext U V o i
  simp [ReplayTable.alphabet, physicalAlphabet, h1, h2, h3, h4, h5]

section Compress

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation} [StarRing L.K]
  (ι : P.field.K →+* L.K) (period : ℕ) (ι_emb : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)
  (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))

include ι_emb star_emb in
/-- **A coupon whose entries are a multiple of the compression of an actual gadget between the physical words of
two words of old letters is a bank member at the charts of its words** (Section 13 and Theorem 14.1). -/
theorem EvenDatumCore.couponMem_compress {names : List ℕ} (T : ReplayTable L.K)
    (C : EvenDatumCore L.K L.complexEmbedding names T.alphabet.dim) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K} {current : ℕ → List R₀.PortCurrent}
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (T.alphabet.dim names[i])))
    (placed : ∀ x ∈ T.oldLetters, (pl (C.nameIdx x)).PlacedAs (fine x) ((current x).map (R₀.loosenCurrent period))
      (fun a c => L.complexEmbedding (embed x a c)))
    (old : ∀ x ∈ T.oldLetters, x ∈ names) (k : Fin C.coupons) (U V : Word)
    (hwU : (C.couponWords k).1 = U) (hwV : (C.couponWords k).2 = V)
    (hU : ∀ a ∈ U, a.1 ∈ T.oldLetters) (hV : ∀ a ∈ V, a.1 ∈ T.oldLetters)
    (G : MarkedRectangularOperator R₀ (wordFine fine U).get (wordFine fine V).get
      (currentAt R₀ (wordCurrent R₀ current U)) (currentAt R₀ (wordCurrent R₀ current V)))
    (s : L.K) (hs : s ≠ 0)
    (hE : ∀ o i, Valid T.alphabet.dim V o → Valid T.alphabet.dim U i →
      C.couponTable k o i = s * compress ι fine embed U V G.table o i) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  have hN := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem G))
  have e1 : ∀ W : Word, (fun j : Fin (wordFine fine W).length => (wordFine fine W).getD j.val false) =
      (wordFine fine W).get := fun W => funext fun j => by rw [List.get_eq_getElem, List.getD_eq_getElem]
  have e3 : ∀ W : Word, (fun j : Fin (wordFine fine W).length => currentAt (localExt R₀ period ι)
      (wordCurrent (localExt R₀ period ι) (fun x => (current x).map (R₀.loosenCurrent period)) W) j) =
      R₀.loosenCurrent period ∘ currentAt R₀ (wordCurrent R₀ current W) := fun W => funext fun j => by
    show (wordCurrent (R₀.phaseLoosened period) (fun x => (current x).map (R₀.loosenCurrent period)) W).getD j.val 0 =
      R₀.loosenCurrent period ((wordCurrent R₀ current W).getD j.val 0)
    rw [wordCurrent_loosen]
    exact (currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ j).symm
  refine C.couponMem_of_physical R₀ ι period f conj hf codePl pl fine
    (fun x a c => L.complexEmbedding (embed x a c)) (fun x => (current x).map (R₀.loosenCurrent period)) k U V hwU hwV
    (fun a ha => ⟨old a.1 (hU a ha), placed a.1 (hU a ha)⟩) (fun a ha => ⟨old a.1 (hV a ha), placed a.1 (hV a ha)⟩)
    (N := G.table.map P.field.complexEmbedding) (by rw [e1, e1, e3, e3]; exact hN) s hs ?_
  intro o i ho hi
  rw [hE o i ho hi]
  exact compress_read ι ι_emb star_emb _ _ _ _ _ _ _ _

/-- The conditions on the letters of each kind of key of the catalogue. -/
def RouteKeyData.KeyCond {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (κ : RouteKeyData (K := K)) :
    CouponKey → Prop
  | .occ l u v => (l ∈ T.oldLabels ∨ l ∈ κ.extraLabels) ∧ (u, v) ∈ routeTypes T κ.couponType κ.extraTypes l
  | .rail _ x => x.1 ∈ κ.names
  | .rot _ z => z.1 ∈ κ.names
  | .one a => a ∈ κ.railLetters
  | .dup a b => a ∈ κ.railLetters ∧ b ∈ κ.railLetters ∧ b.1 = a.1
  | .trans x M => x.1 ∈ κ.names ∧ M ∈ κ.names

/-- **Every key of the catalogue satisfies the conditions of its kind.** -/
theorem RouteKeyData.mem_keys_cases {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (κ : RouteKeyData (K := K))
    {key : CouponKey} (h : key ∈ κ.keys (T := T)) : κ.KeyCond T key := by
  cases key with
  | occ l u v => exact (mem_keys_occ κ).mp h
  | rail s x =>
    simp only [RouteKeyData.keys, RouteKeyData.occKeys, List.mem_append, List.mem_flatMap, List.mem_map,
      mem_nameLetters] at h
    rcases h with ((((⟨_, _, _, _, h⟩ | ⟨_, _, x', hx, h⟩) | ⟨_, _, _, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, _, _, h⟩) |
      ⟨_, _, _, _, h⟩ <;> cases h
    exact hx
  | rot s z =>
    simp only [RouteKeyData.keys, RouteKeyData.occKeys, List.mem_append, List.mem_flatMap, List.mem_map,
      mem_nameLetters] at h
    rcases h with ((((⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) | ⟨_, _, z', hz, h⟩) | ⟨_, _, h⟩) | ⟨_, _, _, _, h⟩) |
      ⟨_, _, _, _, h⟩ <;> cases h
    exact hz
  | one a =>
    simp only [RouteKeyData.keys, RouteKeyData.occKeys, List.mem_append, List.mem_flatMap, List.mem_map,
      mem_nameLetters] at h
    rcases h with ((((⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) | ⟨_, _, _, _, h⟩) | ⟨a', ha, h⟩) | ⟨_, _, _, _, h⟩) |
      ⟨_, _, _, _, h⟩ <;> cases h
    exact ha
  | dup a b =>
    simp only [RouteKeyData.keys, RouteKeyData.occKeys, List.mem_append, List.mem_flatMap, List.mem_map,
      mem_nameLetters, List.mem_filter, decide_eq_true_eq] at h
    rcases h with ((((⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) | ⟨_, _, _, _, h⟩) | ⟨_, _, h⟩) | ⟨a', ha, b', ⟨hb, hab⟩, h⟩) |
      ⟨_, _, _, _, h⟩ <;> cases h
    exact ⟨ha, hb, hab⟩
  | trans x M =>
    simp only [RouteKeyData.keys, RouteKeyData.occKeys, List.mem_append, List.mem_flatMap, List.mem_map,
      mem_nameLetters] at h
    rcases h with ((((⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) | ⟨_, _, _, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, _, _, h⟩) |
      ⟨x', hx, M', hM, h⟩ <;> cases h
    exact ⟨hx, hM⟩

omit [StarRing L.K] in
/-- **A coupon with zero entries reads zero** (Lemma 14.34): the tensor of the datum at a coupon of
the table whose entries
vanish is the zero matrix. -/
theorem EvenDatumCore.alphRead_coupon_eq_zero {names : List ℕ} {dimOf : ℕ → ℕ}
    (C : EvenDatumCore L.K L.complexEmbedding names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin C.coupons)
    (h : ∀ o i, C.couponTable k o i = 0) :
    (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 := by
  ext o i
  change L.complexEmbedding ((C.datum f conj).coupon k ((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k) o)
    ((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k) i)) = 0
  refine (congrArg L.complexEmbedding (C.coupon_entry hf (RingHom.id L.K) (fun _ => rfl) k _ _)).trans ?_
  rw [RingHom.id_apply, h, map_zero]

include ι_emb star_emb in
/-- **Every coupon of the datum of the route reads zero or is a bank member at the charts of its words** (Section 13
and Theorem 14.1): the hypothesis `memCoupon` of the probe bank, from the actual table, the placements of the old
letters and of the strands, the placed gadgets of the unit state and duplication of a strand and of the letter
transports, the named memberships of the keys of the further labels, and the keys of the dual rails and of the
passages and transports through physical letters reading zero or bank members. -/
theorem RouteCoupons.memCoupon_route (T : ReplayTable L.K) (κ : RouteKeyData (K := L.K))
    (C : EvenDatumCore L.K L.complexEmbedding κ.names T.alphabet.dim) (H : RouteCoupons κ (T := T) C)
    (f : ℂ → L.K) (conj : L.K →+* L.K) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K} {current : ℕ → List R₀.PortCurrent}
    {codeWord : ℕ → List Bool} {codeCurrent : ℕ → List R₀.PortCurrent}
    {codeEmbed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K}
    (actual : ReplayTable.ActualFor R₀ ι T fine embed current κ.couponType codeWord codeCurrent codeEmbed)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin κ.names.length, PortPlacement (localExt R₀ period ι) (Fin (T.alphabet.dim κ.names[i])))
    (placed : ∀ x ∈ T.oldLetters, (pl (C.nameIdx x)).PlacedAs (fine x) ((current x).map (R₀.loosenCurrent period))
      (fun a c => L.complexEmbedding (embed x a c)))
    (old : ∀ x ∈ T.oldLetters, x ∈ κ.names) (hq : T.q = q)
    (strandNames : ∀ s, T.L.strand s ∈ κ.names)
    (placedRail : ∀ s, (pl (C.nameIdx (T.L.strand s))).PlacedAs [s] [0] (railEmbed s))
    (railStrand : ∀ a ∈ κ.railLetters, ∃ s, a.1 = T.L.strand s)
    (unit : ∀ s, ∃ (G : MarkedRectangularOperator R₀ (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0)
      (c0 : P.field.K), c0 ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c0 else 0)
    (dup : ∀ s, ∃ (G : MarkedRectangularOperator R₀ (fun _ : Fin 1 => s)
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0 (Fin.append (0 : Fin 1 → R₀.PortCurrent) 0))
      (c0 : P.field.K), c0 ≠ 0 ∧ ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c0 else 0)
    (transActual : ∀ (x : Letter) (M : ℕ), x.1 ∈ T.oldLetters → M ∈ T.oldLetters → κ.tr x M ∈ T.oldLetters →
      κ.transE x M = 0 ∨
      ∃ (G : MarkedRectangularOperator R₀ (wordFine fine [x, (M, false)]).get
          (wordFine fine [(κ.tr x M, false), x]).get (currentAt R₀ (wordCurrent R₀ current [x, (M, false)]))
          (currentAt R₀ (wordCurrent R₀ current [(κ.tr x M, false), x])))
        (s : L.K), s ≠ 0 ∧ ∀ o i, Valid T.alphabet.dim [(κ.tr x M, false), x] o →
          Valid T.alphabet.dim [x, (M, false)] i →
            κ.transE x M o i = s * compress ι fine embed [x, (M, false)] [(κ.tr x M, false), x] G.table o i)
    (extraMem : ∀ l ∈ κ.extraLabels, l ∉ T.oldLabels → ∀ t ∈ κ.extraTypes l, ∀ k : Fin C.coupons,
      C.couponWords k = t → C.couponTable k = T.alphabet.coupon l t.1 t.2 →
        C.CouponMem R₀ ι period f conj codePl pl k)
    (rotMem : ∀ (s : Bool) (z : Letter), z.1 ∈ κ.names → ∀ k : Fin C.coupons,
      C.couponWords k = κ.rotW s z → C.couponTable k = κ.rotE s z →
        (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨ C.CouponMem R₀ ι period f conj codePl pl k)
    (railMem : ∀ (s : Bool) (x : Letter), x.1 ∈ κ.names → x.1 ∉ T.oldLetters → ∀ k : Fin C.coupons,
      C.couponWords k = κ.words (T := T) (.rail s x) → C.couponTable k = κ.table (T := T) (.rail s x) →
        (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨ C.CouponMem R₀ ι period f conj codePl pl k)
    (transMem : ∀ (x : Letter) (M : ℕ), x.1 ∈ κ.names → M ∈ κ.names →
      ¬ (x.1 ∈ T.oldLetters ∧ M ∈ T.oldLetters ∧ κ.tr x M ∈ T.oldLetters) → ∀ k : Fin C.coupons,
        C.couponWords k = κ.words (T := T) (.trans x M) → C.couponTable k = κ.transE x M →
          (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨ C.CouponMem R₀ ι period f conj codePl pl k)
    (k : Fin C.coupons) :
    (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨ C.CouponMem R₀ ι period f conj codePl pl k := by
  set k' : Fin (routeCatalogue κ (T := T)).coupons := Fin.cast H.coupons.symm k
  have hk : Fin.cast H.coupons k' = k := Fin.ext rfl
  have hwk : C.couponWords k = κ.words (T := T) (routeCatalogue κ (T := T)).keys[k'] := by
    rw [← hk, H.words]
    rfl
  have htk : C.couponTable k = κ.table (T := T) (routeCatalogue κ (T := T)).keys[k'] := by
    rw [← hk, H.table]
    rfl
  have hmem := κ.mem_keys_cases (T := T) (List.getElem_mem (l := (routeCatalogue κ (T := T)).keys) k'.isLt)
  generalize (routeCatalogue κ (T := T)).keys[k'] = key at hwk htk hmem
  have dimA : ∀ s, T.alphabet.dim (T.L.strand s) = q := fun s => (T.dim_strand s).trans hq
  cases key with
  | occ l u v =>
    refine Or.inr ?_
    by_cases hl : l ∈ T.oldLabels
    · have huv : (u, v) = κ.couponType l := by
        have := hmem.2
        simp only [routeTypes, hl, ↓reduceIte, List.mem_singleton] at this
        exact this
      refine C.memCoupon_old R₀ ι ι_emb star_emb period T f conj hf actual codePl pl placed old k hl
        (hwk.trans huv) fun o i => ?_
      rw [htk, hwk]
      exact congrFun (congrFun (congrFun (congrFun (T.alphabet_coupon_old hl) u) v) o) i
    · have hle : l ∈ κ.extraLabels := hmem.1.resolve_left hl
      have ht : (u, v) ∈ κ.extraTypes l := by
        have := hmem.2
        simp only [routeTypes, hl, ↓reduceIte] at this
        exact this
      exact extraMem l hle hl (u, v) ht k hwk htk
  | rail s x =>
    by_cases hx : x.1 ∈ T.oldLetters
    · exact Or.inr (C.couponMem_rail R₀ ι period ι_emb star_emb T f conj hf actual codePl pl placed old s
        (strandNames s) (placedRail s) hq x hx k hwk (fun o i => by rw [htk]; rfl))
    · exact railMem s x hmem hx k hwk htk
  | rot s z => exact rotMem s z hmem k hwk htk
  | one a =>
    refine Or.inr ?_
    obtain ⟨s, hs⟩ := railStrand a hmem
    obtain ⟨a1, ao⟩ := a
    simp only at hs
    subst hs
    exact C.couponMem_copyOne R₀ ι period ι_emb f conj hf codePl pl (T.L.strand s) s (strandNames s) (placedRail s)
      (dimA s) (unit s) ao k hwk (fun o i => by rw [htk]; rfl)
  | dup a b =>
    refine Or.inr ?_
    obtain ⟨s, hs⟩ := railStrand a hmem.1
    obtain ⟨a1, ao⟩ := a
    obtain ⟨b1, bo⟩ := b
    have hab : b1 = a1 := hmem.2.2
    simp only at hs
    subst hs hab
    exact C.couponMem_copyDup R₀ ι period ι_emb f conj hf codePl pl (T.L.strand s) s (strandNames s)
      (placedRail s) (dimA s) (dup s) ao bo k hwk (fun o i => by rw [htk]; rfl)
  | trans x M =>
    by_cases hall : x.1 ∈ T.oldLetters ∧ M ∈ T.oldLetters ∧ κ.tr x M ∈ T.oldLetters
    · rcases transActual x M hall.1 hall.2.1 hall.2.2 with h0 | ⟨G, s, hs, hG⟩
      · left
        exact C.alphRead_coupon_eq_zero f conj hf k (fun o i => by
          rw [htk]
          exact congrFun (congrFun h0 o) i)
      right
      refine C.couponMem_compress R₀ ι period ι_emb star_emb T f conj hf codePl pl placed old k _ _
        (congrArg Prod.fst hwk) (congrArg Prod.snd hwk) ?_ ?_ G s hs fun o i ho hi => ?_
      · intro a ha
        change a ∈ [x, (M, false)] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hall.1
        · exact hall.2.1
      · intro a ha
        change a ∈ [(κ.tr x M, false), x] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hall.2.2
        · exact hall.1
      · rw [htk]
        exact hG o i ho hi
    · exact transMem x M hmem.1 hmem.2 hall k hwk htk

end Compress

end SymPlGH.Record.Direct
