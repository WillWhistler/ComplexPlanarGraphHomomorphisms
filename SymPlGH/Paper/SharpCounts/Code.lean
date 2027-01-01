module

public import SymPlGH.Paper.SharpCounts.Itemised

/-!
# The itemised bounds of Theorem 42.2 are decided by a computation

The number `n_wt` of nonzero weights is computed from the listed pairs: normalized (`normPat`), with the zero patterns
removed and each pair listed once (`shoreCodes`), they are in bijection with the nonzero weights
(`card_shoreWeights`), so `nWeightsCode = nWeights` (`nWeightsCode_eq`). The itemised bounds of Theorem 42.2 are the
value `true` of a Boolean test on the parts and the candidate (`itemisedB_iff`), which is primitive recursive
(`itemisedB_primrec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Decision.Branch SymPlGH.Decision.Even.Bound
open scoped BigOperators

/-! ### Lists through left folds -/

section Folds

variable {α β : Type*} [Primcodable α] [Primcodable β]

omit [Primcodable α] [Primcodable β] in
theorem foldl_and_eq (p : β → Bool) : ∀ (l : List β) (init : Bool),
    l.foldl (fun r b => r && p b) init = (init && l.all p)
  | [], init => by simp
  | b :: l, init => by rw [List.foldl_cons, foldl_and_eq p l, List.all_cons, Bool.and_assoc]

theorem primrec_all {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have h := Primrec.list_foldl (h := fun a (q : Bool × β) => q.1 && p a q.2) hf (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  exact h.of_eq fun a => by rw [foldl_and_eq, Bool.true_and]

omit [Primcodable α] [Primcodable β] in
theorem foldl_count_eq (p : β → Bool) : ∀ (l : List β) (init : ℕ),
    l.foldl (fun n b => n + cond (p b) 1 0) init = init + (l.filter p).length
  | [], init => by simp
  | b :: l, init => by
    rw [List.foldl_cons, foldl_count_eq p l, List.filter_cons]
    cases p b <;> simp
    ring

theorem primrec_count {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => ((f a).filter (p a)).length := by
  have h := Primrec.list_foldl (h := fun a (q : ℕ × β) => q.1 + cond (p a q.2) 1 0) hf (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.cond (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const 1)
        (Primrec.const 0))).to₂
  exact h.of_eq fun a => by rw [foldl_count_eq, Nat.zero_add]

theorem primrec_prod {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => (f a).prod := by
  have h := Primrec.list_foldl (h := fun _ (q : ℕ × ℕ) => q.1 * q.2) hf (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun a => ?_
  rw [List.prod_eq_foldl]

end Folds

theorem decide_le_primrec {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a ≤ g a) :=
  (Primrec.nat_le.comp hf hg).decide

/-! ### The number of nonzero weights by a computation -/

/-- **A normalized pattern**: `n` exponents, read modulo `M`. -/
def normPat (M n : ℕ) (f : Pat) : Pat := (List.range n).map fun x => (f.getD x none).map (· % M)

/-- **The codes of the nonzero weights of a shore**: the listed pairs with normalized patterns, without the zero
patterns, each listed once. -/
def shoreCodes (t n : ℕ) (L : List (ℕ × Pat)) : List (ℕ × Pat) :=
  ((L.map fun e => (e.1, normPat (2 ^ t) n e.2)).filter fun e => !patZero e.2).foldl insertNew []

/-- **The number of nonzero weights of the two sides, by a computation.** -/
def nWeightsCode (d : CycCode) : ℕ :=
  (shoreCodes d.1 d.2.2.1 (shorePairs d false)).length + (shoreCodes d.1 d.2.2.1 (shorePairs d true)).length

theorem getD_normPat {M n x : ℕ} (f : Pat) (hx : x < n) :
    (normPat M n f).getD x none = (f.getD x none).map (· % M) := by
  unfold normPat
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getElem_range]

theorem patFun_normPat (t n : ℕ) (f : Pat) : patFun t n (normPat (2 ^ t) n f) = patFun t n f := by
  funext x
  simp only [patFun, patVal, getD_normPat f x.isLt]
  rcases f.getD x none with _ | v
  · rfl
  · exact pow_mod_of_pow_eq_one (zetaTwo_pow t) v

theorem normalPair_normPat (t n k G : ℕ) (hk : k < G) (f : Pat) :
    NormalPair G (2 ^ t) n (k, normPat (2 ^ t) n f) := by
  refine ⟨hk, by simp [normPat], fun x e he => ?_⟩
  by_cases hx : x < n
  · rw [getD_normPat f hx] at he
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 he
    exact Nat.mod_lt _ (Nat.two_pow_pos t)
  · rw [List.getD_eq_default _ _ (by simp [normPat]; omega)] at he
    cases he

theorem getD_eq_none_of_patZero {g : Pat} (h : patZero g = true) (x : ℕ) : g.getD x none = none := by
  unfold patZero at h
  rw [List.all_eq_true] at h
  by_cases hx : x < g.length
  · rw [List.getD_eq_getElem _ _ hx]
    have := h _ (List.getElem_mem hx)
    rcases e : g[x] with _ | v
    · rfl
    · rw [e] at this; exact absurd this (by simp)
  · exact List.getD_eq_default _ _ (by omega)

theorem patZero_normPat_iff (t n : ℕ) (f : Pat) :
    patZero (normPat (2 ^ t) n f) = false ↔ patFun t n f ≠ 0 := by
  constructor
  · intro h
    rw [← patFun_normPat]
    exact patFun_ne_zero (normalPair_normPat t n 0 1 Nat.one_pos f) h
  · intro h
    by_contra h'
    rw [Bool.not_eq_false] at h'
    apply h
    rw [← patFun_normPat]
    funext x
    simp only [patFun, patVal, getD_eq_none_of_patZero h' x.val, Option.elim, Pi.zero_apply]

theorem nodup_foldl_insertNew (l : List (ℕ × Pat)) : (l.foldl insertNew []).Nodup :=
  foldl_induction (fun S : List (ℕ × Pat) => S.Nodup) insertNew l [] List.nodup_nil
    fun _ b _ h => nodup_insertNew h b

theorem mem_foldl_insertNew_iff (l : List (ℕ × Pat)) (e : ℕ × Pat) : e ∈ l.foldl insertNew [] ↔ e ∈ l := by
  constructor
  · intro h
    rcases mem_foldl_insertNew (fun b => b) l [] h with h | ⟨b, hb, rfl⟩
    · cases h
    · exact hb
  · intro h
    exact foldl_insertNew_mem_self (fun b => b) l [] h

/-- **The codes of the nonzero weights of a shore are as many as its nonzero weights.** -/
theorem card_shoreWeights (t n : ℕ) (L : List (ℕ × Pat)) :
    (shoreWeights t n L).card = (shoreCodes t n L).length := by
  classical
  set S := shoreCodes t n L with hS
  have hnd : S.Nodup := nodup_foldl_insertNew _
  have hmem : ∀ e, e ∈ S ↔ ∃ e₀ ∈ L, e = (e₀.1, normPat (2 ^ t) n e₀.2) ∧ patFun t n e₀.2 ≠ 0 := by
    intro e
    rw [hS, shoreCodes, mem_foldl_insertNew_iff, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩, hz⟩
      exact ⟨e₀, he₀, rfl, (patZero_normPat_iff t n e₀.2).1 (by simpa using hz)⟩
    · rintro ⟨e₀, he₀, rfl, hz⟩
      exact ⟨⟨e₀, he₀, rfl⟩, by simpa using (patZero_normPat_iff t n e₀.2).2 hz⟩
  have hinj : ∀ e ∈ S, ∀ e' ∈ S, (fun e : ℕ × Pat => (e.1, patFun t n e.2)) e =
      (fun e : ℕ × Pat => (e.1, patFun t n e.2)) e' → e = e' := by
    intro e he e' he' h
    obtain ⟨e₀, -, rfl, -⟩ := (hmem e).1 he
    obtain ⟨e₀', -, rfl, -⟩ := (hmem e').1 he'
    exact eq_of_patFun_eq (normalPair_normPat t n _ (e₀.1 + e₀'.1 + 1) (by omega) _)
      (normalPair_normPat t n _ (e₀.1 + e₀'.1 + 1) (by omega) _) h
  have hnd' : (S.map fun e : ℕ × Pat => (e.1, patFun t n e.2)).Nodup := hnd.map_on hinj
  rw [← List.length_map (f := fun e : ℕ × Pat => (e.1, patFun t n e.2)), ← List.toFinset_card_of_nodup hnd']
  congr 1
  ext p
  unfold shoreWeights
  rw [List.mem_toFinset, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨⟨e₀, he₀, rfl⟩, hz⟩
    refine ⟨(e₀.1, normPat (2 ^ t) n e₀.2), (hmem _).2 ⟨e₀, he₀, rfl, of_decide_eq_true hz⟩, ?_⟩
    simp only [patFun_normPat]
  · rintro ⟨e, he, rfl⟩
    obtain ⟨e₀, he₀, rfl, hz⟩ := (hmem e).1 he
    refine ⟨⟨e₀, he₀, ?_⟩, ?_⟩
    · simp only [patFun_normPat]
    · exact decide_eq_true (by simpa only [patFun_normPat] using hz)

theorem nWeightsCode_eq (d : CycCode) : nWeightsCode d = nWeights d := by
  rw [nWeightsCode, nWeights, card_shoreWeights, card_shoreWeights]

/-! ### The Boolean test of the itemised bounds -/

/-- **The Boolean test of the itemised bounds of Theorem 42.2** for parts `D` at a candidate `w` of a code `c`. -/
def itemisedB (c : SheetCode) (D : EvenParts) (w : PrimCert) : Bool :=
  decide ((D.bankRolesOf.1.filter fun m => decide (m.1 = false ∧ m.2.1.2 = false)).length ≤ sideOf w) &&
  decide ((D.bankRolesOf.1.filter fun m => decide (m.1 = true ∧ m.2.1.2 = false)).length ≤ sideOf w) &&
  decide (D.dims.length - D.nNames ≤
    2 * (2 ^ w.t + nWeightsCode ((cycOf c w).getD default) + 2 * bankOf w)) &&
  (List.range D.dims.length).all (fun i => !decide (D.nNames ≤ i) || decide (D.dims.getD i 0 ≤ (w.n ^ 4) ^ 2 ^ w.t)) &&
  decide (D.rolesOf.decoders.length ≤ nWeightsCode ((cycOf c w).getD default) + 2 * bankOf w + 2) &&
  D.rolesOf.decoders.all (fun k => decide (k.2.2.1.length ≤ 1)) &&
  decide (D.nNames + 1 ≤ namesOf w) &&
  (List.range D.nNames).all (fun i => decide (D.dims.getD i 0 ≤ namesOf w)) &&
  D.nRolesOf.1.all (fun z => decide (z.length ≤ namesOf w)) &&
  D.nRolesOf.2.all (fun g => decide (g.2.2.2.length ≤ (g.2.1.map D.wireDim).prod))

/-- **The Boolean test decides the itemised bounds.** -/
theorem itemisedB_iff (c : SheetCode) (D : EvenParts) (w : PrimCert) : itemisedB c D w = true ↔ Itemised D w := by
  have hn : nWeightsCode ((cycOf c w).getD default) = nWeights (cycData w.couponExponent w.period w.t w.n w.cExp
      w.moments) := nWeightsCode_eq _
  simp only [itemisedB, Itemised, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hn, Bool.forall_bool, not_le]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    refine ⟨⟨h1, h2⟩, h3, fun i hi hi' => ?_, h5, h6, h7, h8, h9, h10⟩
    rcases h4 i hi' with h | h
    · omega
    · exact h
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun i hi => ?_⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    by_cases h : D.nNames ≤ i
    · exact Or.inr (h4 i h hi)
    · exact Or.inl (by omega)

/-! ### The test is primitive recursive -/

theorem insertNew_eq (S : List (ℕ × Pat)) (a : ℕ × Pat) :
    insertNew S a = cond (S.all fun b => !decide (b = a)) (S ++ [a]) S := by
  unfold insertNew
  cases S.all fun b => !decide (b = a) <;> rfl

theorem insertNew_primrec : Primrec₂ insertNew := by
  have h : Primrec fun p : List (ℕ × Pat) × (ℕ × Pat) => cond (p.1.all fun b => !decide (b = p.2)) (p.1 ++ [p.2]) p.1 :=
    Primrec.cond (primrec_all Primrec.fst (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd
      (Primrec.snd.comp Primrec.fst))).to₂) (Primrec.list_concat.comp Primrec.fst Primrec.snd) Primrec.fst
  exact h.to₂.of_eq fun S a => (insertNew_eq S a).symm

theorem normPat_primrec : Primrec fun p : ℕ × ℕ × Pat => normPat p.1 p.2.1 p.2.2 := by
  have h : Primrec fun p : ℕ × ℕ × Pat => (List.range p.2.1).map fun x => (p.2.2.getD x none).map (· % p.1) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.option_map ((Primrec.list_getD none).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd) (Primrec.nat_mod.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂
  exact h.of_eq fun _ => rfl

theorem shoreCodes_primrec : Primrec fun p : ℕ × ℕ × List (ℕ × Pat) => shoreCodes p.1 p.2.1 p.2.2 := by
  have hpow : Primrec fun k : ℕ => 2 ^ k := Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have hmap : Primrec fun p : ℕ × ℕ × List (ℕ × Pat) => p.2.2.map fun e => (e.1, normPat (2 ^ p.1) p.2.1 e.2) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd) (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (normPat_primrec.comp (Primrec.pair (hpow.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))))).to₂
  have hfil : Primrec fun p : ℕ × ℕ × List (ℕ × Pat) =>
      (p.2.2.map fun e => (e.1, normPat (2 ^ p.1) p.2.1 e.2)).filter fun e => !patZero e.2 := by
    have h := Primrec.listFilterMap (g := fun (_ : ℕ × ℕ × List (ℕ × Pat)) (e : ℕ × Pat) =>
      cond (!patZero e.2) (some e) none) hmap
      (Primrec.cond (Primrec.not.comp (patZero_primrec.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
    refine h.of_eq fun p => ?_
    rw [← List.filterMap_eq_filter]
    congr 1
    funext e
    cases h : patZero e.2 <;> simp [Option.guard, h]
  exact (Primrec.list_foldl hfil (Primrec.const []) (insertNew_primrec.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

theorem nWeightsCode_primrec : Primrec nWeightsCode := by
  have ht : Primrec fun d : CycCode => d.1 := Primrec.fst
  have hn : Primrec fun d : CycCode => d.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec fun d : CycCode => d.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hR : Primrec fun d : CycCode => d.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.nat_add.comp
    (Primrec.list_length.comp (shoreCodes_primrec.comp (Primrec.pair ht (Primrec.pair hn hL))))
    (Primrec.list_length.comp (shoreCodes_primrec.comp (Primrec.pair ht (Primrec.pair hn hR))))).of_eq fun _ => rfl

/-- **The bound `3^(φ(ℓ) n^16)` of the displacement wires of a side is primitive recursive.** -/
theorem sideOf_primrec : Primrec sideOf :=
  pow_primrec.comp (Primrec.const 3) (Primrec.nat_mul.comp (pow_primrec.comp (Primrec.const 2)
    (Primrec.nat_sub.comp t_primrec (Primrec.const 1))) (pow_primrec.comp qOf_primrec (Primrec.const 4)))

/-- **The Boolean test of the itemised bounds is primitive recursive.** -/
theorem itemisedB_primrec : Primrec fun x : SheetCode × EvenParts × PrimCert => itemisedB x.1 x.2.1 x.2.2 := by
  have hc : Primrec fun x : SheetCode × EvenParts × PrimCert => x.1 := Primrec.fst
  have hD : Primrec fun x : SheetCode × EvenParts × PrimCert => x.2.1 := Primrec.fst.comp Primrec.snd
  have hw : Primrec fun x : SheetCode × EvenParts × PrimCert => x.2.2 := Primrec.snd.comp Primrec.snd
  have hlay : Primrec fun D : EvenParts => D.lay := Primrec.fst.comp partsEquiv_primrec
  have hhdr : Primrec fun D : EvenParts => D.hdr := (Primrec.fst.comp Primrec.snd).comp partsEquiv_primrec
  have hdims : Primrec fun D : EvenParts => D.dims := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp
    partsEquiv_primrec
  have hnN : Primrec fun D : EvenParts => D.nNames := Primrec.fst.comp hlay
  have hBR : Primrec fun D : EvenParts => D.bankRolesOf :=
    Primrec.option_getD_default.comp (Primrec.decode.comp ((Primrec.list_getD 0).comp hhdr (Primrec.const 3)))
  have hR : Primrec fun D : EvenParts => D.rolesOf :=
    Primrec.option_getD_default.comp (Primrec.decode.comp ((Primrec.list_getD 0).comp hhdr (Primrec.const 0)))
  have hNR : Primrec fun D : EvenParts => D.nRolesOf :=
    Primrec.option_getD_default.comp (Primrec.decode.comp ((Primrec.list_getD 0).comp hhdr (Primrec.const 7)))
  have hdec : Primrec fun D : EvenParts => D.rolesOf.decoders :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp hR
  have hpow : Primrec fun k : ℕ => 2 ^ k := Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have hnd : Primrec fun x : SheetCode × EvenParts × PrimCert => bankOf x.2.2 := bankOf_primrec.comp hw
  have hsd : Primrec fun x : SheetCode × EvenParts × PrimCert => sideOf x.2.2 := sideOf_primrec.comp hw
  have hns : Primrec fun x : SheetCode × EvenParts × PrimCert => namesOf x.2.2 := namesOf_primrec.comp hw
  have hl : Primrec fun x : SheetCode × EvenParts × PrimCert => 2 ^ x.2.2.t := hpow.comp (t_primrec.comp hw)
  have hwt : Primrec fun x : SheetCode × EvenParts × PrimCert => nWeightsCode ((cycOf x.1 x.2.2).getD default) :=
    nWeightsCode_primrec.comp (Primrec.option_getD_default.comp (cycOf_primrec.comp hc hw))
  have hdisp : ∀ s : Bool, Primrec fun x : SheetCode × EvenParts × PrimCert =>
      decide ((x.2.1.bankRolesOf.1.filter fun m => decide (m.1 = s ∧ m.2.1.2 = false)).length ≤ sideOf x.2.2) :=
    fun s => decide_le_primrec (primrec_count (Primrec.fst.comp (hBR.comp hD))
      (Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const s))
        (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.const false))).to₂ |>.of_eq fun x => by
            rfl) hsd
  have h3 : Primrec fun x : SheetCode × EvenParts × PrimCert => decide (x.2.1.dims.length - x.2.1.nNames ≤
      2 * (2 ^ x.2.2.t + nWeightsCode ((cycOf x.1 x.2.2).getD default) + 2 * bankOf x.2.2)) :=
    decide_le_primrec (Primrec.nat_sub.comp (Primrec.list_length.comp (hdims.comp hD)) (hnN.comp hD))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.nat_add.comp hl hwt)
        (Primrec.nat_mul.comp (Primrec.const 2) hnd)))
  have h4 : Primrec fun x : SheetCode × EvenParts × PrimCert => (List.range x.2.1.dims.length).all
      (fun i => !decide (x.2.1.nNames ≤ i) || decide (x.2.1.dims.getD i 0 ≤ (x.2.2.n ^ 4) ^ 2 ^ x.2.2.t)) :=
    primrec_all (Primrec.list_range.comp (Primrec.list_length.comp (hdims.comp hD)))
      (Primrec.or.comp (Primrec.not.comp (decide_le_primrec (hnN.comp (hD.comp Primrec.fst)) Primrec.snd))
        (decide_le_primrec ((Primrec.list_getD 0).comp (hdims.comp (hD.comp Primrec.fst)) Primrec.snd)
          (Primrec.nat_pow.comp (Primrec.nat_pow.comp (n_primrec.comp (hw.comp Primrec.fst)) (Primrec.const 4))
            (hl.comp Primrec.fst)))).to₂
  have h5 : Primrec fun x : SheetCode × EvenParts × PrimCert => decide (x.2.1.rolesOf.decoders.length ≤
      nWeightsCode ((cycOf x.1 x.2.2).getD default) + 2 * bankOf x.2.2 + 2) :=
    decide_le_primrec (Primrec.list_length.comp (hdec.comp hD))
      (Primrec.nat_add.comp (Primrec.nat_add.comp hwt (Primrec.nat_mul.comp (Primrec.const 2) hnd)) (Primrec.const 2))
  have h6 : Primrec fun x : SheetCode × EvenParts × PrimCert =>
      x.2.1.rolesOf.decoders.all (fun k => decide (k.2.2.1.length ≤ 1)) :=
    primrec_all (hdec.comp hD) (decide_le_primrec (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd)))) (Primrec.const 1)).to₂
  have h7 : Primrec fun x : SheetCode × EvenParts × PrimCert => decide (x.2.1.nNames + 1 ≤ namesOf x.2.2) :=
    decide_le_primrec (Primrec.succ.comp (hnN.comp hD)) hns
  have h8 : Primrec fun x : SheetCode × EvenParts × PrimCert =>
      (List.range x.2.1.nNames).all (fun i => decide (x.2.1.dims.getD i 0 ≤ namesOf x.2.2)) :=
    primrec_all (Primrec.list_range.comp (hnN.comp hD))
      (decide_le_primrec ((Primrec.list_getD 0).comp (hdims.comp (hD.comp Primrec.fst)) Primrec.snd)
        (hns.comp Primrec.fst)).to₂
  have h9 : Primrec fun x : SheetCode × EvenParts × PrimCert =>
      x.2.1.nRolesOf.1.all (fun z => decide (z.length ≤ namesOf x.2.2)) :=
    primrec_all (Primrec.fst.comp (hNR.comp hD))
      (decide_le_primrec (Primrec.list_length.comp Primrec.snd) (hns.comp Primrec.fst)).to₂
  have hwd : Primrec₂ fun (D : EvenParts) (a : ℕ × Bool) => D.wireDim a := by
    have h : Primrec fun p : EvenParts × (ℕ × Bool) =>
        p.1.dims.getD (p.1.nNames + 2 * p.2.1 + cond p.2.2 1 0) 0 :=
      (Primrec.list_getD 0).comp (hdims.comp Primrec.fst) (Primrec.nat_add.comp (Primrec.nat_add.comp
        (hnN.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)))
        (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)))
    refine h.to₂.of_eq fun D a => ?_
    unfold EvenParts.wireDim
    cases a.2 <;> rfl
  have h10 : Primrec fun x : SheetCode × EvenParts × PrimCert =>
      x.2.1.nRolesOf.2.all (fun g => decide (g.2.2.2.length ≤ (g.2.1.map x.2.1.wireDim).prod)) :=
    primrec_all (Primrec.snd.comp (hNR.comp hD))
      (decide_le_primrec (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.snd))))
        (primrec_prod (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (hwd.comp (hD.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (hdisp false) (hdisp true)) h3) h4) h5)
      h6) h7) h8) h9) h10).of_eq fun _ => rfl

end SymPlGH.Decision.Even.Exist
