module

public import SymPlGH.Decision.Even.EvenSpecA
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMoreComp
public import SymPlGH.Util.SharedFacts

/-!
# The even checks of a certificate

Section 42 and Theorem 42.2 with Theorem 45.2 (ill-typed descriptions are discarded). The even
checks of a shape `s` at a cyclic datum `cc` are boolean tests on
the integer data of the shape and of its layout (`layOf s`, read from the header):

* the structure of the layout (`layB`): no symmetric letters, the reference `ℂ`, the mark kind is a
  kind, every piece has a parent code, slot codes of kinds or remainders, and a tensor slot of the
  sizes of its colours;
* the names (`namesB`): the first `nN` remainders are the names, every block of a decomposition has a
  target name or `R₀`, and the decomposition of a name has no summand `R₀` (Section 42: the names are
  nonzero);
* the actions of the reference are literal identities (`actB`);
* the replica size (`sizeB`): the mark kind has dimension `q ^ 4` (the four digits of the mixed replica) and
  `0 < N`;
* no map `b` from a remainder to `R₀` (`bmapsB`);
* the cyclic datum has `q` labels (`cycB`);
* the further identities `more c cc s lay` of Theorem 42.1 belong to the shape (`moreB`).

`evenValid_struct`, `evenValid_cyc`, `evenValid_names` and `evenValid_more` read the properties from
a passing check; `evenValid_computable` gives the computability of the validity test of the bounded
specification `evenSpecA`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Algorithm.Language

/-! ### The checks -/

/-- Decidable equality of the complex literal numbers. -/
def decEqCP : DecidableEq CP := inferInstance

/-- Equality on `NumC` is decidable. -/
instance decEqNumC : DecidableEq NumC := @instDecidableEqProd CP CP decEqCP decEqCP

/-- A slot code names a kind or a remainder. -/
def slotB (s : Shape) (lay : EvenLayout) (c : ℕ) : Bool :=
  if c % 2 = 0 then decide (c / 2 < lay.kinds.length) else decide (c / 2 < s.nrem)

/-- The checks of a piece: parent code, slot codes, tensor slot and its sizes. -/
def pieceB (s : Shape) (lay : EvenLayout) (p : ℕ × List ℕ × ℕ) : Bool :=
  (decide (p.1 = 0) || decide (p.1 - 1 < lay.kinds.length)) && p.2.1.all (slotB s lay) &&
    decide (pslot p < s.mats.length) && decide (s.rows (pslot p) = sigSz s lay p.2.1) &&
    decide (s.cols (pslot p) = parSz lay p.1)

/-- **The structure of the layout.** -/
def layB (s : Shape) (lay : EvenLayout) : Bool :=
  decide (s.nsym = 0) && decide (s.kdim = 1) && decide (lay.mk < lay.kinds.length) &&
    lay.pieces.all (pieceB s lay)

/-- **The names**: the first `nN` remainders, the targets of all blocks, no summand `R₀` in a name. -/
def namesB (s : Shape) (lay : EvenLayout) : Bool :=
  decide (lay.nN ≤ s.nrem) &&
    s.eblocks.all (fun r => r.all fun b => b.all fun x => decide (x.1 ≤ lay.nN)) &&
    (List.range lay.nN).all fun l => (s.eblk 0 l).all fun x => decide (x.1 ≠ 0)

/-- The action slots of a letter code hold literal identities. -/
def actAtB (s : Shape) (c : ℕ) : Bool :=
  decide (s.actLIdx c 0 < s.mats.length) &&
    decide (s.mats.getD (s.actLIdx c 0) (0, 0, none) = (s.cdim c, s.cdim c, some (idLit (s.cdim c)))) &&
    decide (s.actRIdx c 0 < s.mats.length) &&
    decide (s.mats.getD (s.actRIdx c 0) (0, 0, none) = (s.cdim c, s.cdim c, some (idLit (s.cdim c))))

/-- **The actions of the reference are literal identities.** -/
def actB (s : Shape) : Bool := (List.range (s.dims.length + 1)).all (actAtB s)

/-- **The replica size**: the mark kind has dimension `q ^ 4`, the four digits of the mixed replica, and
`0 < N`. -/
def sizeB (lay : EvenLayout) : Bool := decide (lay.q ^ 4 = lay.kd lay.mk) && decide (0 < lay.N)

/-- **The cyclic datum has `q` labels.** -/
def cycB (cc : Option CycCode) (lay : EvenLayout) : Bool :=
  cc.elim false fun d => decide (d.2.2.1 = lay.q)

/-- **No map `b` from a remainder to `R₀`** (Section 42: the only maps `b` are the identities). -/
def bmapsB (s : Shape) : Bool := s.bmaps.all fun b => decide (b.1 = 0) || decide (b.2.1 ≠ 0)

/-- The checks on the integer data of a shape at a layout. -/
def evenCore (s : Shape) (lay : EvenLayout) : Bool :=
  layB s lay && namesB s lay && actB s && sizeB lay && bmapsB s

/-- The further identities required of a shape at a code, a cyclic datum and a layout. -/
abbrev MoreIds := SheetCode → Option CycCode → Shape → EvenLayout → Ids

/-- **The even checks at a layout.** -/
def evenValidAt (more : MoreIds) (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) :
    Bool :=
  evenCore s lay && cycB cc lay && (more c cc s lay).all fun e => memE e s.extra

/-- **The even checks of a certificate** (for Theorem 42.1): the header carries a layout and the shape
passes the even checks at it. -/
def evenValid (more : MoreIds) (c : SheetCode) (cc : Option CycCode) (s : Shape) : Bool :=
  (s.layout EvenLayout).isSome && evenValidAt more c cc s (layOf s)

/-! ### From the checks to the properties -/

/-- A member of a row read by index is a member of some row. -/
theorem mem_of_mem_getD_nil {β : Type} {L : List (List β)} {i : ℕ} {x : β} (h : x ∈ L.getD i []) :
    ∃ r ∈ L, x ∈ r := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hh : L[i]? with
  | none => simp [hh] at h
  | some r => exact ⟨r, List.mem_of_getElem? hh, by simpa [hh] using h⟩

/-- Every listed encoding block belongs to some block list of the shape. -/
theorem mem_eblocks_of_mem_eblk {s : Shape} {c l : ℕ} {x : ℕ × List ℕ × ℕ} (h : x ∈ s.eblk c l) :
    ∃ r ∈ s.eblocks, ∃ b ∈ r, x ∈ b := by
  obtain ⟨b, hb, hx⟩ := mem_of_mem_getD_nil h
  obtain ⟨r, hr, hb'⟩ := mem_of_mem_getD_nil hb
  exact ⟨r, hr, b, hb', hx⟩

/-- A slot code passes the slot check exactly when it decodes. -/
theorem slotB_iff {s : Shape} {lay : EvenLayout} {c : ℕ} : slotB s lay c = true ↔ decSlot s lay c ≠ none := by
  unfold slotB decSlot
  by_cases h : c % 2 = 0
  · simp only [h, ↓reduceIte]
    by_cases h' : c / 2 < lay.kinds.length <;> simp [h']
  · simp only [h, ↓reduceIte]
    by_cases h' : c / 2 < s.nrem <;> simp [h']

/-- A passing name check bounds the names by the remainder letters, bounds the block names and
    excludes zero at the reference. -/
theorem namesB_spec {s : Shape} {lay : EvenLayout} (h : namesB s lay = true) :
    lay.nN ≤ s.nrem ∧ (∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ lay.nN) ∧ ∀ l < lay.nN, ∀ x ∈ s.eblk 0 l, x.1 ≠ 0 := by
  simp only [namesB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun c l x hx => ?_, fun l hl x hx => h3 l hl x hx⟩
  obtain ⟨r, hr, b, hb, hxb⟩ := mem_eblocks_of_mem_eblk hx
  exact h2 r hr b hb x hxb

/-- A layout passing the layout and name tests satisfies the layout conditions. -/
theorem layOK_of {s : Shape} {lay : EvenLayout} (hl : layB s lay = true) (hn : namesB s lay = true) :
    LayOK s lay := by
  obtain ⟨hnr, htg, -⟩ := namesB_spec hn
  simp only [layB, pieceB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  exact {
    nsym := h1
    kdim := h2
    targets := fun c l x hx => (htg c l x hx).trans hnr
    mkLt := h3
    parent := fun p hp => (h4 p hp).1.1.1.1
    slots := fun p hp c hc => slotB_iff.1 ((h4 p hp).1.1.1.2 c hc)
    slotIdx := fun p hp => (h4 p hp).1.1.2
    rows := fun p hp => (h4 p hp).1.2
    cols := fun p hp => (h4 p hp).2 }

/-- A passing action check gives the action facts. -/
theorem actOK_of {s : Shape} (h : actB s = true) : ActOK s := by
  simp only [actB, actAtB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun c hc => ⟨(h c hc).1.1.1, (h c hc).1.1.2⟩, fun c hc => ⟨(h c hc).1.2, (h c hc).2⟩⟩

/-- A passing even check passes at the layout of the shape. -/
theorem evenValid_at {more : MoreIds} {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (h : evenValid more c cc s = true) : evenValidAt more c cc s (layOf s) = true := by
  simp only [evenValid, Bool.and_eq_true] at h
  exact h.2

/-- **The structure of a passing certificate** (the hypothesis `hstruct` of `evenSpecA_inputs`). -/
theorem evenValid_struct {more : MoreIds} {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (h : evenValid more c cc s = true) :
    LayOK s (layOf s) ∧ ActOK s ∧ (layOf s).q ^ 4 = (layOf s).kd (layOf s).mk ∧
      0 < (layOf s).N := by
  have h' := evenValid_at h
  simp only [evenValidAt, evenCore, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨hl, hn⟩, ha⟩, hs⟩, -⟩, -⟩, -⟩ := h'
  simp only [sizeB, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨layOK_of hl hn, actOK_of ha, hs.1, hs.2⟩

/-- **The cyclic datum of a passing certificate has `q` labels.** -/
theorem evenValid_cyc {more : MoreIds} {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (h : evenValid more c cc s = true) : ∃ d : CycCode, cc = some d ∧ d.2.2.1 = (layOf s).q := by
  have h' := evenValid_at h
  simp only [evenValidAt, Bool.and_eq_true] at h'
  have hc := h'.1.2
  cases cc with
  | none => simp [cycB] at hc
  | some d => exact ⟨d, rfl, by simpa [cycB] using hc⟩

/-- **The names of a passing certificate** (for Theorem 42.1): the targets of all blocks are `R₀` or names, and
the decomposition of a name has no summand `R₀`. -/
theorem evenValid_names {more : MoreIds} {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (h : evenValid more c cc s = true) :
    (layOf s).nN ≤ s.nrem ∧ (∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ (layOf s).nN) ∧
      ∀ l < (layOf s).nN, ∀ x ∈ s.eblk 0 l, x.1 ≠ 0 := by
  have h' := evenValid_at h
  simp only [evenValidAt, evenCore, Bool.and_eq_true] at h'
  exact namesB_spec h'.1.1.1.1.1.2

/-- **No map `b` of a passing certificate goes from a remainder to `R₀`.** -/
theorem evenValid_bmaps {more : MoreIds} {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (h : evenValid more c cc s = true) : ∀ b ∈ s.bmaps, b.1 = 0 ∨ b.2.1 ≠ 0 := by
  have h' := evenValid_at h
  simp only [evenValidAt, evenCore, bmapsB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h'
  exact h'.1.1.2

/-- **The further identities of a passing certificate belong to the shape.** -/
theorem evenValid_more {more : MoreIds} {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (h : evenValid more c cc s = true) : ∀ e ∈ more c cc s (layOf s), e ∈ s.extra := by
  have h' := evenValid_at h
  simp only [evenValidAt, Bool.and_eq_true, List.all_eq_true] at h'
  intro e he
  have := h'.2 e he
  simpa [memE] using this

/-! ### Computability -/

section Comp

open Primrec

/-- The power `a ^ b` of natural numbers is primitive recursive in `a` and `b`. -/
alias natPow_pr := SymPlGH.Shared.primrec₂_natPow

section Acc

variable {α : Type} [Primcodable α] {f : α → Shape} {g h : α → ℕ} {k : α → EvenLayout}

/-- `dims` is primitive recursive in its arguments. -/
theorem pr_dims (hf : Primrec f) : Primrec fun a => (f a).dims :=
  Primrec.comp (f := fun s : Shape => s.dims) (g := f) (by unfold Shape.dims; exact fst) hf

/-- `nsym` is primitive recursive in its arguments. -/
theorem pr_nsym (hf : Primrec f) : Primrec fun a => (f a).nsym :=
  Primrec.comp (f := fun s : Shape => s.nsym) (g := f) Shape.nsym_primrec hf

/-- `kdim` is primitive recursive in its arguments. -/
theorem pr_kdim (hf : Primrec f) : Primrec fun a => (f a).kdim :=
  Primrec.comp (f := fun s : Shape => s.kdim) (g := f) Shape.kdim_primrec hf

/-- `mats` is primitive recursive in its arguments. -/
theorem pr_mats (hf : Primrec f) : Primrec fun a => (f a).mats :=
  Primrec.comp (f := fun s : Shape => s.mats) (g := f) Shape.mats_primrec hf

/-- `extra` is primitive recursive in its arguments. -/
theorem pr_extra (hf : Primrec f) : Primrec fun a => (f a).extra :=
  Primrec.comp (f := fun s : Shape => s.extra) (g := f) Shape.extra_primrec hf

/-- `eblocks` is primitive recursive in its arguments. -/
theorem pr_eblocks (hf : Primrec f) : Primrec fun a => (f a).eblocks :=
  Primrec.comp (f := fun s : Shape => s.eblocks) (g := f) (by
    unfold Shape.eblocks
    exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))) hf

/-- `nrem` is primitive recursive in its arguments. -/
theorem pr_nrem (hf : Primrec f) : Primrec fun a => (f a).nrem :=
  nat_sub.comp (list_length.comp (pr_dims hf)) (pr_nsym hf)

/-- `dim` is primitive recursive in its arguments. -/
theorem pr_dim (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).dim (g a) :=
  (list_getD 0).comp (pr_dims hf) hg

/-- `rows` is primitive recursive in its arguments. -/
theorem pr_rows (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).rows (g a) :=
  fst.comp ((list_getD (0, 0, none)).comp (pr_mats hf) hg)

/-- `cols` is primitive recursive in its arguments. -/
theorem pr_cols (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).cols (g a) :=
  fst.comp (snd.comp ((list_getD (0, 0, none)).comp (pr_mats hf) hg))

/-- `eblk` is primitive recursive in its arguments. -/
theorem pr_eblk (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) : Primrec fun a => (f a).eblk (g a) (h a) :=
  (list_getD []).comp ((list_getD []).comp (pr_eblocks hf) hg) hh

/-- `actLIdx` is primitive recursive in its arguments. -/
theorem pr_actLIdx (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => (f a).actLIdx (g a) (h a) :=
  Primrec.comp (f := fun x : Shape × ℕ × ℕ => x.1.actLIdx x.2.1 x.2.2) (g := fun a => (f a, g a, h a))
    Bal.Shape.actLIdx_primrec (Primrec.pair hf (Primrec.pair hg hh))

/-- `actRIdx` is primitive recursive in its arguments. -/
theorem pr_actRIdx (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => (f a).actRIdx (g a) (h a) :=
  Primrec.comp (f := fun x : Shape × ℕ × ℕ => x.1.actRIdx x.2.1 x.2.2) (g := fun a => (f a, g a, h a))
    Bal.Shape.actRIdx_primrec (Primrec.pair hf (Primrec.pair hg hh))

/-- `cdim` is primitive recursive in its arguments. -/
theorem pr_cdim (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).cdim (g a) :=
  Primrec.comp (f := fun x : Shape × ℕ => x.1.cdim x.2) (g := fun a => (f a, g a))
    Bal.Shape.cdim_primrec (Primrec.pair hf hg)

/-- `nN` is primitive recursive in its arguments. -/
theorem pr_nN (hk : Primrec k) : Primrec fun a => (k a).nN := fst.comp hk
/-- `kinds` is primitive recursive in its arguments. -/
theorem pr_kinds (hk : Primrec k) : Primrec fun a => (k a).kinds := fst.comp (snd.comp hk)
/-- `mk` is primitive recursive in its arguments. -/
theorem pr_mk (hk : Primrec k) : Primrec fun a => (k a).mk := fst.comp (snd.comp (snd.comp hk))
/-- `pieces` is primitive recursive in its arguments. -/
theorem pr_pieces (hk : Primrec k) : Primrec fun a => (k a).pieces := fst.comp (snd.comp (snd.comp (snd.comp hk)))
/-- `q` is primitive recursive in its arguments. -/
theorem pr_q (hk : Primrec k) : Primrec fun a => (k a).q :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hk))))
/-- `N` is primitive recursive in its arguments. -/
theorem pr_N (hk : Primrec k) : Primrec fun a => (k a).N :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hk))))

/-- `kd` is primitive recursive in its arguments. -/
theorem pr_kd (hk : Primrec k) (hg : Primrec g) : Primrec fun a => (k a).kd (g a) :=
  (list_getD 0).comp (pr_kinds hk) hg

/-- `P` is primitive recursive in its arguments. -/
theorem pr_P (hk : Primrec k) : Primrec fun a => (k a).P := pr_kd hk (pr_mk hk)

end Acc

/-- The argument of the checks on integer data. -/
abbrev SL := Shape × EvenLayout

/-- Taking the component `.1` of a tuple is primitive recursive. -/
theorem sl_s : Primrec fun x : SL => x.1 := fst
/-- Taking the component `.2` of a tuple is primitive recursive. -/
theorem sl_l : Primrec fun x : SL => x.2 := snd

section Fns

variable {α : Type} [Primcodable α] {f : α → Shape} {g : α → ℕ} {k : α → EvenLayout} {m : α → List ℕ}

/-- `slotSz` is primitive recursive in its arguments. -/
theorem pr_slotSz (hf : Primrec f) (hk : Primrec k) (hg : Primrec g) : Primrec fun a => slotSz (f a) (k a) (g a) :=
  (Primrec.ite (c := fun a => g a % 2 = 0) (Primrec.eq.comp (nat_mod.comp hg (const 2)) (const 0))
    (pr_kd hk (nat_div.comp hg (const 2))) (pr_dim hf (nat_div.comp hg (const 2)))).of_eq fun _ => rfl

/-- The product of a list is primitive recursive. -/
theorem list_prod_pr : Primrec fun l : List ℕ => l.prod :=
  (list_foldr Primrec.id (const 1) (nat_mul.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => by
    rw [List.prod_eq_foldr]; rfl

/-- `sigSz` is primitive recursive in its arguments. -/
theorem pr_sigSz (hf : Primrec f) (hk : Primrec k) (hm : Primrec m) : Primrec fun a => sigSz (f a) (k a) (m a) :=
  (list_prod_pr.comp (list_map hm (pr_slotSz (hf.comp fst) (hk.comp fst) snd).to₂)).of_eq fun _ => rfl

/-- `parSz` is primitive recursive in its arguments. -/
theorem pr_parSz (hk : Primrec k) (hg : Primrec g) : Primrec fun a => parSz (k a) (g a) :=
  (Primrec.ite (c := fun a => g a = 0) (Primrec.eq.comp hg (const 0)) (const 1)
    (pr_kd hk (nat_sub.comp hg (const 1)))).of_eq fun _ => rfl

/-- `slotB` is primitive recursive in its arguments. -/
theorem pr_slotB (hf : Primrec f) (hk : Primrec k) (hg : Primrec g) : Primrec fun a => slotB (f a) (k a) (g a) :=
  (Primrec.ite (c := fun a => g a % 2 = 0) (Primrec.eq.comp (nat_mod.comp hg (const 2)) (const 0))
    (nat_lt.decide.comp (nat_div.comp hg (const 2)) (list_length.comp (pr_kinds hk)))
    (nat_lt.decide.comp (nat_div.comp hg (const 2)) (pr_nrem hf))).of_eq fun _ => rfl

end Fns

/-- `pieceB` is primitive recursive as a function of the tuple of its arguments. -/
theorem pieceB_pr : Primrec₂ fun (x : SL) (p : ℕ × List ℕ × ℕ) => pieceB x.1 x.2 p := by
  have hs : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => y.1.1 := fst.comp fst
  have hl : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => y.1.2 := snd.comp fst
  have p1 : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => y.2.1 := fst.comp snd
  have p2 : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => y.2.2.1 := fst.comp (snd.comp snd)
  have ps : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => pslot y.2 := snd.comp (snd.comp snd)
  have a1 : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => decide (y.2.1 = 0) || decide (y.2.1 - 1 < y.1.2.kinds.length) :=
    Primrec.or.comp (Primrec.eq.decide.comp p1 (const 0))
      (nat_lt.decide.comp (nat_sub.comp p1 (const 1)) (list_length.comp (pr_kinds hl)))
  have a2s : Primrec fun z : (SL × (ℕ × List ℕ × ℕ)) × ℕ => slotB z.1.1.1 z.1.1.2 z.2 :=
    pr_slotB (hs.comp fst) (hl.comp fst) snd
  have a2 : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => y.2.2.1.all (slotB y.1.1 y.1.2) := primrec_all p2 a2s.to₂
  have a3 : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => decide (pslot y.2 < y.1.1.mats.length) :=
    nat_lt.decide.comp ps (list_length.comp (pr_mats hs))
  have a4 : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => decide (y.1.1.rows (pslot y.2) = sigSz y.1.1 y.1.2 y.2.2.1) :=
    Primrec.eq.decide.comp (pr_rows hs ps) (pr_sigSz hs hl p2)
  have a5 : Primrec fun y : SL × (ℕ × List ℕ × ℕ) => decide (y.1.1.cols (pslot y.2) = parSz y.1.2 y.2.1) :=
    Primrec.eq.decide.comp (pr_cols hs ps) (pr_parSz hl p1)
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp a1 a2) a3) a4) a5).to₂

/-- `layB` is primitive recursive as a function of the tuple of its arguments. -/
theorem layB_pr : Primrec fun x : SL => layB x.1 x.2 := by
  have a1 : Primrec fun x : SL => decide (x.1.nsym = 0) := Primrec.eq.decide.comp (pr_nsym sl_s) (const 0)
  have a2 : Primrec fun x : SL => decide (x.1.kdim = 1) := Primrec.eq.decide.comp (pr_kdim sl_s) (const 1)
  have a3 : Primrec fun x : SL => decide (x.2.mk < x.2.kinds.length) :=
    nat_lt.decide.comp (pr_mk sl_l) (list_length.comp (pr_kinds sl_l))
  have a4 : Primrec fun x : SL => x.2.pieces.all (pieceB x.1 x.2) := primrec_all (pr_pieces sl_l) pieceB_pr
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp a1 a2) a3) a4

/-- `namesB` is primitive recursive as a function of the tuple of its arguments. -/
theorem namesB_pr : Primrec fun x : SL => namesB x.1 x.2 := by
  have a1 : Primrec fun x : SL => decide (x.2.nN ≤ x.1.nrem) := nat_le.decide.comp (pr_nN sl_l) (pr_nrem sl_s)
  have t1 : Primrec fun z : (SL × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ) =>
      z.2.all fun y => decide (y.1 ≤ z.1.1.2.nN) :=
    primrec_all snd (nat_le.decide.comp (fst.comp snd) (pr_nN (sl_l.comp (fst.comp (fst.comp fst))))).to₂
  have t2 : Primrec fun z : SL × List (List (ℕ × List ℕ × ℕ)) =>
      z.2.all fun b => b.all fun y => decide (y.1 ≤ z.1.2.nN) := primrec_all snd t1.to₂
  have a2 : Primrec fun x : SL => x.1.eblocks.all (fun r => r.all fun b => b.all fun y => decide (y.1 ≤ x.2.nN)) :=
    primrec_all (pr_eblocks sl_s) t2.to₂
  have t4 : Primrec fun z : (SL × ℕ) × (ℕ × List ℕ × ℕ) => decide (z.2.1 ≠ 0) :=
    (Primrec.not.comp (Primrec.eq.decide.comp (fst.comp snd) (const 0))).of_eq fun _ => by simp
  have t6 : Primrec fun z : SL × ℕ => (z.1.1.eblk 0 z.2).all fun y => decide (y.1 ≠ 0) :=
    primrec_all (pr_eblk (sl_s.comp fst) (const 0) snd) t4.to₂
  have a3 : Primrec fun x : SL => (List.range x.2.nN).all fun l => (x.1.eblk 0 l).all fun y => decide (y.1 ≠ 0) :=
    primrec_all (list_range.comp (pr_nN sl_l)) t6.to₂
  exact Primrec.and.comp (Primrec.and.comp a1 a2) a3

/-- The function `idLit` is primitive recursive. -/
theorem idLit_pr : Primrec idLit :=
  list_map list_range (list_map (list_range.comp fst)
    (Primrec.ite (c := fun y : (ℕ × ℕ) × ℕ => y.1.2 = y.2) (Primrec.eq.comp (snd.comp fst) snd)
      (const ((CP.int 1, CP.int 1) : NumC)) (const ((CP.int 0, CP.int 1) : NumC))).to₂).to₂

/-- The function `actAtB` is primitive recursive. -/
theorem actAtB_pr : Primrec₂ actAtB := by
  have hs : Primrec fun y : Shape × ℕ => y.1 := fst
  have hc : Primrec fun y : Shape × ℕ => y.2 := snd
  have iL : Primrec fun y : Shape × ℕ => y.1.actLIdx y.2 0 := pr_actLIdx hs hc (const 0)
  have iR : Primrec fun y : Shape × ℕ => y.1.actRIdx y.2 0 := pr_actRIdx hs hc (const 0)
  have len : Primrec fun y : Shape × ℕ => y.1.mats.length := list_length.comp (pr_mats hs)
  have cd : Primrec fun y : Shape × ℕ => y.1.cdim y.2 := pr_cdim hs hc
  have tgt : Primrec fun y : Shape × ℕ => ((y.1.cdim y.2, y.1.cdim y.2, some (idLit (y.1.cdim y.2))) :
      ℕ × ℕ × Option (List (List NumC))) :=
    Primrec.pair cd (Primrec.pair cd (option_some.comp (idLit_pr.comp cd)))
  have gL : Primrec fun y : Shape × ℕ => y.1.mats.getD (y.1.actLIdx y.2 0) (0, 0, none) :=
    (list_getD (0, 0, none)).comp (pr_mats hs) iL
  have gR : Primrec fun y : Shape × ℕ => y.1.mats.getD (y.1.actRIdx y.2 0) (0, 0, none) :=
    (list_getD (0, 0, none)).comp (pr_mats hs) iR
  have a1 := nat_lt.decide.comp iL len
  have a2 := Primrec.eq.decide.comp gL tgt
  have a3 := nat_lt.decide.comp iR len
  have a4 := Primrec.eq.decide.comp gR tgt
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp a1 a2) a3) a4).to₂

/-- The function `actB` is primitive recursive. -/
theorem actB_pr : Primrec actB :=
  primrec_all (list_range.comp (succ.comp (list_length.comp (pr_dims Primrec.id)))) actAtB_pr

/-- The function `sizeB` is primitive recursive. -/
theorem sizeB_pr : Primrec sizeB :=
  Primrec.and.comp (Primrec.eq.decide.comp (natPow_pr.comp (pr_q Primrec.id) (const 4))
    (pr_P Primrec.id)) (nat_lt.decide.comp (const 0) (pr_N Primrec.id))

/-- The function `bmapsB` is primitive recursive. -/
theorem bmapsB_pr : Primrec bmapsB := by
  have hb : Primrec fun s : Shape => s.bmaps :=
    Primrec.comp (f := fun s : Shape => s.bmaps) (g := id) (by
      unfold Shape.bmaps
      exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))) Primrec.id
  have hne : Primrec fun z : Shape × (ℕ × ℕ × List ℕ × ℕ) => decide (z.2.2.1 ≠ 0) :=
    (Primrec.not.comp (Primrec.eq.decide.comp (fst.comp (snd.comp snd)) (const 0))).of_eq fun _ => by simp
  have hor : Primrec fun z : Shape × (ℕ × ℕ × List ℕ × ℕ) => decide (z.2.1 = 0) || decide (z.2.2.1 ≠ 0) :=
    Primrec.or.comp (Primrec.eq.decide.comp (fst.comp snd) (const 0)) hne
  exact primrec_all hb hor.to₂

/-- `evenCore` is primitive recursive as a function of the tuple of its arguments. -/
theorem evenCore_pr : Primrec fun x : SL => evenCore x.1 x.2 :=
  Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp layB_pr namesB_pr) (actB_pr.comp sl_s))
    (sizeB_pr.comp sl_l)) (bmapsB_pr.comp sl_s)

/-- The function `cycB` is primitive recursive. -/
theorem cycB_pr : Primrec₂ cycB :=
  (option_casesOn fst (const false)
    (Primrec.eq.decide.comp (fst.comp (snd.comp (snd.comp snd))) (pr_q (snd.comp fst))).to₂).of_eq
    fun x => by cases x.1 <;> rfl

/-- The function `layOf` is computable. -/
theorem layOf_computable : Computable layOf :=
  (Computable.option_getD (Shape.layout_computable EvenLayout) (Computable.const default)).of_eq fun _ => rfl

/-- The argument of the even checks. -/
abbrev VArg := SheetCode × Option CycCode × Shape

/-- **The even checks are computable**, for computable further identities. -/
theorem evenValid_computable' {more : MoreIds}
    (hmore : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => more x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : VArg => evenValid more x.1 x.2.1 x.2.2 := by
  have hs : Computable fun x : VArg => x.2.2 := Computable.snd.comp Computable.snd
  have hcc : Computable fun x : VArg => x.2.1 := Computable.fst.comp Computable.snd
  have hl : Computable fun x : VArg => layOf x.2.2 := layOf_computable.comp hs
  have a0 : Computable fun x : VArg => (x.2.2.layout EvenLayout).isSome :=
    Primrec.option_isSome.to_comp.comp ((Shape.layout_computable EvenLayout).comp hs)
  have a1 : Computable fun x : VArg => evenCore x.2.2 (layOf x.2.2) :=
    Computable.comp (f := fun y : SL => evenCore y.1 y.2) (g := fun x : VArg => (x.2.2, layOf x.2.2))
      evenCore_pr.to_comp (Computable.pair hs hl)
  have a2 : Computable fun x : VArg => cycB x.2.1 (layOf x.2.2) :=
    Computable.comp (f := fun y : Option CycCode × EvenLayout => cycB y.1 y.2)
      (g := fun x : VArg => (x.2.1, layOf x.2.2)) cycB_pr.to_comp (Computable.pair hcc hl)
  have hm : Computable fun x : VArg => more x.1 x.2.1 x.2.2 (layOf x.2.2) :=
    Computable.comp (f := fun y : SheetCode × Option CycCode × Shape × EvenLayout => more y.1 y.2.1 y.2.2.1 y.2.2.2)
      (g := fun x : VArg => (x.1, x.2.1, x.2.2, layOf x.2.2)) hmore
      (Computable.pair Computable.fst (Computable.pair hcc (Computable.pair hs hl)))
  have hall : Primrec fun y : Ids × Ids => y.1.all fun e => memE e y.2 :=
    primrec_all (f := fun y : Ids × Ids => y.1) (q := fun y e => memE e y.2) fst (primrec_memE snd (snd.comp fst)).to₂
  have hx : Computable fun x : VArg => x.2.2.extra := (pr_extra Primrec.id).to_comp.comp hs
  have a3 : Computable fun x : VArg => (more x.1 x.2.1 x.2.2 (layOf x.2.2)).all fun e => memE e x.2.2.extra :=
    Computable.comp (f := fun y : Ids × Ids => y.1.all fun e => memE e y.2)
      (g := fun x : VArg => (more x.1 x.2.1 x.2.2 (layOf x.2.2), x.2.2.extra)) hall.to_comp (Computable.pair hm hx)
  exact Primrec.and.to_comp.comp a0 (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp a1 a2) a3)

/-- **The validity test of the bounded specification is computable** (the hypothesis `hval` of
`evenSpecA`). -/
theorem evenValid_computable {more : MoreIds}
    (hmore : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => more x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable₂ fun (c : SheetCode) (x : (Ty.prod Prog.shapeT primCertT).denote) =>
      primaryCertFull c (x.2 : PrimCert) && evenValid more c (cycOf c x.2) x.1 := by
  have hw : Computable fun p : SheetCode × (Shape × PrimCert) => p.2.2 := Computable.snd.comp Computable.snd
  have hs : Computable fun p : SheetCode × (Shape × PrimCert) => p.2.1 := Computable.fst.comp Computable.snd
  have h1 : Computable fun p : SheetCode × (Shape × PrimCert) => primaryCertFull p.1 p.2.2 :=
    (primaryCertFull_computable.comp (Computable.pair Computable.fst hw) :)
  have hc : Computable fun p : SheetCode × (Shape × PrimCert) => cycOf p.1 p.2.2 :=
    cycOf_computable.comp Computable.fst hw
  have h2 : Computable fun p : SheetCode × (Shape × PrimCert) => evenValid more p.1 (cycOf p.1 p.2.2) p.2.1 :=
    Computable.comp (f := fun x : VArg => evenValid more x.1 x.2.1 x.2.2)
      (g := fun p : SheetCode × (Shape × PrimCert) => (p.1, cycOf p.1 p.2.2, p.2.1)) (evenValid_computable' hmore)
      (Computable.pair Computable.fst (Computable.pair hc hs))
  exact (Primrec.and.to_comp.comp h1 h2 :)

end Comp

end SymPlGH.Decision.Even.Cert
