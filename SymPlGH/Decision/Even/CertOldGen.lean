module

public import SymPlGH.Decision.Even.CertPiecesComp

/-!
# The old maps of the certificate are generators

Section 42 (the initial old coupons are `J_j`, `B_{f,j}`, `E` of the entrance equations, among them the matrices
`E_j E_i^*`; in every region the old content supplies an allowed state `b` on
the inputs at that boundary by planar composition) and Theorem 42.1 (the plane composites of the elementary
old operations). Every old map the reduction composes is a listed generator of the certificate, with the codes of the
remainders `ℓ(x)` of its words (code `ℓ + 1`, as in `BlocksGenerated`):

* every map `J_ν` of the normal form of every coupon: (codes of the term word, codes of the port word, `J_ν`);
* every bank vacuum: (`[]`, `[ℓM]`, `ω_M`); every product: (`[ℓM₁, ℓM₂]`, `[ℓM₁₂]`, `R`); every transport:
  (`[ℓX, ℓM]`, `[ℓN, ℓX]`, `β`);
* the letter cups in both orientations: (`[]`, `[ℓ(x, b), ℓ(x, !b)]`, cup), with the cup the column
  `Σ_a e_a ⊗ e_a` (`ogIds`); `coev_N` is one of them.

The cups are carried by the eighth further identity (`GRoles`). The checks are the further identities `ogOf`, with
laws `OGLaws` (`ogLaws_of`, `ogLaws_of_extra`); in the slot model a map with the reading of a listed generator is
generated (`generated_of_catGens`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Record.Direct Primrec

/-- **The cup roles**: for every table letter the slots of its cups `(ℓ(x), ℓ(x̄))` and `(ℓ(x̄), ℓ(x))`. -/
abbrev GRoles := List (ℕ × ℕ)

/-- The number carried by the eighth further identity of a shape. -/
def header8 (s : Shape) : ℕ :=
  match s.extra.getD 7 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The cup roles read from a shape.** -/
def gRolesOf (s : Shape) : GRoles := (Encodable.decode (α := GRoles) (header8 s)).getD default

/-- The cup slot of an oriented letter. -/
def cupSlot (G : GRoles) (a : Letter) : ℕ := if a.2 then (G.getD a.1 (0, 0)).2 else (G.getD a.1 (0, 0)).1

/-- The generator codes of a word of table letters. -/
def remCodes (Q : PRoles) (W : Word) : List ℕ := W.map fun a => Q.rem a + 1

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles) (Q : PRoles) (B : BankRoles) (C : CpnRoles) (G : GRoles)

/-- **The cup identities**: the cup of `x` is the column `Σ_a e_a ⊗ e_a`. -/
def ogIds : List (List MTok × List MTok) :=
  (List.range R.letters.length).flatMap fun x => [false, true].flatMap fun b =>
    (List.range (R.dim x)).flatMap fun a => (List.range (R.dim x)).map fun a' =>
      (rowToks (R.unitSlots (R.dim x * R.dim x) (a * R.dim x + a')) (cupSlot G (x, b)),
        if a = a' then [(1, 1, 0)] else zeroToks 1)

/-- **The old maps are listed generators**, and the cups are well formed. -/
def ogOK : Bool :=
  (C.all.all fun cp => cp.2.2.all fun t => memE (remCodes Q (termWord t), remCodes Q cp.1, t.1) s.catGens) &&
  (B.curs.all fun m => memE ([], remCodes Q (curWord m), m.2.2.1) s.catGens) &&
  (B.prods.all fun p => memE (remCodes Q (curWord (B.cur p.1) ++ curWord (B.cur p.2.1)),
    remCodes Q (curWord (B.cur p.2.2.1)), p.2.2.2.1) s.catGens) &&
  (B.trans.all fun t => memE (remCodes Q ([t.1] ++ curWord (B.cur t.2.1)), remCodes Q (curWord (B.cur t.2.2.1) ++ [t.1]),
    t.2.2.2.1) s.catGens) &&
  decide (G.length = R.letters.length) &&
  ((List.range R.letters.length).all fun x => [false, true].all fun b =>
    memE ([], remCodes Q [(x, b), (x, !b)], cupSlot G (x, b)) s.catGens &&
    slotSizeB s (cupSlot G (x, b)) (R.dim x * R.dim x) 1 &&
    (List.range (R.dim x * R.dim x)).all fun a => unitSlotB s (R.unitSlots (R.dim x * R.dim x) a) (R.dim x * R.dim x) a)

/-- **The further identities of the old generators.** -/
def ogOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (_lay : EvenLayout) : Ids :=
  if ogOK s (rolesOf s) (pRolesOf s) (bankRolesOf s) (cpnRolesOf s) (gRolesOf s) then ogIds (rolesOf s) (gRolesOf s)
  else [badId]

variable (A : ℕ → FM)

/-- **The laws of the old generators.** -/
structure OGLaws : Prop where
  cpn : ∀ cp ∈ C.all, ∀ t ∈ cp.2.2, (remCodes Q (termWord t), remCodes Q cp.1, t.1) ∈ s.catGens
  vac : ∀ m ∈ B.curs, ([], remCodes Q (curWord m), m.2.2.1) ∈ s.catGens
  prod : ∀ p ∈ B.prods, (remCodes Q (curWord (B.cur p.1) ++ curWord (B.cur p.2.1)),
    remCodes Q (curWord (B.cur p.2.2.1)), p.2.2.2.1) ∈ s.catGens
  trans : ∀ t ∈ B.trans, (remCodes Q ([t.1] ++ curWord (B.cur t.2.1)), remCodes Q (curWord (B.cur t.2.2.1) ++ [t.1]),
    t.2.2.2.1) ∈ s.catGens
  cup : ∀ x < R.letters.length, ∀ b, ([], remCodes Q [(x, b), (x, !b)], cupSlot G (x, b)) ∈ s.catGens ∧
    ∀ a < R.dim x, ∀ a' < R.dim x,
      (evenAug s lay).mat A (cupSlot G (x, b)) (a * R.dim x + a') 0 = if a = a' then 1 else 0

/-- The Boolean membership test passes only for members of the list. -/
theorem mem_of_memE {β : Type} [DecidableEq β] {x : β} {l : List β} (h : memE x l = true) : x ∈ l := by
  simp only [memE, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact hy

variable {s lay R Q B C G A}

/-- **The laws of the old generators from their identities.** -/
theorem ogLaws_of {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : ogOK s R Q B C G = true)
    (h : ∀ e ∈ ogIds R G, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    OGLaws s lay R Q B C G A := by
  simp only [ogOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨hc, hv⟩, hp⟩, ht⟩, -⟩, hx⟩ := hok
  refine ⟨fun cp hcp t htt => mem_of_memE (hc cp hcp t htt), fun m hm => mem_of_memE (hv m hm),
    fun p hp' => mem_of_memE (hp p hp'), fun t ht' => mem_of_memE (ht t ht'), fun x hxl b => ?_⟩
  have hb : memE ([], remCodes Q [(x, b), (x, !b)], cupSlot G (x, b)) s.catGens = true ∧
      slotSizeB s (cupSlot G (x, b)) (R.dim x * R.dim x) 1 = true ∧
      ∀ a < R.dim x * R.dim x, unitSlotB s (R.unitSlots (R.dim x * R.dim x) a) (R.dim x * R.dim x) a = true := by
    have := hx x hxl
    cases b
    · exact ⟨this.1.1.1, this.1.1.2, this.1.2⟩
    · exact ⟨this.2.1.1, this.2.1.2, this.2.2⟩
  obtain ⟨hm, hsz, hun⟩ := hb
  refine ⟨mem_of_memE hm, fun a ha a' ha' => ?_⟩
  have hidx : a * R.dim x + a' < R.dim x * R.dim x := by nlinarith
  have hmem : (rowToks (R.unitSlots (R.dim x * R.dim x) (a * R.dim x + a')) (cupSlot G (x, b)),
      if a = a' then ([(1, 1, 0)] : List MTok) else zeroToks 1) ∈ ogIds R G :=
    List.mem_flatMap.2 ⟨x, List.mem_range.2 hxl, List.mem_flatMap.2 ⟨b, by cases b <;> simp,
      List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_map.2 ⟨a', List.mem_range.2 ha', rfl⟩⟩⟩⟩
  have eX := ev_rowToks (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols)
    (unitSlot_aug hl (hun _ hidx)) (slotSize_aug hsz)
  by_cases hc' : a = a'
  · have e := (h _ hmem)
    simp only [hc', ↓reduceIte] at e ⊢
    have := pairAt_entry eX (ev_id 1) (by subst hc'; simpa using h _ hmem) 0 zero_lt_one 0 zero_lt_one
    rw [row_entry hidx _ 0 zero_lt_one] at this
    subst hc'
    simpa [fOps, fid] using this
  · have := pairAt_entry eX (ev_zeroToks 1) (by simpa [hc'] using h _ hmem) 0 zero_lt_one 0 zero_lt_one
    rw [row_entry hidx _ 0 zero_lt_one] at this
    simp only [hc', ↓reduceIte]
    simpa [fOps] using this

/-! ### Computability and the branch -/

/-- The eighth header of a shape is read from its eighth extra identity. -/
theorem header8_eq (s : Shape) : header8 s = ((s.extra.getD 7 ([], [])).1.headI).2.2 := by
  unfold header8
  rcases s.extra.getD 7 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

/-- The function `header8` is primitive recursive. -/
theorem header8_primrec : Primrec header8 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 7)))))).of_eq fun s => (header8_eq s).symm

/-- The function `gRolesOf` is primitive recursive. -/
theorem gRolesOf_primrec : Primrec gRolesOf :=
  (option_getD.comp (Primrec.decode.comp header8_primrec) (const default)).of_eq fun _ => rfl

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {R : α → EvenRoles} {Q : α → PRoles} {B : α → BankRoles}
  {C : α → CpnRoles} {G : α → GRoles}

/-- `cupSlot` is primitive recursive in its arguments. -/
theorem pr_cupSlot (hG : Primrec G) {a : α → Letter} (ha : Primrec a) : Primrec fun z => cupSlot (G z) (a z) :=
  (Primrec.ite (Primrec.eq.comp (snd.comp ha) (const true)) (snd.comp ((list_getD (0, 0)).comp hG (fst.comp ha)))
    (fst.comp ((list_getD (0, 0)).comp hG (fst.comp ha)))).of_eq fun _ => rfl

/-- `remCodes` is primitive recursive in its arguments. -/
theorem pr_remCodes (hQ : Primrec Q) {W : α → Word} (hW : Primrec W) : Primrec fun a => remCodes (Q a) (W a) :=
  list_map hW (succ.comp (pr_prem (hQ.comp fst) snd)).to₂

/-- `ogIds` is primitive recursive in its arguments. -/
theorem pr_ogIds (hR : Primrec R) (hG : Primrec G) : Primrec fun a => ogIds (R a) (G a) := by
  -- contexts: (a, x), ((a, x), b), (((a, x), b), y), ((((a, x), b), y), y')
  have a4 : Primrec fun z : (((α × ℕ) × Bool) × ℕ) × ℕ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have x4 : Primrec fun z : (((α × ℕ) × Bool) × ℕ) × ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have b4 : Primrec fun z : (((α × ℕ) × Bool) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have d4 := pr_rdim (hR.comp a4) x4
  have inner : Primrec fun z : (((α × ℕ) × Bool) × ℕ) × ℕ =>
      (rowToks ((R z.1.1.1.1).unitSlots ((R z.1.1.1.1).dim z.1.1.1.2 * (R z.1.1.1.1).dim z.1.1.1.2)
          (z.1.2 * (R z.1.1.1.1).dim z.1.1.1.2 + z.2)) (cupSlot (G z.1.1.1.1) (z.1.1.1.2, z.1.1.2)),
        if z.1.2 = z.2 then ([(1, 1, 0)] : List MTok) else zeroToks 1) :=
    Primrec.pair (pr_rowToks (pr_unitSlots (hR.comp a4) (nat_mul.comp d4 d4) (nat_add.comp (nat_mul.comp (snd.comp fst) d4) snd))
      (pr_cupSlot (hG.comp a4) (Primrec.pair x4 b4))) (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const _) (const _))
  have d1 : Primrec fun z : (α × ℕ) × Bool => (R z.1.1).dim z.1.2 := pr_rdim (hR.comp (fst.comp fst)) (snd.comp fst)
  exact (list_flatMap (list_range.comp (list_length.comp (pr_letters hR))) (list_flatMap (const [false, true])
    (list_flatMap (list_range.comp d1) (list_map (list_range.comp (d1.comp fst)) inner.to₂).to₂).to₂).to₂).of_eq
    fun _ => rfl

/-- `ogOK` is primitive recursive in its arguments. -/
theorem pr_ogOK {S : α → Shape} (hS : Primrec S) (hR : Primrec R) (hQ : Primrec Q) (hB : Primrec B) (hC : Primrec C)
    (hG : Primrec G) : Primrec fun a => ogOK (S a) (R a) (Q a) (B a) (C a) (G a) := by
  have cg : ∀ {β : Type} [Primcodable β], Primrec fun z : α × β => (S z.1).catGens := pr_catGens (hS.comp fst)
  have p1 : Primrec fun a => (C a).all.all fun cp => cp.2.2.all fun t =>
      memE (remCodes (Q a) (termWord t), remCodes (Q a) cp.1, t.1) (S a).catGens :=
    primrec_all (pr_call hC) (primrec_all (snd.comp (snd.comp snd)) (primrec_memE (Primrec.pair
      (pr_remCodes (hQ.comp (fst.comp fst)) (pr_termWord snd)) (Primrec.pair
        (pr_remCodes (hQ.comp (fst.comp fst)) (fst.comp (snd.comp fst))) (fst.comp snd)))
      (pr_catGens (hS.comp (fst.comp fst)))).to₂).to₂
  have p2 : Primrec fun a => (B a).curs.all fun m => memE ([], remCodes (Q a) (curWord m), m.2.2.1) (S a).catGens :=
    primrec_all (fst.comp hB) (primrec_memE (Primrec.pair (const []) (Primrec.pair
      (pr_remCodes (hQ.comp fst) (pr_curWord snd)) (fst.comp (snd.comp (snd.comp snd))))) cg).to₂
  have bc : ∀ {β : Type} [Primcodable β] {g : α × β → ℕ}, Primrec g → Primrec fun z : α × β => (B z.1).cur (g z) :=
    fun hg => pr_bcur (hB.comp fst) hg
  have p3 : Primrec fun a => (B a).prods.all fun p => memE (remCodes (Q a) (curWord ((B a).cur p.1) ++
      curWord ((B a).cur p.2.1)), remCodes (Q a) (curWord ((B a).cur p.2.2.1)), p.2.2.2.1) (S a).catGens :=
    primrec_all (fst.comp (snd.comp hB)) (primrec_memE (Primrec.pair
      (pr_remCodes (hQ.comp fst) (list_append.comp (pr_curWord (bc (fst.comp snd))) (pr_curWord (bc (fst.comp (snd.comp snd))))))
      (Primrec.pair (pr_remCodes (hQ.comp fst) (pr_curWord (bc (fst.comp (snd.comp (snd.comp snd))))))
        (fst.comp (snd.comp (snd.comp (snd.comp snd)))))) cg).to₂
  have p4 : Primrec fun a => (B a).trans.all fun t => memE (remCodes (Q a) ([t.1] ++ curWord ((B a).cur t.2.1)),
      remCodes (Q a) (curWord ((B a).cur t.2.2.1) ++ [t.1]), t.2.2.2.1) (S a).catGens :=
    primrec_all (fst.comp (snd.comp (snd.comp hB))) (primrec_memE (Primrec.pair
      (pr_remCodes (hQ.comp fst) (list_append.comp (pr_cons (fst.comp snd) pr_nil) (pr_curWord (bc (fst.comp (snd.comp snd))))))
      (Primrec.pair (pr_remCodes (hQ.comp fst) (list_append.comp (pr_curWord (bc (fst.comp (snd.comp (snd.comp snd)))))
        (pr_cons (fst.comp snd) pr_nil))) (fst.comp (snd.comp (snd.comp (snd.comp snd)))))) cg).to₂
  have p6 : Primrec fun a => (List.range (R a).letters.length).all fun x => [false, true].all fun b =>
      memE ([], remCodes (Q a) [(x, b), (x, !b)], cupSlot (G a) (x, b)) (S a).catGens &&
      slotSizeB (S a) (cupSlot (G a) (x, b)) ((R a).dim x * (R a).dim x) 1 &&
      (List.range ((R a).dim x * (R a).dim x)).all fun k =>
        unitSlotB (S a) ((R a).unitSlots ((R a).dim x * (R a).dim x) k) ((R a).dim x * (R a).dim x) k := by
    have a2 : Primrec fun z : (α × ℕ) × Bool => z.1.1 := fst.comp fst
    have x2 : Primrec fun z : (α × ℕ) × Bool => z.1.2 := snd.comp fst
    have b2 : Primrec fun z : (α × ℕ) × Bool => z.2 := snd
    have d2 := pr_rdim (hR.comp a2) x2
    have dd := nat_mul.comp d2 d2
    have cs := pr_cupSlot (hG.comp a2) (Primrec.pair x2 b2)
    have inner : Primrec fun z : (α × ℕ) × Bool =>
        memE ([], remCodes (Q z.1.1) [(z.1.2, z.2), (z.1.2, !z.2)], cupSlot (G z.1.1) (z.1.2, z.2)) (S z.1.1).catGens &&
        slotSizeB (S z.1.1) (cupSlot (G z.1.1) (z.1.2, z.2)) ((R z.1.1).dim z.1.2 * (R z.1.1).dim z.1.2) 1 &&
        (List.range ((R z.1.1).dim z.1.2 * (R z.1.1).dim z.1.2)).all fun k =>
          unitSlotB (S z.1.1) ((R z.1.1).unitSlots ((R z.1.1).dim z.1.2 * (R z.1.1).dim z.1.2) k)
            ((R z.1.1).dim z.1.2 * (R z.1.1).dim z.1.2) k :=
      Primrec.and.comp (Primrec.and.comp (primrec_memE (Primrec.pair (const []) (Primrec.pair
        (pr_remCodes (hQ.comp a2) (pr_cons (Primrec.pair x2 b2) (pr_cons (Primrec.pair x2 (Primrec.not.comp b2)) pr_nil))) cs))
        (pr_catGens (hS.comp a2))) (pr_slotSizeB (hS.comp a2) cs dd (const 1)))
        (primrec_all (list_range.comp dd) (pr_unitSlotB (hS.comp (a2.comp fst))
          (pr_unitSlots (hR.comp (a2.comp fst)) (dd.comp fst) snd) (dd.comp fst) snd).to₂)
    exact primrec_all (list_range.comp (list_length.comp (pr_letters hR))) (primrec_all (const [false, true]) inner.to₂).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp p1 p2) p3) p4)
    (Primrec.eq.decide.comp (list_length.comp hG) (list_length.comp (pr_letters hR)))) p6).of_eq fun _ => rfl

end Gen

/-- **The further identities of the old generators are primitive recursive.** -/
theorem ogOf_primrec : Primrec fun x : Shape × EvenLayout => ogOf default none x.1 x.2 := by
  have hS : Primrec fun x : Shape × EvenLayout => x.1 := fst
  have hR := rolesOf_primrec.comp hS
  exact (Primrec.ite (Primrec.eq.comp (pr_ogOK hS hR (pRolesOf_primrec.comp hS) (bankRolesOf_primrec.comp hS)
    (cpnRolesOf_primrec.comp hS) (gRolesOf_primrec.comp hS)) (const true))
    (pr_ogIds hR (gRolesOf_primrec.comp hS)) (const [badId])).of_eq fun _ => rfl

/-- **The further identities of an even certificate with the old generators.** -/
def moreG (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreP c cc s lay ++ ogOf c cc s lay

/-- **The further identities with the old generators are computable.** -/
theorem moreG_computable :
    Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => moreG x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => ogOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (ogOf_primrec.to_comp.comp (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.list_append.comp moreP_computable h2).of_eq fun _ => rfl

/-- **Passing `moreG` passes `moreP`.** -/
theorem evenValid_moreP_of_moreG {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : evenValid moreG c cc s = true) : evenValid moreP c cc s = true :=
  evenValid_mono (fun _ _ _ _ _ he => List.mem_append_left _ he) hv

/-- **The laws of the old generators** at a passing certificate with the identities `moreG`. -/
theorem ogLaws_of_moreG {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : evenValid moreG c cc s = true) (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    OGLaws s (layOf s) (rolesOf s) (pRolesOf s) (bankRolesOf s) (cpnRolesOf s) (gRolesOf s) A := by
  have hm := evenValid_more hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  have hog : ∀ e ∈ ogOf c cc s (layOf s), e ∈ s.extra := fun e he => hm e (List.mem_append_right _ he)
  by_cases hok : ogOK s (rolesOf s) (pRolesOf s) (bankRolesOf s) (cpnRolesOf s) (gRolesOf s) = true
  · refine ogLaws_of hl hok fun e he => hx e (hog e ?_)
    simp only [ogOf, hok, ↓reduceIte]
    exact he
  · exfalso
    have hb : badId ∈ s.extra := hog badId (by simp [ogOf, hok])
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
