module

public import SymPlGH.Decision.Even.CertBank
public import SymPlGH.Decision.Even.CertCpnComp

/-!
# The identities of the banks are computable

See Theorem 45.2. The identities `bankOf` of the old operations of the banks are built from the integer data of
the shape, its layout, its roles and its bank roles by list operations, so they are primitive recursive
(`bankOf_primrec`). The further identities of an even certificate with the banks are `moreT := moreC ++ bankOf`,
computable (`moreT_computable`); this gives the bounded specification `evenSpecT` of the branch, and at a passing
certificate the laws of the table, of the entrance, of the block maps, of the coupons, of the dual cubes and based
decoders, and of the banks.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch Primrec
open SymPlGH.Record.Direct

/-- The fifth header of a shape is read from its fifth extra identity. -/
theorem header5_eq (s : Shape) : header5 s = ((s.extra.getD 4 ([], [])).1.headI).2.2 := by
  unfold header5
  rcases s.extra.getD 4 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

/-- The function `header5` is primitive recursive. -/
theorem header5_primrec : Primrec header5 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 4)))))).of_eq fun s => (header5_eq s).symm

/-- The function `bankRolesOf` is primitive recursive. -/
theorem bankRolesOf_primrec : Primrec bankRolesOf :=
  (option_getD.comp (Primrec.decode.comp header5_primrec) (const default)).of_eq fun _ => rfl

/-- The identities of a reader are the decoder identities at each position and unit coordinate. -/
theorem readerIds_eq (s : Shape) (lay : EvenLayout) (R : EvenRoles) (B : BankRoles) (r : BankReader) :
    readerIds s lay R B r =
      (List.range lay.P).flatMap fun x => (List.range (R.dim (B.cur r.1).2.1.1)).map fun a =>
        (bin (slotTok (R.unitSlots (R.dim (B.cur r.1).2.1.1) a) ++ [(4, 0, 0)])
            (bin ((wbTab lay.P (uq s lay) (lettersOf R.dim (R.slot (B.cur r.1).1) (curWord (B.cur r.1))) x).getD x [])
              (slotTok (B.cur r.1).2.2.1) 2) 2,
          bin (slotTok (B.cslot (B.cur r.1).1)) (entUV (uq s lay) (R.unitSlots (R.dim (B.cur r.1).2.1.1))
            (slotTok (R.decoders.getD r.2 default).2.2.2) x a) 2) := by
  simp only [readerIds]
  refine List.flatMap_congr fun x hx => List.map_congr_left fun a _ => ?_
  rw [wbTab_getD _ _ x _ x (List.mem_range.1 hx)]

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {R : α → EvenRoles} {B : α → BankRoles}

/-- `curWord` is primitive recursive in its arguments. -/
theorem pr_curWord {m : α → BankCur} (hm : Primrec m) : Primrec fun a => curWord (m a) :=
  pr_cons (fst.comp (snd.comp hm)) pr_nil

/-- `curDualWord` is primitive recursive in its arguments. -/
theorem pr_curDualWord {m : α → BankCur} (hm : Primrec m) : Primrec fun a => curDualWord (m a) :=
  pr_cons (Primrec.pair (fst.comp (fst.comp (snd.comp hm))) (Primrec.not.comp (snd.comp (fst.comp (snd.comp hm)))))
    pr_nil

/-- `cur` is primitive recursive in its arguments. -/
theorem pr_bcur (hB : Primrec B) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (B a).cur (f a) :=
  (list_getD default).comp (fst.comp hB) hf

/-- `cslot` is primitive recursive in its arguments. -/
theorem pr_cslot (hB : Primrec B) {sh : α → Bool} (hsh : Primrec sh) : Primrec fun a => (B a).cslot (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hB))))))
    (fst.comp (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hB))))))).of_eq fun _ => rfl

/-- `cinv` is primitive recursive in its arguments. -/
theorem pr_cinv (hB : Primrec B) {sh : α → Bool} (hsh : Primrec sh) : Primrec fun a => (B a).cinv (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hB))))))
    (snd.comp (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hB))))))).of_eq fun _ => rfl

/-- `nat2Ids` is primitive recursive in its arguments. -/
theorem pr_nat2Ids (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) {Y X : α → Word} {J : α → ℕ} (hY : Primrec Y)
    (hX : Primrec X) (hJ : Primrec J) : Primrec fun a => nat2Ids (S a) (L a) (R a) (Y a) (X a) (J a) :=
  list_append.comp (pr_natMapIds hS hL (pr_lettersOf hR (const false) hY) (pr_lettersOf hR (const false) hX) hJ)
    (pr_natMapIds hS hL (pr_lettersOf hR (const true) hY) (pr_lettersOf hR (const true) hX) hJ)

/-- `curIds` is primitive recursive in its arguments. -/
theorem pr_curIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hB : Primrec B) {m : α → BankCur}
    (hm : Primrec m) : Primrec fun a => curIds (S a) (L a) (R a) (B a) (m a) := by
  have hsh : Primrec fun a => !(m a).1 := Primrec.not.comp (fst.comp hm)
  have d := pr_rdim hR (fst.comp (fst.comp (snd.comp hm)))
  have dv : Primrec fun a => ((B a).cur (m a).2.2.2).2.2.1 :=
    fst.comp (snd.comp (snd.comp (pr_bcur hB (snd.comp (snd.comp (snd.comp hm))))))
  have inner : Primrec fun z : α × ℕ =>
      (rowToks ((R z.1).unitSlots ((R z.1).dim (m z.1).2.1.1) z.2) ((B z.1).cur (m z.1).2.2.2).2.2.1,
        bin (slotTok (m z.1).2.2.1 ++ [(4, 0, 0)]) (slotTok ((R z.1).unitSlots ((R z.1).dim (m z.1).2.1.1) z.2)) 2) :=
    Primrec.pair (pr_rowToks (pr_unitSlots (hR.comp fst) (d.comp fst) snd) (dv.comp fst))
      (pr_bin (list_append.comp (pr_slotTok (fst.comp (snd.comp (snd.comp (hm.comp fst))))) (const [((4, 0, 0) : MTok)]))
        (pr_slotTok (pr_unitSlots (hR.comp fst) (d.comp fst) snd)) (const 2))
  exact (list_append.comp
    (pr_natIds hS hL (pr_lettersOf hR hsh (pr_curWord hm)) (fst.comp (snd.comp (snd.comp hm))))
    (list_map (list_range.comp d) inner.to₂)).of_eq fun _ => rfl

/-- `prodIds` is primitive recursive in its arguments. -/
theorem pr_prodIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hB : Primrec B) {p : α → BankProd}
    (hp : Primrec p) : Primrec fun a => prodIds (S a) (L a) (R a) (B a) (p a) := by
  have m1 := pr_bcur hB (fst.comp hp)
  have m2 := pr_bcur hB (fst.comp (snd.comp hp))
  have m12 := pr_bcur hB (fst.comp (snd.comp (snd.comp hp)))
  have hRs := fst.comp (snd.comp (snd.comp (snd.comp hp)))
  have hRss := snd.comp (snd.comp (snd.comp (snd.comp hp)))
  have w12 := list_append.comp (pr_curWord m1) (pr_curWord m2)
  have v1 := fst.comp (snd.comp (snd.comp m1))
  have v2 := fst.comp (snd.comp (snd.comp m2))
  have v12 := fst.comp (snd.comp (snd.comp m12))
  exact (list_append.comp (list_append.comp (pr_nat2Ids hS hL hR (pr_curWord m12) w12 hRs)
    (pr_nat2Ids hS hL hR w12 (pr_curWord m12) hRss))
    (pr_cons (Primrec.pair (pr_slotTok hRss) (list_append.comp (pr_slotTok hRs) (const [((4, 0, 0) : MTok)])))
      (pr_cons (Primrec.pair (pr_bin (pr_slotTok hRss) (pr_slotTok v12) (const 2))
        (pr_bin (pr_slotTok v1) (pr_slotTok v2) (const 3)))
        (pr_cons (Primrec.pair (pr_bin (pr_slotTok hRs) (pr_bin (pr_slotTok v1) (pr_slotTok v2) (const 3)) (const 2))
          (pr_slotTok v12)) pr_nil)))).of_eq fun _ => rfl

/-- `transIdsB` is primitive recursive in its arguments. -/
theorem pr_transIdsB (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hB : Primrec B) {t : α → BankTrans}
    (ht : Primrec t) : Primrec fun a => transIdsB (S a) (L a) (R a) (B a) (t a) := by
  have mM := pr_bcur hB (fst.comp (snd.comp ht))
  have mN := pr_bcur hB (fst.comp (snd.comp (snd.comp ht)))
  have hb := fst.comp (snd.comp (snd.comp (snd.comp ht)))
  have hbi := snd.comp (snd.comp (snd.comp (snd.comp ht)))
  have dX := pr_rdim hR (fst.comp (fst.comp ht))
  have dM := pr_rdim hR (fst.comp (fst.comp (snd.comp mM)))
  have dN := pr_rdim hR (fst.comp (fst.comp (snd.comp mN)))
  have X1 : Primrec fun a => [(t a).1] := pr_cons (fst.comp ht) pr_nil
  have Y := list_append.comp (pr_curWord mN) X1
  have Xw := list_append.comp X1 (pr_curWord mM)
  have idX : Primrec fun a => ([(1, R a |>.dim (t a).1.1, 0)] : List MTok) := pr_cons (pr_tok (const 1) dX (const 0)) pr_nil
  exact (list_append.comp (list_append.comp (pr_nat2Ids hS hL hR Y Xw hb) (pr_nat2Ids hS hL hR Xw Y hbi))
    (pr_cons (Primrec.pair (pr_bin (pr_slotTok hb) (pr_slotTok hbi) (const 2))
        (pr_cons (pr_tok (const 1) (nat_mul.comp dN dX) (const 0)) pr_nil))
      (pr_cons (Primrec.pair (pr_bin (pr_slotTok hbi) (pr_slotTok hb) (const 2))
          (pr_cons (pr_tok (const 1) (nat_mul.comp dX dM) (const 0)) pr_nil))
        (pr_cons (Primrec.pair (pr_slotTok hbi) (list_append.comp (pr_slotTok hb) (const [((4, 0, 0) : MTok)])))
          (pr_cons (Primrec.pair (pr_bin (pr_slotTok hb) (pr_bin idX (pr_slotTok (fst.comp (snd.comp (snd.comp mM))))
              (const 3)) (const 2))
            (pr_bin (pr_slotTok (fst.comp (snd.comp (snd.comp mN)))) idX (const 3))) pr_nil))))).of_eq fun _ => rfl

/-- `readerIds` is primitive recursive in its arguments. -/
theorem pr_readerIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hB : Primrec B) {r : α → BankReader}
    (hr : Primrec r) : Primrec fun a => readerIds (S a) (L a) (R a) (B a) (r a) := by
  have m := pr_bcur hB (fst.comp hr)
  have d := pr_rdim hR (fst.comp (fst.comp (snd.comp m)))
  have hc := pr_cslot hB (fst.comp m)
  have D : Primrec fun a => ((R a).decoders.getD (r a).2 default).2.2.2 :=
    snd.comp (snd.comp (snd.comp ((list_getD default).comp (pr_decoders hR) (snd.comp hr))))
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hx : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have ha : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have ls := pr_lettersOf (hR.comp a2) (fst.comp (m.comp a2)) (pr_curWord (m.comp a2))
  have tab := (list_getD []).comp (pr_wbTab (pr_uq₂ (hS.comp a2) (hL.comp a2)) ls (pr_P (hL.comp a2)) hx) hx
  have w2 : Primrec₂ fun (z : (α × ℕ) × ℕ) k =>
      (R z.1.1).unitSlots ((R z.1.1).dim ((B z.1.1).cur (r z.1.1).1).2.1.1) k :=
    (pr_unitSlots (hR.comp (a2.comp fst)) (d.comp (a2.comp fst)) snd).to₂
  have inner := Primrec.pair (pr_bin (list_append.comp (pr_slotTok (pr_unitSlots (hR.comp a2) (d.comp a2) ha))
        (const [((4, 0, 0) : MTok)])) (pr_bin tab (pr_slotTok (fst.comp (snd.comp (snd.comp (m.comp a2))))) (const 2))
        (const 2))
      (pr_bin (pr_slotTok (hc.comp a2)) (pr_entUV (pr_uq₂ (hS.comp a2) (hL.comp a2)) w2 (pr_slotTok (D.comp a2)) hx ha)
        (const 2))
  have whole := list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (d.comp fst)) inner.to₂).to₂
  refine whole.of_eq fun a => ?_
  rw [readerIds_eq]

/-- `bankIds` is primitive recursive in its arguments. -/
theorem pr_bankIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hB : Primrec B) :
    Primrec fun a => bankIds (S a) (L a) (R a) (B a) := by
  have consts : Primrec fun a => [false, true].map fun sh =>
      (bin (slotTok ((B a).cslot sh)) (slotTok ((B a).cinv sh)) 2, ([(1, 1, 0)] : List MTok)) :=
    list_map (const [false, true]) (Primrec.pair (pr_bin (pr_slotTok (pr_cslot (hB.comp fst) snd))
      (pr_slotTok (pr_cinv (hB.comp fst) snd)) (const 2)) (const _)).to₂
  exact (list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_flatMap (fst.comp hB) (pr_curIds (hS.comp fst) (hL.comp fst) (hR.comp fst) (hB.comp fst) snd).to₂)
    (list_flatMap (fst.comp (snd.comp hB)) (pr_prodIds (hS.comp fst) (hL.comp fst) (hR.comp fst) (hB.comp fst) snd).to₂))
    (list_flatMap (fst.comp (snd.comp (snd.comp hB)))
      (pr_transIdsB (hS.comp fst) (hL.comp fst) (hR.comp fst) (hB.comp fst) snd).to₂))
    (list_flatMap (fst.comp (snd.comp (snd.comp (snd.comp hB))))
      (pr_readerIds (hS.comp fst) (hL.comp fst) (hR.comp fst) (hB.comp fst) snd).to₂)) consts).of_eq fun _ => rfl

/-- `bankOK` is primitive recursive in its arguments. -/
theorem pr_bankOK (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hB : Primrec B) :
    Primrec fun a => bankOK (S a) (L a) (R a) (B a) := by
  have ncur : ∀ {β : Type} [Primcodable β], Primrec fun z : α × β => (B z.1).curs.length :=
    list_length.comp (fst.comp (hB.comp fst))
  have bc : ∀ {β : Type} [Primcodable β] {g : α × β → ℕ}, Primrec g → Primrec fun z : α × β => (B z.1).cur (g z) :=
    fun hg => pr_bcur (hB.comp fst) hg
  have dimc : ∀ {β : Type} [Primcodable β] {g : α × β → ℕ}, Primrec g →
      Primrec fun z : α × β => (R z.1).dim ((B z.1).cur (g z)).2.1.1 :=
    fun hg => pr_rdim (hR.comp fst) (fst.comp (fst.comp (snd.comp (bc hg))))
  have curOK' : Primrec fun z : α × BankCur => curOK (S z.1) (R z.1) (B z.1) z.2 :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (nat_lt.decide.comp (fst.comp (fst.comp (snd.comp snd))) (list_length.comp (pr_letters (hR.comp fst))))
      (pr_slotSizeB (hS.comp fst) (fst.comp (snd.comp (snd.comp snd)))
        (pr_rdim (hR.comp fst) (fst.comp (fst.comp (snd.comp snd)))) (const 1)))
      (nat_lt.decide.comp (snd.comp (snd.comp (snd.comp snd))) ncur))
      (Primrec.eq.decide.comp (fst.comp (bc (snd.comp (snd.comp (snd.comp snd))))) (fst.comp snd)))
      (Primrec.eq.decide.comp (fst.comp (snd.comp (bc (snd.comp (snd.comp (snd.comp snd))))))
        (Primrec.pair (fst.comp (fst.comp (snd.comp snd))) (Primrec.not.comp (snd.comp (fst.comp (snd.comp snd))))))
  have prodOK : Primrec fun z : α × BankProd =>
      decide (z.2.1 < (B z.1).curs.length) && decide (z.2.2.1 < (B z.1).curs.length) &&
      decide (z.2.2.2.1 < (B z.1).curs.length) && decide (((B z.1).cur z.2.2.2.1).1 = ((B z.1).cur z.2.1).1) &&
      slotSizeB (S z.1) z.2.2.2.2.1 ((R z.1).dim ((B z.1).cur z.2.2.2.1).2.1.1)
        ((R z.1).dim ((B z.1).cur z.2.1).2.1.1 * (R z.1).dim ((B z.1).cur z.2.2.1).2.1.1) &&
      slotSizeB (S z.1) z.2.2.2.2.2 ((R z.1).dim ((B z.1).cur z.2.1).2.1.1 * (R z.1).dim ((B z.1).cur z.2.2.1).2.1.1)
        ((R z.1).dim ((B z.1).cur z.2.2.2.1).2.1.1) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (nat_lt.decide.comp (fst.comp snd) ncur) (nat_lt.decide.comp (fst.comp (snd.comp snd)) ncur))
      (nat_lt.decide.comp (fst.comp (snd.comp (snd.comp snd))) ncur))
      (Primrec.eq.decide.comp (fst.comp (bc (fst.comp (snd.comp (snd.comp snd))))) (fst.comp (bc (fst.comp snd)))))
      (pr_slotSizeB (hS.comp fst) (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (dimc (fst.comp (snd.comp (snd.comp snd))))
        (nat_mul.comp (dimc (fst.comp snd)) (dimc (fst.comp (snd.comp snd))))))
      (pr_slotSizeB (hS.comp fst) (snd.comp (snd.comp (snd.comp (snd.comp snd))))
        (nat_mul.comp (dimc (fst.comp snd)) (dimc (fst.comp (snd.comp snd)))) (dimc (fst.comp (snd.comp (snd.comp snd)))))
  have prodCov : Primrec fun a => (List.range (B a).curs.length).all fun i => (List.range (B a).curs.length).all fun j =>
      !decide (((B a).cur i).1 = ((B a).cur j).1) || (B a).prods.any fun p => decide (p.1 = i) && decide (p.2.1 = j) := by
    have inner : Primrec fun z : (α × ℕ) × ℕ => !decide (((B z.1.1).cur z.1.2).1 = ((B z.1.1).cur z.2).1) ||
        (B z.1.1).prods.any fun p => decide (p.1 = z.1.2) && decide (p.2.1 = z.2) :=
      Primrec.or.comp (Primrec.not.comp (Primrec.eq.decide.comp (fst.comp (pr_bcur (hB.comp (fst.comp fst)) (snd.comp fst)))
        (fst.comp (pr_bcur (hB.comp (fst.comp fst)) snd))))
        (primrec_any (fst.comp (snd.comp (hB.comp (fst.comp fst)))) (Primrec.and.comp
          (Primrec.eq.decide.comp (fst.comp snd) (snd.comp (fst.comp fst)))
          (Primrec.eq.decide.comp (fst.comp (snd.comp snd)) (snd.comp fst))).to₂)
    exact primrec_all (list_range.comp (list_length.comp (fst.comp hB)))
      (primrec_all (list_range.comp (list_length.comp (fst.comp (hB.comp fst)))) inner.to₂).to₂
  have dX : Primrec fun z : α × BankTrans => (R z.1).dim z.2.1.1 := pr_rdim (hR.comp fst) (fst.comp (fst.comp snd))
  have transOK : Primrec fun z : α × BankTrans =>
      decide (z.2.1.1 < (R z.1).letters.length) && decide (z.2.2.1 < (B z.1).curs.length) &&
      decide (z.2.2.2.1 < (B z.1).curs.length) && decide (((B z.1).cur z.2.2.2.1).1 = ((B z.1).cur z.2.2.1).1) &&
      slotSizeB (S z.1) z.2.2.2.2.1 ((R z.1).dim ((B z.1).cur z.2.2.2.1).2.1.1 * (R z.1).dim z.2.1.1)
        ((R z.1).dim z.2.1.1 * (R z.1).dim ((B z.1).cur z.2.2.1).2.1.1) &&
      slotSizeB (S z.1) z.2.2.2.2.2 ((R z.1).dim z.2.1.1 * (R z.1).dim ((B z.1).cur z.2.2.1).2.1.1)
        ((R z.1).dim ((B z.1).cur z.2.2.2.1).2.1.1 * (R z.1).dim z.2.1.1) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (nat_lt.decide.comp (fst.comp (fst.comp snd)) (list_length.comp (pr_letters (hR.comp fst))))
      (nat_lt.decide.comp (fst.comp (snd.comp snd)) ncur))
      (nat_lt.decide.comp (fst.comp (snd.comp (snd.comp snd))) ncur))
      (Primrec.eq.decide.comp (fst.comp (bc (fst.comp (snd.comp (snd.comp snd))))) (fst.comp (bc (fst.comp (snd.comp snd))))))
      (pr_slotSizeB (hS.comp fst) (fst.comp (snd.comp (snd.comp (snd.comp snd))))
        (nat_mul.comp (dimc (fst.comp (snd.comp (snd.comp snd)))) dX) (nat_mul.comp dX (dimc (fst.comp (snd.comp snd))))))
      (pr_slotSizeB (hS.comp fst) (snd.comp (snd.comp (snd.comp (snd.comp snd))))
        (nat_mul.comp dX (dimc (fst.comp (snd.comp snd)))) (nat_mul.comp (dimc (fst.comp (snd.comp (snd.comp snd)))) dX))
  have transCov : Primrec fun a => (List.range (R a).letters.length).all fun x => [false, true].all fun b =>
      (List.range (B a).curs.length).all fun i => (B a).trans.any fun t => decide (t.1 = (x, b)) && decide (t.2.1 = i) := by
    have inner : Primrec fun z : ((α × ℕ) × Bool) × ℕ => (B z.1.1.1).trans.any fun t =>
        decide (t.1 = (z.1.1.2, z.1.2)) && decide (t.2.1 = z.2) :=
      primrec_any (fst.comp (snd.comp (snd.comp (hB.comp (fst.comp (fst.comp fst))))))
        (Primrec.and.comp (Primrec.eq.decide.comp (fst.comp snd)
          (Primrec.pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
          (Primrec.eq.decide.comp (fst.comp (snd.comp snd)) (snd.comp fst))).to₂
    exact primrec_all (list_range.comp (list_length.comp (pr_letters hR))) (primrec_all (const [false, true])
      (primrec_all (list_range.comp (list_length.comp (fst.comp (hB.comp (fst.comp fst))))) inner.to₂).to₂).to₂
  have ReaderOK : Primrec fun z : α × BankReader =>
      decide (z.2.1 < (B z.1).curs.length) && decide (z.2.2 < (R z.1).decoders.length) &&
      decide (((R z.1).decoders.getD z.2.2 default).2.2.1 = curDualWord ((B z.1).cur z.2.1)) &&
      decide (((R z.1).decoders.getD z.2.2 default).2.1 = ((B z.1).cur z.2.1).1) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (nat_lt.decide.comp (fst.comp snd) ncur)
      (nat_lt.decide.comp (snd.comp snd) (list_length.comp (pr_decoders (hR.comp fst)))))
      (Primrec.eq.decide.comp (fst.comp (snd.comp (snd.comp ((list_getD default).comp (pr_decoders (hR.comp fst))
        (snd.comp snd))))) (pr_curDualWord (bc (fst.comp snd)))))
      (Primrec.eq.decide.comp (fst.comp (snd.comp ((list_getD default).comp (pr_decoders (hR.comp fst)) (snd.comp snd))))
        (fst.comp (bc (fst.comp snd))))
  have readerCov : Primrec fun a => (List.range (B a).curs.length).all fun i => (B a).readers.any fun r => decide (r.1 = i) :=
    primrec_all (list_range.comp (list_length.comp (fst.comp hB)))
      (primrec_any (fst.comp (snd.comp (snd.comp (snd.comp (hB.comp fst)))))
        (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst)).to₂).to₂
  have consts : Primrec fun a => [false, true].all fun sh =>
      slotSizeB (S a) ((B a).cslot sh) 1 1 && slotSizeB (S a) ((B a).cinv sh) 1 1 :=
    primrec_all (const [false, true]) (Primrec.and.comp (pr_slotSizeB (hS.comp fst) (pr_cslot (hB.comp fst) snd)
      (const 1) (const 1)) (pr_slotSizeB (hS.comp fst) (pr_cinv (hB.comp fst) snd) (const 1) (const 1))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp
    (pr_rolesOK hR hS hL) (primrec_all (fst.comp hB) curOK'.to₂))
    (primrec_all (fst.comp (snd.comp hB)) prodOK.to₂)) prodCov)
    (primrec_all (fst.comp (snd.comp (snd.comp hB))) transOK.to₂)) transCov)
    (primrec_all (fst.comp (snd.comp (snd.comp (snd.comp hB)))) ReaderOK.to₂)) readerCov) consts).of_eq fun _ => rfl

end Gen

/-- `vacBankB` is primitive recursive in its arguments. -/
theorem pr_vacBankB {α : Type} [Primcodable α] {B : α → BankRoles} {C : α → CpnRoles} (hB : Primrec B)
    (hC : Primrec C) : Primrec fun a => vacBankB (B a) (C a) := by
  have vin : ∀ (sh : Bool), Primrec₂ fun (a : α) (v : NFVac) => vacInBank (B a) sh v := by
    intro sh
    have inner : Primrec₂ fun (z : α × NFVac) (b : Letter × ℕ) => (B z.1).curs.any fun m =>
        decide (m.1 = sh) && decide (m.2.1 = b.1) && decide (m.2.2.1 = b.2) :=
      (primrec_any (fst.comp (hB.comp (fst.comp fst))) (Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.decide.comp (fst.comp snd) (const sh))
        (Primrec.eq.decide.comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp fst))))
        (Primrec.eq.decide.comp (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp fst)))).to₂).to₂
    exact (option_casesOn snd (const true) inner).to₂.of_eq fun a v => by rcases v with _ | b <;> rfl
  have term : Primrec fun z : (α × NFCoupon) × NFTerm => vacInBank (B z.1.1) true z.2.2.1 &&
      vacInBank (B z.1.1) false z.2.2.2 :=
    Primrec.and.comp ((vin true).comp (fst.comp fst) (fst.comp (snd.comp snd)))
      ((vin false).comp (fst.comp fst) (snd.comp (snd.comp snd)))
  exact (primrec_all (pr_call hC) (primrec_all (snd.comp (snd.comp snd)) term.to₂).to₂).of_eq fun _ => rfl

/-- **The identities of the banks are primitive recursive.** -/
theorem bankOf_primrec : Primrec fun x : Shape × EvenLayout => bankOf default none x.1 x.2 := by
  have hR := rolesOf_primrec.comp (fst : Primrec fun x : Shape × EvenLayout => x.1)
  have hB := bankRolesOf_primrec.comp (fst : Primrec fun x : Shape × EvenLayout => x.1)
  have hC := cpnRolesOf_primrec.comp (fst : Primrec fun x : Shape × EvenLayout => x.1)
  exact (Primrec.ite (Primrec.eq.comp (Primrec.and.comp (pr_bankOK fst snd hR hB) (pr_vacBankB hB hC)) (const true))
    (pr_bankIds fst snd hR hB) (const [badId])).of_eq fun _ => rfl

/-- **The further identities of an even certificate with the banks**: those of `moreC` and of the banks. -/
def moreT (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreC c cc s lay ++ bankOf c cc s lay

/-- **The further identities with the banks are computable.** -/
theorem moreT_computable :
    Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => moreT x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout =>
      bankOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (bankOf_primrec.to_comp.comp (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.list_append.comp moreC_computable h2).of_eq fun _ => rfl

/-! ### The laws at a passing certificate -/

variable {s : Shape} {A : ℕ → FM} {L : List ℝ} {c : SheetCode}

/-- **Every further identity of `moreT` is one of `moreC` or of the banks**; passing `moreT` passes `moreC`. -/
theorem evenValid_moreC_of_moreT {cc : Option CycCode} (hv : evenValid moreT c cc s = true) :
    ∀ e ∈ moreC c cc s (layOf s), e ∈ s.extra := fun e he =>
  evenValid_more hv e (List.mem_append_left _ he)

/-- **The laws of the banks** at a passing certificate with the identities `moreT`. -/
theorem bankLaws_of_moreT {cc : Option CycCode} (hv : evenValid moreT c cc s = true)
    (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    BankLaws s (layOf s) (rolesOf s) (bankRolesOf s) A ∧
      ∀ cp ∈ (cpnRolesOf s).all, ∀ t ∈ cp.2.2,
        (∀ b, t.2.1 = some b → ∃ m ∈ (bankRolesOf s).curs, m.1 = true ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2) ∧
        (∀ b, t.2.2 = some b → ∃ m ∈ (bankRolesOf s).curs, m.1 = false ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2) :=
  bankLaws_of_extra (fun _ _ _ _ _ he => List.mem_append_right _ he) hv hl hex

/-- **The laws of the coupons** at a passing certificate with the identities `moreT`. -/
theorem cpnLaws_of_moreT {d : CycCode} (hv : evenValid moreT c (some d) s = true)
    (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    CpnLaws s (layOf s) (rolesOf s) (entRolesOf s) (cpnRolesOf s) A d :=
  cpnLaws_of_extra (fun _ _ _ _ _ he => List.mem_append_left _ (moreE_sub_moreC
      (List.mem_append_left _ (List.mem_append_right _ he))))
    (fun _ _ _ _ _ he => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))) hv hl hex

/-- **The laws of the entrance** at a passing certificate with the identities `moreT`. -/
theorem entLaws_of_moreT {d : CycCode} (hv : evenValid moreT c (some d) s = true)
    (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    EntLaws s (layOf s) (rolesOf s) (entRolesOf s) A d.1 d.2.2.1 d.2.2.2.1 :=
  entLaws_of_extra (fun _ _ _ _ _ he => List.mem_append_left _ (moreE_sub_moreC
    (List.mem_append_left _ (List.mem_append_right _ he)))) hv hl hex

/-- **The dual cubes and the based decoders** at a passing certificate with the identities `moreT`. -/
theorem baseLaws_of_moreT {cc : Option CycCode} (hv : evenValid moreT c cc s = true)
    (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    BaseLaws s (layOf s) (rolesOf s) A :=
  baseLaws_of_extra (fun _ _ _ _ _ he => List.mem_append_left _ (moreE_sub_moreC
      (List.mem_append_left _ (List.mem_append_left _ he))))
    (fun _ _ _ _ _ he => List.mem_append_left _ (List.mem_append_right _ he)) hv hl hex

/-- **The check of the block maps** at a passing certificate with the identities `moreT`. -/
theorem blocksGenB_of_moreT {cc : Option CycCode} (hv : evenValid moreT c cc s = true)
    (hex : (evenAug s (layOf s)).Extra A) : blocksGenB s = true :=
  blocksGenB_of_extra (fun _ _ _ _ _ he => List.mem_append_left _ (moreE_sub_moreC (List.mem_append_right _ he))) hv hex

/-- **The laws of the table read from the roles** at a passing certificate with the identities `moreT`. -/
theorem roleLaws_of_moreT {cc : Option CycCode} (hv : evenValid moreT c cc s = true)
    (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    RoleLaws s (layOf s) A (rolesOf s) := by
  have hm := evenValid_moreC_of_moreT hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  have hmo : ∀ e ∈ moreOf c cc s (layOf s), e ∈ s.extra := fun e he =>
    hm e (moreE_sub_moreC (List.mem_append_left _ (List.mem_append_left _ he)))
  by_cases hok : rolesOK s (layOf s) (rolesOf s) = true
  · refine roleLaws_of hl hok fun e he => hx e (hmo e ?_)
    simp only [moreOf, hok, ↓reduceIte]
    exact he
  · exfalso
    have hb : badId ∈ s.extra := hmo badId (by simp [moreOf, hok])
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
