module

public import SymPlGH.Decision.Even.CertCompl

/-!
# The identities of the completions are computable

See Theorem 45.2. The identities `complOf` of the completions are built from the integer data of the shape, its
layout and its roles by list operations and folds along the paths, so they are primitive recursive
(`complOf_primrec`). The further identities of an even certificate with the completions are
`moreQ := moreG ++ complOf`, computable (`moreQ_computable`); this gives the bounded specification `evenSpecQ` of the
branch, and at a passing certificate the laws of the completions (`complLaws_of_moreQ`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Record.Direct Primrec

/-- The ninth header of a shape is read from its ninth extra identity. -/
theorem header9_eq (s : Shape) : header9 s = ((s.extra.getD 8 ([], [])).1.headI).2.2 := by
  unfold header9
  rcases s.extra.getD 8 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

/-- The function `header9` is primitive recursive. -/
theorem header9_primrec : Primrec header9 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 8)))))).of_eq fun s => (header9_eq s).symm

/-- The function `nRolesOf` is primitive recursive. -/
theorem nRolesOf_primrec : Primrec nRolesOf :=
  (option_getD.comp (Primrec.decode.comp header9_primrec) (const default)).of_eq fun _ => rfl

/-- `tails` is primitive recursive as a function of the tuple of its arguments. -/
theorem primrec_tails {β : Type} [Primcodable β] : Primrec (@List.tails β) :=
  (list_foldr Primrec.id (const [[]])
    (list_cons.comp (list_cons.comp (fst.comp snd) (list_headI.comp (snd.comp snd)
      )) (snd.comp snd)).to₂).of_eq fun l => (list_tails_eq l).symm

/-- `distinctB` is primitive recursive in its arguments. -/
theorem pr_distinctB {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β] {l : α → List β} (hl : Primrec l) :
    Primrec fun a => distinctB (l a) :=
  primrec_all (primrec_tails.comp hl) (primrec_all (list_tail.comp snd)
    (Primrec.not.comp (Primrec.eq.decide.comp (option_some.comp snd) (list_head?.comp (snd.comp fst)))).to₂).to₂

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {R : α → EvenRoles} {Q : α → PRoles}
  {B : α → BankRoles} {N : α → NRoles}

/-- `path` is primitive recursive in its arguments. -/
theorem pr_npath (hN : Primrec N) {n : α → ℕ} (hn : Primrec n) : Primrec fun a => (N a).path (n a) :=
  ((list_getD []).comp (fst.comp hN) hn).of_eq fun _ => rfl

/-- `pathWord` is primitive recursive in its arguments. -/
theorem pr_pathWord {p : α → List (Letter × ℕ)} (hp : Primrec p) : Primrec fun a => pathWord (p a) :=
  list_map hp (fst.comp snd).to₂

/-- `stepEntry` is primitive recursive in its arguments. -/
theorem pr_stepEntry (hS : Primrec S) (hQ : Primrec Q) {c : α → ℕ} (hc : Primrec c) {p : α → Letter × ℕ}
    (hp : Primrec p) : Primrec fun a => stepEntry (S a) (Q a) (c a) (p a) :=
  ((list_getD (0, [], 0)).comp (pr_eblk hS hc (pr_prem hQ (fst.comp hp))) (snd.comp hp)).of_eq fun _ => rfl

/-- `vState` is primitive recursive in its arguments. -/
theorem pr_vState (hS : Primrec S) (hR : Primrec R) (hQ : Primrec Q) {p : α → List (Letter × ℕ)} (hp : Primrec p) :
    Primrec fun a => vState (S a) (R a) (Q a) (p a) := by
  have a1 : Primrec fun z : α × ((ℕ × ℕ × List MTok) × (Letter × ℕ)) => z.1 := fst
  have st : Primrec fun z : α × ((ℕ × ℕ × List MTok) × (Letter × ℕ)) => z.2.1 := fst.comp snd
  have pp : Primrec fun z : α × ((ℕ × ℕ × List MTok) × (Letter × ℕ)) => z.2.2 := snd.comp snd
  have e := pr_stepEntry (hS.comp a1) (hQ.comp a1) (fst.comp st) pp
  have dy := pr_rdim (hR.comp a1) (fst.comp (fst.comp pp))
  have step : Primrec fun z : α × ((ℕ × ℕ × List MTok) × (Letter × ℕ)) => vStep (S z.1) (R z.1) (Q z.1) z.2.1 z.2.2 :=
    (Primrec.pair (fst.comp e) (Primrec.pair (nat_mul.comp (fst.comp (snd.comp st)) dy)
      (pr_bin (pr_bin (snd.comp (snd.comp st)) (pr_cons (pr_tok (const 1) dy (const 0)) pr_nil) (const 3))
        (list_append.comp (pr_slotTok (snd.comp (snd.comp e))) (const [((4, 0, 0) : MTok)])) (const 2)))).of_eq
      fun _ => rfl
  exact (list_foldl hp (const ((0, 1, [(1, 1, 0)]) : ℕ × ℕ × List MTok)) step.to₂).of_eq fun _ => rfl

/-- `pathOK` is primitive recursive in its arguments. -/
theorem pr_pathOK (hS : Primrec S) (hR : Primrec R) (hQ : Primrec Q) {p : α → List (Letter × ℕ)} (hp : Primrec p) :
    Primrec fun a => pathOK (S a) (R a) (Q a) (p a) := by
  have a1 : Primrec fun z : α × ((ℕ × Bool) × (Letter × ℕ)) => z.1 := fst
  have st : Primrec fun z : α × ((ℕ × Bool) × (Letter × ℕ)) => z.2.1 := fst.comp snd
  have pp : Primrec fun z : α × ((ℕ × Bool) × (Letter × ℕ)) => z.2.2 := snd.comp snd
  have e := pr_stepEntry (hS.comp a1) (hQ.comp a1) (fst.comp st) pp
  have dy := pr_rdim (hR.comp a1) (fst.comp (fst.comp pp))
  have step : Primrec fun z : α × ((ℕ × Bool) × (Letter × ℕ)) => pathStepB (S z.1) (R z.1) (Q z.1) z.2.1 z.2.2 :=
    (Primrec.pair (fst.comp e) (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (snd.comp st)
      (nat_lt.decide.comp (fst.comp (fst.comp pp)) (list_length.comp (pr_letters (hR.comp a1)))))
      (nat_lt.decide.comp (snd.comp pp) (list_length.comp (pr_eblk (hS.comp a1) (fst.comp st)
        (pr_prem (hQ.comp a1) (fst.comp pp))))))
      (pr_slotSizeB (hS.comp a1) (snd.comp (snd.comp e)) (pr_dimC (hS.comp a1) (fst.comp e))
        (nat_mul.comp (pr_dimC (hS.comp a1) (fst.comp st)) dy)))).of_eq fun _ => rfl
  exact (snd.comp (list_foldl hp (const ((0, true) : ℕ × Bool)) step.to₂)).of_eq fun _ => rfl

variable {g : α → (ℕ × Letter × ℕ) × NFCoupon}

/-- `genEntry` is primitive recursive in its arguments. -/
theorem pr_genEntry (hS : Primrec S) (hQ : Primrec Q) (hg : Primrec g) :
    Primrec fun a => genEntry (S a) (Q a) (g a) :=
  ((list_getD (0, [], 0)).comp (pr_eblk hS (fst.comp (fst.comp hg)) (pr_prem hQ (fst.comp (snd.comp (fst.comp hg)))))
    (snd.comp (snd.comp (fst.comp hg)))).of_eq fun _ => rfl

/-- `genOut` is primitive recursive in its arguments. -/
theorem pr_genOut (hN : Primrec N) (hg : Primrec g) : Primrec fun a => genOut (N a) (g a) :=
  list_append.comp (pr_pathWord (pr_npath hN (fst.comp (fst.comp hg)))) (pr_cons (fst.comp (snd.comp (fst.comp hg))) pr_nil)

/-- `genIn` is primitive recursive in its arguments. -/
theorem pr_genIn (hS : Primrec S) (hQ : Primrec Q) (hN : Primrec N) (hg : Primrec g) :
    Primrec fun a => genIn (S a) (Q a) (N a) (g a) :=
  pr_pathWord (pr_npath hN (fst.comp (pr_genEntry hS hQ hg)))

/-- `gammaToks` is primitive recursive in its arguments. -/
theorem pr_gammaToks (hS : Primrec S) (hR : Primrec R) (hQ : Primrec Q) (hN : Primrec N) (hg : Primrec g) :
    Primrec fun a => gammaToks (S a) (R a) (Q a) (N a) (g a) := by
  have ge := pr_genEntry hS hQ hg
  have vn := snd.comp (snd.comp (pr_vState hS hR hQ (pr_npath hN (fst.comp (fst.comp hg)))))
  have vk := snd.comp (snd.comp (pr_vState hS hR hQ (pr_npath hN (fst.comp ge))))
  have dy := pr_rdim hR (fst.comp (fst.comp (snd.comp (fst.comp hg))))
  exact (pr_bin (pr_bin (pr_bin vn (pr_cons (pr_tok (const 1) dy (const 0)) pr_nil) (const 3))
    (list_append.comp (pr_slotTok (snd.comp (snd.comp ge))) (const [((4, 0, 0) : MTok)])) (const 2))
    (list_append.comp vk (const [((4, 0, 0) : MTok)])) (const 2)).of_eq fun _ => rfl

/-- `gammaIds` is primitive recursive in its arguments. -/
theorem pr_gammaIds (hS : Primrec S) (hR : Primrec R) (hQ : Primrec Q) (hN : Primrec N) (hg : Primrec g) :
    Primrec fun a => gammaIds (S a) (R a) (Q a) (N a) (g a) := by
  have a0 : Primrec fun z : (α × List ℕ) × List ℕ => z.1.1 := fst.comp fst
  have bb : Primrec fun z : (α × List ℕ) × List ℕ => z.1.2 := snd.comp fst
  have aa : Primrec fun z : (α × List ℕ) × List ℕ => z.2 := snd
  have gz := hg.comp a0
  have W := fst.comp (snd.comp gz)
  have gO := pr_genOut (hN.comp a0) gz
  have gI := pr_genIn (hS.comp a0) (hQ.comp a0) (hN.comp a0) gz
  have row := pr_rowToks (pr_unitSlots (hR.comp a0) (pr_wdim (hR.comp a0) W)
    (flatOf_primrec.comp (pr_dimsOf (hR.comp a0) W) (list_append.comp bb (list_reverse.comp aa))))
    (fst.comp (snd.comp (snd.comp gz)))
  have uO : Primrec₂ fun (z : (α × List ℕ) × List ℕ) (k : ℕ) =>
      (R z.1.1).unitSlots (wdim (R z.1.1) (genOut (N z.1.1) (g z.1.1))) k :=
    (pr_unitSlots (hR.comp (a0.comp fst)) (pr_wdim (hR.comp (a0.comp fst)) (gO.comp fst)) snd).to₂
  have uI : Primrec₂ fun (z : (α × List ℕ) × List ℕ) (k : ℕ) =>
      (R z.1.1).unitSlots (wdim (R z.1.1) (genIn (S z.1.1) (Q z.1.1) (N z.1.1) (g z.1.1))) k :=
    (pr_unitSlots (hR.comp (a0.comp fst)) (pr_wdim (hR.comp (a0.comp fst)) (gI.comp fst)) snd).to₂
  have ent := pr_entUV uO uI (pr_gammaToks (hS.comp a0) (hR.comp a0) (hQ.comp a0) (hN.comp a0) gz)
    (flatOf_primrec.comp (pr_dimsOf (hR.comp a0) gO) bb) (flatOf_primrec.comp (pr_dimsOf (hR.comp a0) gI) aa)
  have inner := Primrec.pair row ent
  exact (list_flatMap (allAssign_primrec.comp (pr_dimsOf hR (pr_genOut hN hg)))
    (list_map (allAssign_primrec.comp (pr_dimsOf (hR.comp fst) (pr_genIn (hS.comp fst) (hQ.comp fst) (hN.comp fst)
      (hg.comp fst)))) inner.to₂).to₂).of_eq fun _ => rfl

/-- `unitsB` is primitive recursive in its arguments. -/
theorem pr_unitsB (hS : Primrec S) (hR : Primrec R) {n : α → ℕ} (hn : Primrec n) :
    Primrec fun a => unitsB (S a) (R a) (n a) :=
  primrec_all (list_range.comp hn)
    (pr_unitSlotB (hS.comp fst) (pr_unitSlots (hR.comp fst) (hn.comp fst) snd) (hn.comp fst) snd).to₂

/-- `vacInBank` is primitive recursive in its arguments. -/
theorem pr_vacInBank (hB : Primrec B) (sh : Bool) {v : α → NFVac} (hv : Primrec v) :
    Primrec fun a => vacInBank (B a) sh (v a) := by
  have inner : Primrec₂ fun (a : α) (b : Letter × ℕ) => (B a).curs.any fun m =>
      decide (m.1 = sh) && decide (m.2.1 = b.1) && decide (m.2.2.1 = b.2) :=
    (primrec_any (fst.comp (hB.comp fst)) (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (fst.comp snd) (const sh))
      (Primrec.eq.decide.comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp fst))))
      (Primrec.eq.decide.comp (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp fst)))).to₂).to₂
  exact (option_casesOn hv (const true) inner).of_eq fun a => by rcases v a with _ | b <;> rfl

/-- `complIds` is primitive recursive in its arguments. -/
theorem pr_complIds (hS : Primrec S) (hR : Primrec R) (hQ : Primrec Q) (hL : Primrec L) (hN : Primrec N) :
    Primrec fun a => complIds (S a) (R a) (Q a) (L a) (N a) := by
  have vS := snd.comp (snd.comp (pr_vState (hS.comp fst) (hR.comp fst) (hQ.comp fst) (pr_npath (hN.comp fst) snd)))
  have iso : Primrec fun z : α × ℕ => (bin ((vState (S z.1) (R z.1) (Q z.1) ((N z.1).path z.2)).2.2 ++ [(4, 0, 0)])
      (vState (S z.1) (R z.1) (Q z.1) ((N z.1).path z.2)).2.2 2, ([(1, dimC (S z.1) z.2, 0)] : List MTok)) :=
    Primrec.pair (pr_bin (list_append.comp vS (const [((4, 0, 0) : MTok)])) vS (const 2))
      (pr_cons (pr_tok (const 1) (pr_dimC (hS.comp fst) snd) (const 0)) pr_nil)
  have gen : Primrec fun z : α × ((ℕ × Letter × ℕ) × NFCoupon) =>
      gammaIds (S z.1) (R z.1) (Q z.1) (N z.1) z.2 ++ nfIds (S z.1) (L z.1) (R z.1) z.2.2 :=
    list_append.comp (pr_gammaIds (hS.comp fst) (hR.comp fst) (hQ.comp fst) (hN.comp fst) snd)
      (pr_nfIds (hR.comp fst) (hS.comp fst) (hL.comp fst) (snd.comp snd))
  exact (list_append.comp (list_map (list_range.comp (succ.comp (pr_nN hL))) iso.to₂)
    (list_flatMap (snd.comp hN) gen.to₂)).of_eq fun _ => rfl

/-- `complOK` is primitive recursive in its arguments. -/
theorem pr_complOK (hS : Primrec S) (hR : Primrec R) (hQ : Primrec Q) (hL : Primrec L) (hB : Primrec B)
    (hN : Primrec N) : Primrec fun a => complOK (S a) (R a) (Q a) (L a) (B a) (N a) := by
  have c0 := Primrec.and.comp (Primrec.and.comp (pr_rolesOK hR hS hL)
    (Primrec.eq.decide.comp (pr_npath hN (const 0)) (const ([] : List (Letter × ℕ)))))
    (pr_distinctB (list_map (fst.comp hB) (fst.comp (snd.comp snd)).to₂))
  have c1 : Primrec fun a => (List.range ((L a).nN + 1)).all fun n =>
      pathOK (S a) (R a) (Q a) ((N a).path n) && decide ((vState (S a) (R a) (Q a) ((N a).path n)).1 = n) := by
    have np := pr_npath (hN.comp fst) snd
    exact primrec_all (list_range.comp (succ.comp (pr_nN hL))) (Primrec.and.comp
      (pr_pathOK (hS.comp fst) (hR.comp fst) (hQ.comp fst) np)
      (Primrec.eq.decide.comp (fst.comp (pr_vState (hS.comp fst) (hR.comp fst) (hQ.comp fst) np)) snd)).to₂
  have c2 : Primrec fun a => (List.range ((L a).nN + 1)).all fun n => (List.range (R a).letters.length).all fun x =>
      [false, true].all fun b => (List.range ((S a).eblk n ((Q a).rem (x, b))).length).all fun j =>
        (N a).2.any fun g => decide (g.1 = (n, (x, b), j)) := by
    have a4 : Primrec fun z : (((α × ℕ) × ℕ) × Bool) × ℕ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
    have n4 : Primrec fun z : (((α × ℕ) × ℕ) × Bool) × ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
    have x4 : Primrec fun z : (((α × ℕ) × ℕ) × Bool) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
    have b4 : Primrec fun z : (((α × ℕ) × ℕ) × Bool) × ℕ => z.1.2 := snd.comp fst
    have j4 : Primrec fun z : (((α × ℕ) × ℕ) × Bool) × ℕ => z.2 := snd
    have key := Primrec.pair n4 (Primrec.pair (Primrec.pair x4 b4) j4)
    have i4 : Primrec fun z : (((α × ℕ) × ℕ) × Bool) × ℕ => (N z.1.1.1.1).2.any fun g =>
        decide (g.1 = (z.1.1.1.2, (z.1.1.2, z.1.2), z.2)) :=
      primrec_any (snd.comp (hN.comp a4)) (Primrec.eq.decide.comp (fst.comp snd) (key.comp fst)).to₂
    have a3 : Primrec fun z : ((α × ℕ) × ℕ) × Bool => z.1.1.1 := fst.comp (fst.comp fst)
    have i3 : Primrec fun z : ((α × ℕ) × ℕ) × Bool =>
        (List.range ((S z.1.1.1).eblk z.1.1.2 ((Q z.1.1.1).rem (z.1.2, z.2))).length).all fun j =>
          (N z.1.1.1).2.any fun g => decide (g.1 = (z.1.1.2, (z.1.2, z.2), j)) :=
      primrec_all (list_range.comp (list_length.comp (pr_eblk (hS.comp a3) (snd.comp (fst.comp fst))
        (pr_prem (hQ.comp a3) (Primrec.pair (snd.comp fst) snd))))) i4.to₂
    exact primrec_all (list_range.comp (succ.comp (pr_nN hL))) (primrec_all
      (list_range.comp (list_length.comp (pr_letters (hR.comp fst))))
      (primrec_all (const [false, true]) i3.to₂).to₂).to₂
  have c3 : Primrec fun a => (N a).2.all fun g => decide (g.1.1 ≤ (L a).nN) &&
      decide (g.1.2.1.1 < (R a).letters.length) &&
      decide (g.1.2.2 < ((S a).eblk g.1.1 ((Q a).rem g.1.2.1)).length) &&
      decide ((genEntry (S a) (Q a) g).1 ≤ (L a).nN) &&
      slotSizeB (S a) (genEntry (S a) (Q a) g).2.2 (dimC (S a) (genEntry (S a) (Q a) g).1)
        (dimC (S a) g.1.1 * (R a).dim g.1.2.1.1) &&
      decide (g.2.1 = genOut (N a) g ++ bentW (genIn (S a) (Q a) (N a) g)) && nfOK (S a) (R a) g.2 &&
      unitsB (S a) (R a) (wdim (R a) g.2.1) && unitsB (S a) (R a) (wdim (R a) (genOut (N a) g)) &&
      unitsB (S a) (R a) (wdim (R a) (genIn (S a) (Q a) (N a) g)) &&
      (g.2.2.2.all fun t => vacInBank (B a) true t.2.1 && vacInBank (B a) false t.2.2 &&
        memE (remCodes (Q a) (termWord t), remCodes (Q a) g.2.1, t.1) (S a).catGens) := by
    have a1 : Primrec fun z : α × ((ℕ × Letter × ℕ) × NFCoupon) => z.1 := fst
    have gg : Primrec fun z : α × ((ℕ × Letter × ℕ) × NFCoupon) => z.2 := snd
    have sA := hS.comp a1
    have rA := hR.comp a1
    have qA := hQ.comp a1
    have nA := hN.comp a1
    have ge := pr_genEntry sA qA gg
    have gO := pr_genOut nA gg
    have gI := pr_genIn sA qA nA gg
    have yy := fst.comp (snd.comp (fst.comp gg))
    have dy := pr_rdim rA (fst.comp yy)
    have W := fst.comp (snd.comp gg)
    have t1 := nat_le.decide.comp (fst.comp (fst.comp gg)) (pr_nN (hL.comp a1))
    have t2 := nat_lt.decide.comp (fst.comp yy) (list_length.comp (pr_letters rA))
    have t3 := nat_lt.decide.comp (snd.comp (snd.comp (fst.comp gg)))
      (list_length.comp (pr_eblk sA (fst.comp (fst.comp gg)) (pr_prem qA yy)))
    have t4 := nat_le.decide.comp (fst.comp ge) (pr_nN (hL.comp a1))
    have t5 := pr_slotSizeB sA (snd.comp (snd.comp ge)) (pr_dimC sA (fst.comp ge))
      (nat_mul.comp (pr_dimC sA (fst.comp (fst.comp gg))) dy)
    have t6 := Primrec.eq.decide.comp W (list_append.comp gO (bentW_primrec.comp gI))
    have t7 := pr_nfOK rA sA (snd.comp gg)
    have t8 := pr_unitsB sA rA (pr_wdim rA W)
    have t9 := pr_unitsB sA rA (pr_wdim rA gO)
    have t10 := pr_unitsB sA rA (pr_wdim rA gI)
    have term : Primrec fun z : (α × ((ℕ × Letter × ℕ) × NFCoupon)) × NFTerm =>
        vacInBank (B z.1.1) true z.2.2.1 && vacInBank (B z.1.1) false z.2.2.2 &&
          memE (remCodes (Q z.1.1) (termWord z.2), remCodes (Q z.1.1) z.1.2.2.1, z.2.1) (S z.1.1).catGens :=
      Primrec.and.comp (Primrec.and.comp (pr_vacInBank (hB.comp (fst.comp fst)) true (fst.comp (snd.comp snd)))
        (pr_vacInBank (hB.comp (fst.comp fst)) false (snd.comp (snd.comp snd))))
        (primrec_memE (Primrec.pair (pr_remCodes (hQ.comp (fst.comp fst)) (pr_termWord snd))
          (Primrec.pair (pr_remCodes (hQ.comp (fst.comp fst)) (W.comp fst)) (fst.comp snd)))
          (pr_catGens (hS.comp (fst.comp fst))))
    have t11 := primrec_all (snd.comp (snd.comp (snd.comp gg))) term.to₂
    exact primrec_all (snd.comp hN) (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        t1 t2) t3) t4) t5) t6) t7) t8) t9) t10) t11).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c0 c1) c2) c3).of_eq fun _ => rfl

end Gen

/-- **The further identities of the completions are primitive recursive.** -/
theorem complOf_primrec : Primrec fun x : Shape × EvenLayout => complOf default none x.1 x.2 := by
  have hS : Primrec fun x : Shape × EvenLayout => x.1 := fst
  have hR := rolesOf_primrec.comp hS
  have hQ := pRolesOf_primrec.comp hS
  have hN := nRolesOf_primrec.comp hS
  exact (Primrec.ite (Primrec.eq.comp (pr_complOK hS hR hQ snd (bankRolesOf_primrec.comp hS) hN) (const true))
    (pr_complIds hS hR hQ snd hN) (const [badId])).of_eq fun _ => rfl

/-- **The further identities of an even certificate with the completions.** -/
def moreQ (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreG c cc s lay ++ complOf c cc s lay

/-- **The further identities with the completions are computable.** -/
theorem moreQ_computable :
    Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => moreQ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => complOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (complOf_primrec.to_comp.comp (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.list_append.comp moreG_computable h2).of_eq fun _ => rfl

/-- **The bounded specification of the sorted even branch with the completions.** -/
def evenSpecQ (κ : ℕ) : SymPlGH.Decision.Bounded.BoundedSpec := evenSpecB moreQ moreQ_computable κ

/-- Soundness of `evenSpecQ` from the open moves at the cyclic datum of Theorem 42.1. -/
theorem evenSpecQ_soundBP {κ : ℕ} (spec : Compile.Bal.Branch → SymPlGH.Decision.Bounded.BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedEven = evenSpecQ κ) (h : EvenMovesAt moreQ) :
    SymPlGH.Decision.Bounded.BranchSoundBP spec Compile.Bal.Branch.sortedEven :=
  evenSpecB_soundBP_of_movesAt moreQ moreQ_computable spec he h

/-- **Passing `moreQ` passes `moreG`.** -/
theorem evenValid_moreG_of_moreQ {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : evenValid moreQ c cc s = true) : evenValid moreG c cc s = true :=
  evenValid_mono (fun _ _ _ _ _ he => List.mem_append_left _ he) hv

/-- **The laws of the completions** at a passing certificate with the identities `moreQ`. -/
theorem complLaws_of_moreQ {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : evenValid moreQ c cc s = true) (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    ComplLaws s (rolesOf s) (pRolesOf s) (layOf s) (bankRolesOf s) (nRolesOf s) A := by
  have hm := evenValid_more hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  have hq : ∀ e ∈ complOf c cc s (layOf s), e ∈ s.extra := fun e he => hm e (List.mem_append_right _ he)
  by_cases hok : complOK s (rolesOf s) (pRolesOf s) (layOf s) (bankRolesOf s) (nRolesOf s) = true
  · refine complLaws_of hl hok fun e he => hx e (hq e ?_)
    simp only [complOf, hok, ↓reduceIte]
    exact he
  · exfalso
    have hb : badId ∈ s.extra := hq badId (by simp [complOf, hok])
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
