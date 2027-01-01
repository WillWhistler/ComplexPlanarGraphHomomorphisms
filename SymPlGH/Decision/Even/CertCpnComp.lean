module

public import SymPlGH.Decision.Even.CertCpnMore
public import SymPlGH.Decision.Even.CertEntComp
public import SymPlGH.Decision.Even.CertBase

/-!
# The identities of the coupons are computable

See Theorem 45.2. The identities `cpnOf` of the junction, vertex and edge coupons are built from the integer data
of the shape, its layout, its roles, its entrance and coupon roles and its cyclic datum by list operations, so they
are primitive recursive (`cpnOf_primrec`). The further identities of an even certificate with the coupons are
`moreC := moreE ++ cpnOf ++ baseOf`, computable (`moreC_computable`); this gives the bounded specification `evenSpecC`
of the branch, and at a passing certificate the laws of the table, of the entrance, of the block maps, of the
coupons, and of the dual cubes and the based decoders.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch Primrec
open SymPlGH.Record.Direct
open SymPlGH.Decision.Arithmetic (sortedWeight sortedWeight_primrec)

/-! ### Words and assignments -/

/-- The assignments of a dimension list are a right fold over it. -/
theorem allAssign_eq (ds : List ℕ) :
    allAssign ds = ds.foldr (fun d acc => (List.range d).flatMap fun a => acc.map (a :: ·)) [[]] := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [allAssign, List.foldr_cons, ih]

/-- The function `allAssign` is primitive recursive. -/
theorem allAssign_primrec : Primrec allAssign := by
  have step : Primrec₂ fun (_ : List ℕ) (p : ℕ × List (List ℕ)) => (List.range p.1).flatMap fun a => p.2.map (a :: ·) :=
    (list_flatMap (list_range.comp (fst.comp snd))
      (list_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  exact (list_foldr Primrec.id (const [[]]) step).of_eq fun ds => (allAssign_eq ds).symm

/-- The flat index of a colour list `y` with dimensions `ds` is the mixed-radix number `∑ᵢ yᵢ
    ∏_{k>i} d_k`. -/
theorem flatOf_eq : ∀ ds y : List ℕ,
    flatOf ds y = ((List.range (min ds.length y.length)).map fun i => y.getD i 0 * (ds.drop (i + 1)).prod).sum
  | [], y => by simp [flatOf]
  | _ :: _, [] => by simp [flatOf]
  | d :: ds, a :: y => by
    rw [flatOf, flatOf_eq ds y]
    simp only [List.length_cons, Nat.add_min_add_right, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.sum_cons, List.getD_cons_zero, zero_add, List.drop_one, List.tail_cons]
    congr 1

/-- The function `flatOf` is primitive recursive. -/
theorem flatOf_primrec : Primrec₂ flatOf := by
  have inner : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) => p.2.getD i 0 * (p.1.drop (i + 1)).prod :=
    (nat_mul.comp ((list_getD 0).comp (snd.comp fst) snd)
      (list_prod_pr.comp (list_drop.comp (succ.comp snd) (fst.comp fst)))).to₂
  exact (list_sum_pr.comp (list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
    inner)).to₂.of_eq fun ds y => (flatOf_eq ds y).symm

/-- The function `bentW` is primitive recursive. -/
theorem bentW_primrec : Primrec bentW :=
  (list_map list_reverse (Primrec.pair (fst.comp snd) (Primrec.not.comp (snd.comp snd))).to₂).of_eq fun _ => rfl

/-- The function `predGrade` is primitive recursive. -/
theorem predGrade_primrec : Primrec₂ predGrade :=
  (Primrec.ite (Primrec.eq.comp snd (const 1)) fst (nat_sub.comp snd (const 1))).to₂.of_eq fun _ _ => rfl

/-- `replicaPat` is primitive recursive as a function of the tuple of its arguments. -/
theorem replicaPat_primrec : Primrec fun x : ℕ × Pat × ℕ => replicaPat x.1 x.2.1 x.2.2 := by
  have digs : Primrec fun z : (ℕ × Pat × ℕ) × ℕ =>
      (z.1.2.1.getD (digit z.1.1 z.1.2.2 z.2) none).map (sortedWeight z.2 * ·) :=
    option_map ((list_getD none).comp (fst.comp (snd.comp fst)) (pr_digit (fst.comp fst) (snd.comp (snd.comp fst)) snd))
      (Primrec.nat_mul.comp (sortedWeight_primrec.comp (snd.comp fst)) snd).to₂
  have step : Primrec₂ fun (_ : ℕ × Pat × ℕ) (p : Option ℕ × Option ℕ) =>
      p.1.bind fun x => p.2.map (x + ·) :=
    (option_bind (fst.comp snd) (option_map (snd.comp (snd.comp fst)) (nat_add.comp (snd.comp fst) snd).to₂).to₂).to₂
  exact (list_foldr (list_map (list_range.comp (const 4)) digs.to₂) (const (some 0)) step).of_eq fun _ => rfl

/-- The naturality identities of a map are the entry identities at each pair of positions. -/
theorem natMapIds_eq (q : ℕ) (u : ℕ → ℕ) (lsY lsX : List (ℕ × ℕ)) (J : ℕ) :
    natMapIds q u lsY lsX J = (List.range q).flatMap fun j => (List.range q).map fun i =>
      (bin ((wbTab q u lsY j).getD i []) (slotTok J) 2, bin (slotTok J) ((wbTab q u lsX j).getD i []) 2) := by
  unfold natMapIds
  refine List.flatMap_congr fun j _ => List.map_congr_left fun i hi => ?_
  rw [wbTab_getD q u j lsY i (List.mem_range.1 hi), wbTab_getD q u j lsX i (List.mem_range.1 hi)]

/-- The fourth header of a shape is read from its fourth extra identity. -/
theorem header4_eq (s : Shape) : header4 s = ((s.extra.getD 3 ([], [])).1.headI).2.2 := by
  unfold header4
  rcases s.extra.getD 3 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

/-- The function `header4` is primitive recursive. -/
theorem header4_primrec : Primrec header4 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 3)))))).of_eq fun s => (header4_eq s).symm


/-- The function `cpnRolesOf` is primitive recursive. -/
theorem cpnRolesOf_primrec : Primrec cpnRolesOf :=
  (option_getD.comp (Primrec.decode.comp header4_primrec) (const default)).of_eq fun _ => rfl

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {f g h : α → ℕ}

/-- `natMapIds` is primitive recursive in its arguments. -/
theorem pr_natMapIds (hS : Primrec S) (hL : Primrec L) {lsY lsX : α → List (ℕ × ℕ)} (hY : Primrec lsY)
    (hX : Primrec lsX) {J : α → ℕ} (hJ : Primrec J) :
    Primrec fun a => natMapIds (L a).P (uq (S a) (L a)) (lsY a) (lsX a) (J a) := by
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hj : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hi : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have u2 := pr_uq₂ (hS.comp a2) (hL.comp a2)
  have tY : Primrec fun z : (α × ℕ) × ℕ => (wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (lsY z.1.1) z.1.2).getD z.2 [] :=
    (list_getD []).comp (pr_wbTab u2 (hY.comp a2) (pr_P (hL.comp a2)) hj) hi
  have tX : Primrec fun z : (α × ℕ) × ℕ => (wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (lsX z.1.1) z.1.2).getD z.2 [] :=
    (list_getD []).comp (pr_wbTab u2 (hX.comp a2) (pr_P (hL.comp a2)) hj) hi
  have inner := Primrec.pair (pr_bin tY (pr_slotTok (hJ.comp a2)) (const 2)) (pr_bin (pr_slotTok (hJ.comp a2)) tX (const 2))
  refine (list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (pr_P (hL.comp fst)))
    inner.to₂).to₂).of_eq fun a => ?_
  rw [natMapIds_eq]

/-- `vacToks` is primitive recursive in its arguments. -/
theorem pr_vacToks {v : α → NFVac} (hv : Primrec v) : Primrec fun a => vacToks (v a) :=
  (option_casesOn hv (const [((1, 1, 0) : MTok)]) (pr_slotTok (snd.comp snd)).to₂).of_eq fun a => by
    rcases v a with _ | b <;> rfl

/-- `vacWord` is primitive recursive in its arguments. -/
theorem pr_vacWord {v : α → NFVac} (hv : Primrec v) : Primrec fun a => vacWord (v a) :=
  (option_casesOn hv (const ([] : Word)) (pr_cons (fst.comp snd) pr_nil).to₂).of_eq
    fun a => by rcases v a with _ | b <;> rfl

/-- `termToks` is primitive recursive in its arguments. -/
theorem pr_termToks {t : α → NFTerm} (ht : Primrec t) : Primrec fun a => termToks (t a) :=
  pr_bin (pr_slotTok (fst.comp ht)) (pr_bin (pr_vacToks (fst.comp (snd.comp ht))) (pr_vacToks (snd.comp (snd.comp ht)))
    (const 3)) (const 2)

/-- `termWord` is primitive recursive in its arguments. -/
theorem pr_termWord {t : α → NFTerm} (ht : Primrec t) : Primrec fun a => termWord (t a) :=
  list_append.comp (pr_vacWord (fst.comp (snd.comp ht))) (pr_vacWord (snd.comp (snd.comp ht)))

/-- `prodSumToks` is primitive recursive in its arguments. -/
theorem pr_prodSumToks {ps : α → List (List MTok × List MTok)} (hps : Primrec ps) :
    Primrec fun a => prodSumToks (ps a) :=
  sumToks_pr.comp (list_map hps (pr_bin (fst.comp snd) (snd.comp snd) (const 2)).to₂)

variable {R : α → EvenRoles} (hR : Primrec R)
include hR

/-- `wdim` is primitive recursive in its arguments. -/
theorem pr_wdim {W : α → Word} (hW : Primrec W) : Primrec fun a => wdim (R a) (W a) :=
  list_prod_pr.comp (pr_dimsOf hR hW)

/-- `nfIds` is primitive recursive in its arguments. -/
theorem pr_nfIds (hS : Primrec S) (hL : Primrec L) {cp : α → NFCoupon} (hcp : Primrec cp) :
    Primrec fun a => nfIds (S a) (L a) (R a) (cp a) := by
  have c1 : Primrec fun z : α × NFTerm => z.1 := fst
  have nat : ∀ b : Bool, Primrec fun z : α × NFTerm => natMapIds (L z.1).P (uq (S z.1) (L z.1))
      (lettersOf (R z.1).dim ((R z.1).slot b) (cp z.1).1) (lettersOf (R z.1).dim ((R z.1).slot b) (termWord z.2)) z.2.1 :=
    fun b => pr_natMapIds (hS.comp c1) (hL.comp c1) (pr_lettersOf (hR.comp c1) (const b) (fst.comp (hcp.comp c1)))
      (pr_lettersOf (hR.comp c1) (const b) (pr_termWord snd)) (fst.comp snd)
  exact (list_append.comp (list_flatMap (snd.comp (snd.comp hcp)) (list_append.comp (nat false) (nat true)).to₂)
    (pr_cons (Primrec.pair (pr_slotTok (fst.comp (snd.comp hcp)))
      (sumToks_pr.comp (list_map (snd.comp (snd.comp hcp)) (pr_termToks snd).to₂))) pr_nil)).of_eq fun _ => rfl

/-- `vacOK` is primitive recursive in its arguments. -/
theorem pr_vacOK (hS : Primrec S) {v : α → NFVac} (hv : Primrec v) : Primrec fun a => vacOK (S a) (R a) (v a) := by
  have b : Primrec fun z : α × (Letter × ℕ) => decide (z.2.1.1 < (R z.1).letters.length) &&
      slotSizeB (S z.1) z.2.2 ((R z.1).dim z.2.1.1) 1 :=
    Primrec.and.comp (nat_lt.decide.comp (fst.comp (fst.comp snd)) (list_length.comp (pr_letters (hR.comp fst))))
      (pr_slotSizeB (hS.comp fst) (snd.comp snd) (pr_rdim (hR.comp fst) (fst.comp (fst.comp snd))) (const 1))
  exact (option_casesOn hv (const true) b.to₂).of_eq fun a => by rcases v a with _ | b <;> rfl

/-- `nfOK` is primitive recursive in its arguments. -/
theorem pr_nfOK (hS : Primrec S) {cp : α → NFCoupon} (hcp : Primrec cp) : Primrec fun a => nfOK (S a) (R a) (cp a) := by
  have hW := fst.comp hcp
  have hd := pr_wdim hR hW
  have letLt : Primrec fun a => (cp a).1.all fun x => decide (x.1 < (R a).letters.length) :=
    primrec_all hW (nat_lt.decide.comp (fst.comp snd) (list_length.comp (pr_letters (hR.comp fst)))).to₂
  have termOK : Primrec fun z : α × NFTerm => slotSizeB (S z.1) z.2.1 (wdim (R z.1) (cp z.1).1)
      (wdim (R z.1) (termWord z.2)) && vacOK (S z.1) (R z.1) z.2.2.1 && vacOK (S z.1) (R z.1) z.2.2.2 :=
    Primrec.and.comp (Primrec.and.comp (pr_slotSizeB (hS.comp fst) (fst.comp snd) (hd.comp fst)
      (pr_wdim (hR.comp fst) (pr_termWord snd))) (pr_vacOK (hR.comp fst) (hS.comp fst) (fst.comp (snd.comp snd))))
      (pr_vacOK (hR.comp fst) (hS.comp fst) (snd.comp (snd.comp snd)))
  have units : Primrec fun a => (List.range (wdim (R a) (cp a).1)).all fun k =>
      unitSlotB (S a) ((R a).unitSlots (wdim (R a) (cp a).1) k) (wdim (R a) (cp a).1) k :=
    primrec_all (list_range.comp hd) (pr_unitSlotB (hS.comp fst) (pr_unitSlots (hR.comp fst) (hd.comp fst) snd)
      (hd.comp fst) snd).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.not.comp (Primrec.eq.decide.comp (list_length.comp (snd.comp (snd.comp hcp))) (const 0))) letLt)
    (pr_slotSizeB hS (fst.comp (snd.comp hcp)) hd (const 1)))
    (primrec_all (snd.comp (snd.comp hcp)) termOK.to₂)) units).of_eq fun a => by
      simp only [nfOK]
      congr 4
      cases (cp a).2.2 <;> rfl

end Gen

section Gen2

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {f g h : α → ℕ}

/-- `jnIds` is primitive recursive in its arguments. -/
theorem pr_jnIds {q dj dT VTj V1 Vp Sl : α → ℕ} {u wj wS w1 wp : α → ℕ → ℕ} {tri : α → List (ℕ × ℕ × ℕ)}
    (hq : Primrec q) (hdj : Primrec dj) (hdT : Primrec dT) (hVTj : Primrec VTj) (hV1 : Primrec V1) (hVp : Primrec Vp)
    (hSl : Primrec Sl) (hu : Primrec₂ u) (hwj : Primrec₂ wj) (hwS : Primrec₂ wS) (hw1 : Primrec₂ w1)
    (hwp : Primrec₂ wp) (htri : Primrec tri) :
    Primrec fun a => jnIds (q a) (u a) (dj a) (dT a) (VTj a) (V1 a) (Vp a) (Sl a) (wj a) (wS a) (w1 a) (wp a) (tri a) := by
  -- contexts: a, (a, x), ((a, x), e), (((a, x), e), c)
  have b2 : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ) => z.1.1 := fst.comp fst
  have x2 : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ) => z.1.2 := snd.comp fst
  have e2 : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ) => z.2 := snd
  have b3 : Primrec fun z : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
  have x3 : Primrec fun z : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have e3 : Primrec fun z : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => z.1.2 := snd.comp fst
  have c3 : Primrec fun z : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => z.2 := snd
  have u3 : Primrec₂ fun (z : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) (k : ℕ) => u z.1.1.1 k := (hu.comp (b3.comp fst) snd).to₂
  have wj3 : Primrec₂ fun (z : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) (k : ℕ) => wj z.1.1.1 k := (hwj.comp (b3.comp fst) snd).to₂
  have pc : Primrec fun z : ((α × ℕ) × (ℕ × ℕ × ℕ)) × ℕ =>
      (entUV (u z.1.1.1) (wj z.1.1.1) (slotTok (VTj z.1.1.1)) z.1.1.2 z.2,
        rowToks (wS z.1.1.1 (z.2 * dT z.1.1.1 + z.1.2.1)) (Sl z.1.1.1)) :=
    Primrec.pair (pr_entUV u3 wj3 (pr_slotTok (hVTj.comp b3)) x3 c3)
      (pr_rowToks (hwS.comp b3 (nat_add.comp (nat_mul.comp c3 (hdT.comp b3)) (fst.comp e3))) (hSl.comp b3))
  have u2 : Primrec₂ fun (z : (α × ℕ) × (ℕ × ℕ × ℕ)) (k : ℕ) => u z.1.1 k := (hu.comp (b2.comp fst) snd).to₂
  have w12 : Primrec₂ fun (z : (α × ℕ) × (ℕ × ℕ × ℕ)) (k : ℕ) => w1 z.1.1 k := (hw1.comp (b2.comp fst) snd).to₂
  have wp2 : Primrec₂ fun (z : (α × ℕ) × (ℕ × ℕ × ℕ)) (k : ℕ) => wp z.1.1 k := (hwp.comp (b2.comp fst) snd).to₂
  have inner : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ) =>
      (prodSumToks ((List.range (dj z.1.1)).map fun c => (entUV (u z.1.1) (wj z.1.1) (slotTok (VTj z.1.1)) z.1.2 c,
          rowToks (wS z.1.1 (c * dT z.1.1 + z.2.1)) (Sl z.1.1))),
        bin (entUV (w1 z.1.1) (u z.1.1) (slotTok (V1 z.1.1)) z.2.2.1 z.1.2)
          (entUV (wp z.1.1) (u z.1.1) (slotTok (Vp z.1.1)) z.2.2.2 z.1.2) 2) :=
    Primrec.pair (pr_prodSumToks (list_map (list_range.comp (hdj.comp b2)) pc.to₂))
      (pr_bin (pr_entUV w12 u2 (pr_slotTok (hV1.comp b2)) (fst.comp (snd.comp e2)) x2)
        (pr_entUV wp2 u2 (pr_slotTok (hVp.comp b2)) (snd.comp (snd.comp e2)) x2) (const 2))
  exact (list_flatMap (list_range.comp hq) (list_map (htri.comp fst) inner.to₂).to₂).of_eq fun _ => rfl

/-- `vnIds` is primitive recursive in its arguments. -/
theorem pr_vnIds {q Sl D C Zs G Vg gr : α → ℕ} {u wS wZ wg : α → ℕ → ℕ} {fld : α → ℕ → Option ℕ}
    {pairs : α → List (ℕ × List (ℕ × ℕ))} (hq : Primrec q) (hSl : Primrec Sl) (hD : Primrec D) (hC : Primrec C)
    (hZs : Primrec Zs) (hG : Primrec G) (hVg : Primrec Vg) (hgr : Primrec gr) (hu : Primrec₂ u) (hwS : Primrec₂ wS)
    (hwZ : Primrec₂ wZ) (hwg : Primrec₂ wg) (hfld : Primrec₂ fld) (hpairs : Primrec pairs) :
    Primrec fun a => vnIds (q a) (u a) (Sl a) (D a) (C a) (Zs a) (G a) (Vg a) (gr a) (wS a) (wZ a) (wg a) (fld a)
      (pairs a) := by
  have b2 : Primrec fun z : (α × ℕ) × (ℕ × List (ℕ × ℕ)) => z.1.1 := fst.comp fst
  have a2 : Primrec fun z : (α × ℕ) × (ℕ × List (ℕ × ℕ)) => z.1.2 := snd.comp fst
  have p2 : Primrec fun z : (α × ℕ) × (ℕ × List (ℕ × ℕ)) => z.2 := snd
  have b3 : Primrec fun z : ((α × ℕ) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ) => z.1.1.1 := fst.comp (fst.comp fst)
  have a3 : Primrec fun z : ((α × ℕ) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ) => z.1.1.2 := snd.comp (fst.comp fst)
  have z3 : Primrec fun z : ((α × ℕ) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ) => z.2 := snd
  have u3 : Primrec₂ fun (z : ((α × ℕ) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ)) (k : ℕ) => u z.1.1.1 k :=
    (hu.comp (b3.comp fst) snd).to₂
  have wZ3 : Primrec₂ fun (z : ((α × ℕ) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ)) (k : ℕ) => wZ z.1.1.1 k :=
    (hwZ.comp (b3.comp fst) snd).to₂
  have pz : Primrec fun z : ((α × ℕ) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ) =>
      (rowToks (wS z.1.1.1 z.2.1) (Sl z.1.1.1), entUV (u z.1.1.1) (wZ z.1.1.1) (slotTok (D z.1.1.1)) z.1.1.2 z.2.2) :=
    Primrec.pair (pr_rowToks (hwS.comp b3 (fst.comp z3)) (hSl.comp b3))
      (pr_entUV u3 wZ3 (pr_slotTok (hD.comp b3)) a3 (snd.comp z3))
  have some : Primrec₂ fun (z : (α × ℕ) × (ℕ × List (ℕ × ℕ))) (e : ℕ) =>
      bin (slotTok (C z.1.1)) (bin (powT (slotTok (Zs z.1.1)) e)
        (bin (powT (rowToks (u z.1.1 z.1.2) (G z.1.1)) (gr z.1.1))
          (entUV (wg z.1.1) (u z.1.1) (slotTok (Vg z.1.1)) z.2.1 z.1.2) 2) 2) 2 :=
    (pr_bin (pr_slotTok (hC.comp (b2.comp fst))) (pr_bin (pr_powT (pr_slotTok (hZs.comp (b2.comp fst))) snd)
      (pr_bin (pr_powT (pr_rowToks (hu.comp (b2.comp fst) (a2.comp fst)) (hG.comp (b2.comp fst))) (hgr.comp (b2.comp fst)))
        (pr_entUV (hwg.comp (b2.comp (fst.comp fst)) snd).to₂
          (hu.comp (b2.comp (fst.comp fst)) snd).to₂ (pr_slotTok (hVg.comp (b2.comp fst)))
          (fst.comp (p2.comp fst)) (a2.comp fst)) (const 2)) (const 2)) (const 2)).to₂
  have rhs : Primrec fun z : (α × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      vnRhs (u z.1.1) (C z.1.1) (Zs z.1.1) (G z.1.1) (Vg z.1.1) (gr z.1.1) (wg z.1.1) (fld z.1.1 z.1.2) z.1.2 z.2.1 :=
    (option_casesOn (hfld.comp b2 a2) (const (zeroToks 1)) some).of_eq fun z => by
      unfold vnRhs; rcases fld z.1.1 z.1.2 with _ | e <;> rfl
  have inner : Primrec fun z : (α × ℕ) × (ℕ × List (ℕ × ℕ)) =>
      (prodSumToks (z.2.2.map fun w => (rowToks (wS z.1.1 w.1) (Sl z.1.1),
          entUV (u z.1.1) (wZ z.1.1) (slotTok (D z.1.1)) z.1.2 w.2)),
        vnRhs (u z.1.1) (C z.1.1) (Zs z.1.1) (G z.1.1) (Vg z.1.1) (gr z.1.1) (wg z.1.1) (fld z.1.1 z.1.2) z.1.2 z.2.1) :=
    Primrec.pair (pr_prodSumToks (list_map (snd.comp p2) pz.to₂)) rhs
  exact (list_flatMap (list_range.comp hq) (list_map (hpairs.comp fst) inner.to₂).to₂).of_eq fun _ => rfl

end Gen2

section Roles

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {R : α → EvenRoles} {E : α → EntRoles}
  {C : α → CpnRoles} {f g : α → ℕ}

/-- `jns` is primitive recursive in its arguments. -/
theorem pr_jns (hC : Primrec C) {sh : α → Bool} (hsh : Primrec sh) : Primrec fun a => (C a).jns (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (snd.comp (fst.comp hC)) (fst.comp (fst.comp hC))).of_eq
    fun _ => rfl

/-- The join list `(C a).jn (sh a) (f a)` of a coupon code is primitive recursive in `a`. -/
theorem pr_cjn (hC : Primrec C) {sh : α → Bool} (hsh : Primrec sh) (hf : Primrec f) :
    Primrec fun a => (C a).jn (sh a) (f a) :=
  (list_getD default).comp (pr_jns hC hsh) (nat_sub.comp hf (const 1))

/-- `vns` is primitive recursive in its arguments. -/
theorem pr_vns (hC : Primrec C) {sh : α → Bool} (hsh : Primrec sh) : Primrec fun a => (C a).vns (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (snd.comp (fst.comp (snd.comp hC)))
    (fst.comp (fst.comp (snd.comp hC)))).of_eq fun _ => rfl

/-- `edgeNF` is primitive recursive in its arguments. -/
theorem pr_edgeNF (hC : Primrec C) : Primrec fun a => (C a).edgeNF := snd.comp (snd.comp hC)

/-- The list `(C a).all` of a coupon code is primitive recursive in `a`. -/
theorem pr_call (hC : Primrec C) : Primrec fun a => (C a).all :=
  list_append.comp (list_append.comp (list_append.comp (list_append.comp (pr_jns hC (const false))
    (pr_jns hC (const true))) (list_map (pr_vns hC (const false)) (fst.comp snd).to₂))
    (list_map (pr_vns hC (const true)) (fst.comp snd).to₂)) (pr_cons (pr_edgeNF hC) pr_nil)

/-- `shorePairs` is primitive recursive in its arguments. -/
theorem pr_shorePairs {d : α → CycCode} (hd : Primrec d) {sh : α → Bool} (hsh : Primrec sh) :
    Primrec fun a => shorePairs (d a) (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hd))))))
    (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hd)))))).of_eq fun _ => rfl

/-- `jnTri` is primitive recursive in its arguments. -/
theorem pr_jnTri (hR : Primrec R) {W1 Wp : α → Word} (h1 : Primrec W1) (hp : Primrec Wp) :
    Primrec fun a => jnTri (R a) (W1 a) (Wp a) := by
  have c2 : Primrec fun z : (α × List ℕ) × List ℕ => z.1.1 := fst.comp fst
  have inner : Primrec fun z : (α × List ℕ) × List ℕ =>
      (flatOf (dimsOf (R z.1.1).dim (bentW (W1 z.1.1) ++ bentW (Wp z.1.1))) (z.1.2.reverse ++ z.2.reverse),
        flatOf (dimsOf (R z.1.1).dim (W1 z.1.1)) z.1.2, flatOf (dimsOf (R z.1.1).dim (Wp z.1.1)) z.2) :=
    Primrec.pair (flatOf_primrec.comp (pr_dimsOf (hR.comp c2) (list_append.comp (bentW_primrec.comp (h1.comp c2))
        (bentW_primrec.comp (hp.comp c2))))
        (list_append.comp (list_reverse.comp (snd.comp fst)) (list_reverse.comp snd)))
      (Primrec.pair (flatOf_primrec.comp (pr_dimsOf (hR.comp c2) (h1.comp c2)) (snd.comp fst))
        (flatOf_primrec.comp (pr_dimsOf (hR.comp c2) (hp.comp c2)) snd))
  exact (list_flatMap (allAssign_primrec.comp (pr_dimsOf hR h1)) (list_map (allAssign_primrec.comp
    (pr_dimsOf (hR.comp fst) (hp.comp fst))) inner.to₂).to₂).of_eq fun _ => rfl

/-- `jnIdsAt` is primitive recursive in its arguments. -/
theorem pr_jnIdsAt (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hE : Primrec E) (hC : Primrec C)
    {sh : α → Bool} (hsh : Primrec sh) (hj : Primrec f) :
    Primrec fun a => jnIdsAt (S a) (L a) (R a) (E a) (C a) (sh a) (f a) := by
  have sj := pr_estr hE hsh hj
  have s1 := pr_estr hE hsh (const 1)
  have sp := pr_estr hE hsh (predGrade_primrec.comp (pr_N hL) hj)
  have cj := pr_cjn hC hsh hj
  have hT := list_append.comp (bentW_primrec.comp (fst.comp s1)) (bentW_primrec.comp (fst.comp sp))
  have us : ∀ {k : α → ℕ}, Primrec k → Primrec₂ fun a i => (R a).unitSlots (k a) i :=
    fun hk => (pr_unitSlots (hR.comp fst) (hk.comp fst) snd).to₂
  exact (pr_jnIds (pr_P hL) (pr_wdim hR (fst.comp sj)) (pr_wdim hR hT) (snd.comp (snd.comp sj))
    (fst.comp (snd.comp s1)) (fst.comp (snd.comp sp)) (fst.comp (snd.comp cj)) (pr_uq₂ hS hL)
    (us (pr_wdim hR (fst.comp sj))) (us (pr_wdim hR (fst.comp cj))) (us (pr_wdim hR (fst.comp s1)))
    (us (pr_wdim hR (fst.comp sp))) (pr_jnTri hR (fst.comp s1) (fst.comp sp))).of_eq fun _ => rfl

/-- `jnOK` is primitive recursive in its arguments. -/
theorem pr_jnOK (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hE : Primrec E) (hC : Primrec C)
    {sh : α → Bool} (hsh : Primrec sh) (hj : Primrec f) :
    Primrec fun a => jnOK (S a) (L a) (R a) (E a) (C a) (sh a) (f a) := by
  have sj := pr_estr hE hsh hj
  have s1 := pr_estr hE hsh (const 1)
  have sp := pr_estr hE hsh (predGrade_primrec.comp (pr_N hL) hj)
  have cj := pr_cjn hC hsh hj
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.eq.decide.comp (fst.comp cj) (list_append.comp (fst.comp sj)
    (list_append.comp (bentW_primrec.comp (fst.comp s1)) (bentW_primrec.comp (fst.comp sp)))))
    (nat_lt.decide.comp (const 0) (pr_wdim hR (fst.comp sj)))) (pr_nfOK hR hS cj)).of_eq fun _ => rfl

/-- `vnPairs` is primitive recursive in its arguments. -/
theorem pr_vnPairs (hR : Primrec R) {Wg Z : α → Word} (hg : Primrec Wg) (hZ : Primrec Z) :
    Primrec fun a => vnPairs (R a) (Wg a) (Z a) := by
  have c2 : Primrec fun z : (α × List ℕ) × List ℕ => z.1.1 := fst.comp fst
  have inner : Primrec fun z : (α × List ℕ) × List ℕ =>
      (flatOf (dimsOf (R z.1.1).dim (bentW (Wg z.1.1) ++ (Z z.1.1))) (z.1.2.reverse ++ z.2),
        flatOf (dimsOf (R z.1.1).dim (Z z.1.1)) z.2) :=
    Primrec.pair (flatOf_primrec.comp (pr_dimsOf (hR.comp c2) (list_append.comp (bentW_primrec.comp (hg.comp c2))
        (hZ.comp c2))) (list_append.comp (list_reverse.comp (snd.comp fst)) snd))
      (flatOf_primrec.comp (pr_dimsOf (hR.comp c2) (hZ.comp c2)) snd)
  have outer : Primrec fun z : α × List ℕ => (flatOf (dimsOf (R z.1).dim (Wg z.1)) z.2,
      (allAssign (dimsOf (R z.1).dim (Z z.1))).map fun w =>
        (flatOf (dimsOf (R z.1).dim (bentW (Wg z.1) ++ (Z z.1))) (z.2.reverse ++ w),
          flatOf (dimsOf (R z.1).dim (Z z.1)) w)) :=
    Primrec.pair (flatOf_primrec.comp (pr_dimsOf (hR.comp fst) (hg.comp fst)) snd)
      (list_map (allAssign_primrec.comp (pr_dimsOf (hR.comp fst) (hZ.comp fst))) inner.to₂)
  exact (list_map (allAssign_primrec.comp (pr_dimsOf hR hg)) outer.to₂).of_eq fun _ => rfl

/-- `vnDec` is primitive recursive in its arguments. -/
theorem pr_vnDec (hR : Primrec R) {v : α → VnRole} (hv : Primrec v) : Primrec fun a => vnDec (R a) (v a) :=
  (list_getD default).comp (pr_decoders hR) (fst.comp (snd.comp hv))

/-- `vnIdsAt` is primitive recursive in its arguments. -/
theorem pr_vnIdsAt (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hE : Primrec E) (hC : Primrec C)
    {d : α → CycCode} (hd : Primrec d) {sh : α → Bool} (hsh : Primrec sh) (hn : Primrec f) :
    Primrec fun a => vnIdsAt (S a) (L a) (R a) (E a) (C a) (d a) (sh a) (f a) := by
  have hv : Primrec fun a => (C a).vns (sh a) |>.getD (f a) default := (list_getD default).comp (pr_vns hC hsh) hn
  have hg := fst.comp (snd.comp (snd.comp hv))
  have sg := pr_estr hE hsh hg
  have dec := pr_vnDec hR hv
  have us : ∀ {k : α → ℕ}, Primrec k → Primrec₂ fun a i => (R a).unitSlots (k a) i :=
    fun hk => (pr_unitSlots (hR.comp fst) (hk.comp fst) snd).to₂
  have hpair := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hv))))
  have pat : Primrec fun a => ((shorePairs (d a) (sh a)).getD ((C a).vns (sh a) |>.getD (f a) default).2.2.2.2.2
      (0, [])).2 :=
    snd.comp ((list_getD (0, [])).comp (pr_shorePairs hd hsh) hpair)
  have fld : Primrec₂ fun a x => replicaPat (d a).2.2.1
      ((shorePairs (d a) (sh a)).getD ((C a).vns (sh a) |>.getD (f a) default).2.2.2.2.2 (0, [])).2 x :=
    (replicaPat_primrec.comp (Primrec.pair (fst.comp (snd.comp (snd.comp (hd.comp fst))))
      (Primrec.pair (pat.comp fst) snd))).to₂
  have hCs := fst.comp (snd.comp (snd.comp (snd.comp hv)))
  exact (list_append.comp (pr_vnIds (pr_P hL) (fst.comp (snd.comp (fst.comp hv))) (snd.comp (snd.comp (snd.comp dec)))
    hCs (pr_zslot hE) (pr_egauge hE hsh) (fst.comp (snd.comp sg)) hg (pr_uq₂ hS hL)
    (us (pr_wdim hR (fst.comp (fst.comp hv)))) (us (pr_wdim hR (fst.comp (snd.comp (snd.comp dec)))))
    (us (pr_wdim hR (fst.comp sg))) fld (pr_vnPairs hR (fst.comp sg) (fst.comp (snd.comp (snd.comp dec)))))
    (pr_cons (Primrec.pair (pr_bin (pr_slotTok hCs) (pr_slotTok (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hv))))))
      (const 2)) (const _)) pr_nil)).of_eq fun _ => rfl

end Roles

section Roles2

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {R : α → EvenRoles} {E : α → EntRoles}
  {C : α → CpnRoles} {f : α → ℕ}

/-- `vnOK` is primitive recursive in its arguments. -/
theorem pr_vnOK (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hE : Primrec E) (hC : Primrec C)
    {sh : α → Bool} (hsh : Primrec sh) (hn : Primrec f) :
    Primrec fun a => vnOK (S a) (L a) (R a) (E a) (C a) (sh a) (f a) := by
  have hv : Primrec fun a => (C a).vns (sh a) |>.getD (f a) default := (list_getD default).comp (pr_vns hC hsh) hn
  have hg := fst.comp (snd.comp (snd.comp hv))
  have sg := pr_estr hE hsh hg
  have dec := pr_vnDec hR hv
  have hZ := fst.comp (snd.comp (snd.comp dec))
  have dZ := pr_wdim hR hZ
  have units : Primrec fun a => (List.range (wdim (R a) (vnDec (R a) ((C a).vns (sh a) |>.getD (f a) default)).2.2.1)).all
      fun k => unitSlotB (S a) ((R a).unitSlots (wdim (R a) (vnDec (R a) ((C a).vns (sh a) |>.getD (f a) default)).2.2.1) k)
        (wdim (R a) (vnDec (R a) ((C a).vns (sh a) |>.getD (f a) default)).2.2.1) k :=
    primrec_all (list_range.comp dZ) (pr_unitSlotB (hS.comp fst) (pr_unitSlots (hR.comp fst) (dZ.comp fst) snd)
      (dZ.comp fst) snd).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (nat_lt.decide.comp (fst.comp (snd.comp hv)) (list_length.comp (pr_decoders hR)))
      (Primrec.eq.decide.comp (fst.comp (snd.comp dec)) hsh))
      (nat_le.decide.comp (const 1) hg)) (nat_le.decide.comp hg (pr_N hL)))
      (Primrec.eq.decide.comp (fst.comp (fst.comp hv)) (list_append.comp (bentW_primrec.comp (fst.comp sg))
        hZ)))
      (nat_lt.decide.comp (const 0) dZ)) units)
      (pr_slotSizeB hS (fst.comp (snd.comp (snd.comp (snd.comp hv)))) (const 1) (const 1)))
      (pr_slotSizeB hS (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hv))))) (const 1) (const 1)))
      (pr_nfOK hR hS (fst.comp hv))).of_eq fun _ => rfl

/-- `cpnIds` is primitive recursive in its arguments. -/
theorem pr_cpnIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hE : Primrec E) (hC : Primrec C)
    {d : α → CycCode} (hd : Primrec d) : Primrec fun a => cpnIds (S a) (L a) (R a) (E a) (C a) (d a) := by
  have jn : Primrec fun z : α × Bool => (List.range (L z.1).N).flatMap fun j =>
      jnIdsAt (S z.1) (L z.1) (R z.1) (E z.1) (C z.1) z.2 (j + 1) :=
    list_flatMap (list_range.comp (pr_N (hL.comp fst))) (pr_jnIdsAt (hS.comp (fst.comp fst)) (hL.comp (fst.comp fst))
      (hR.comp (fst.comp fst)) (hE.comp (fst.comp fst)) (hC.comp (fst.comp fst)) (snd.comp fst) (succ.comp snd)).to₂
  have vn : Primrec fun z : α × Bool => (List.range ((C z.1).vns z.2).length).flatMap fun n =>
      vnIdsAt (S z.1) (L z.1) (R z.1) (E z.1) (C z.1) (d z.1) z.2 n :=
    list_flatMap (list_range.comp (list_length.comp (pr_vns (hC.comp fst) snd))) (pr_vnIdsAt (hS.comp (fst.comp fst))
      (hL.comp (fst.comp fst)) (hR.comp (fst.comp fst)) (hE.comp (fst.comp fst)) (hC.comp (fst.comp fst))
      (hd.comp (fst.comp fst)) (snd.comp fst) snd).to₂
  exact (list_append.comp (list_append.comp (list_flatMap (const [false, true]) jn.to₂)
    (list_flatMap (const [false, true]) vn.to₂))
    (list_flatMap (pr_call hC) (pr_nfIds (hR.comp fst) (hS.comp fst) (hL.comp fst) snd).to₂)).of_eq fun _ => rfl

/-- `patZero` is primitive recursive in its arguments. -/
theorem pr_patZero {f : α → Pat} (hf : Primrec f) : Primrec fun a => patZero (f a) :=
  (primrec_all hf (option_casesOn snd (const true) (const false).to₂).to₂).of_eq fun a => by
    unfold patZero; congr 1

/-- `coverB` is primitive recursive in its arguments. -/
theorem pr_coverB (hL : Primrec L) (hC : Primrec C) {d : α → CycCode} (hd : Primrec d) {sh : α → Bool}
    (hsh : Primrec sh) : Primrec fun a => coverB (L a) (C a) (d a) (sh a) := by
  have pairs : Primrec fun a => shorePairs (d a) (sh a) := pr_shorePairs hd hsh
  -- contexts: (a, p), ((a, p), g), (((a, p), g), v)
  have pr2 : Primrec fun z : α × ℕ => (shorePairs (d z.1) (sh z.1)).getD z.2 (0, []) :=
    (list_getD (0, [])).comp (pairs.comp fst) snd
  have G2 : Primrec fun z : (α × ℕ) × ℕ => (d z.1.1).2.1 := fst.comp (snd.comp (hd.comp (fst.comp fst)))
  have inner : Primrec fun z : ((α × ℕ) × ℕ) × VnRole => decide (z.2.2.2.2.2.2 = z.1.1.2) &&
      decide (z.2.2.2.1 = z.1.2 + 1) :=
    Primrec.and.comp (Primrec.eq.decide.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
      (snd.comp (fst.comp fst))) (Primrec.eq.decide.comp (fst.comp (snd.comp (snd.comp snd))) (succ.comp (snd.comp fst)))
  have perG : Primrec fun z : (α × ℕ) × ℕ =>
      (!decide (2 * (z.2 + 1) % (d z.1.1).2.1 = ((shorePairs (d z.1.1) (sh z.1.1)).getD z.1.2 (0, [])).1 % (d z.1.1).2.1)) ||
      ((C z.1.1).vns (sh z.1.1)).any fun v => decide (v.2.2.2.2.2 = z.1.2) && decide (v.2.2.1 = z.2 + 1) :=
    Primrec.or.comp (Primrec.not.comp (Primrec.eq.decide.comp (nat_mod.comp (nat_mul.comp (const 2) (succ.comp snd)) G2)
      (nat_mod.comp (fst.comp (pr2.comp fst)) G2)))
      (primrec_any (pr_vns (hC.comp (fst.comp fst)) (hsh.comp (fst.comp fst))) inner.to₂)
  have perP : Primrec fun z : α × ℕ => patZero ((shorePairs (d z.1) (sh z.1)).getD z.2 (0, [])).2 ||
      (List.range (L z.1).N).all fun g =>
        (!decide (2 * (g + 1) % (d z.1).2.1 = ((shorePairs (d z.1) (sh z.1)).getD z.2 (0, [])).1 % (d z.1).2.1)) ||
        ((C z.1).vns (sh z.1)).any fun v => decide (v.2.2.2.2.2 = z.2) && decide (v.2.2.1 = g + 1) :=
    Primrec.or.comp (pr_patZero (snd.comp pr2)) (primrec_all (list_range.comp (pr_N (hL.comp fst))) perG.to₂)
  exact (primrec_all (list_range.comp (list_length.comp pairs)) perP.to₂).of_eq fun _ => rfl

/-- `cpnOK` is primitive recursive in its arguments. -/
theorem pr_cpnOK (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hE : Primrec E) (hC : Primrec C)
    {d : α → CycCode} (hd : Primrec d) : Primrec fun a => cpnOK (S a) (L a) (R a) (E a) (C a) (d a) := by
  have shore : Primrec fun z : α × Bool => decide (((C z.1).jns z.2).length = (L z.1).N) &&
      ((List.range (L z.1).N).all fun j => jnOK (S z.1) (L z.1) (R z.1) (E z.1) (C z.1) z.2 (j + 1)) &&
      (((C z.1).vns z.2).all fun v => decide (v.2.2.2.2.2 < (shorePairs (d z.1) z.2).length)) &&
      coverB (L z.1) (C z.1) (d z.1) z.2 &&
      ((List.range ((C z.1).vns z.2).length).all fun n => vnOK (S z.1) (L z.1) (R z.1) (E z.1) (C z.1) z.2 n) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (list_length.comp (pr_jns (hC.comp fst) snd)) (pr_N (hL.comp fst)))
      (primrec_all (list_range.comp (pr_N (hL.comp fst))) (pr_jnOK (hS.comp (fst.comp fst)) (hL.comp (fst.comp fst))
        (hR.comp (fst.comp fst)) (hE.comp (fst.comp fst)) (hC.comp (fst.comp fst)) (snd.comp fst) (succ.comp snd)).to₂))
      (primrec_all (pr_vns (hC.comp fst) snd) (nat_lt.decide.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
        (list_length.comp (pr_shorePairs (hd.comp (fst.comp fst)) (snd.comp fst)))).to₂))
      (pr_coverB (hL.comp fst) (hC.comp fst) (hd.comp fst) snd))
      (primrec_all (list_range.comp (list_length.comp (pr_vns (hC.comp fst) snd)))
        (pr_vnOK (hS.comp (fst.comp fst)) (hL.comp (fst.comp fst)) (hR.comp (fst.comp fst)) (hE.comp (fst.comp fst))
          (hC.comp (fst.comp fst)) (snd.comp fst) snd).to₂)
  have e1 := pr_estr hE (const true) (const 1)
  have e2 := pr_estr hE (const false) (const 1)
  have hdvd : Primrec fun a => decide ((d a).2.1 ∣ 2 * (L a).N) :=
    (Primrec.eq.decide.comp (nat_mod.comp (nat_mul.comp (const 2) (pr_N hL)) (fst.comp (snd.comp hd)))
      (const 0)).of_eq fun a => by simp [Nat.dvd_iff_mod_eq_zero]
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (pr_entOK hR hS hL hE) (primrec_all (const [false, true]) shore.to₂))
    (Primrec.eq.decide.comp (fst.comp (pr_edgeNF hC)) (list_append.comp (fst.comp e1) (fst.comp e2))))
    (Primrec.eq.decide.comp (fst.comp (snd.comp (pr_edgeNF hC))) (pr_eedge hE)))
    (pr_nfOK hR hS (pr_edgeNF hC))) hdvd).of_eq fun _ => rfl

end Roles2

/-- **The identities of the coupons are primitive recursive** in the shape, the layout and the cyclic datum. -/
theorem cpnOf_primrec : Primrec fun x : (Shape × EvenLayout) × Option CycCode => cpnOf default x.2 x.1.1 x.1.2 := by
  have hS : Primrec fun z : ((Shape × EvenLayout) × Option CycCode) × CycCode => z.1.1.1 := fst.comp (fst.comp fst)
  have hL : Primrec fun z : ((Shape × EvenLayout) × Option CycCode) × CycCode => z.1.1.2 := snd.comp (fst.comp fst)
  have hR := rolesOf_primrec.comp hS
  have hE := entRolesOf_primrec.comp hS
  have hC := cpnRolesOf_primrec.comp hS
  have inner : Primrec fun z : ((Shape × EvenLayout) × Option CycCode) × CycCode =>
      if cpnOK z.1.1.1 z.1.1.2 (rolesOf z.1.1.1) (entRolesOf z.1.1.1) (cpnRolesOf z.1.1.1) z.2 = true then
        cpnIds z.1.1.1 z.1.1.2 (rolesOf z.1.1.1) (entRolesOf z.1.1.1) (cpnRolesOf z.1.1.1) z.2
      else [badId] :=
    Primrec.ite (Primrec.eq.comp (pr_cpnOK hS hL hR hE hC snd) (const true)) (pr_cpnIds hS hL hR hE hC snd)
      (const [badId])
  refine (option_casesOn snd (const [badId]) inner.to₂).of_eq fun x => ?_
  rcases x with ⟨⟨s, lay⟩, _ | d⟩ <;> rfl

/-- **The further identities of an even certificate with the coupons**: those of Theorem 42.1, of the entrance, of
the block maps, of the coupons, and of the dual cubes and the based decoders. -/
def moreC (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreE c cc s lay ++ cpnOf c cc s lay ++ baseOf c cc s lay

/-- **The further identities with the coupons are computable.** -/
theorem moreC_computable :
    Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => moreC x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout =>
      cpnOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (cpnOf_primrec.to_comp.comp (Computable.pair (Computable.pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (Computable.fst.comp Computable.snd))).of_eq
      fun _ => rfl
  have h3 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout =>
      baseOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (baseOf_primrec.to_comp.comp (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.list_append.comp (Computable.list_append.comp moreE_computable h2) h3).of_eq fun _ => rfl

/-! ### The laws at a passing certificate -/

variable {s : Shape} {A : ℕ → FM} {L : List ℝ} {c : SheetCode}

/-- Every further even identity is among the further identities of the certificate. -/
theorem moreE_sub_moreC {c : SheetCode} {cc : Option CycCode} {s : Shape} {lay : EvenLayout} {e : List MTok × List MTok}
    (he : e ∈ moreE c cc s lay) : e ∈ moreC c cc s lay := List.mem_append_left _ (List.mem_append_left _ he)

end SymPlGH.Decision.Even.Cert
