module

public import SymPlGH.Decision.Even.CertEntMore
public import SymPlGH.Decision.Even.CertBlocksGen
public import SymPlGH.Decision.Even.CertMoreComp

/-!
# The identities of the entrance and the check of the block maps are computable

See Theorem 45.2. The identities `entOf` of the
entrance and the identities `blockGenOf` of the block maps are built from the integer data of the shape, its
layout, its roles and its cyclic datum by list operations, so they are primitive recursive (`entOf_primrec`,
`blockGenOf_primrec`). The further identities of an even certificate are those of Theorem 42.1 (`moreOf`), of
the entrance and of the block maps (`moreE`); they are computable (`moreE_computable`), which gives the bounded
specification `evenSpecE` of the branch with its soundness from the open moves and its completeness from the
existence of bounded certificates. At a passing certificate the identities give the laws of the table read from
the roles (`roleLaws_of_moreE`), the laws of the entrance (`entLaws_of_moreE`) and the generated block maps
(`blocksGenerated_of_moreE`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch Primrec
open SymPlGH.Decision.Arithmetic (sortedWeight sortedWeight_primrec)

/-- The power program of `X` is iterated multiplication by `X` starting from one. -/
theorem powT_eq (X : List MTok) : ∀ e, powT X e = (fun Y => bin Y X 2)^[e] [(1, 1, 0)]
  | 0 => rfl
  | e + 1 => by rw [Function.iterate_succ_apply', ← powT_eq X e]; rfl

/-- The costate identities of a position are the entry identities against each other position. -/
theorem costateIds_eq (q : ℕ) (u : ℕ → ℕ) (ls : List (ℕ × ℕ)) (V : ℕ) {i : ℕ} (hi : i < q) :
    Costate.costateIds q u ls V i = (List.range q).map fun k =>
      if k = i then (bin (rowToks (u i) V) ((wbTab q u ls i).getD i []) 2, rowToks (u i) V)
      else zeroId (bin (rowToks (u i) V) ((wbTab q u ls k).getD i []) 2) := by
  unfold Costate.costateIds
  refine List.map_congr_left fun k _ => ?_
  rw [wbTab_getD q u i ls i hi, wbTab_getD q u k ls i hi]

/-- The third header of a shape is read from its third extra identity. -/
theorem header3_eq (s : Shape) : header3 s = ((s.extra.getD 2 ([], [])).1.headI).2.2 := by
  unfold header3
  rcases s.extra.getD 2 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {f g h : α → ℕ}

/-- `catGens` is primitive recursive in its arguments. -/
theorem pr_catGens (hS : Primrec S) : Primrec fun a => (S a).catGens :=
  Primrec.comp (f := fun s : Shape => s.catGens) (g := S) (by
    unfold Shape.catGens
    exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))))) hS

/-- `blocksGenB` is primitive recursive in its arguments. -/
theorem pr_blocksGenB (hS : Primrec S) : Primrec fun a => blocksGenB (S a) := by
  have a3 : Primrec fun z : ((α × ℕ) × ℕ) × (ℕ × List ℕ × ℕ) => z.1.1.1 := fst.comp (fst.comp fst)
  have hc : Primrec fun z : ((α × ℕ) × ℕ) × (ℕ × List ℕ × ℕ) => z.1.1.2 := snd.comp (fst.comp fst)
  have hl : Primrec fun z : ((α × ℕ) × ℕ) × (ℕ × List ℕ × ℕ) => z.1.2 := snd.comp fst
  have he : Primrec fun z : ((α × ℕ) × ℕ) × (ℕ × List ℕ × ℕ) => z.2 := snd
  have inner : Primrec fun z : ((α × ℕ) × ℕ) × (ℕ × List ℕ × ℕ) =>
      decide (z.2.2.1 = [0]) && memE ([z.1.1.2, z.1.2 + 1], [z.2.1, 0], z.2.2.2) (S z.1.1.1).catGens :=
    Primrec.and.comp (Primrec.eq.decide.comp (fst.comp (snd.comp he)) (const [0]))
      (primrec_memE (Primrec.pair (pr_cons hc (pr_cons (succ.comp hl) pr_nil))
        (Primrec.pair (pr_cons (fst.comp he) (pr_cons (const 0) pr_nil)) (snd.comp (snd.comp he))))
        (pr_catGens (hS.comp a3)))
  have mid : Primrec fun z : (α × ℕ) × ℕ => (S z.1.1).eblk z.1.2 z.2 :=
    pr_eblk (hS.comp (fst.comp fst)) (snd.comp fst) snd
  refine (primrec_all (list_range.comp (succ.comp (pr_nrem hS))) (primrec_all
    (list_range.comp (pr_nrem (hS.comp fst))) (primrec_all mid inner.to₂).to₂).to₂).of_eq fun _ => rfl

/-- `digit` is primitive recursive in its arguments. -/
theorem pr_digit {n x i : α → ℕ} (hn : Primrec n) (hx : Primrec x) (hi : Primrec i) :
    Primrec fun a => digit (n a) (x a) (i a) :=
  nat_mod.comp (nat_div.comp hx (natPow_pr.comp hn hi)) hn

/-- `hExp` is primitive recursive in its arguments. -/
theorem pr_hExp {t n x y : α → ℕ} {cE : α → List (List ℕ)} (ht : Primrec t) (hn : Primrec n)
    (hcE : Primrec cE) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => hExp (t a) (n a) (cE a) (x a) (y a) := by
  have inner : Primrec fun z : α × ℕ =>
      sortedWeight z.2 * ((cE z.1).getD (digit (n z.1) (x z.1) z.2) []).getD (digit (n z.1) (y z.1) z.2) 0 :=
    Primrec.nat_mul.comp (sortedWeight_primrec.comp snd)
      ((list_getD 0).comp ((list_getD []).comp (hcE.comp fst) (pr_digit (hn.comp fst) (hx.comp fst) snd))
        (pr_digit (hn.comp fst) (hy.comp fst) snd))
  exact nat_mod.comp (list_sum_pr.comp (list_map (list_range.comp (const 4)) inner.to₂))
    (natPow_pr.comp (const 2) ht)

/-- `powT` is primitive recursive in its arguments. -/
theorem pr_powT {X : α → List MTok} (hX : Primrec X) (hf : Primrec f) : Primrec fun a => powT (X a) (f a) :=
  (nat_iterate hf (const [((1, 1, 0) : MTok)]) (pr_bin snd (hX.comp fst) (const 2)).to₂).of_eq
    fun a => by rw [powT_eq]

/-- `zetaIds` is primitive recursive in its arguments. -/
theorem pr_zetaIds (hS : Primrec S) (hL : Primrec L) {t n H Z : α → ℕ} {cE : α → List (List ℕ)}
    (ht : Primrec t) (hn : Primrec n) (hH : Primrec H) (hZ : Primrec Z) (hcE : Primrec cE) :
    Primrec fun a => zetaIds (t a) (n a) (L a).P (H a) (Z a) (cE a) (uq (S a) (L a)) := by
  have head : Primrec fun a => if t a = 0 then (slotTok (Z a), ([(1, 1, 0)] : List MTok))
      else (powT (slotTok (Z a)) (2 ^ (t a - 1)), negOne) :=
    Primrec.ite (Primrec.eq.comp ht (const 0)) (Primrec.pair (pr_slotTok hZ) (const _))
      (Primrec.pair (pr_powT (pr_slotTok hZ) (natPow_pr.comp (const 2) (nat_sub.comp ht (const 1)))) (const _))
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hx : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hy : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have inner : Primrec fun z : (α × ℕ) × ℕ =>
      (entX (uq (S z.1.1) (L z.1.1)) (slotTok (H z.1.1)) z.1.2 z.2,
        powT (slotTok (Z z.1.1)) (hExp (t z.1.1) (n z.1.1) (cE z.1.1) z.1.2 z.2)) :=
    Primrec.pair (pr_entX (pr_uq₂ (hS.comp a2) (hL.comp a2)) (pr_slotTok (hH.comp a2)) hx hy)
      (pr_powT (pr_slotTok (hZ.comp a2)) (pr_hExp (ht.comp a2) (hn.comp a2) (hcE.comp a2) hx hy))
  exact (pr_cons head (list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (pr_P (hL.comp fst)))
    inner.to₂).to₂)).of_eq fun _ => rfl

/-- `gaugeIds` is primitive recursive in its arguments. -/
theorem pr_gaugeIds (hS : Primrec S) (hL : Primrec L) {G : α → ℕ} (hG : Primrec G) :
    Primrec fun a => gaugeIds (L a).P (L a).N (uq (S a) (L a)) (G a) :=
  (list_map (list_range.comp (pr_P hL)) (Primrec.pair (pr_powT (pr_rowToks (pr_uq (hS.comp fst) (hL.comp fst) snd)
    (hG.comp fst)) (pr_N (hL.comp fst))) (const _)).to₂).of_eq fun _ => rfl

/-- The concatenation over `i < P` of the costate identities `costateIds` is primitive recursive in
    its arguments. -/
theorem pr_matchAll (hS : Primrec S) (hL : Primrec L) {ls : α → List (ℕ × ℕ)} (hls : Primrec ls) {V : α → ℕ}
    (hV : Primrec V) : Primrec fun a => (List.range (L a).P).flatMap fun i =>
      Costate.costateIds (L a).P (uq (S a) (L a)) (ls a) (V a) i := by
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hi : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hk : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have tab : ∀ {r : (α × ℕ) × ℕ → ℕ}, Primrec r → Primrec fun z =>
      wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) (r z) :=
    fun hr => pr_wbTab (pr_uq₂ (hS.comp a2) (hL.comp a2)) (hls.comp a2) (pr_P (hL.comp a2)) hr
  have row : Primrec fun z : (α × ℕ) × ℕ => rowToks (uq (S z.1.1) (L z.1.1) z.1.2) (V z.1.1) :=
    pr_rowToks (pr_uq (hS.comp a2) (hL.comp a2) hi) (hV.comp a2)
  have t1 : Primrec fun z : (α × ℕ) × ℕ =>
      (wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.1.2).getD z.1.2 [] := (list_getD []).comp (tab hi) hi
  have t2 : Primrec fun z : (α × ℕ) × ℕ =>
      (wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.2).getD z.1.2 [] := (list_getD []).comp (tab hk) hi
  have yes : Primrec fun z : (α × ℕ) × ℕ =>
      (bin (rowToks (uq (S z.1.1) (L z.1.1) z.1.2) (V z.1.1))
        ((wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.1.2).getD z.1.2 []) 2, rowToks (uq (S z.1.1) (L z.1.1) z.1.2) (V z.1.1)) :=
    Primrec.pair (pr_bin row t1 (const 2)) row
  have no : Primrec fun z : (α × ℕ) × ℕ =>
      zeroId (bin (rowToks (uq (S z.1.1) (L z.1.1) z.1.2) (V z.1.1))
        ((wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.2).getD z.1.2 []) 2) :=
    pr_zeroId (pr_bin row t2 (const 2))
  have inner := Primrec.ite (Primrec.eq.comp hk hi) yes no
  have whole := list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (pr_P (hL.comp fst)))
    inner.to₂).to₂
  refine whole.of_eq fun a => List.flatMap_congr fun i hi => ?_
  rw [costateIds_eq _ _ _ _ (List.mem_range.1 hi)]

/-- `entUV` is primitive recursive in its arguments. -/
theorem pr_entUV {ua ub : α → ℕ → ℕ} (hua : Primrec₂ ua) (hub : Primrec₂ ub) {X : α → List MTok} (hX : Primrec X)
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => entUV (ua a) (ub a) (X a) (f a) (g a) :=
  pr_bin (pr_bin (list_append.comp (pr_slotTok (hua.comp Primrec.id hf)) (const [((4, 0, 0) : MTok)])) hX (const 2))
    (pr_slotTok (hub.comp Primrec.id hg)) (const 2)

/-- `transIds` is primitive recursive in its arguments. -/
theorem pr_transIds {d q V VT : α → ℕ} {u w : α → ℕ → ℕ} (hd : Primrec d) (hq : Primrec q) (hu : Primrec₂ u)
    (hw : Primrec₂ w) (hV : Primrec V) (hVT : Primrec VT) :
    Primrec fun a => transIds (d a) (q a) (u a) (w a) (V a) (VT a) := by
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have u2 : Primrec₂ fun (z : (α × ℕ) × ℕ) (k : ℕ) => u z.1.1 k := (hu.comp (a2.comp fst) snd).to₂
  have w2 : Primrec₂ fun (z : (α × ℕ) × ℕ) (k : ℕ) => w z.1.1 k := (hw.comp (a2.comp fst) snd).to₂
  have inner : Primrec fun z : (α × ℕ) × ℕ =>
      (entUV (u z.1.1) (w z.1.1) (slotTok (VT z.1.1)) z.2 z.1.2,
        entUV (w z.1.1) (u z.1.1) (slotTok (V z.1.1)) z.1.2 z.2) :=
    Primrec.pair (pr_entUV u2 w2 (pr_slotTok (hVT.comp a2)) snd (snd.comp fst))
      (pr_entUV w2 u2 (pr_slotTok (hV.comp a2)) (snd.comp fst) snd)
  exact (list_flatMap (list_range.comp hd) (list_map (list_range.comp (hq.comp fst)) inner.to₂).to₂).of_eq
    fun _ => rfl

/-- `edgeIds` is primitive recursive in its arguments. -/
theorem pr_edgeIds (hS : Primrec S) (hL : Primrec L) {gL gR VTR VTL E C Ci H : α → ℕ} (hgL : Primrec gL)
    (hgR : Primrec gR) (hVTR : Primrec VTR) (hVTL : Primrec VTL) (hE : Primrec E) (hC : Primrec C)
    (hCi : Primrec Ci) (hH : Primrec H) :
    Primrec fun a => edgeIds (L a).P (uq (S a) (L a)) (gL a) (gR a) (VTR a) (VTL a) (E a) (C a) (Ci a) (H a) := by
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hx : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hy : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have u2 := pr_uq₂ (hS.comp a2) (hL.comp a2)
  have ux := pr_uq (hS.comp a2) (hL.comp a2) hx
  have uy := pr_uq (hS.comp a2) (hL.comp a2) hy
  have ent := pr_entX u2 (pr_slotTok (hH.comp a2)) hx hy
  have inner : Primrec fun z : (α × ℕ) × ℕ =>
      (edgeLhs (uq (S z.1.1) (L z.1.1)) (gL z.1.1) (gR z.1.1) (VTR z.1.1) (VTL z.1.1) (E z.1.1) z.1.2 z.2,
        bin (slotTok (C z.1.1)) (bin (entX (uq (S z.1.1) (L z.1.1)) (slotTok (H z.1.1)) z.1.2 z.2)
          (entX (uq (S z.1.1) (L z.1.1)) (slotTok (H z.1.1)) z.1.2 z.2) 2) 2) :=
    Primrec.pair (pr_bin (pr_bin (pr_rowToks ux (hgL.comp a2)) (pr_rowToks uy (hgR.comp a2)) (const 2))
        (pr_bin (pr_bin (pr_rowToks uy (hVTR.comp a2)) (pr_rowToks ux (hVTL.comp a2)) (const 3))
          (pr_slotTok (hE.comp a2)) (const 2)) (const 2))
      (pr_bin (pr_slotTok (hC.comp a2)) (pr_bin ent ent (const 2)) (const 2))
  exact (pr_cons (Primrec.pair (pr_bin (pr_slotTok hC) (pr_slotTok hCi) (const 2)) (const _))
    (list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (pr_P (hL.comp fst)))
      inner.to₂).to₂)).of_eq fun _ => rfl

/-! ### The entrance roles -/

/-- The function `header3` is primitive recursive. -/
theorem header3_primrec : Primrec header3 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 2)))))).of_eq fun s => (header3_eq s).symm

/-- The function `entRolesOf` is primitive recursive. -/
theorem entRolesOf_primrec : Primrec entRolesOf :=
  (option_getD.comp (Primrec.decode.comp header3_primrec) (const default)).of_eq fun _ => rfl

section Acc

variable {E : α → EntRoles} (hE : Primrec E)
include hE

/-- `zslot` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_zslot : Primrec fun a => (E a).zslot := fst.comp hE
/-- `gauge` is primitive recursive in its arguments. -/
theorem pr_egauge {sh : α → Bool} (hsh : Primrec sh) : Primrec fun a => (E a).gauge (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (snd.comp (fst.comp (snd.comp hE)))
    (fst.comp (fst.comp (snd.comp hE)))).of_eq fun _ => rfl
/-- `strings` is primitive recursive in its arguments. -/
theorem pr_estrings {sh : α → Bool} (hsh : Primrec sh) : Primrec fun a => (E a).strings (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (snd.comp (fst.comp (snd.comp (snd.comp hE))))
    (fst.comp (fst.comp (snd.comp (snd.comp hE))))).of_eq fun _ => rfl
/-- `str` is primitive recursive in its arguments. -/
theorem pr_estr {sh : α → Bool} (hsh : Primrec sh) (hf : Primrec f) : Primrec fun a => (E a).str (sh a) (f a) :=
  (list_getD default).comp (pr_estrings hE hsh) (nat_sub.comp hf (const 1))
/-- `edge` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_eedge : Primrec fun a => (E a).edge := fst.comp (snd.comp (snd.comp (snd.comp hE)))
/-- `econst` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_econst : Primrec fun a => (E a).econst := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hE))))
/-- `einv` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_einv : Primrec fun a => (E a).einv := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hE))))

end Acc

variable {R : α → EvenRoles} (hR : Primrec R)
include hR

/-- `strDim` is primitive recursive in its arguments. -/
theorem pr_strDim {St : α → EntString} (hSt : Primrec St) : Primrec fun a => strDim (R a) (St a) :=
  list_prod_pr.comp (pr_dimsOf hR (fst.comp hSt))

/-- `strIds` is primitive recursive in its arguments. -/
theorem pr_strIds (hS : Primrec S) (hL : Primrec L) {sh : α → Bool} (hsh : Primrec sh) {St : α → EntString}
    (hSt : Primrec St) : Primrec fun a => strIds (S a) (L a) (R a) (sh a) (St a) := by
  have hd := pr_strDim hR hSt
  have hw : Primrec₂ fun a k => (R a).unitSlots (strDim (R a) (St a)) k :=
    (pr_unitSlots (hR.comp fst) (hd.comp fst) snd).to₂
  exact (list_append.comp (pr_matchAll hS hL (pr_lettersOf hR hsh (fst.comp hSt)) (snd.comp (snd.comp hSt)))
    (pr_transIds hd (pr_P hL) (pr_uq₂ hS hL) hw (fst.comp (snd.comp hSt)) (snd.comp (snd.comp hSt)))).of_eq
    fun _ => rfl

/-- `entIds` is primitive recursive in its arguments. -/
theorem pr_entIds (hS : Primrec S) (hL : Primrec L) {E : α → EntRoles} (hE : Primrec E) {t n : α → ℕ}
    {cE : α → List (List ℕ)} (ht : Primrec t) (hn : Primrec n) (hcE : Primrec cE) :
    Primrec fun a => entIds (S a) (L a) (R a) (E a) (t a) (n a) (cE a) := by
  have strs : ∀ b : Bool, Primrec fun a => ((E a).strings b).flatMap (strIds (S a) (L a) (R a) b) := fun b =>
    list_flatMap (pr_estrings hE (const b)) (pr_strIds (hR.comp fst) (hS.comp fst) (hL.comp fst) (const b) snd).to₂
  exact (list_append.comp (list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (pr_zetaIds hS hL ht hn (pr_hslot hR) (pr_zslot hE) hcE)
    (pr_gaugeIds hS hL (pr_egauge hE (const false)))) (pr_gaugeIds hS hL (pr_egauge hE (const true))))
    (strs false)) (strs true))
    (pr_edgeIds hS hL (pr_egauge hE (const false)) (pr_egauge hE (const true))
      (snd.comp (snd.comp (pr_estr hE (const true) (const 1)))) (snd.comp (snd.comp (pr_estr hE (const false) (const 1))))
      (pr_eedge hE) (pr_econst hE) (pr_einv hE) (pr_hslot hR))).of_eq fun _ => rfl

/-- `strOK` is primitive recursive in its arguments. -/
theorem pr_strOK (hS : Primrec S) (hL : Primrec L) {E : α → EntRoles} (hE : Primrec E) {sh : α → Bool}
    (hsh : Primrec sh) : Primrec fun a => strOK (S a) (L a) (R a) (E a) (sh a) := by
  have c1 : Primrec fun z : α × EntString => z.1 := fst
  have hSt : Primrec fun z : α × EntString => z.2 := snd
  have hd := pr_strDim (hR.comp c1) hSt
  have letLt : Primrec fun z : α × EntString => z.2.1.all fun x => decide (x.1 < (R z.1).letters.length) :=
    primrec_all (fst.comp hSt) (nat_lt.decide.comp (fst.comp snd)
      (list_length.comp (pr_letters (hR.comp (fst.comp fst))))).to₂
  have units : Primrec fun z : α × EntString => (List.range (strDim (R z.1) z.2)).all fun a =>
      unitSlotB (S z.1) ((R z.1).unitSlots (strDim (R z.1) z.2) a) (strDim (R z.1) z.2) a :=
    primrec_all (list_range.comp hd) (pr_unitSlotB (hS.comp (c1.comp fst))
      (pr_unitSlots (hR.comp (c1.comp fst)) (hd.comp fst) snd) (hd.comp fst) snd).to₂
  have one : Primrec fun z : α × EntString =>
      z.2.1.all (fun x => decide (x.1 < (R z.1).letters.length)) &&
      slotSizeB (S z.1) z.2.2.1 (strDim (R z.1) z.2) (L z.1).P && slotSizeB (S z.1) z.2.2.2 (L z.1).P (strDim (R z.1) z.2) &&
      (List.range (strDim (R z.1) z.2)).all fun a =>
        unitSlotB (S z.1) ((R z.1).unitSlots (strDim (R z.1) z.2) a) (strDim (R z.1) z.2) a :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp letLt
      (pr_slotSizeB (hS.comp c1) (fst.comp (snd.comp hSt)) hd (pr_P (hL.comp c1))))
      (pr_slotSizeB (hS.comp c1) (snd.comp (snd.comp hSt)) (pr_P (hL.comp c1)) hd)) units
  exact (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp (pr_estrings hE hsh)) (pr_N hL))
    (primrec_all (pr_estrings hE hsh) one.to₂)).of_eq fun _ => rfl

/-- `entOK` is primitive recursive in its arguments. -/
theorem pr_entOK (hS : Primrec S) (hL : Primrec L) {E : α → EntRoles} (hE : Primrec E) :
    Primrec fun a => entOK (S a) (L a) (R a) (E a) := by
  have d1 := pr_strDim hR (pr_estr hE (const true) (const 1))
  have d2 := pr_strDim hR (pr_estr hE (const false) (const 1))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (pr_rolesOK hR hS hL) (nat_lt.decide.comp (const 0) (pr_N hL)))
      (pr_slotSizeB hS (pr_zslot hE) (const 1) (const 1)))
      (pr_slotSizeB hS (pr_egauge hE (const false)) (pr_P hL) (const 1)))
      (pr_slotSizeB hS (pr_egauge hE (const true)) (pr_P hL) (const 1)))
      (pr_strOK hR hS hL hE (const false))) (pr_strOK hR hS hL hE (const true)))
      (pr_slotSizeB hS (pr_eedge hE) (nat_mul.comp d1 d2) (const 1)))
      (pr_slotSizeB hS (pr_econst hE) (const 1) (const 1)))
      (pr_slotSizeB hS (pr_einv hE) (const 1) (const 1))).of_eq fun _ => rfl

end Gen

/-- **The identities of the entrance are primitive recursive** in the shape, the layout and the cyclic datum. -/
theorem entOf_primrec : Primrec fun x : (Shape × EvenLayout) × Option CycCode => entOf default x.2 x.1.1 x.1.2 := by
  have hS : Primrec fun z : ((Shape × EvenLayout) × Option CycCode) × CycCode => z.1.1.1 := fst.comp (fst.comp fst)
  have hL : Primrec fun z : ((Shape × EvenLayout) × Option CycCode) × CycCode => z.1.1.2 := snd.comp (fst.comp fst)
  have hR := rolesOf_primrec.comp hS
  have hE := entRolesOf_primrec.comp hS
  have hd : Primrec fun z : ((Shape × EvenLayout) × Option CycCode) × CycCode => z.2 := snd
  have inner : Primrec fun z : ((Shape × EvenLayout) × Option CycCode) × CycCode =>
      if entOK z.1.1.1 z.1.1.2 (rolesOf z.1.1.1) (entRolesOf z.1.1.1) = true then
        entIds z.1.1.1 z.1.1.2 (rolesOf z.1.1.1) (entRolesOf z.1.1.1) z.2.1 z.2.2.2.1 z.2.2.2.2.1
      else [badId] :=
    Primrec.ite (Primrec.eq.comp (pr_entOK hR hS hL hE) (const true))
      (pr_entIds hR hS hL hE (fst.comp hd) (fst.comp (snd.comp (snd.comp hd)))
        (fst.comp (snd.comp (snd.comp (snd.comp hd))))) (const [badId])
  refine (option_casesOn snd (const [badId]) inner.to₂).of_eq fun x => ?_
  rcases x with ⟨⟨s, lay⟩, _ | d⟩ <;> rfl

/-- **The check of the block maps is primitive recursive.** -/
theorem blockGenOf_primrec : Primrec fun s : Shape => blockGenOf default none s default :=
  (Primrec.ite (Primrec.eq.comp (pr_blocksGenB Primrec.id) (const true)) (const []) (const [badId])).of_eq
    fun _ => rfl

/-- **The further identities of an even certificate**: those of Theorem 42.1, of the entrance and of the block
maps. -/
def moreE (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreOf c cc s lay ++ entOf c cc s lay ++ blockGenOf c cc s lay

/-- **The further identities are computable** (the hypothesis `hmore` of `evenValid_computable`). -/
theorem moreE_computable :
    Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => moreE x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout =>
      entOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (entOf_primrec.to_comp.comp (Computable.pair (Computable.pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (Computable.fst.comp Computable.snd))).of_eq
      fun _ => rfl
  have h3 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout =>
      blockGenOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (blockGenOf_primrec.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))).of_eq
      fun _ => rfl
  exact (Computable.list_append.comp (Computable.list_append.comp moreOf_computable h2) h3).of_eq fun _ => rfl

/-! ### The laws at a passing certificate -/

variable {s : Shape} {A : ℕ → FM} {L : List ℝ} {c : SheetCode}

end SymPlGH.Decision.Even.Cert
