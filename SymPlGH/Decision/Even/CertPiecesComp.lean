module

public import SymPlGH.Decision.Even.CertPieces
public import SymPlGH.Decision.Even.CertUZero

/-!
# The identities of the pieces are computable

See Theorem 45.2. The identities `pcOf` of the pieces are built from the integer data of the shape, its layout,
its roles and its piece roles by list operations, so they are primitive recursive (`pcOf_primrec`). The further
identities of an even certificate with the pieces are `moreP := moreV ++ pcOf`, with the bounded specification
`evenSpecP`; at a passing certificate the pieces satisfy `PcLaws` (`pcLaws_of_moreP`) and every earlier law holds
(`evenValid_moreV_of_moreP`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch Primrec
open SymPlGH.Record.Direct

/-! ### The tag definitions as conditional chains -/

/-- The shape of a piece tag by cases on its kind. -/
theorem pieceShape_eq (lay : EvenLayout) (R : EvenRoles) (Q : PRoles) (t : PTag) :
    pieceShape lay R Q t =
      if t.1 = 0 then (Q.kind lay t.2.1 + 1, [2 * Q.kind lay t.2.1, 2 * Q.kind lay t.2.1])
      else if t.1 = 1 then (Q.kind lay t.2.1 + 1, [])
      else if t.1 = 2 then (Q.kind lay t.2.1 + 1, [2 * Q.rem (t.2.2.1, !t.2.2.2) + 1, 2 * Q.kind lay t.2.1,
        2 * Q.rem (t.2.2.1, t.2.2.2) + 1])
      else if t.1 = 3 then (Q.kind lay t.2.1 + 1, (R.decoders.getD t.2.2.1 default).2.2.1.map fun a => 2 * Q.rem a + 1)
      else (0, [2 * Q.kind lay t.2.1]) := by
  unfold pieceShape
  rcases t with ⟨_ | _ | _ | _ | n, sh, x, b⟩ <;> simp

/-- The tensor identities of a piece tag by cases on its kind. -/
theorem pcTensorIds_eq (s : Shape) (lay : EvenLayout) (R : EvenRoles) (T : ℕ) (t : PTag) :
    pcTensorIds s lay R T t =
      if t.1 = 0 then (List.range lay.P).flatMap fun c₁ => (List.range lay.P).flatMap fun c₂ =>
        (List.range lay.P).map fun p => (entUV (uqq s lay) (uq s lay) (slotTok T) (c₁ * lay.P + c₂) p,
          if c₁ = p ∧ c₂ = p then [(1, 1, 0)] else zeroToks 1)
      else if t.1 = 1 then (List.range lay.P).map fun p => (bin (slotTok T) (slotTok (uq s lay p)) 2, [(1, 1, 0)])
      else if t.1 = 2 then (List.range (R.dim t.2.2.1)).flatMap fun a => (List.range lay.P).flatMap fun l =>
        (List.range (R.dim t.2.2.1)).flatMap fun c => (List.range lay.P).map fun p =>
          (entUV (R.unitSlots (R.dim t.2.2.1 * lay.P * R.dim t.2.2.1)) (uq s lay) (slotTok T)
              (a * lay.P * R.dim t.2.2.1 + l * R.dim t.2.2.1 + c) p,
            entUV (R.unitSlots (R.dim t.2.2.1 * lay.P)) (R.unitSlots (lay.P * R.dim t.2.2.1))
              (slotTok (R.slot t.2.1 (t.2.2.1, t.2.2.2))) (a * lay.P + p) (l * R.dim t.2.2.1 + c))
      else if t.1 = 3 then transIds (wdim R (R.decoders.getD t.2.2.1 default).2.2.1) lay.P (uq s lay)
        (R.unitSlots (wdim R (R.decoders.getD t.2.2.1 default).2.2.1)) T (R.decoders.getD t.2.2.1 default).2.2.2
      else (List.range lay.P).map fun p => (rowToks (uq s lay p) T, [(1, 1, 0)]) := by
  unfold pcTensorIds
  rcases t with ⟨_ | _ | _ | _ | n, sh, x, b⟩ <;> simp

/-- The size of a piece tag by cases on its kind. -/
theorem tagSize_eq (lay : EvenLayout) (R : EvenRoles) (t : PTag) :
    tagSize lay R t =
      if t.1 = 0 then (lay.P * lay.P, lay.P) else if t.1 = 1 then (1, lay.P)
      else if t.1 = 2 then (R.dim t.2.2.1 * lay.P * R.dim t.2.2.1, lay.P)
      else if t.1 = 3 then (wdim R (R.decoders.getD t.2.2.1 default).2.2.1, lay.P) else (lay.P, 1) := by
  unfold tagSize
  rcases t with ⟨_ | _ | _ | _ | n, sh, x, b⟩ <;> simp

/-- The unit slot check of a piece tag by cases on its kind. -/
theorem tagUnits_eq (s : Shape) (lay : EvenLayout) (R : EvenRoles) (t : PTag) :
    tagUnits s lay R t =
      if t.1 = 2 then [R.dim t.2.2.1 * lay.P * R.dim t.2.2.1, R.dim t.2.2.1 * lay.P, lay.P * R.dim t.2.2.1].all fun n =>
        (List.range n).all fun a => unitSlotB s (R.unitSlots n a) n a
      else if t.1 = 3 then (List.range (wdim R (R.decoders.getD t.2.2.1 default).2.2.1)).all fun a =>
        unitSlotB s (R.unitSlots (wdim R (R.decoders.getD t.2.2.1 default).2.2.1) a)
          (wdim R (R.decoders.getD t.2.2.1 default).2.2.1) a
      else true := by
  unfold tagUnits
  rcases t with ⟨_ | _ | _ | _ | n, sh, x, b⟩ <;> simp

/-- The index check of a piece tag by cases on its kind. -/
theorem tagIdx_eq (R : EvenRoles) (t : PTag) :
    tagIdx R t =
      if t.1 = 2 then decide (t.2.2.1 < R.letters.length)
      else if t.1 = 3 then decide (t.2.2.1 < R.decoders.length) && decide ((R.decoders.getD t.2.2.1 default).2.1 = t.2.1)
      else decide (t.1 ≤ 4) := by
  unfold tagIdx
  rcases t with ⟨_ | _ | _ | _ | n, sh, x, b⟩ <;> simp

/-- The seventh header of a shape is read from its seventh extra identity. -/
theorem header7_eq (s : Shape) : header7 s = ((s.extra.getD 6 ([], [])).1.headI).2.2 := by
  unfold header7
  rcases s.extra.getD 6 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

/-- The function `header7` is primitive recursive. -/
theorem header7_primrec : Primrec header7 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 6)))))).of_eq fun s => (header7_eq s).symm

/-- The function `pRolesOf` is primitive recursive. -/
theorem pRolesOf_primrec : Primrec pRolesOf :=
  (option_getD.comp (Primrec.decode.comp header7_primrec) (const default)).of_eq fun _ => rfl

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {R : α → EvenRoles} {Q : α → PRoles}

/-- `kind` is primitive recursive in its arguments. -/
theorem pr_pkind (hL : Primrec L) (hQ : Primrec Q) {sh : α → Bool} (hsh : Primrec sh) :
    Primrec fun a => (Q a).kind (L a) (sh a) :=
  (Primrec.ite (Primrec.eq.comp hsh (const true)) (fst.comp hQ) (pr_mk hL)).of_eq fun _ => rfl

/-- `rem` is primitive recursive in its arguments. -/
theorem pr_prem (hQ : Primrec Q) {x : α → Letter} (hx : Primrec x) : Primrec fun a => (Q a).rem (x a) :=
  (Primrec.ite (Primrec.eq.comp (snd.comp hx) (const true))
    (snd.comp ((list_getD (0, 0)).comp (fst.comp (snd.comp hQ)) (fst.comp hx)))
    (fst.comp ((list_getD (0, 0)).comp (fst.comp (snd.comp hQ)) (fst.comp hx)))).of_eq fun _ => rfl

/-- `tag` is primitive recursive in its arguments. -/
theorem pr_ptag (hQ : Primrec Q) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (Q a).tag (f a) :=
  (list_getD default).comp (snd.comp (snd.comp hQ)) hf

/-- `pieceShape` is primitive recursive in its arguments. -/
theorem pr_pieceShape (hL : Primrec L) (hR : Primrec R) (hQ : Primrec Q) {t : α → PTag} (ht : Primrec t) :
    Primrec fun a => pieceShape (L a) (R a) (Q a) (t a) := by
  have k := pr_pkind hL hQ (fst.comp (snd.comp ht))
  have f := fst.comp ht
  have x := fst.comp (snd.comp (snd.comp ht))
  have b := snd.comp (snd.comp (snd.comp ht))
  have D : Primrec fun a => ((R a).decoders.getD (t a).2.2.1 default).2.2.1 :=
    fst.comp (snd.comp (snd.comp ((list_getD default).comp (pr_decoders hR) x)))
  have c2 : Primrec fun a => 2 * (Q a).kind (L a) (t a).2.1 := nat_mul.comp (const 2) k
  have r1 : Primrec fun a => 2 * (Q a).rem ((t a).2.2.1, !(t a).2.2.2) + 1 :=
    succ.comp (nat_mul.comp (const 2) (pr_prem hQ (Primrec.pair x (Primrec.not.comp b))))
  have r2 : Primrec fun a => 2 * (Q a).rem ((t a).2.2.1, (t a).2.2.2) + 1 :=
    succ.comp (nat_mul.comp (const 2) (pr_prem hQ (Primrec.pair x b)))
  have dw : Primrec fun a => ((R a).decoders.getD (t a).2.2.1 default).2.2.1.map fun y => 2 * (Q a).rem y + 1 :=
    list_map D (succ.comp (nat_mul.comp (const 2) (pr_prem (hQ.comp fst) snd))).to₂
  exact (Primrec.ite (Primrec.eq.comp f (const 0)) (Primrec.pair (succ.comp k) (pr_cons c2 (pr_cons c2 pr_nil)))
    (Primrec.ite (Primrec.eq.comp f (const 1)) (Primrec.pair (succ.comp k) (const []))
    (Primrec.ite (Primrec.eq.comp f (const 2)) (Primrec.pair (succ.comp k) (pr_cons r1 (pr_cons c2 (pr_cons r2 pr_nil))))
    (Primrec.ite (Primrec.eq.comp f (const 3)) (Primrec.pair (succ.comp k) dw)
      (Primrec.pair (const 0) (pr_cons c2 pr_nil)))))).of_eq fun a => (pieceShape_eq _ _ _ _).symm

/-- `pcTensorIds` is primitive recursive in its arguments. -/
theorem pr_pcTensorIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) {T : α → ℕ} (hT : Primrec T)
    {t : α → PTag} (ht : Primrec t) : Primrec fun a => pcTensorIds (S a) (L a) (R a) (T a) (t a) := by
  have f := fst.comp ht
  have hP := pr_P hL
  -- form 0
  have f0 : Primrec fun a => (List.range (L a).P).flatMap fun c₁ => (List.range (L a).P).flatMap fun c₂ =>
      (List.range (L a).P).map fun p => (entUV (uqq (S a) (L a)) (uq (S a) (L a)) (slotTok (T a)) (c₁ * (L a).P + c₂) p,
        if c₁ = p ∧ c₂ = p then ([(1, 1, 0)] : List MTok) else zeroToks 1) := by
    have a3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
    have inner : Primrec fun z : ((α × ℕ) × ℕ) × ℕ =>
        (entUV (uqq (S z.1.1.1) (L z.1.1.1)) (uq (S z.1.1.1) (L z.1.1.1)) (slotTok (T z.1.1.1))
          (z.1.1.2 * (L z.1.1.1).P + z.1.2) z.2,
          if z.1.1.2 = z.2 ∧ z.1.2 = z.2 then ([(1, 1, 0)] : List MTok) else zeroToks 1) :=
      Primrec.pair (pr_entUV (pr_uqq₂ (hS.comp a3) (hL.comp a3)) (pr_uq₂ (hS.comp a3) (hL.comp a3))
          (pr_slotTok (hT.comp a3)) (nat_add.comp (nat_mul.comp (snd.comp (fst.comp fst)) (hP.comp a3)) (snd.comp fst)) snd)
        (Primrec.ite (PrimrecPred.and (Primrec.eq.comp (snd.comp (fst.comp fst)) snd) (Primrec.eq.comp (snd.comp fst) snd))
          (const _) (const _))
    exact list_flatMap (list_range.comp hP) (list_flatMap (list_range.comp (hP.comp fst))
      (list_map (list_range.comp (hP.comp (fst.comp fst))) inner.to₂).to₂).to₂
  have f1 : Primrec fun a => (List.range (L a).P).map fun p =>
      (bin (slotTok (T a)) (slotTok (uq (S a) (L a) p)) 2, ([(1, 1, 0)] : List MTok)) :=
    list_map (list_range.comp hP) (Primrec.pair (pr_bin (pr_slotTok (hT.comp fst))
      (pr_slotTok (pr_uq (hS.comp fst) (hL.comp fst) snd)) (const 2)) (const _)).to₂
  have f4 : Primrec fun a => (List.range (L a).P).map fun p =>
      (rowToks (uq (S a) (L a) p) (T a), ([(1, 1, 0)] : List MTok)) :=
    list_map (list_range.comp hP) (Primrec.pair (pr_rowToks (pr_uq (hS.comp fst) (hL.comp fst) snd) (hT.comp fst))
      (const _)).to₂
  have f3 : Primrec fun a => transIds (wdim (R a) ((R a).decoders.getD (t a).2.2.1 default).2.2.1) (L a).P
      (uq (S a) (L a)) ((R a).unitSlots (wdim (R a) ((R a).decoders.getD (t a).2.2.1 default).2.2.1)) (T a)
      ((R a).decoders.getD (t a).2.2.1 default).2.2.2 := by
    have Dd := (list_getD default).comp (pr_decoders hR) (fst.comp (snd.comp (snd.comp ht)))
    have dz := pr_wdim hR (fst.comp (snd.comp (snd.comp Dd)))
    exact pr_transIds dz hP (pr_uq₂ hS hL) (pr_unitSlots (hR.comp fst) (dz.comp fst) snd).to₂ hT
      (snd.comp (snd.comp (snd.comp Dd)))
  have f2 : Primrec fun a => (List.range ((R a).dim (t a).2.2.1)).flatMap fun x => (List.range (L a).P).flatMap fun l =>
      (List.range ((R a).dim (t a).2.2.1)).flatMap fun c => (List.range (L a).P).map fun p =>
        (entUV ((R a).unitSlots ((R a).dim (t a).2.2.1 * (L a).P * (R a).dim (t a).2.2.1)) (uq (S a) (L a))
            (slotTok (T a)) (x * (L a).P * (R a).dim (t a).2.2.1 + l * (R a).dim (t a).2.2.1 + c) p,
          entUV ((R a).unitSlots ((R a).dim (t a).2.2.1 * (L a).P)) ((R a).unitSlots ((L a).P * (R a).dim (t a).2.2.1))
            (slotTok ((R a).slot (t a).2.1 ((t a).2.2.1, (t a).2.2.2))) (x * (L a).P + p) (l * (R a).dim (t a).2.2.1 + c)) := by
    have a4 : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
    have d4 := pr_rdim (hR.comp a4) (fst.comp (snd.comp (snd.comp (ht.comp a4))))
    have P4 := hP.comp a4
    have hx : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
    have hl : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
    have hc : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
    have hp := (snd : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.2)
    have us : ∀ {k : (((α × ℕ) × ℕ) × ℕ) × ℕ → ℕ}, Primrec k →
        Primrec₂ fun (z : (((α × ℕ) × ℕ) × ℕ) × ℕ) (i : ℕ) => (R z.1.1.1.1).unitSlots (k z) i :=
      fun hk => (pr_unitSlots (hR.comp (a4.comp fst)) (hk.comp fst) snd).to₂
    have inner := Primrec.pair
      (pr_entUV (us (nat_mul.comp (nat_mul.comp d4 P4) d4)) (pr_uq₂ (hS.comp a4) (hL.comp a4)) (pr_slotTok (hT.comp a4))
        (nat_add.comp (nat_add.comp (nat_mul.comp (nat_mul.comp hx P4) d4) (nat_mul.comp hl d4)) hc) hp)
      (pr_entUV (us (nat_mul.comp d4 P4)) (us (nat_mul.comp P4 d4))
        (pr_slotTok (pr_rslot (hR.comp a4) (fst.comp (snd.comp (ht.comp a4)))
          (Primrec.pair (fst.comp (snd.comp (snd.comp (ht.comp a4)))) (snd.comp (snd.comp (snd.comp (ht.comp a4)))))))
        (nat_add.comp (nat_mul.comp hx P4) hp) (nat_add.comp (nat_mul.comp hl d4) hc))
    have d0 := pr_rdim hR (fst.comp (snd.comp (snd.comp ht)))
    exact list_flatMap (list_range.comp d0) (list_flatMap (list_range.comp (hP.comp fst))
      (list_flatMap (list_range.comp (d0.comp (fst.comp fst))) (list_map (list_range.comp (hP.comp (fst.comp (fst.comp fst))))
        inner.to₂).to₂).to₂).to₂
  exact (Primrec.ite (Primrec.eq.comp f (const 0)) f0 (Primrec.ite (Primrec.eq.comp f (const 1)) f1
    (Primrec.ite (Primrec.eq.comp f (const 2)) f2 (Primrec.ite (Primrec.eq.comp f (const 3)) f3 f4)))).of_eq
    fun a => (pcTensorIds_eq _ _ _ _ _).symm

end Gen

section Gen2

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {R : α → EvenRoles} {Q : α → PRoles}

/-- `tagSize` is primitive recursive in its arguments. -/
theorem pr_tagSize (hL : Primrec L) (hR : Primrec R) {t : α → PTag} (ht : Primrec t) :
    Primrec fun a => tagSize (L a) (R a) (t a) := by
  have f := fst.comp ht
  have hP := pr_P hL
  have d := pr_rdim hR (fst.comp (snd.comp (snd.comp ht)))
  have dz := pr_wdim hR (fst.comp (snd.comp (snd.comp ((list_getD default).comp (pr_decoders hR)
    (fst.comp (snd.comp (snd.comp ht)))))))
  exact (Primrec.ite (Primrec.eq.comp f (const 0)) (Primrec.pair (nat_mul.comp hP hP) hP)
    (Primrec.ite (Primrec.eq.comp f (const 1)) (Primrec.pair (const 1) hP)
    (Primrec.ite (Primrec.eq.comp f (const 2)) (Primrec.pair (nat_mul.comp (nat_mul.comp d hP) d) hP)
    (Primrec.ite (Primrec.eq.comp f (const 3)) (Primrec.pair dz hP) (Primrec.pair hP (const 1)))))).of_eq
    fun a => (tagSize_eq _ _ _).symm

/-- `tagIdx` is primitive recursive in its arguments. -/
theorem pr_tagIdx (hR : Primrec R) {t : α → PTag} (ht : Primrec t) : Primrec fun a => tagIdx (R a) (t a) := by
  have f := fst.comp ht
  have x := fst.comp (snd.comp (snd.comp ht))
  exact (Primrec.ite (Primrec.eq.comp f (const 2)) (nat_lt.decide.comp x (list_length.comp (pr_letters hR)))
    (Primrec.ite (Primrec.eq.comp f (const 3)) (Primrec.and.comp (nat_lt.decide.comp x (list_length.comp (pr_decoders hR)))
      (Primrec.eq.decide.comp (fst.comp (snd.comp ((list_getD default).comp (pr_decoders hR) x))) (fst.comp (snd.comp ht))))
      (nat_le.decide.comp f (const 4)))).of_eq fun a => (tagIdx_eq _ _).symm

/-- `tagUnits` is primitive recursive in its arguments. -/
theorem pr_tagUnits (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) {t : α → PTag} (ht : Primrec t) :
    Primrec fun a => tagUnits (S a) (L a) (R a) (t a) := by
  have f := fst.comp ht
  have hP := pr_P hL
  have d := pr_rdim hR (fst.comp (snd.comp (snd.comp ht)))
  have dz := pr_wdim hR (fst.comp (snd.comp (snd.comp ((list_getD default).comp (pr_decoders hR)
    (fst.comp (snd.comp (snd.comp ht)))))))
  have allU : ∀ {n : α → ℕ}, Primrec n → Primrec fun a => (List.range (n a)).all fun k =>
      unitSlotB (S a) ((R a).unitSlots (n a) k) (n a) k := fun hn =>
    primrec_all (list_range.comp hn) (pr_unitSlotB (hS.comp fst) (pr_unitSlots (hR.comp fst) (hn.comp fst) snd)
      (hn.comp fst) snd).to₂
  have allN : Primrec fun a => [(R a).dim (t a).2.2.1 * (L a).P * (R a).dim (t a).2.2.1, (R a).dim (t a).2.2.1 * (L a).P,
      (L a).P * (R a).dim (t a).2.2.1].all fun n => (List.range n).all fun k => unitSlotB (S a) ((R a).unitSlots n k) n k :=
    primrec_all (pr_cons (nat_mul.comp (nat_mul.comp d hP) d) (pr_cons (nat_mul.comp d hP) (pr_cons (nat_mul.comp hP d)
      pr_nil))) (primrec_all (list_range.comp snd) (pr_unitSlotB (hS.comp (fst.comp fst))
        (pr_unitSlots (hR.comp (fst.comp fst)) (snd.comp fst) snd) (snd.comp fst) snd).to₂).to₂
  exact (Primrec.ite (Primrec.eq.comp f (const 2)) allN (Primrec.ite (Primrec.eq.comp f (const 3)) (allU dz)
    (const true))).of_eq fun a => (tagUnits_eq _ _ _ _).symm

/-- `pcIds` is primitive recursive in its arguments. -/
theorem pr_pcIds (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hQ : Primrec Q) :
    Primrec fun a => pcIds (S a) (L a) (R a) (Q a) :=
  (list_map (list_flatMap (list_range.comp (list_length.comp (pr_pieces hL)))
    (pr_pcTensorIds (hS.comp fst) (hL.comp fst) (hR.comp fst)
      (pr_pslot ((list_getD default).comp (pr_pieces (hL.comp fst)) snd)) (pr_ptag (hQ.comp fst) snd)).to₂)
    (Primrec.pair (fst.comp snd) (list_append.comp (snd.comp snd) (const ([(4,0,0)] : List MTok)))).to₂).of_eq
    fun _ => rfl

/-- `pcOK` is primitive recursive in its arguments. -/
theorem pr_pcOK (hS : Primrec S) (hL : Primrec L) (hR : Primrec R) (hQ : Primrec Q) :
    Primrec fun a => pcOK (S a) (L a) (R a) (Q a) := by
  have nlet := list_length.comp (pr_letters hR)
  have npc := list_length.comp (pr_pieces hL)
  have tags := snd.comp (snd.comp hQ)
  have remOK : Primrec fun a => (List.range (R a).letters.length).all fun x => [false, true].all fun b =>
      decide ((Q a).rem (x, b) < (S a).nrem) && decide ((S a).dim ((Q a).rem (x, b)) = (R a).dim x) := by
    have rr : Primrec fun z : (α × ℕ) × Bool => (Q z.1.1).rem (z.1.2, z.2) :=
      pr_prem (hQ.comp (fst.comp fst)) (Primrec.pair (snd.comp fst) snd)
    exact primrec_all (list_range.comp nlet) (primrec_all (const [false, true]) (Primrec.and.comp
      (nat_lt.decide.comp rr (pr_nrem (hS.comp (fst.comp fst))))
      (Primrec.eq.decide.comp (pr_dim (hS.comp (fst.comp fst)) rr) (pr_rdim (hR.comp (fst.comp fst)) (snd.comp fst)))).to₂).to₂
  have perPiece : Primrec fun z : α × ℕ =>
      decide ((((L z.1).pieces.getD z.2 default).1, ((L z.1).pieces.getD z.2 default).2.1) =
        pieceShape (L z.1) (R z.1) (Q z.1) ((Q z.1).tag z.2)) &&
      tagIdx (R z.1) ((Q z.1).tag z.2) && tagUnits (S z.1) (L z.1) (R z.1) ((Q z.1).tag z.2) &&
      slotSizeB (S z.1) (pslot ((L z.1).pieces.getD z.2 default)) (tagSize (L z.1) (R z.1) ((Q z.1).tag z.2)).1
        (tagSize (L z.1) (R z.1) ((Q z.1).tag z.2)).2 := by
    have pc := (list_getD default).comp (pr_pieces (hL.comp fst)) snd
    have tg := pr_ptag (hQ.comp fst) snd
    have sz := pr_tagSize (hL.comp fst) (hR.comp fst) tg
    exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.pair (fst.comp pc) (fst.comp (snd.comp pc)))
        (pr_pieceShape (hL.comp fst) (hR.comp fst) (hQ.comp fst) tg))
      (pr_tagIdx (hR.comp fst) tg)) (pr_tagUnits (hS.comp fst) (hL.comp fst) (hR.comp fst) tg))
      (pr_slotSizeB (hS.comp fst) (pr_pslot pc) (fst.comp sz) (snd.comp sz))
  have covCopy : Primrec fun a => [false, true].all fun sh => [0, 1, 4].all fun f =>
      (Q a).2.2.any fun t => decide (t.1 = f) && decide (t.2.1 = sh) :=
    primrec_all (const [false, true]) (primrec_all (const [0, 1, 4]) (primrec_any (tags.comp (fst.comp fst))
      (Primrec.and.comp (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst))
        (Primrec.eq.decide.comp (fst.comp (snd.comp snd)) (snd.comp (fst.comp fst)))).to₂).to₂).to₂
  have covStrip : Primrec fun a => [false, true].all fun sh => (List.range (R a).letters.length).all fun x =>
      [false, true].all fun b => (Q a).2.2.any fun t => decide (t = (2, sh, x, b)) :=
    primrec_all (const [false, true]) (primrec_all (list_range.comp (nlet.comp fst)) (primrec_all (const [false, true])
      (primrec_any (tags.comp (fst.comp (fst.comp fst))) (Primrec.eq.decide.comp snd
        (Primrec.pair (const 2) (Primrec.pair (snd.comp (fst.comp (fst.comp fst)))
          (Primrec.pair (snd.comp (fst.comp fst)) (snd.comp fst))))).to₂).to₂).to₂).to₂
  have covDec : Primrec fun a => (List.range (R a).decoders.length).all fun j =>
      (Q a).2.2.any fun t => decide (t = (3, ((R a).decoders.getD j default).2.1, j, false)) :=
    primrec_all (list_range.comp (list_length.comp (pr_decoders hR))) (primrec_any (tags.comp fst)
      (Primrec.eq.decide.comp snd (Primrec.pair (const 3) (Primrec.pair
        (fst.comp (snd.comp ((list_getD default).comp (pr_decoders (hR.comp (fst.comp fst))) (snd.comp fst))))
        (Primrec.pair (snd.comp fst) (const false))))).to₂).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (pr_rolesOK hR hS hL) (nat_lt.decide.comp (fst.comp hQ) (list_length.comp (pr_kinds hL))))
    (Primrec.eq.decide.comp (pr_kd hL (fst.comp hQ)) (pr_P hL)))
    (Primrec.eq.decide.comp (list_length.comp (fst.comp (snd.comp hQ))) nlet)) remOK)
    (Primrec.eq.decide.comp (list_length.comp tags) npc))
    (primrec_all (list_range.comp npc) perPiece.to₂)) covCopy) covStrip) covDec).of_eq fun _ => rfl

end Gen2

/-- **The identities of the pieces are primitive recursive.** -/
theorem pcOf_primrec : Primrec fun x : Shape × EvenLayout => pcOf default none x.1 x.2 := by
  have hR := rolesOf_primrec.comp (fst : Primrec fun x : Shape × EvenLayout => x.1)
  have hQ := pRolesOf_primrec.comp (fst : Primrec fun x : Shape × EvenLayout => x.1)
  exact (Primrec.ite (Primrec.eq.comp (pr_pcOK fst snd hR hQ) (const true)) (pr_pcIds fst snd hR hQ)
    (const [badId])).of_eq fun _ => rfl

/-- **The further identities of an even certificate with the pieces.** -/
def moreP (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreV c cc s lay ++ pcOf c cc s lay

/-- **The further identities with the pieces are computable.** -/
theorem moreP_computable :
    Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => moreP x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => pcOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (pcOf_primrec.to_comp.comp (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.list_append.comp moreV_computable h2).of_eq fun _ => rfl

/-- **Passing `moreP` passes `moreV`**: every earlier law holds at a certificate passing `moreP`. -/
theorem evenValid_moreV_of_moreP {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : evenValid moreP c cc s = true) : evenValid moreV c cc s = true :=
  evenValid_mono (fun _ _ _ _ _ he => List.mem_append_left _ he) hv

/-- **The laws of the pieces** at a passing certificate with the identities `moreP`. -/
theorem pcLaws_of_moreP {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : evenValid moreP c cc s = true) (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    PcLaws s (layOf s) (rolesOf s) (pRolesOf s) A :=
  pcLaws_of_extra (fun _ _ _ _ _ he => List.mem_append_right _ he) hv hl hex

end SymPlGH.Decision.Even.Cert
