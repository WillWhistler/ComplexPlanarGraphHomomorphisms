module

public import SymPlGH.Paper.Section14RecordPlusValueSides
public import SymPlGH.Paper.Section14RecordPlusValueRot

/-!
# The value of the expansion `D⁺` (Section 14.10, 'The expansion of the closed diagram'; proof of Lemma 14.34)

"Each replacement is the definition of what it replaces, so that the value of `D⁺`, with the fixed scalars that are
taken out, is `Z(D)`." Under the laws of the kit at the expansion, every node of the expressions of a well-typed record
whose expansion is defined denotes a value of the datum, read on the expanded strings as the value of the node divided
by the product of the fixed scalars below it (`node_den`). At the content of the plane of a closed record whose fixed
scalars are taken out once, this is `Z(D) = c₊ · ι(value of D⁺)` (`closedValue_eq_cplus_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped BigOperators

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}

theorem envSome {α : Type} {f : ℕ → Option α} {i a : ℕ} {x : α} (h : (if a < i then f a else none) = some x) :
    a < i ∧ f a = some x := by
  by_cases ha : a < i
  · rw [if_pos ha] at h; exact ⟨ha, h⟩
  · rw [if_neg ha] at h; cases h

theorem NVal.ReadsN.scale_eq {V N : NVal} {s s' : ℂ} (h : V.ReadsN dimE wk s N) (e : s = s') :
    V.ReadsN dimE wk s' N := e ▸ h

/-- The product of the fixed scalars below a node. -/
def Record.scaleBelow (K : RecordKit) (r : Record) (i : ℕ) : ℂ := ((r.scalarsBelow i).map K.const).prod

theorem itemsWord_append (ws : WordProgram) (a b : List Item) :
    itemsWord ws (a ++ b) = itemsWord ws a ++ itemsWord ws b := by
  simp [itemsWord]

section Legs

variable {K' : RecordKit} {ws : WordProgram} {env : ℕ → Option (List Item × List Item)} {L : List Item × List Item}

theorem legs_apply {mm a : ℕ} (h : (ENode.apply mm a).legs K' ws env = some L) :
    ∃ la lm, env a = some la ∧ env mm = some lm ∧ itemsWord ws la.2 = itemsWord ws lm.1 := by
  unfold ENode.legs at h
  cases ha : env a with
  | none => simp [ha] at h
  | some la =>
    cases hm : env mm with
    | none => simp [ha, hm] at h
    | some lm =>
      simp only [ha, hm, Option.bind_some] at h
      split_ifs at h with hw
      exact ⟨la, lm, rfl, rfl, hw⟩

theorem legs_mcomp {a b : ℕ} (h : (ENode.mcomp a b).legs K' ws env = some L) :
    ∃ la lb, env a = some la ∧ env b = some lb ∧ itemsWord ws la.2 = itemsWord ws lb.1 := by
  unfold ENode.legs at h
  cases ha : env a with
  | none => simp [ha] at h
  | some la =>
    cases hb : env b with
    | none => simp [ha, hb] at h
    | some lb =>
      simp only [ha, hb, Option.bind_some] at h
      split_ifs at h with hw
      exact ⟨la, lb, rfl, rfl, hw⟩

theorem legs_rotate {a k : ℕ} (h : (ENode.rotate a k).legs K' ws env = some L) :
    ∃ la, env a = some la ∧ la.1 = [] := by
  unfold ENode.legs at h
  cases ha : env a with
  | none => simp [ha] at h
  | some la =>
      simp only [ha, Option.bind_some] at h
      split_ifs at h with h0
      exact ⟨la, rfl, h0⟩

theorem legs_close {a n p : ℕ} (h : (ENode.close a n p).legs K' ws env = some L) :
    ∃ la cc dd, env a = some la ∧ splitItems ws n la.2 = some cc ∧
      splitItems ws (2 * (ws.word p).length) cc.2 = some dd ∧
      itemsWord ws dd.1 = ws.word p ++ WordNode.dualWord (ws.word p) := by
  unfold ENode.legs at h
  cases ha : env a with
  | none => simp [ha] at h
  | some la =>
    cases hc : splitItems ws n la.2 with
    | none => simp [ha, hc] at h
    | some cc =>
      cases hd : splitItems ws (2 * (ws.word p).length) cc.2 with
      | none => simp [ha, hc, hd] at h
      | some dd =>
        simp only [ha, hc, hd, Option.bind_some] at h
        split_ifs at h with hw
        exact ⟨la, cc, dd, rfl, hc, hd, hw⟩

theorem legs_ident {p : ℕ} (h : (ENode.ident p).legs K' ws env = some L) :
    L = ([Item.node p false], [Item.node p false]) := by
  unfold ENode.legs at h
  exact (Option.some.inj h).symm

theorem legs_detached {t : RTree} {w : ℕ} {l : List Item} (hl : t.items = some l)
    (h : (ENode.detached t w).legs K' ws env = some L) : L.2 = dualItems l := by
  simp only [ENode.legs, hl, Option.map_some, Option.some.injEq] at h
  rw [← h]

end Legs

/-- **Every node of the expressions denotes its value.** -/
theorem node_den (H : ValueHyps Cat dimE K wk m leg r) :
    ∀ i, i < r.exprs.length → ∀ c, r.plusAt Cat leg K i = some c →
      ∃ N, CDen (Cat.plusProgram r.program) c N ∧ (nodeValue K r i).ReadsN dimE wk (r.scaleBelow K i) N := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi c hc
  have hV := nodeValue_eq K r i hi
  have hS : r.scaleBelow K i = _ := congrArg (fun l => (l.map K.const).prod) (scalarsBelow_eq r i hi)
  have hL := exprLegs_eq K r i hi
  obtain ⟨src, tgt, hLi, hws, hwt, hin⟩ := H.typed i hi
  have hNB := H.below _ (List.getElem_mem hi)
  have hmem := List.getElem_mem hi
  have hET := H.exprTyped i hi
  have hei : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
  rw [plusAt_eq Cat leg K r i hi] at hc
  have KD := H.laws.dims
  have hP := H.pieces
  rw [hLi] at hL
  replace hL := hL.symm
  generalize r.exprs[i] = e at hV hS hL hc hNB hmem hET hei
  cases e with
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨hb, hyb⟩ := envSome hy
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      obtain ⟨Nb, hdb, hrb⟩ := ih b hb (by omega) y hyb
      refine ⟨Na.tensor Nb, cden_tensor hda hdb, ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha, if_pos hb]
      refine (readsN_tensor hra hrb).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, if_pos hb, Record.scaleBelow]
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨hb, hyb⟩ := envSome hy
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      obtain ⟨Nb, hdb, hrb⟩ := ih b hb (by omega) y hyb
      refine ⟨Na.tensor Nb, cden_tensor hda hdb, ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha, if_pos hb]
      refine (readsN_tensor hra hrb).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, if_pos hb, Record.scaleBelow]
  | scalar c0 a =>
      simp only [PlusCatalogue.nodePlus] at hc
      obtain ⟨ha, hxa⟩ := envSome hc
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) c hxa
      refine ⟨Na, hda, ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha]
      refine (readsN_smul (K.const c0) hra).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, Record.scaleBelow]
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      subst hc
      have hp : p < r.program.length := hNB
      refine ⟨_, cden_cupNode hP KD.wl hp, ?_⟩
      rw [hV]
      simp only [ENode.value]
      refine (readsN_cupOf (r.program.word p)).scale_eq ?_
      rw [hS]; simp [ENode.scalars, Record.scaleBelow]
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      subst hc
      have hp : p < r.program.length := by
        have e := legs_ident hL
        simp only [Prod.mk.injEq] at e
        exact hin (Item.node p false) (by rw [e.1]; simp)
      refine ⟨_, cden_identNode hP KD.wl hp, ?_⟩
      rw [hV]
      simp only [ENode.value]
      refine (readsN_idOn (r.program.word p)).scale_eq ?_
      rw [hS]; simp [ENode.scalars, Record.scaleBelow]
  | apply mm a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨hm, hym⟩ := envSome hy
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      obtain ⟨Nm, hdm, hrm⟩ := ih mm hm (by omega) y hym
      have hcomp : (nodeValue K r a).tgt = (nodeValue K r mm).src := by
        obtain ⟨la, lm, hla, hlm, hw⟩ := legs_apply hL
        obtain ⟨-, hla⟩ := envSome (f := fun j => r.exprLegs K j) (i := i) hla
        obtain ⟨-, hlm⟩ := envSome (f := fun j => r.exprLegs K j) (i := i) hlm
        obtain ⟨sa, ta, hLa, -, hta, -⟩ := H.typed a (by omega)
        obtain ⟨sm, tm, hLm, hsm, -, -⟩ := H.typed mm (by omega)
        rw [hLa, Option.some.injEq] at hla
        rw [hLm, Option.some.injEq] at hlm
        subst hla hlm
        rw [← hta, ← hsm]; exact hw
      refine ⟨_, cden_comp hda hdm (by rw [hra.2.1, hrm.1, hcomp]) (by rw [hra.2.1]; exact hP.dfitsE KD.wl _), ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha, if_pos hm]
      rw [KD.dim]
      refine (readsN_comp hcomp hra hrm).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, if_pos hm, Record.scaleBelow]
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨hb, hyb⟩ := envSome hy
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      obtain ⟨Nb, hdb, hrb⟩ := ih b hb (by omega) y hyb
      have hcomp : (nodeValue K r a).tgt = (nodeValue K r b).src := by
        obtain ⟨la, lb, hla, hlb, hw⟩ := legs_mcomp hL
        obtain ⟨-, hla⟩ := envSome (f := fun j => r.exprLegs K j) (i := i) hla
        obtain ⟨-, hlb⟩ := envSome (f := fun j => r.exprLegs K j) (i := i) hlb
        obtain ⟨sa, ta, hLa, -, hta, -⟩ := H.typed a (by omega)
        obtain ⟨sb, tb, hLb, hsb, -, -⟩ := H.typed b (by omega)
        rw [hLa, Option.some.injEq] at hla
        rw [hLb, Option.some.injEq] at hlb
        subst hla hlb
        rw [← hta, ← hsb]; exact hw
      refine ⟨_, cden_comp hda hdb (by rw [hra.2.1, hrb.1, hcomp]) (by rw [hra.2.1]; exact hP.dfitsE KD.wl _), ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha, if_pos hb]
      rw [KD.dim]
      refine (readsN_comp hcomp hra hrb).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, if_pos hb, Record.scaleBelow]
  | fixed t s g =>
      simp only [PlusCatalogue.nodePlus] at hc
      obtain ⟨kk, hk, hd⟩ := cden_occSelAt hP H.legs i 0 hc (fun kk e => Cat.fixed_words _ _ _ kk e)
        (hP.flatW_listed _) (hP.flatW_listed _)
      refine ⟨_, hd, ?_⟩
      rw [hV]
      simp only [ENode.value]
      refine ⟨by simp [couponVal, flatW_eq KD.wl], by simp [couponVal, flatW_eq KD.wl], ?_⟩
      rw [hS]
      simpa [ENode.scalars, Record.scaleBelow] using H.laws.fixed t _ _ kk hk
  | fixedMap t s g =>
      simp only [PlusCatalogue.nodePlus] at hc
      obtain ⟨kk, hk, hd⟩ := cden_occSelAt hP H.legs i 0 hc (fun kk e => Cat.fixed_words _ _ _ kk e)
        (hP.flatW_listed _) (hP.flatW_listed _)
      refine ⟨_, hd, ?_⟩
      rw [hV]
      simp only [ENode.value]
      refine ⟨by simp [couponVal, flatW_eq KD.wl], by simp [couponVal, flatW_eq KD.wl], ?_⟩
      rw [hS]
      simpa [ENode.scalars, Record.scaleBelow] using H.laws.fixed t _ _ kk hk
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨sa, ta, hLa, hsa, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hla
      subst hla
      obtain ⟨hsplit, hlen⟩ := splitItems_spec _ n ta cc hcc
      have hin1 : ∀ it ∈ cc.1, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin2 : ∀ it ∈ cc.2, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hp : p < r.program.length := hNB
      have hVa : (nodeValue K r a).tgt = itemsWord r.program cc.1 ++ itemsWord r.program cc.2 := by
        rw [← hta, hsplit, itemsWord_append]
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      have cT := cden_tensor (cden_idItems hP KD.wl cc.1 hin1)
        (cden_tensor (cden_cupNode hP KD.wl hp) (cden_idItems hP KD.wl cc.2 hin2))
      have cC := cden_comp hda cT
        (by rw [hra.2.1, hVa]; simp [NVal.tensor, NVal.idOn, NVal.cupOf, expandW_app])
        (by rw [hra.2.1]; exact hP.dfitsE KD.wl _)
      refine ⟨_, cC, ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha]
      rw [← hlen]
      have eq := insertOut_eqOn (wholeDim dimE wk) (NVal.cupOf (r.program.word p)) (nodeValue K r a)
        (itemsWord r.program cc.1) (itemsWord r.program cc.2) rfl hVa
      have rd := readsN_comp (by rw [hVa]; simp [NVal.tensor, NVal.idOn, NVal.cupOf]) hra
        (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk) (itemsWord r.program cc.1))
          (readsN_tensor (readsN_cupOf (dimE := dimE) (wk := wk) (r.program.word p))
            (readsN_idOn (dimE := dimE) (wk := wk) (itemsWord r.program cc.2))))
      refine (rd.of_eqOn eq).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, Record.scaleBelow]
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨sa, ta, hLa, hsa, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hla
      subst hla
      have hs0 : (nodeValue K r a).src = [] := by
        obtain ⟨la', hla', h0⟩ := legs_rotate hL
        obtain ⟨-, hla'⟩ := envSome (f := fun j => r.exprLegs K j) (i := i) hla'
        rw [hLa, Option.some.injEq] at hla'
        subst hla'
        have h0' : sa = [] := h0
        rw [← hsa, h0']; rfl
      obtain ⟨hsplit, hlen⟩ := splitItems_spec _ n ta cc hcc
      have hin1 : ∀ it ∈ cc.1, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin2 : ∀ it ∈ cc.2, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin21 : ∀ it ∈ cc.2 ++ cc.1, it.InProgram r.program := by
        intro it h; rcases List.mem_append.mp h with h | h
        · exact hin2 it h
        · exact hin1 it h
      have hVa : (nodeValue K r a).tgt = (itemsWord r.program cc.1) ++ (itemsWord r.program cc.2) := by rw [← hta, hsplit, itemsWord_append]
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      have hNs : Na.src = [] := by rw [hra.1, hs0]; rfl
      have c5 := cden_idItems hP KD.wl (cc.2 ++ cc.1) hin21
      rw [itemsWord_append] at c5
      have hports : Cat.ports r.program cc.2 ++ Cat.ports r.program cc.1 = Cat.ports r.program (cc.2 ++ cc.1) := by
        simp [PlusCatalogue.ports]
      have cin := cden_comp (dimE := dimE)
        (cden_tensor (cden_idItemsDual hP KD.wl cc.1 hin1) (cden_tensor hda (cden_idItems hP KD.wl cc.1 hin1)))
        (cden_tensor (cden_capItems hP KD.wl cc.1 hin1) c5)
        (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hra.2.1, hVa, expandW_app, expandW_dual])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, hra.2.1, hP.listedE KD.wl]))
      have cC := cden_comp (dimE := dimE) (cden_cupItemsDual hP KD.wl cc.1 hin1) cin
        (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hNs, expandW_dual, dualWord_dualWord])
        (hP.dfits (by simp [NVal.cupOf, hP.listedE KD.wl]))
      refine ⟨_, by rw [hports]; exact cC, ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha]
      rw [← hlen]
      have eq := rotateOut_eqOn (wholeDim dimE wk) (nodeValue K r a) (itemsWord r.program cc.1) (itemsWord r.program cc.2) hs0 hVa
      have rd := readsN_comp (by simp [NVal.cupOf, NVal.comp, NVal.tensor, NVal.idOn, hs0, dualWord_dualWord])
        (readsN_cupOf (dimE := dimE) (wk := wk) (WordNode.dualWord (itemsWord r.program cc.1)))
        (readsN_comp (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hVa])
          (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk) (WordNode.dualWord (itemsWord r.program cc.1)))
            (readsN_tensor hra (readsN_idOn (dimE := dimE) (wk := wk) (itemsWord r.program cc.1))))
          (readsN_tensor (readsN_capOf (dimE := dimE) (wk := wk) (itemsWord r.program cc.1))
            (readsN_idOn (dimE := dimE) (wk := wk) ((itemsWord r.program cc.2) ++ (itemsWord r.program cc.1)))))
      refine (rd.of_eqOn eq).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, Record.scaleBelow]
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨sa, ta, hLa, hsa, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hla
      subst hla
      have hwd : itemsWord r.program dd.1 = r.program.word p ++ WordNode.dualWord (r.program.word p) := by
        obtain ⟨la', cc', dd', hla', hcc', hdd', h0⟩ := legs_close hL
        obtain ⟨-, hla'⟩ := envSome (f := fun j => r.exprLegs K j) (i := i) hla'
        rw [hLa, Option.some.injEq] at hla'
        subst hla'
        rw [hcc, Option.some.injEq] at hcc'
        subst hcc'
        rw [hdd, Option.some.injEq] at hdd'
        subst hdd'
        exact h0
      obtain ⟨hsplit, hlen⟩ := splitItems_spec _ n ta cc hcc
      obtain ⟨hsplit2, -⟩ := splitItems_spec _ _ cc.2 dd hdd
      have hin1 : ∀ it ∈ cc.1, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin2 : ∀ it ∈ dd.2, it.InProgram r.program := fun it h => hina it (by rw [hsplit, hsplit2]; simp [h])
      have hp : p < r.program.length := hNB
      have hVa : (nodeValue K r a).tgt = (itemsWord r.program cc.1) ++ ((r.program.word p) ++ (WordNode.dualWord (r.program.word p) ++ (itemsWord r.program dd.2))) := by
        rw [← hta, hsplit, hsplit2, itemsWord_append, itemsWord_append, hwd]; simp
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      have cT := cden_tensor (cden_idItems hP KD.wl cc.1 hin1)
        (cden_tensor (cden_capNodeDual hP KD.wl hp) (cden_idItems hP KD.wl dd.2 hin2))
      have cC := cden_comp hda cT
        (by rw [hra.2.1, hVa]; simp [NVal.tensor, NVal.idOn, NVal.capOf, expandW_app, expandW_dual, dualWord_dualWord])
        (by rw [hra.2.1]; exact hP.dfitsE KD.wl _)
      refine ⟨_, cC, ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha]
      rw [KD.dim, ← hlen]
      have eq := closeOut_eqOn (wholeDim dimE wk) (nodeValue K r a) (itemsWord r.program cc.1) (r.program.word p) (itemsWord r.program dd.2) hVa
      have rd := readsN_comp (by rw [hVa]; simp [NVal.tensor, NVal.idOn, NVal.capOf, dualWord_dualWord]) hra
        (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk) (itemsWord r.program cc.1))
          (readsN_tensor (readsN_capOf (dimE := dimE) (wk := wk) (WordNode.dualWord (r.program.word p)))
            (readsN_idOn (dimE := dimE) (wk := wk) (itemsWord r.program dd.2))))
      refine (rd.of_eqOn eq).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, Record.scaleBelow]
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨ha, hxa⟩ := envSome hx
      obtain ⟨sa, ta, hLa, hsa, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hla
      subst hla
      obtain ⟨hsplit, hlen⟩ := splitItems_spec _ n sa cc hcc
      have hin1 : ∀ it ∈ cc.1, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin2 : ∀ it ∈ cc.2, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hVa : (nodeValue K r a).src = (itemsWord r.program cc.1) ++ (itemsWord r.program cc.2) := by rw [← hsa, hsplit, itemsWord_append]
      obtain ⟨Na, hda, hra⟩ := ih a ha (by omega) x hxa
      have cC := cden_comp (dimE := dimE)
        (cden_tensor (cden_cupItemsDual hP KD.wl cc.1 hin1) (cden_idItems hP KD.wl cc.2 hin2))
        (cden_tensor (cden_idItemsDual hP KD.wl cc.1 hin1) hda)
        (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hra.1, hVa, expandW_app, expandW_dual, dualWord_dualWord])
        (hP.dfits (by simp [NVal.tensor, NVal.cupOf, NVal.idOn, hP.listedE KD.wl]))
      refine ⟨_, cC, ?_⟩
      rw [hV]
      simp only [ENode.value, if_pos ha]
      rw [← hlen]
      have eq := bendIn_eqOn (wholeDim dimE wk) (nodeValue K r a) (itemsWord r.program cc.1) (itemsWord r.program cc.2) hVa
      have rd := readsN_comp (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hVa, dualWord_dualWord])
        (readsN_tensor (readsN_cupOf (dimE := dimE) (wk := wk) (WordNode.dualWord (itemsWord r.program cc.1)))
          (readsN_idOn (dimE := dimE) (wk := wk) (itemsWord r.program cc.2)))
        (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk) (WordNode.dualWord (itemsWord r.program cc.1))) hra)
      refine (rd.of_eqOn eq).scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos ha, Record.scaleBelow]
  | transport p w inv =>
      have hp : p < r.program.length := hNB
      simp only [PlusCatalogue.nodePlus] at hc
      obtain ⟨hsrc, hrest⟩ := H.laws.transport (r.program.word p) w inv
      have hfp : Cat.flatAddr r.program p < Cat.n1 r.program := flatAddr_lt_n1 Cat hp
      have pY : portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p, false) =
          Cat.flatW (r.program.word p) := by rw [port_flat hp]; rfl
      have lY := hP.flatW_listed (r.program.word p)
      have oY := hP.flatW_old (r.program.word p)
      rcases hw : Cat.wl (K.wire w) with _ | ⟨⟨M, b⟩, _ | ⟨x, l⟩⟩
      · simp [hw] at hc
      · cases b
        swap
        · -- the inverse at a wire of the dual current of a bank: the transport with its current legs bent
          simp only [hw] at hc
          split_ifs at hc with hcond
          obtain ⟨rfl, hin, hbk, hrt⟩ := hcond
          cases hc
          obtain ⟨hsrcB, nn, hnn, htgtB, hRB⟩ := H.laws.bent (r.program.word p) w M hin hw hbk hrt
          have hNt : (M, true) ∈ Cat.letters := hP.wl (K.wire w) (M, true) (by rw [hw]; simp)
          have hMt : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, true) ∈ Cat.letters :=
            hP.wl nn _ (by rw [hnn]; simp)
          have hNf : (M, false) ∈ Cat.letters := Cat.letters_dual _ hNt
          have hMf : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false) ∈ Cat.letters :=
            Cat.letters_dual _ hMt
          have e1 : portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program (Cat.flatAddr r.program p) false
              (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false) true, false) =
              Cat.flatW (r.program.word p) ++ [(Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false)] := by
            show (Cat.plusProgram r.program).word _ = _
            rw [Cat.word_transAddr _ _ hfp _ _ hMf, if_pos rfl, word_portNode hfp, pY]
          have e2 : portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program (Cat.flatAddr r.program p) false
              (M, false) false, false) = (M, false) :: Cat.flatW (r.program.word p) := by
            show (Cat.plusProgram r.program).word _ = _
            rw [Cat.word_transAddr _ _ hfp _ _ hNf, if_neg (by simp), word_portNode hfp, pY]
          have hs : (P.X.table Cat.transLabel (portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program
              (Cat.flatAddr r.program p) false (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false)
                true, false)) (portWordAt (Cat.plusProgram r.program)
              (Cat.transAddr r.program (Cat.flatAddr r.program p) false (M, false) false, false))).isSome := by
            rw [e1, e2]
            have := Cat.trans_some _ _ oY hbk
            rwa [hrt] at this
          have hT := cden_table (P := P) (pw := Cat.plusProgram r.program) Cat.transLabel _ _ hs
          rw [e1, e2] at hT
          have iY := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.flatAddr r.program p, false)
          rw [pY] at iY
          have rN := cden_read (P := P) (pw := Cat.plusProgram r.program) (M, false)
          have hTR := (cden_comp (dimE := dimE) hT (cden_tensor rN iY) (by simp [tableVal, NVal.tensor, NVal.idOn])
            (hP.dfits (by simp [tableVal, lY, hNf]))).of_eqOn
            (comp_reads_eqOn dimE _ _ _ (by simp [tableVal]))
            (hP.dfits (by simp [NVal.comp, tableVal, lY, hMf]))
            (hP.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, lY, hNf]))
          have leafW : ∀ a ∈ Cat.letters, portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, false) = [a] :=
            fun a ha => by simp [portWordAt, Cat.word_leafAddr _ _ ha]
          have iNt := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.leafAddr r.program (M, true), false)
          rw [leafW _ hNt] at iNt
          have iMt := cden_identity (P := P) (pw := Cat.plusProgram r.program)
            (Cat.leafAddr r.program (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, true), false)
          rw [leafW _ hMt] at iMt
          have uM := cden_cup (pw := Cat.plusProgram r.program) hP.turns
            (Cat.leafAddr r.program (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false), false)
            (hP.dfits (by rw [leafW _ hMf]; simp [hMf]))
          rw [leafW _ hMf] at uM
          have kN := cden_cap (pw := Cat.plusProgram r.program) hP.turns (Cat.leafAddr r.program (M, false), false)
            (hP.dfits (by rw [leafW _ hNf]; simp [hNf]))
          rw [leafW _ hNf] at kN
          have c23 := cden_comp (dimE := dimE) (cden_tensor iNt (cden_tensor hTR iMt))
            (cden_tensor kN (cden_tensor iY iMt))
            (by simp [NVal.tensor, NVal.idOn, NVal.capOf, tableVal, dualWord_one_letter])
            (hP.dfits (by simp [NVal.tensor, NVal.idOn, tableVal, lY, hNt, hNf, hMt]))
          have cC := cden_comp (dimE := dimE) (cden_tensor iNt (cden_tensor iY uM)) c23
            (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, tableVal, dualWord_one_letter])
            (hP.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, lY, hNt, hMf, hMt, dualWord_one_letter]))
          refine ⟨_, cC, ?_, ?_, ?_⟩
          · rw [hV]; simp only [ENode.value]
            rw [hsrcB, ← flatW_eq KD.wl]
            simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.flatW, hw]
          · rw [hV]; simp only [ENode.value]
            rw [htgtB, ← flatW_eq KD.wl, flatW_append]
            simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.flatW, hnn]
          · rw [hV, hS]
            simp only [ENode.value, ENode.scalars, Record.scaleBelow, List.map_nil, List.prod_nil]
            have hTV : Cat.transV (Cat.flatW (r.program.word p))
                (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M) =
                tableVal (P := P) Cat.transLabel
                  (Cat.flatW (r.program.word p) ++ [(Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false)])
                  ((M, false) :: Cat.flatW (r.program.word p)) := by
              simp only [PlusCatalogue.transV, hrt]
            rw [← hTV]
            exact hRB
        simp only [hw] at hc
        by_cases hbank : Cat.bank M
        swap
        · rw [if_neg hbank] at hc; cases hc
        rw [if_pos hbank] at hc
        have hMl : (M, false) ∈ Cat.letters := hP.wl (K.wire w) (M, false) (by rw [hw]; simp)
        have hlaw := hrest M hw hbank
        cases inv
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc hlaw
          subst hc
          obtain ⟨nn, hnn, htgt, hR⟩ := hlaw
          have hNl : (Cat.trW (Cat.flatW (r.program.word p)) M, false) ∈ Cat.letters :=
            hP.wl nn _ (by rw [hnn]; simp)
          have e1 : portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program (Cat.flatAddr r.program p) false
              (M, false) true, false) = Cat.flatW (r.program.word p) ++ [(M, false)] := by
            show (Cat.plusProgram r.program).word _ = _
            rw [Cat.word_transAddr _ _ hfp _ _ hMl, if_pos rfl, word_portNode hfp, pY]
          have e2 : portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program (Cat.flatAddr r.program p) false
              (Cat.trW (Cat.flatW (r.program.word p)) M, false) false, false) =
              (Cat.trW (Cat.flatW (r.program.word p)) M, false) :: Cat.flatW (r.program.word p) := by
            show (Cat.plusProgram r.program).word _ = _
            rw [Cat.word_transAddr _ _ hfp _ _ hNl, if_neg (by simp), word_portNode hfp, pY]
          have hs : (P.X.table Cat.transLabel (portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program
              (Cat.flatAddr r.program p) false (M, false) true, false)) (portWordAt (Cat.plusProgram r.program)
              (Cat.transAddr r.program (Cat.flatAddr r.program p) false
                (Cat.trW (Cat.flatW (r.program.word p)) M, false) false, false))).isSome := by
            rw [e1, e2]; exact Cat.trans_some _ M oY hbank
          have hd0 := cden_table (P := P) (pw := Cat.plusProgram r.program) Cat.transLabel _ _ hs
          rw [e1, e2] at hd0
          have iY0 := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.flatAddr r.program p, false)
          rw [pY] at iY0
          have hd := (cden_comp (dimE := dimE) hd0 (cden_tensor (cden_read (P := P) (pw := Cat.plusProgram r.program)
              (Cat.trW (Cat.flatW (r.program.word p)) M, false)) iY0) (by simp [tableVal, NVal.tensor, NVal.idOn])
            (hP.dfits (by simp [tableVal, lY, hNl]))).of_eqOn
            (comp_reads_eqOn dimE _ _ _ (by simp [tableVal]))
            (hP.dfits (by simp [NVal.comp, tableVal, lY, hMl]))
            (hP.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, lY, hNl]))
          refine ⟨_, hd, ?_, ?_, ?_⟩
          · rw [hV]; simp only [ENode.value]
            rw [hsrc, ← flatW_eq KD.wl]
            simp [tableVal, PlusCatalogue.flatW, hw]
          · rw [hV]; simp only [ENode.value]
            rw [htgt, ← flatW_eq KD.wl, flatW_append]
            simp [tableVal, PlusCatalogue.flatW, hnn]
          · rw [hV, hS]
            simp only [ENode.value, ENode.scalars, Record.scaleBelow, List.map_nil, List.prod_nil]
            exact hR
        · simp only [↓reduceIte, Option.some.injEq] at hc hlaw
          subst hc
          obtain ⟨nn, hnn, htgt, hR⟩ := hlaw
          have hNl : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false) ∈ Cat.letters :=
            hP.wl nn _ (by rw [hnn]; simp)
          have pYd : portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p, true) =
              WordNode.dualWord (Cat.flatW (r.program.word p)) := by rw [port_flat hp]; rfl
          have e1 : portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program (Cat.flatAddr r.program p) true
              (M, false) true, false) = WordNode.dualWord (Cat.flatW (r.program.word p)) ++ [(M, false)] := by
            show (Cat.plusProgram r.program).word _ = _
            rw [Cat.word_transAddr _ _ hfp _ _ hMl, if_pos rfl, word_portNode hfp, pYd]
          have e2 : portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program (Cat.flatAddr r.program p) true
              (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false) false, false) =
              (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false) ::
                WordNode.dualWord (Cat.flatW (r.program.word p)) := by
            show (Cat.plusProgram r.program).word _ = _
            rw [Cat.word_transAddr _ _ hfp _ _ hNl, if_neg (by simp), word_portNode hfp, pYd]
          have oYd : ∀ a ∈ WordNode.dualWord (Cat.flatW (r.program.word p)), a.1 ∈ Cat.oldNames := by
            intro a ha
            simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
            obtain ⟨b, hb, rfl⟩ := ha
            exact oY b hb
          have hs : (P.X.table Cat.transLabel (portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program
              (Cat.flatAddr r.program p) true (M, false) true, false)) (portWordAt (Cat.plusProgram r.program)
              (Cat.transAddr r.program (Cat.flatAddr r.program p) true
                (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false) false, false))).isSome := by
            rw [e1, e2]; exact Cat.trans_some _ M oYd hbank
          have hT0 := cden_table (P := P) (pw := Cat.plusProgram r.program) Cat.transLabel _ _ hs
          rw [e1, e2] at hT0
          have iYd := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.flatAddr r.program p, true)
          rw [pYd] at iYd
          have hT := (cden_comp (dimE := dimE) hT0 (cden_tensor (cden_read (P := P) (pw := Cat.plusProgram r.program)
              (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false)) iYd)
              (by simp [tableVal, NVal.tensor, NVal.idOn])
            (hP.dfits (by simp [tableVal, lY, hNl]))).of_eqOn
            (comp_reads_eqOn dimE _ _ _ (by simp [tableVal]))
            (hP.dfits (by simp [NVal.comp, tableVal, lY, hMl]))
            (hP.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, lY, hNl]))
          have uY := cden_cup (pw := Cat.plusProgram r.program) hP.turns (Cat.flatAddr r.program p, false)
            (hP.dfits (hP.port _))
          rw [pY] at uY
          have kY := cden_cap (pw := Cat.plusProgram r.program) hP.turns (Cat.flatAddr r.program p, false)
            (hP.dfits (hP.port _))
          rw [pY] at kY
          have iY := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.flatAddr r.program p, false)
          rw [pY] at iY
          have iM := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.leafAddr r.program (M, false), false)
          rw [show portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program (M, false), false) = [(M, false)] by
            simp [portWordAt, Cat.word_leafAddr _ _ hMl]] at iM
          have iN := cden_identity (P := P) (pw := Cat.plusProgram r.program)
            (Cat.leafAddr r.program (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false), false)
          rw [show portWordAt (Cat.plusProgram r.program)
              (Cat.leafAddr r.program (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false), false) =
              [(Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false)] by
            simp [portWordAt, Cat.word_leafAddr _ _ hNl]] at iN
          have c23 := cden_comp (dimE := dimE) (cden_tensor iY (cden_tensor hT iY)) (cden_tensor iY (cden_tensor iN kY))
            (by simp [NVal.tensor, NVal.idOn, NVal.capOf, tableVal])
            (hP.dfits (by simp [NVal.tensor, NVal.idOn, tableVal, lY, hNl]))
          have cC := cden_comp (dimE := dimE) (cden_tensor uY (cden_tensor iM iY)) c23
            (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, tableVal])
            (hP.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, lY, hMl]))
          refine ⟨_, cC, ?_, ?_, ?_⟩
          · rw [hV]; simp only [ENode.value]
            rw [hsrc, ← flatW_eq KD.wl]
            simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.flatW, hw]
          · rw [hV]; simp only [ENode.value]
            rw [htgt, ← flatW_eq KD.wl, flatW_append]
            simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.flatW, hnn]
          · rw [hV, hS]
            simp only [ENode.value, ENode.scalars, Record.scaleBelow, List.map_nil, List.prod_nil]
            exact hR
      · simp [hw] at hc
  | detached t w =>
      have hNBt : t.NodesBelow r.program.length := hNB
      obtain ⟨hsrc, hrest⟩ := H.laws.detached r.program t w
      simp only [PlusCatalogue.nodePlus, hsrc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, hl, rfl⟩ := hc
      obtain ⟨v, hv, hvs, hdv⟩ := cden_treeMap hP H.legs H.back i (Cat.side (K.wire w)) t 2 tm htm hNBt
      have hinc : (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome := by
        have h := hincl
        revert h
        unfold PlusCatalogue.occAt
        cases Cat.inclusion (Cat.side (K.wire w)) (K.wire w) <;> simp
      have hLl : tgt = dualItems l := by
        exact legs_detached hl hL
      have hinl : ∀ it ∈ dualItems l, it.InProgram r.program := by
        intro it hit
        exact hin it (by rw [hLl]; simp [hit, couponVal])
      have htgt : (K.detached t r.program w).tgt = itemsWord r.program (dualItems l) := by
        rw [← hLl, hwt, hV]; rfl
      have hR := hrest hinc l v hl (H.spells _ hmem t w rfl) htgt hv
      have hvt : v.tgt = (Cat.portWords r.program (dualItems l)).flatten := by
        rw [treeV_tgt_dual KD.wl _ t v l (H.spells _ hmem t w rfl) hv hl, ← pws_ports hP KD.wl (dualItems l) hinl, pws_eq,
          ports_map hP (dualItems l) hinl]
      have hwl := fun kk e => (Cat.inclusion_words (Cat.side (K.wire w)) (K.wire w) kk e)
      obtain ⟨ki, hki, hdi⟩ := cden_occAt hP H.legs i 0 hincl
        (fun kk e => ⟨(hwl kk e).1, by rw [(hwl kk e).2]; simp [PlusCatalogue.colourLetter, hvt, couponVal]⟩)
        (hP.wl _) (by simp)
      obtain ⟨ko, hko, hdo⟩ := cden_occAt hP H.legs i 1 hone
        (fun kk e => ⟨(Cat.eqOne_words _ kk e).1, by rw [(Cat.eqOne_words _ kk e).2, colourLetter_false]; rfl⟩)
        (by simp) (by simp)
      have iA := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.colourPort r.program (Cat.side (K.wire w)) false)
      rw [word_colourPort] at iA
      have iAd := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.colourPort r.program (Cat.side (K.wire w)) true)
      rw [word_colourPort] at iAd
      obtain ⟨kt, hkt, kA⟩ := cden_occAt hP H.legs i tm.2 htwo
        (fun kk e => ⟨by rw [(Cat.eqTwo_words _ kk e).1]; simp [PlusCatalogue.colourLetter, couponVal],
          (Cat.eqTwo_words _ kk e).2⟩) (by simp) (by simp)
      have cr := cden_crossLeft hP (Cat.side (K.wire w)) _ (ports_ok hP (dualItems l) hinl)
      rw [ports_map hP (dualItems l) hinl] at cr
      have idY := cden_idPortsV hP (Cat.ports r.program (dualItems l))
      rw [ports_map hP (dualItems l) hinl] at idY
      have hYl : Cat.Listed (Cat.portWords r.program (dualItems l)).flatten := by
        rw [← ports_map hP (dualItems l) hinl, ← pws_eq]; exact hP.pws _
      have oneTm := cden_comp (dimE := dimE) hdo hdv (by simp [couponVal, hvs, hvt]) (hP.dfits (by simp [couponVal, hvt]))
      have c34 := cden_comp (dimE := dimE) (cden_tensor iAd cr) (cden_tensor kA idY)
        (by simp [NVal.tensor, NVal.idOn, NVal.capOf, idPortsV_src, PlusCatalogue.crossLeftV, crossLeftRevV_tgt, hvt, couponVal])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.crossLeftV, crossLeftRevV_tgt, hYl, hvt, couponVal]))
      have c234 := cden_comp (dimE := dimE) (cden_tensor iAd (cden_tensor oneTm iA)) c34
        (by simp [NVal.tensor, NVal.idOn, NVal.comp, PlusCatalogue.crossLeftV, crossLeftRevV_src, hvt, couponVal])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, NVal.comp, PlusCatalogue.crossLeftV, crossLeftRevV_src, hYl, hvt, couponVal]))
      have cC := cden_comp (dimE := dimE) hdi c234
        (by simp [NVal.tensor, NVal.idOn, NVal.comp, couponVal, hvs, hvt])
        (hP.dfits (by simp [couponVal, hvt]))
      simp only [PlusCatalogue.phiV, hki, hko, hkt, optVal] at hR
      refine ⟨_, cC, ?_, ?_, ?_⟩
      · rw [hV]; simp only [ENode.value]
        rw [hsrc, ← flatW_eq KD.wl]
        simp [NVal.comp, couponVal, PlusCatalogue.flatW, hvt]
      · rw [hV]; simp only [ENode.value]
        rw [htgt, ← flatW_eq KD.wl, ← pws_ports hP KD.wl (dualItems l) hinl, pws_eq, ports_map hP (dualItems l) hinl]
        simp [NVal.comp, NVal.tensor, NVal.capOf, idPortsV_tgt, hvt, couponVal]
      · rw [hV, hS]
        simp only [ENode.value]
        simpa [ENode.scalars, Record.scaleBelow] using hR
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc
      obtain ⟨hR, hxR⟩ := envSome hxR
      obtain ⟨hL', hxL⟩ := envSome hxL
      obtain ⟨hJ, hxJ⟩ := envSome hxJ
      obtain ⟨NR, hdR, hrR⟩ := ih tR hR (by omega) xR hxR
      obtain ⟨NL, hdL, hrL⟩ := ih tL hL' (by omega) xL hxL
      obtain ⟨NJ, hdJ, hrJ⟩ := ih j hJ (by omega) xJ hxJ
      obtain ⟨⟨-, pR, -, hkR, hsdR⟩, ⟨-, pL, -, hkL, hsdL⟩⟩ := H.rots i tR tL j k hei
      have scale1 : ∀ {t p : ℕ}, t < r.exprs.length →
          (r.exprs[t]? = some (.ident p) ∨ ∃ w, r.exprs[t]? = some (.transport p w true)) →
          r.scaleBelow K t = 1 := by
        intro t p ht hsd
        unfold Record.scaleBelow
        rw [scalarsBelow_eq r t ht]
        rcases hsd with e | ⟨w, e⟩ <;> rw [List.getElem?_eq_getElem ht, Option.some.injEq] at e <;>
          rw [e] <;> simp [ENode.scalars]
      obtain ⟨wR1, -⟩ := rotSide_words H (t := tR) (by omega) hkR hsdR
      obtain ⟨-, wL2⟩ := rotSide_words H (t := tL) (by omega) hkL hsdL
      obtain ⟨sR, tR', hLR, hsR, htR, hinR⟩ := H.typed tR (by omega)
      obtain ⟨sL, tL', hLL, hsL, htL, hinL⟩ := H.typed tL (by omega)
      obtain ⟨sJ, tJ', hLJ, hsJ, htJ, hinJ⟩ := H.typed j (by omega)
      have hlR0 := hlR
      have hlL0 := hlL
      rw [hLR, Option.some.injEq] at hlR
      rw [hLL, Option.some.injEq] at hlL
      rw [hLJ, Option.some.injEq] at hlJ
      subst hlR hlL hlJ
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hET
      have wJ0 := splitItems_words _ hcJ
      simp only at wJ0
      rw [htJ] at wJ0
      have sJ0 := splitItems_spec _ _ _ _ hcJ
      simp only at sJ0
      have inJ10 : ∀ it ∈ cJ.1, it.InProgram r.program := fun it h => hinJ it (by rw [sJ0.1]; simp [h])
      have hJwR : WordNode.dualWord (itemsWord r.program cJ.1) = r.program.word pR := by
        rw [wJ0.1, t6, dualWord_dualWord, wR1]
      have hJwL : WordNode.dualWord (itemsWord r.program cJ.1) = r.program.word pL := by
        rw [wJ0.1, t6, dualWord_dualWord, ← t4, wL2]
      obtain ⟨NR, hdR, hrR⟩ := side_den H (t := tR) (by omega) hkR hsdR (scale1 (by omega) hsdR) hdR hrR hlR0
        hcR hcRt inJ10 hJwR
      obtain ⟨NL, hdL, hrL⟩ := side_den H (t := tL) (by omega) hkL hsdL (scale1 (by omega) hsdL) hdL hrL hlL0
        hc_l hcLt inJ10 hJwL
      have wJ := splitItems_words _ hcJ
      have wR := splitItems_words _ hcR
      have wL := splitItems_words _ hc_l
      have wLt := splitItems_words _ hcLt
      simp only at wJ wR wL wLt
      rw [htJ] at wJ
      rw [hsR] at wR
      rw [hsL] at wL
      rw [htL] at wLt
      have sJ' := splitItems_spec _ _ _ _ hcJ
      have sR' := splitItems_spec _ _ _ _ hcR
      have sL' := splitItems_spec _ _ _ _ hc_l
      have sLt' := splitItems_spec _ _ _ _ hcLt
      simp only at sJ' sR' sL' sLt'
      have inJ1 : ∀ it ∈ cJ.1, it.InProgram r.program := fun it h => hinJ it (by rw [sJ'.1]; simp [h])
      have inJ2 : ∀ it ∈ cJ.2, it.InProgram r.program := fun it h => hinJ it (by rw [sJ'.1]; simp [h])
      have inR1 : ∀ it ∈ cR.1, it.InProgram r.program := fun it h => hinR it (by rw [sR'.1]; simp [h])
      have inL1 : ∀ it ∈ cL.1, it.InProgram r.program := fun it h => hinL it (by rw [sL'.1]; simp [h])
      have inLt2 : ∀ it ∈ cLt.2, it.InProgram r.program := fun it h => hinL it (by rw [sLt'.1]; simp [h])
      have inJ21 : ∀ it ∈ cJ.2 ++ cJ.1, it.InProgram r.program := by
        intro it h; rcases List.mem_append.mp h with h | h
        · exact inJ2 it h
        · exact inJ1 it h
      have inRL : ∀ it ∈ cR.1 ++ cL.1, it.InProgram r.program := by
        intro it h; rcases List.mem_append.mp h with h | h
        · exact inR1 it h
        · exact inL1 it h
      have hk : ((nodeValue K r tR).tgt.take k).length = k := t2
      have hLs : (nodeValue K r tL).src = (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k) ++
          (nodeValue K r tR).tgt.take k := by
        rw [← t4, List.take_append_drop]
      have hGs : ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++ (nodeValue K r tL).src) =
          ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++
            (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k)) ++ (nodeValue K r tR).tgt.take k := by
        conv_lhs => rw [hLs]
        simp
      have hGt : (nodeValue K r tR).tgt ++ (nodeValue K r tL).tgt.drop k =
          (nodeValue K r tR).tgt.take k ++ (nodeValue K r j).src := by
        rw [← t5, ← List.append_assoc, List.take_append_drop]
      have hJt : (nodeValue K r j).tgt =
          WordNode.dualWord ((nodeValue K r tR).tgt.take k) ++ (nodeValue K r j).tgt.drop k := by
        rw [← t6, List.take_append_drop]
      -- the datum side
      have i1 := cden_idItems hP KD.wl (cR.1 ++ cL.1) inRL
      rw [itemsWord_append, wR.1, wL.1] at i1
      have u1 := cden_cupItemsDual hP KD.wl cJ.1 inJ1
      rw [wJ.1, t6, dualWord_dualWord] at u1
      have g1 := cden_idItems hP KD.wl cR.1 inR1
      rw [wR.1] at g1
      have g2 := cden_idItems hP KD.wl cLt.2 inLt2
      rw [wLt.2] at g2
      have gG := cden_comp (dimE := dimE) (cden_tensor g1 hdL) (cden_tensor hdR g2)
        (by simp [NVal.tensor, NVal.idOn, hrL.2.1, hrR.1, ← expandW_app, t1])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, hrL.2.1, hP.listedE KD.wl]))
      have pJ := cden_idItems hP KD.wl cJ.1 inJ1
      rw [wJ.1, t6] at pJ
      have qJ := cden_idItemsDual hP KD.wl cJ.1 inJ1
      rw [wJ.1, t6, dualWord_dualWord] at qJ
      have kJ := cden_capItems hP KD.wl cJ.1 inJ1
      rw [wJ.1, t6] at kJ
      have rJ := cden_idItems hP KD.wl (cJ.2 ++ cJ.1) inJ21
      rw [itemsWord_append, wJ.2, wJ.1, t6] at rJ
      have hports : Cat.ports r.program cJ.2 ++ Cat.ports r.program cJ.1 = Cat.ports r.program (cJ.2 ++ cJ.1) := by
        simp [PlusCatalogue.ports]
      have c4 := cden_tensor kJ rJ
      have c3 := cden_tensor qJ (cden_tensor hdJ pJ)
      have c34 := cden_comp (dimE := dimE) c3 c4
        (by
          simp only [NVal.tensor, NVal.idOn, NVal.capOf, hrJ.2.1]
          conv_lhs => rw [hJt]
          simp [expandW_app, expandW_dual, dualWord_dualWord])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, hrJ.2.1, hP.listedE KD.wl]))
      have c2 := cden_tensor gG pJ
      have c234 := cden_comp (dimE := dimE) c2 c34
        (by simp [NVal.tensor, NVal.idOn, NVal.comp, hrR.2.1, hrJ.1, ← expandW_app, ← expandW_dual, hGt])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, NVal.comp, hrR.2.1, hP.listedE KD.wl]))
      have c1 := cden_tensor i1 u1
      have cC := cden_comp (dimE := dimE) c1 c234
        (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hrL.1, ← expandW_app, ← expandW_dual, hGs])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hP.listedE KD.wl]))
      refine ⟨_, by rw [hports]; exact cC, ?_⟩
      -- the kit side
      have rG := readsN_comp (by simp [NVal.tensor, NVal.idOn, t1])
        (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk)
          ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k))) hrL)
        (readsN_tensor hrR (readsN_idOn (dimE := dimE) (wk := wk) ((nodeValue K r tL).tgt.drop k)))
      have rd := readsN_comp (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hGs])
        (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk)
          ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++
            (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k)))
          (readsN_cupOf (dimE := dimE) (wk := wk) ((nodeValue K r tR).tgt.take k)))
        (readsN_comp (by simp [NVal.tensor, NVal.idOn, NVal.comp, hGt])
          (readsN_tensor rG (readsN_idOn (dimE := dimE) (wk := wk)
            (WordNode.dualWord ((nodeValue K r tR).tgt.take k))))
          (readsN_comp (by
              simp only [NVal.tensor, NVal.idOn, NVal.capOf, dualWord_dualWord]
              conv_lhs => rw [hJt]
              simp)
            (readsN_tensor (readsN_idOn (dimE := dimE) (wk := wk) ((nodeValue K r tR).tgt.take k))
              (readsN_tensor hrJ (readsN_idOn (dimE := dimE) (wk := wk)
                (WordNode.dualWord ((nodeValue K r tR).tgt.take k)))))
            (readsN_tensor (readsN_capOf (dimE := dimE) (wk := wk)
                (WordNode.dualWord ((nodeValue K r tR).tgt.take k)))
              (readsN_idOn (dimE := dimE) (wk := wk)
                ((nodeValue K r j).tgt.drop k ++ WordNode.dualWord ((nodeValue K r tR).tgt.take k))))))
      have eq := rotOut_eqOn (wholeDim dimE wk)
        (NVal.comp (wholeDim dimE wk)
          (NVal.tensor (NVal.idOn ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k))) (nodeValue K r tL))
          (NVal.tensor (nodeValue K r tR) (NVal.idOn ((nodeValue K r tL).tgt.drop k)))) (nodeValue K r j)
        ((nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++
          (nodeValue K r tL).src.take ((nodeValue K r tL).src.length - k))
        ((nodeValue K r tR).tgt.take k) (nodeValue K r j).src ((nodeValue K r j).tgt.drop k)
        (by simp [NVal.comp, NVal.tensor, NVal.idOn, hGs]) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hGt]) rfl hJt
      rw [hV]
      simp only [ENode.value, if_pos hR, if_pos hL', if_pos hJ]
      rw [KD.dim]
      have hrot := rd.of_eqOn eq
      rw [hk] at hrot
      refine hrot.scale_eq ?_
      rw [hS]; simp [ENode.scalars, if_pos hR, if_pos hL', if_pos hJ, Record.scaleBelow]; ring

theorem scaleBelow_eq_cplus {root : ℕ} (hsc : r.ScalarsOnce root m) : r.scaleBelow K root = r.cplus K m := by
  unfold Record.scaleBelow Record.cplus
  rw [Finset.prod_list_map_count]
  refine Finset.prod_subset (fun c hc => Finset.mem_range.mpr (hsc.1 c (List.mem_toFinset.mp hc))) ?_ |>.trans ?_
  · intro c _ hc
    rw [List.count_eq_zero_of_not_mem (fun h => hc (List.mem_toFinset.mpr h)), pow_zero]
  · exact Finset.prod_congr rfl fun c hc => by rw [hsc.2 c (Finset.mem_range.mp hc)]

/-- **The value of the expansion `D⁺`** (Section 14.10; proof of Lemma 14.34): for a closed record whose content is a
box on the empty string, under the laws of the kit at the expansion, when the expansion of the content is defined and
the fixed scalars are taken out once, the expansion `D⁺` closes, and `Z(D) = c₊ · ι(value of D⁺)`. -/
theorem closedValue_eq_cplus_mul (H : ValueHyps Cat dimE K wk m leg r) {root : ℕ} (hcl : r.IsClosed root)
    (hroot : root < r.exprs.length) (hsrc : (nodeValue K r root).src = []) (htgt : (nodeValue K r root).tgt = [])
    (hsc : r.ScalarsOnce root m) {c : CExpr P.R.signature} (hdef : r.plusAt Cat leg K root = some c) :
    ∃ (E : OExpr P.R.signature [] []) (ps : List ℕ),
      CExpr.expandVars P.X (r.plusWithG Cat leg K).1 (r.plusWithG Cat leg K).2 = some (⟨[], [], E⟩, ps) ∧
        r.closedValue K root =
          r.cplus K m * P.ι (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E () ()) := by
  obtain ⟨N, hd, hr⟩ := node_den H root hroot c hdef
  have hNs : N.src = [] := by rw [hr.1, hsrc]; rfl
  have hNt : N.tgt = [] := by rw [hr.2.1, htgt]; rfl
  obtain ⟨E, ps, hE, hv⟩ := hd.closed hNs hNt
  have hrootN : r.rootNode = root := by simp [Record.rootNode, hcl.2.2.2]
  have hplus : (r.plusWithG Cat leg K).2 = c := by
    simp only [Record.plusWithG]
    rw [hrootN]
    show ((r.plusAt Cat leg K root)).getD _ = c
    rw [hdef]; rfl
  refine ⟨E, ps, by rw [hplus]; exact hE, ?_⟩
  unfold Record.closedValue
  rw [hr.closed hsrc htgt, hv, scaleBelow_eq_cplus hsc]

/-- **The value of `D⁺` at a given closed expansion.** -/
theorem closedValue_eq_cplus_mul' (H : ValueHyps Cat dimE K wk m leg r) {root : ℕ} (hcl : r.IsClosed root)
    (hroot : root < r.exprs.length) (hsrc : (nodeValue K r root).src = []) (htgt : (nodeValue K r root).tgt = [])
    (hsc : r.ScalarsOnce root m) {c : CExpr P.R.signature} (hdef : r.plusAt Cat leg K root = some c)
    {E : OExpr P.R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars P.X (r.plusWithG Cat leg K).1 (r.plusWithG Cat leg K).2 = some (⟨[], [], E⟩, ps)) :
    r.closedValue K root =
      r.cplus K m * P.ι (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E () ()) := by
  obtain ⟨E', ps', hE', hv⟩ := closedValue_eq_cplus_mul H hcl hroot hsrc htgt hsc hdef
  rw [h, Option.some.injEq, Prod.mk.injEq] at hE'
  obtain ⟨hE, -⟩ := hE'
  cases hE
  exact hv

end SymPlGH.Paper.Section14Record
