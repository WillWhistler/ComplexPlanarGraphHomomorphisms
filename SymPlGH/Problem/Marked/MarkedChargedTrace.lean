module

public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions
public import SymPlGH.Problem.Marked.MarkedRectangularPartialTrace
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Charged caps and traces of marked operators

Two adjacent same-shore ports whose currents cancel are closed by
the COPY cap; every other port keeps its marked current. On a
rectangular operator, a trailing word carrying the same currents at
input and output is traced out. Its two occurrences carry opposite
gadget currents, which cancel at each cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical BigOperators

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem rotate_append_charged {S : Type} (first : Fin a → S) (second : Fin b → S) :
    Fin.append first second ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm =
      Fin.append second first := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.castAdd a j) = Fin.natAdd a j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j a).symm
    simp only [Function.comp_apply,pos,Fin.append_right,Fin.append_left]
  · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.natAdd b j) = Fin.castAdd b j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm
    simp only [Function.comp_apply,pos,Fin.append_left,Fin.append_right]

/-- Close the two adjacent initial ports of a same-shore word whose
currents cancel. The remaining ports keep their marked currents. -/
theorem exists_chargedMarkedCapInitial
    (side : Bool) {word : Fin b → Bool}
    (G : ResidueBoundaryGadget R (Fin.append (fun _ : Fin 2 => side) word))
    (cancel : R.CurrentNeutral side (G.portCurrent (Fin.castAdd b 0) + G.portCurrent (Fin.castAdd b 1))) :
    ∃ Q : ResidueBoundaryGadget R word, (∀ i, Q.portCurrent i = G.portCurrent (Fin.natAdd 2 i)) ∧
      Q.tensor = capInitialTensor G.tensor := by
  let tags := rotate_append_charged (fun _ : Fin 2 => side) word
  let H : ResidueBoundaryGadget R (Fin.append word (fun _ : Fin 2 => side)) := tags ▸ G.rotateMarkedBoundary
  have current (i : Fin (b+2)) :
      H.portCurrent i = G.portCurrent ((finAddFlip : Fin (2+b) ≃ Fin (b+2)).symm i) := by
    dsimp only [H]
    rw [castMarkedWord_current,G.rotateMarkedBoundary_current]
  have tailPos (j : Fin 2) : (finAddFlip : Fin (2+b) ≃ Fin (b+2)).symm (Fin.natAdd b j) = Fin.castAdd b j :=
    (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm
  have keptPos (i : Fin b) : (finAddFlip : Fin (2+b) ≃ Fin (b+2)).symm (Fin.castAdd 2 i) = Fin.natAdd 2 i :=
    (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i 2).symm
  have tail_tag (j : Fin 2) : (Fin.append word (fun _ : Fin 2 => side)) (Fin.natAdd b j) = side :=
    Fin.append_right _ _ j
  have law : H.CopyGatherNeutral side := by
    apply H.copyGatherNeutral_of_portCurrentSum side
    rw [Fin.sum_univ_two,current,current,tailPos,tailPos]
    exact cancel
  let C := H.closeMarkedCopy side tail_tag law
  have prefixWord : Fin.append word (fun _ : Fin 2 => side) ∘ Fin.castAdd 2 = word :=
    funext (Fin.append_left _ _)
  refine ⟨prefixWord ▸ C,?_,?_⟩
  · intro i
    rw [castMarkedWord_current]
    change (H.closeMarkedCopy side tail_tag law).portCurrent i = _
    rw [H.closeMarkedCopy_keptCurrent,current,keptPos]
  · funext pins
    rw [castMarkedWord_tensor]
    change (H.closeMarkedCopy side tail_tag law).tensor pins = _
    rw [H.closeMarkedCopy_tensor]
    apply Finset.sum_congr rfl
    intro colour _
    dsimp only [H]
    rw [castMarkedWord_tensor,G.rotateMarkedBoundary_tensor]
    congr 1
    funext i
    exact congrFun (rotate_append_charged (fun _ : Fin 2 => colour) pins) (finAddFlip i) |>.symm.trans
      (by simp only [Function.comp_apply,Equiv.symm_apply_apply])

private theorem wrap_as_append_charged {S : Type} (xs : Fin n → S) (x y : S) :
    Fin.cons x (Fin.snoc xs y) = Fin.append (Fin.cons x xs) (fun _ : Fin 1 => y) :=
  (Fin.cons_snoc_eq_snoc_cons x xs y).trans (Fin.append_right_eq_snoc _ (fun _ : Fin 1 => y)).symm

private theorem wrap_first_two_charged {S : Type} (xs : Fin n → S) (c : S) :
    Fin.append (fun _ : Fin 1 => c) (Fin.cons c xs) ∘
      Fin.cast (by omega : 2+n = 1+(n+1)) =
      Fin.append (fun _ : Fin 2 => c) xs := by
  calc
    _ = Fin.append (fun _ : Fin 1 => c) (Fin.append (fun _ : Fin 1 => c) xs) ∘
        Fin.cast (Nat.add_assoc 1 1 n) := by
      rw [Fin.cons_eq_append, Fin.append_cast_right]
      have one : Fin.cons c Fin.elim0 = (fun _ : Fin 1 => c) := by
        funext i
        fin_cases i
        rfl
      rw [one]
      funext i
      simp only [Function.comp_apply, Fin.cast_cast]
    _ = Fin.append (Fin.append (fun _ : Fin 1 => c) (fun _ : Fin 1 => c)) xs :=
      (Fin.append_assoc (fun _ : Fin 1 => c) (fun _ : Fin 1 => c) xs).symm
    _ = _ := by
      congr 1
      funext j
      fin_cases j <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Close the two endpoints of a cyclic word across the cut when
their currents cancel. Every port of the middle word keeps its
marked current. -/
theorem exists_chargedMarkedWrapTrace
    (side : Bool) {tags : Fin n → Bool}
    (G : ResidueBoundaryGadget R (Fin.cons side (Fin.snoc tags side)))
    (cancel : R.CurrentNeutral side (G.portCurrent 0 + G.portCurrent (Fin.last (n+1)))) :
    ∃ T : ResidueBoundaryGadget R tags,
      (∀ i, T.portCurrent i = G.portCurrent i.castSucc.succ) ∧
      ∀ pins, T.tensor pins = ∑ c : Fin l ⊕ Fin r, G.tensor (Fin.cons c (Fin.snoc pins c)) := by
  let G' : ResidueBoundaryGadget R (Fin.append (Fin.cons side tags) (fun _ : Fin 1 => side)) :=
    (wrap_as_append_charged tags side side) ▸ G
  have gCur (i : Fin (n+1+1)) : G'.portCurrent i = G.portCurrent i := castMarkedWord_current _ _ _
  let H : ResidueBoundaryGadget R (Fin.append (fun _ : Fin 1 => side) (Fin.cons side tags)) :=
    rotate_append_charged (Fin.cons side tags) (fun _ : Fin 1 => side) ▸ G'.rotateMarkedBoundary
  have hCur (i : Fin (1+(n+1))) :
      H.portCurrent i = G'.portCurrent ((finAddFlip : Fin ((n+1)+1) ≃ Fin (1+(n+1))).symm i) := by
    dsimp only [H]
    rw [castMarkedWord_current,G'.rotateMarkedBoundary_current]
  have hTensor (x : Fin (n+1) → Fin l ⊕ Fin r) (y : Fin 1 → Fin l ⊕ Fin r) :
      H.tensor (Fin.append y x) = G'.tensor (Fin.append x y) := by
    dsimp only [H]
    rw [castMarkedWord_tensor,G'.rotateMarkedBoundary_tensor]
    congr 1
    funext i
    exact (congrFun (rotate_append_charged x y) (finAddFlip i)).symm.trans
      (by simp only [Function.comp_apply,Equiv.symm_apply_apply])
  let e : 2+n = 1+(n+1) := by omega
  let E : ResidueBoundaryGadget R (Fin.append (fun _ : Fin 2 => side) tags) :=
    (wrap_first_two_charged tags side) ▸ H.castMarkedBoundary e
  have eCur (i : Fin (2+n)) : E.portCurrent i = H.portCurrent (Fin.cast e i) := by
    dsimp only [E]
    rw [castMarkedWord_current,castMarkedBoundary_current]
  have flipVal (i : Fin (1+(n+1))) :
      ((finAddFlip : Fin ((n+1)+1) ≃ Fin (1+(n+1))).symm i).val =
        if i.val < 1 then n+1 else i.val - 1 := by
    obtain ⟨j,rfl⟩ := finAddFlip.surjective i
    rw [Equiv.symm_apply_apply]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [finAddFlip_apply_castAdd]
      simp only [Fin.val_natAdd,Fin.val_castAdd]
      split_ifs <;> omega
    · rw [finAddFlip_apply_natAdd]
      simp only [Fin.val_natAdd,Fin.val_castAdd]
      have := k.isLt
      rw [ite_eq_left (by omega)]
      omega
  have cur (i : Fin (2+n)) (k : Fin (n+2))
      (hk : k.val = if i.val < 1 then n+1 else i.val - 1) :
      E.portCurrent i = G.portCurrent k := by
    rw [eCur,hCur,gCur]
    congr 1
    apply Fin.ext
    rw [flipVal,hk]
    simp
  have cancelE : R.CurrentNeutral side (E.portCurrent (Fin.castAdd n 0) + E.portCurrent (Fin.castAdd n 1)) := by
    rw [cur _ (Fin.last (n+1)) (by simp),cur _ 0 (by simp),add_comm]
    exact cancel
  obtain ⟨T, tCur, closed⟩ := exists_chargedMarkedCapInitial side E cancelE
  refine ⟨T,?_,?_⟩
  · intro i
    rw [tCur,cur _ i.castSucc.succ (by simp; omega)]
  · intro pins
    rw [closed, capInitialTensor]
    apply Finset.sum_congr rfl
    intro c _
    simp only [E, castMarkedWord_tensor, castMarkedBoundary_tensor]
    have split : Fin.append (fun _ : Fin 2 => c) pins ∘ Fin.cast e.symm =
        Fin.append (fun _ : Fin 1 => c) (Fin.cons c pins) := by
      funext i
      have h := congrFun (wrap_first_two_charged pins c) (Fin.cast e.symm i)
      simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using h.symm
    rw [split,hTensor]
    dsimp only [G']
    rw [castMarkedWord_tensor, ← wrap_as_append_charged]

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem snoc_comp_cast_charged {S : Type} {n m : ℕ} (h : n = m) (u : Fin m → S) (x : S) :
    Fin.snoc (u ∘ Fin.cast h) x = Fin.snoc u x ∘ Fin.cast (congrArg (·+1) h) := by
  subst m
  rfl

private theorem operatorContour_snoc_charged {S : Type} (u : Fin a → S) (v : Fin b → S) (x y : S) :
    operatorContour (Fin.snoc u x) (Fin.snoc v y) =
      (Fin.cons x (Fin.snoc (operatorContour u v) y)) ∘
        Fin.cast (by omega : (a+1)+(b+1) = (a+b)+2) := by
  simp only [operatorContour,Fin.snoc_comp_rev,Fin.append_cons,Fin.append_snoc,
    snoc_comp_cast_charged,Fin.cons_snoc_eq_snoc_cons]

/-- The outer planar trace of one site carrying the same current at
its input and its output. Every other port keeps its current. -/
theorem exists_chargedTraceLastPort {u : Fin a → Bool} {v : Fin b → Bool} (side : Bool)
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} (d : R.PortCurrent)
    (G : MarkedRectangularOperator R (Fin.snoc u side) (Fin.snoc v side) (Fin.snoc p d) (Fin.snoc q d)) :
    ∃ H : MarkedRectangularOperator R u v p q,
      ∀ y x, H.table y x = ∑ state : Fin l ⊕ Fin r, G.table (Fin.snoc y state) (Fin.snoc x state) := by
  let width : (a+b)+2 = (a+1)+(b+1) := by omega
  let T := G.gadget.castMarkedBoundary width
  have word : operatorContour (Fin.snoc u side) (Fin.snoc v side) ∘ Fin.cast width =
      Fin.cons side (Fin.snoc (operatorContour u v) side) := by
    rw [operatorContour_snoc_charged]
    funext i
    simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]
  let S := (word ▸ T : ResidueBoundaryGadget R _)
  have sCur (i : Fin ((a+b)+2)) : S.portCurrent i = G.gadget.portCurrent (Fin.cast width i) := by
    rw [show S = word ▸ T from rfl,castMarkedWord_current,castMarkedBoundary_current]
  have gIdx (i : Fin ((a+b)+2)) (k : Fin ((a+1)+(b+1))) (h : i.val = k.val) :
      S.portCurrent i = G.gadget.portCurrent k := by
    rw [sCur]
    exact congrArg _ (Fin.ext h)
  have entryLast := G.entry (Fin.last a)
  have exitLast := G.exit (Fin.last b)
  simp only [Fin.snoc_last] at entryLast exitLast
  have cancel : R.CurrentNeutral side (S.portCurrent 0 + S.portCurrent (Fin.last (a+b+1))) := by
    rw [gIdx 0 (Fin.castAdd (b+1) (Fin.last a).rev) (by simp),
      gIdx (Fin.last (a+b+1)) (Fin.natAdd (a+1) (Fin.last b)) (by simp; omega)]
    have sum := R.currentNeutral_add side entryLast exitLast
    rwa [add_add_sub_cancel] at sum
  obtain ⟨U,uCur,read⟩ := S.exists_chargedMarkedWrapTrace side cancel
  refine ⟨{ gadget := U
            entry := ?_
            exit := ?_ },?_⟩
  · intro i
    have e := G.entry i.castSucc
    simp only [Fin.snoc_castSucc] at e
    rw [uCur,gIdx _ (Fin.castAdd (b+1) i.castSucc.rev) (by simp; omega)]
    exact e
  · intro i
    have e := G.exit i.castSucc
    simp only [Fin.snoc_castSucc] at e
    rw [uCur,gIdx _ (Fin.natAdd (a+1) i.castSucc) (by simp; omega)]
    exact e
  · intro y x
    change U.tensor (operatorContour x y) = _
    rw [read]
    apply Finset.sum_congr rfl
    intro state _
    dsimp only [S,T]
    rw [castMarkedWord_tensor,castMarkedBoundary_tensor]
    exact congrArg G.gadget.tensor (operatorContour_snoc_charged x y state state).symm

private theorem append_snoc_init_charged {S : Type*} {n : ℕ} (u : Fin a → S) (w : Fin (n+1) → S) :
    Fin.append u w = Fin.snoc (Fin.append u (Fin.init w)) (w (Fin.last n)) := by
  rw [← Fin.append_snoc,Fin.snoc_init_self]

private def snocAssignmentCharged (S : Type*) (n : ℕ) : ((Fin n → S) × S) ≃ (Fin (n+1) → S) where
  toFun z := Fin.snoc z.1 z.2
  invFun z := (Fin.init z,z (Fin.last n))
  left_inv _ := by simp
  right_inv := Fin.snoc_init_self

private theorem append_noPorts_charged {S : Type*} (u : Fin a → S) (v : Fin 0 → S) : Fin.append u v = u := by
  rw [Fin.append_right_nil _ _ rfl]
  rfl

/-- The exterior trace of a whole trailing word carrying the same
currents at input and output, a sum over trailing assignments. The
retained ports keep their currents. -/
theorem exists_chargedTraceLastWord {u : Fin a → Bool} {v : Fin b → Bool} {n : ℕ}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (probe : Fin n → Bool) (d : Fin n → R.PortCurrent)
    (G : MarkedRectangularOperator R (Fin.append u probe) (Fin.append v probe)
      (Fin.append p d) (Fin.append q d)) :
    ∃ H : MarkedRectangularOperator R u v p q,
      ∀ y x, H.table y x = ∑ z : Fin n → Fin l ⊕ Fin r, G.table (Fin.append y z) (Fin.append x z) := by
  induction n with
  | zero =>
    refine ⟨G.castWordsAndCurrents (append_noPorts_charged _ _) (append_noPorts_charged _ _)
      (append_noPorts_charged _ _) (append_noPorts_charged _ _),?_⟩
    intro y x
    have onlyU (z : Fin 0 → Fin l ⊕ Fin r) : Fin.append x z = x := append_noPorts_charged _ _
    have onlyV (z : Fin 0 → Fin l ⊕ Fin r) : Fin.append y z = y := append_noPorts_charged _ _
    simp only [onlyU,onlyV,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
    rw [table_castWordsAndCurrents]
  | succ n ih =>
    let S := G.castWordsAndCurrents (append_snoc_init_charged u probe) (append_snoc_init_charged v probe)
      (append_snoc_init_charged p d) (append_snoc_init_charged q d)
    have same : S.table = G.table := table_castWordsAndCurrents _ _ _ _ _
    obtain ⟨T,one⟩ := S.exists_chargedTraceLastPort (probe (Fin.last n)) (d (Fin.last n))
    obtain ⟨H,all⟩ := ih (Fin.init probe) (Fin.init d) T
    refine ⟨H,fun y x => ?_⟩
    rw [all]
    simp_rw [one,same]
    rw [← Equiv.sum_comp (snocAssignmentCharged (Fin l ⊕ Fin r) n),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro state _
    change G.table (Fin.snoc (Fin.append y z) state) (Fin.snoc (Fin.append x z) state) =
      G.table (Fin.append y (Fin.snoc z state)) (Fin.append x (Fin.snoc z state))
    rw [Fin.append_snoc,Fin.append_snoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
