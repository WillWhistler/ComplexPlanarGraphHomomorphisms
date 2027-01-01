module

public import SymPlGH.Paper.Section14RecordKitFormOps

/-!
# The gathering map of a single wire (proof of Lemma 14.23, `Boxes`)

The gathering of the base vector of one bank wire `b` alone keeps the wire, with the constant `1` (`gather_one`). Its
fixed map `holdTag s b` goes from the string `[b]` to itself (`baseWordOf_hold`), sends the base vector of `b` to
itself (`KitFormOps.hold_sends`), commutes with the passages of both colours (`KitFormOps.hold_natural`) and is a map
of the system (`KitFormOps.hold_gen`). The emitted vector of an unshaded doubled leaf applies it to the base vector of
the wire that it keeps, in place of the identity on that wire, so that the source of the emitted map is a leg of a
local tensor.

Proof of Lemma 14.23 (`Boxes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The string of the base vector of a single wire. -/
theorem baseWordOf_hold (K : RecordKit) (s : Bool) (b : ℕ) : K.baseWordOf (holdR s b) (holdL s b) = [K.wire b] := by
  cases s <;> simp [RecordKit.baseWordOf, holdR, holdL]

theorem baseWordOf_none_none (K : RecordKit) : K.baseWordOf none none = [] := rfl

theorem optBank_holdR {s : Bool} {b : ℕ} (hb : bank s b) : OptBank bank true (holdR s b) := by
  cases s <;> simp [OptBank, holdR, hb]

theorem optBank_holdL {s : Bool} {b : ℕ} (hb : bank s b) : OptBank bank false (holdL s b) := by
  cases s <;> simp [OptBank, holdL, hb]

theorem optBank_none (s : Bool) : OptBank bank s none := by simp [OptBank]

/-- The base vectors of a single wire, at an index list of one letter. -/
theorem baseOf_hold_f (K : RecordKit) {s : Bool} {b : ℕ} (hs : (K.base b).src = []) (ht : (K.base b).tgt = [K.wire b])
    (m : List ℕ) (hm : m.length = 1) :
    (K.baseOf (holdR s b) (holdL s b)).f m [] = (K.base b).f m [] ∧
      ((K.baseOf (holdR s b) (holdL s b)).tensor (K.baseOf none none)).f m [] = (K.base b).f m [] := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hm
  cases s <;> simp [RecordKit.baseOf, holdR, holdL, NVal.tensor, NVal.unit, hs, ht]

/-! ## A placed cup beside a map that sends a vector to itself -/

/-- **A cup placed in the target of a map `H` that sends `β` to itself**, the composite applied to `β`, is the cup
placed beside the identity applied to `β`, at every index list. -/
theorem comp_insertOut_sends (dim : ℕ → ℕ) {β H C X : NVal} {W : Word} (hβs : β.src = []) (hβt : β.tgt = W)
    (hHs : H.src = W) (hHt : H.tgt = W) (hCs : C.src = []) (hH : SendsM dim H β β) {k : ℕ} (hk : k ≤ W.length)
    (o : List ℕ) :
    (NVal.comp dim β (NVal.comp dim (NVal.insertOut k C H) X)).f o [] =
      (NVal.comp dim β (NVal.comp dim (NVal.insertOut k C (identVal W)) X)).f o [] := by
  have e1 : (NVal.insertOut k C H).tgt = (NVal.insertOut k C (identVal W)).tgt := by
    simp [NVal.insertOut, identVal, hHt]
  by_cases hX : (NVal.insertOut k C H).tgt = X.src
  swap
  · have hX' : ¬ (NVal.insertOut k C (identVal W)).tgt = X.src := by rwa [← e1]
    simp [NVal.comp, hX, hX']
  have hX' : (NVal.insertOut k C (identVal W)).tgt = X.src := by rwa [← e1]
  have s1 : β.tgt = (NVal.comp dim (NVal.insertOut k C H) X).src := by
    simp [NVal.comp, NVal.insertOut, hβt, hHs]
  have s2 : β.tgt = (NVal.comp dim (NVal.insertOut k C (identVal W)) X).src := by
    simp [NVal.comp, NVal.insertOut, hβt, identVal]
  rw [NVal.comp_f s1, NVal.comp_f s2]
  simp only [NVal.comp, if_pos hX, if_pos hX']
  simp only [← sumOver_mul_right]
  rw [sumOver_comm, sumOver_comm (u := β.tgt)]
  rw [← e1]
  refine sumOver_congr _ _ fun l vl => ?_
  -- the letters of the map below the cup
  set l' := l.take k ++ l.drop (k + C.tgt.length) with hl'
  have tl : (NVal.insertOut k C H).tgt = W.take k ++ C.tgt ++ W.drop k := by simp [NVal.insertOut, hHt]
  rw [tl] at vl
  have lk : (W.take k).length = k := by simp; omega
  have v1 : Valid dim (W.take k) (l.take k) := by
    have := (show Valid dim (W.take k ++ (C.tgt ++ W.drop k)) l by rwa [← List.append_assoc]).take_append
    rwa [lk] at this
  have v2 : Valid dim (W.drop k) (l.drop (k + C.tgt.length)) := by
    have := vl.drop_append
    rwa [List.length_append, lk] at this
  have vl' : Valid dim W l' := by
    have := List.rel_append v1 v2
    dsimp only at this
    rw [List.take_append_drop] at this
    exact this
  have hH' := hH l' [] (by rw [hHt]; exact vl') (by rw [hβs]; exact List.Forall₂.nil)
  calc sumOver dim β.tgt (fun m => X.f o l * (NVal.insertOut k C H).f l m * β.f m [])
      = X.f o l * C.f ((l.drop k).take C.tgt.length) [] *
          sumOver dim H.src (fun m => H.f l' m * β.f m []) := by
        rw [← sumOver_mul_left, hβt, hHs]
        exact sumOver_congr _ _ fun m _ => by simp only [NVal.insertOut]; ring
    _ = X.f o l * C.f ((l.drop k).take C.tgt.length) [] * β.f l' [] := by rw [hH']
    _ = sumOver dim β.tgt (fun m => X.f o l * (NVal.insertOut k C (identVal W)).f l m * β.f m []) := by
        rw [hβt]
        have d := MagicBlocks.sumOver_delta dim W l' vl' (fun m => β.f m [])
        rw [← d, ← sumOver_mul_left]
        exact sumOver_congr _ _ fun m _ => by simp only [NVal.insertOut, identVal]; ring

/-- **The smul form**: the same with a scalar multiple of the composite. -/
theorem comp_smul_insertOut_sends (dim : ℕ → ℕ) {β H C X : NVal} {W : Word} (hβs : β.src = []) (hβt : β.tgt = W)
    (hHs : H.src = W) (hHt : H.tgt = W) (hCs : C.src = []) (hH : SendsM dim H β β) {k : ℕ} (hk : k ≤ W.length)
    (c : ℂ) (o : List ℕ) :
    (NVal.comp dim β (NVal.smul c (NVal.comp dim (NVal.insertOut k C H) X))).f o [] =
      (NVal.comp dim β (NVal.smul c (NVal.comp dim (NVal.insertOut k C (identVal W)) X))).f o [] := by
  have e : ∀ Y : NVal, (NVal.comp dim β (NVal.smul c Y)).f o [] = c * (NVal.comp dim β Y).f o [] := by
    intro Y
    by_cases h : β.tgt = Y.src
    · simp only [NVal.comp, NVal.smul, h, ite_true]
      rw [← sumOver_mul_left]
      exact sumOver_congr dim _ fun m _ => by ring
    · simp [NVal.comp, NVal.smul, h]
  rw [e, e, comp_insertOut_sends dim hβs hβt hHs hHt hCs hH hk o]

/-! ## The map beside a cup -/

/-- **Two maps that agree at the valid index lists**, composed after the same map, scaled and applied to the same
vector, agree. -/
theorem comp_smul_comp_congr (dim : ℕ → ℕ) {β P P' X : NVal} (hs : P.src = P'.src) (ht : P.tgt = P'.tgt)
    (h : ∀ l m, Valid dim P.tgt l → Valid dim P.src m → P.f l m = P'.f l m) (c : ℂ) (o i : List ℕ) :
    (NVal.comp dim β (NVal.smul c (NVal.comp dim P X))).f o i =
      (NVal.comp dim β (NVal.smul c (NVal.comp dim P' X))).f o i := by
  obtain ⟨Ps, Pt, Pf⟩ := P
  obtain ⟨Ps', Pt', Pf'⟩ := P'
  simp only at hs ht h
  subst hs ht
  simp only [NVal.comp, NVal.smul]
  split_ifs with h₁ h₂
  · refine sumOver_congr _ _ fun m vm => ?_
    congr 2
    refine sumOver_congr _ _ fun l vl => ?_
    rw [h l m vl (by rw [← h₁]; exact vm)]
  · rfl
  · rfl

/-- **A map beside a cup after it** agrees with the cup placed after its target, at the valid index lists. -/
theorem tensor_insertOut_end (dim : ℕ → ℕ) {H C : NVal} (hCs : C.src = []) (l m : List ℕ)
    (hl : Valid dim (H.tensor C).tgt l) (hm : Valid dim (H.tensor C).src m) :
    (H.tensor C).f l m = (NVal.insertOut H.tgt.length C H).f l m := by
  have ly : l.length = H.tgt.length + C.tgt.length := by
    have := valid_length hl; simpa [NVal.tensor] using this
  have lx : m.length = H.src.length := by
    have := valid_length hm; simpa [NVal.tensor, hCs] using this
  simp only [NVal.tensor, NVal.insertOut, hCs]
  rw [List.take_of_length_le (show m.length ≤ H.src.length by omega),
    List.drop_of_length_le (show m.length ≤ H.src.length by omega),
    List.take_of_length_le (show (l.drop H.tgt.length).length ≤ C.tgt.length by simp; omega),
    List.drop_of_length_le (show l.length ≤ H.tgt.length + C.tgt.length by omega), List.append_nil]
  ring

/-- **A cup beside a map** is the cup placed before its target. -/
theorem tensor_insertOut_zero {H C : NVal} (hCs : C.src = []) : C.tensor H = NVal.insertOut 0 C H := by
  simp only [NVal.tensor, NVal.insertOut, hCs, NVal.mk.injEq, List.nil_append, List.take_zero, List.drop_zero,
    true_and]
  funext o i
  simp

/-- **The hold beside a cup after it, applied to `β`**, is the cup placed after the identity, applied to `β`. -/
theorem comp_smul_tensor_end_sends (dim : ℕ → ℕ) {β H C X : NVal} {W : Word} (hβs : β.src = []) (hβt : β.tgt = W)
    (hHs : H.src = W) (hHt : H.tgt = W) (hCs : C.src = []) (hH : SendsM dim H β β) (c : ℂ) (o : List ℕ) :
    (NVal.comp dim β (NVal.smul c (NVal.comp dim (H.tensor C) X))).f o [] =
      (NVal.comp dim β (NVal.smul c (NVal.comp dim (NVal.insertOut W.length C (identVal W)) X))).f o [] := by
  rw [comp_smul_comp_congr dim (P' := NVal.insertOut H.tgt.length C H) (by simp [NVal.tensor, NVal.insertOut, hCs])
    (by simp [NVal.tensor, NVal.insertOut]) (tensor_insertOut_end dim hCs) c o [], hHt]
  exact comp_smul_insertOut_sends dim hβs hβt hHs hHt hCs hH le_rfl c o

/-- **A cup beside the hold, applied to `β`**, is the cup placed before the identity, applied to `β`. -/
theorem comp_smul_tensor_zero_sends (dim : ℕ → ℕ) {β H C X : NVal} {W : Word} (hβs : β.src = []) (hβt : β.tgt = W)
    (hHs : H.src = W) (hHt : H.tgt = W) (hCs : C.src = []) (hH : SendsM dim H β β) (c : ℂ) (o : List ℕ) :
    (NVal.comp dim β (NVal.smul c (NVal.comp dim (C.tensor H) X))).f o [] =
      (NVal.comp dim β (NVal.smul c (NVal.comp dim (NVal.insertOut 0 C (identVal W)) X))).f o [] := by
  rw [tensor_insertOut_zero hCs]
  exact comp_smul_insertOut_sends dim hβs hβt hHs hHt hCs hH (Nat.zero_le _) c o

/-- **The hold beside a cup after it, applied to `β`**, without a scalar. -/
theorem comp_tensor_end_sends (dim : ℕ → ℕ) {β H C X : NVal} {W : Word} (hβs : β.src = []) (hβt : β.tgt = W)
    (hHs : H.src = W) (hHt : H.tgt = W) (hCs : C.src = []) (hH : SendsM dim H β β) (o : List ℕ) :
    (NVal.comp dim β (NVal.comp dim (H.tensor C) X)).f o [] =
      (NVal.comp dim β (NVal.comp dim (NVal.insertOut W.length C (identVal W)) X)).f o [] := by
  have e : ∀ Y : NVal, (NVal.comp dim β (NVal.smul 1 Y)).f o [] = (NVal.comp dim β Y).f o [] := by
    intro Y; simp [NVal.comp, NVal.smul]
  have h := comp_smul_tensor_end_sends dim (X := X) hβs hβt hHs hHt hCs hH 1 o
  rwa [e, e] at h

/-- **A cup placed after the target of a natural map** is natural: it agrees with the map beside the cup. -/
theorem natural_insertOut_end {Kt : OpenKit} {H C : NVal} (hC : NaturalVal Kt C) (hH : NaturalVal Kt H)
    (hCs : C.src = []) : NaturalVal Kt (NVal.insertOut H.tgt.length C H) := by
  intro s
  have h := natural_tensor hH hC s
  have hs : (H.tensor C).src = (NVal.insertOut H.tgt.length C H).src := by
    simp [NVal.tensor, NVal.insertOut, hCs]
  have ht : (H.tensor C).tgt = (NVal.insertOut H.tgt.length C H).tgt := by
    simp [NVal.tensor, NVal.insertOut]
  rw [hs, ht] at h
  refine IsNaturalMap.congr_valid (fun y x vy vx => ?_) h
  have ly : y.length = H.tgt.length + C.tgt.length := by
    have := valid_length vy; simpa [NVal.insertOut] using this
  have lx : x.length = H.src.length := by
    have := valid_length vx; simpa [NVal.insertOut] using this
  simp only [NVal.tensor, NVal.insertOut, hCs]
  rw [List.take_of_length_le (show x.length ≤ H.src.length by omega),
    List.drop_of_length_le (show x.length ≤ H.src.length by omega),
    List.take_of_length_le (show (y.drop H.tgt.length).length ≤ C.tgt.length by simp; omega),
    List.drop_of_length_le (show y.length ≤ H.tgt.length + C.tgt.length by omega), List.append_nil]
  ring

/-- **A cup placed before the target of a natural map** is natural: it is the cup beside the map. -/
theorem natural_insertOut_zero {Kt : OpenKit} {H C : NVal} (hC : NaturalVal Kt C) (hH : NaturalVal Kt H)
    (hCs : C.src = []) : NaturalVal Kt (NVal.insertOut 0 C H) := by
  intro s
  have h := natural_tensor hC hH s
  have hs : (C.tensor H).src = (NVal.insertOut 0 C H).src := by simp [NVal.tensor, NVal.insertOut, hCs]
  have ht : (C.tensor H).tgt = (NVal.insertOut 0 C H).tgt := by simp [NVal.tensor, NVal.insertOut]
  rw [hs, ht] at h
  refine IsNaturalMap.congr_valid (fun y x _ _ => ?_) h
  simp [NVal.tensor, NVal.insertOut, hCs]

namespace KitFormOps

variable (ops : KitFormOps K Kt letters bank Gen)

/-- **The gathering map of a single wire sends its base vector to itself.** -/
theorem hold_sends {s : Bool} {b : ℕ} (hb : bank s b) :
    SendsM K.A.dim (K.fixedVal (ops.holdTag s b) [K.wire b] [K.wire b]) (K.base b) (K.base b) := by
  have g := ops.gather_sends (holdR s b) (holdL s b) none none (optBank_holdR hb) (optBank_holdL hb)
    (optBank_none true) (optBank_none false)
  obtain ⟨e1, e2, e3⟩ := ops.gather_one s b hb
  rw [e1, e2, e3, baseWordOf_hold, baseWordOf_none_none, List.append_nil] at g
  have hs := ops.base_src s b hb
  have ht := ops.base_tgt s b hb
  unfold KitFormOps.holdTag
  intro o i vo vi
  rw [hs] at vi
  cases vi
  have vs : Valid K.A.dim (K.baseOf (holdR s b) (holdL s b)).src [] := by
    cases s <;> simp [RecordKit.baseOf, holdR, holdL, NVal.tensor, NVal.unit, hs] <;> exact List.Forall₂.nil
  have g' := g o [] vo vs
  have lo : o.length = 1 := by simpa [RecordKit.fixedVal] using valid_length vo
  simp only [NVal.smul, one_mul] at g'
  rw [(baseOf_hold_f K hs ht o lo).2] at g'
  rw [← g']
  refine sumOver_congr _ _ fun m vm => ?_
  rw [(baseOf_hold_f K hs ht m (by simpa [RecordKit.fixedVal] using valid_length vm)).1]

/-- **The gathering map of a single wire commutes with the passages of both colours.** -/
theorem hold_natural {s : Bool} {b : ℕ} (hb : bank s b) :
    NaturalVal Kt (K.fixedVal (ops.holdTag s b) [K.wire b] [K.wire b]) := by
  have g := ops.gather_natural (holdR s b) (holdL s b) none none (optBank_holdR hb) (optBank_holdL hb)
    (optBank_none true) (optBank_none false)
  obtain ⟨e1, e2, -⟩ := ops.gather_one s b hb
  rw [e1, e2, baseWordOf_hold, baseWordOf_none_none, List.append_nil] at g
  exact g

/-- **The gathering map of a single wire is a map of the system.** -/
theorem hold_gen {s : Bool} {b : ℕ} (hb : bank s b) :
    Gen (K.fixedVal (ops.holdTag s b) [K.wire b] [K.wire b]) := by
  have g := ops.gather_gen (holdR s b) (holdL s b) none none (optBank_holdR hb) (optBank_holdL hb)
    (optBank_none true) (optBank_none false)
  obtain ⟨e1, e2, -⟩ := ops.gather_one s b hb
  rw [e1, e2, baseWordOf_hold, baseWordOf_none_none, List.append_nil] at g
  exact g

/-- **The gathering map of a single wire sends the fixed tensor of its base vector to itself.** -/
theorem hold_sends_fixed {s : Bool} {b : ℕ} (hb : bank s b) :
    SendsM K.A.dim (K.fixedVal (ops.holdTag s b) [K.wire b] [K.wire b]) (K.fixedVal (ops.baseTag b) [] [K.wire b])
      (K.fixedVal (ops.baseTag b) [] [K.wire b]) := by
  intro o i vo vi
  have hi : i = [] := by cases vi; rfl
  subst hi
  have h := ops.hold_sends hb o [] vo (by rw [ops.base_src s b hb]; exact List.Forall₂.nil)
  rw [ops.base_fixed s b hb o [] vo List.Forall₂.nil, ← h]
  refine sumOver_congr _ _ fun m vm => ?_
  rw [ops.base_fixed s b hb m [] vm List.Forall₂.nil]

end KitFormOps

end SymPlGH.Paper.Section14Record
