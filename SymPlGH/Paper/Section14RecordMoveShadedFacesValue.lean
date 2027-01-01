module

public import SymPlGH.Paper.Section14RecordMoveShadedCounts
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The value of the merged content of a shaded bigon (proof of Lemma 14.23)

The content of the merged face of a shaded bigon is written as eight nodes (`mergedNodes`): the content `c₁` of the
first face rotated, wrapped in the cup of the string of the trees of the left side and rotated past it; the content
`c₂` of the second face rotated, wrapped in the cup of the string of `I` and rotated past it; the second juxtaposed
with the first, and rotated to the reading. At an index list `A₂ J P_y L_y A₁ I L_x P_x B₂` cut as the reading of the
merged face (`mergedNodes_value`) the last node reads `c₂` at `B₂ A₂ J` rotated back, `c₁` at `A₁ I` rotated back,
and the two cups: `P_x` against `P_y` and `L_y` against `L_x`.

* `nodeValue_of_getElem?`: the value of a node from its operation.
* `wrapNodes_value`: a content wrapped in a cup (or in nothing) and rotated past it.
* `mergedNodes_value`: the value of the last node of the merged content.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The value of a node from its operation.** -/
theorem nodeValue_of_getElem? (K : RecordKit) (r : Record) {i : ℕ} {e : ENode} (h : r.exprs[i]? = some e) :
    nodeValue K r i = e.value K r.program fun j => if j < i then nodeValue K r j else NVal.unit := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [nodeValue_eq K r i hi, he]

/-- The value of a rotation node. -/
theorem nodeValue_rotate_of {K : RecordKit} {r : Record} {i a k : ℕ} (h : r.exprs[i]? = some (.rotate a k))
    (ha : a < i) : nodeValue K r i = NVal.rotateOut k (nodeValue K r a) := by
  rw [nodeValue_of_getElem? K r h]
  simp only [ENode.value, if_pos ha]

/-- The value of a placed cup. -/
theorem nodeValue_placeCup_of {K : RecordKit} {r : Record} {i p a n : ℕ}
    (h : r.exprs[i]? = some (.placeCup p a n)) (ha : a < i) :
    nodeValue K r i = NVal.insertOut n (NVal.cupOf (r.program.word p)) (nodeValue K r a) := by
  rw [nodeValue_of_getElem? K r h]
  simp only [ENode.value, if_pos ha]

/-- The value of a juxtaposition. -/
theorem nodeValue_juxt_of {K : RecordKit} {r : Record} {i a b : ℕ} (h : r.exprs[i]? = some (.juxt a b))
    (ha : a < i) (hb : b < i) : nodeValue K r i = (nodeValue K r a).tensor (nodeValue K r b) := by
  rw [nodeValue_of_getElem? K r h]
  simp only [ENode.value, if_pos ha, if_pos hb]

/-- The value of a closing. -/
theorem nodeValue_close_of {K : RecordKit} {r : Record} {i a j p : ℕ} (h : r.exprs[i]? = some (.close a j p))
    (ha : a < i) : nodeValue K r i = NVal.closeOut K.A.dim j (r.program.word p).length (nodeValue K r a) := by
  rw [nodeValue_of_getElem? K r h]
  simp only [ENode.value, if_pos ha]

theorem rotateOut_tgt_length (k : ℕ) (x : NVal) : (NVal.rotateOut k x).tgt.length = x.tgt.length := by
  simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take]
  omega

theorem rotateOut_f_rot (x : NVal) (k : ℕ) (o : List ℕ) :
    (NVal.rotateOut k x).f o [] = x.f (o.drop (x.tgt.length - k) ++ o.take (x.tgt.length - k)) [] := rfl

/-- **A rotation read at the rotated list**: rotating by `k` letters, at `v ++ u` with `u` of `k` letters, reads the
old value at `u ++ v`. -/
theorem rotateOut_f_append (k : ℕ) (x : NVal) (u v i : List ℕ) (hu : u.length = k)
    (hl : x.tgt.length = u.length + v.length) : (NVal.rotateOut k x).f (v ++ u) i = x.f (u ++ v) i := by
  simp only [NVal.rotateOut]
  rw [show x.tgt.length - k = v.length by omega, List.drop_left, List.take_left]

theorem cupOf_tgt_length (W : Word) : (NVal.cupOf W).tgt.length = 2 * W.length := by
  simp [NVal.cupOf, WordNode.dualWord]; ring

/-- The cup of a word at a list cut into its two halves. -/
theorem cupOf_f_append (W : Word) (u v : List ℕ) (hu : u.length = W.length) :
    (NVal.cupOf W).f (u ++ v) [] = if v = u.reverse then 1 else 0 := by
  simp only [NVal.cupOf, List.drop_left' hu, List.take_left' hu, true_and]

/-- The first node of a wrapping: the cup placed at the front, or a rotation by nothing. -/
def wrapFirst (pO : Option ℕ) (a : ℕ) : ENode :=
  match pO with
  | some p => .placeCup p a 0
  | none => .rotate a 0

/-- The second node of a wrapping: the rotation past the first half of the cup, or by nothing. -/
def wrapSecond (pO : Option ℕ) (i l : ℕ) : ENode :=
  match pO with
  | some _ => .rotate i l
  | none => .rotate i 0

theorem rotateOut_zero_f (x : NVal) (o i : List ℕ) (h : o.length = x.tgt.length) :
    (NVal.rotateOut 0 x).f o i = x.f o i := by
  simp only [NVal.rotateOut, Nat.sub_zero]
  rw [List.drop_of_length_le (by omega), List.take_of_length_le (by omega), List.nil_append]

/-- **A content wrapped in a cup and rotated past it**: the nodes at `i` and `i + 1` place the cup of the node `p` at
the front of the node `a` and rotate it past the first half of the cup (or, without a cup, rotate twice by nothing).
At `Pd ++ X ++ Pw` the last reads the cup, `Pd` the reverse of `Pw`, times the value of `a` at `X`. -/
theorem wrapNodes_value {K : RecordKit} {r : Record} {i a : ℕ} (ha : a < i) (pO : Option ℕ) (l : ℕ)
    (h₁ : r.exprs[i]? = some (wrapFirst pO a)) (h₂ : r.exprs[i + 1]? = some (wrapSecond pO i l))
    (hl : ∀ p, pO = some p → (r.program.word p).length = l) (Pd X Pw : List ℕ)
    (hPd : Pd.length = (accWordS r.program pO).length) (hPw : Pw.length = (accWordS r.program pO).length)
    (hX : X.length = (nodeValue K r a).tgt.length) :
    (nodeValue K r (i + 1)).f (Pd ++ X ++ Pw) [] =
        (if Pd = Pw.reverse then 1 else 0) * (nodeValue K r a).f X [] ∧
      (nodeValue K r (i + 1)).tgt.length = 2 * (accWordS r.program pO).length + (nodeValue K r a).tgt.length := by
  cases pO with
  | none =>
    have e0 : Pd = [] := List.length_eq_zero_iff.mp (by simpa [accWordS] using hPd)
    have e1 : Pw = [] := List.length_eq_zero_iff.mp (by simpa [accWordS] using hPw)
    subst e0 e1
    rw [nodeValue_rotate_of h₂ (by omega), nodeValue_rotate_of h₁ ha]
    refine ⟨?_, ?_⟩
    · simp only [List.nil_append, List.append_nil, List.reverse_nil, if_true, one_mul]
      rw [rotateOut_zero_f _ _ _ (by rw [rotateOut_tgt_length]; exact hX), rotateOut_zero_f _ _ _ hX]
    · rw [rotateOut_tgt_length, rotateOut_tgt_length]; simp [accWordS]
  | some p =>
    have hw : (accWordS r.program (some p)) = r.program.word p := rfl
    rw [hw] at hPd hPw ⊢
    have hl' := hl p rfl
    rw [nodeValue_rotate_of h₂ (by omega), nodeValue_placeCup_of h₁ ha]
    have ht : (NVal.insertOut 0 (NVal.cupOf (r.program.word p)) (nodeValue K r a)).tgt.length =
        2 * (r.program.word p).length + (nodeValue K r a).tgt.length := by
      simp only [NVal.insertOut, List.length_append, List.take_zero, List.drop_zero, List.length_nil,
        cupOf_tgt_length]
      omega
    refine ⟨?_, ?_⟩
    · rw [show Pd ++ X ++ Pw = (Pd ++ X) ++ Pw from rfl,
        rotateOut_f_append l _ Pw (Pd ++ X) [] (by omega) (by rw [ht]; simp; omega)]
      simp only [NVal.insertOut, List.drop_zero, List.take_zero, List.nil_append, Nat.zero_add,
        cupOf_tgt_length]
      have e1 : (Pw ++ (Pd ++ X)).take (2 * (r.program.word p).length) = Pw ++ Pd := by
        rw [show Pw ++ (Pd ++ X) = (Pw ++ Pd) ++ X by simp]
        exact List.take_left' (by simp; omega)
      have e2 : (Pw ++ (Pd ++ X)).drop (2 * (r.program.word p).length) = X := by
        rw [show Pw ++ (Pd ++ X) = (Pw ++ Pd) ++ X by simp]
        exact List.drop_left' (by simp; omega)
      rw [e1, e2, cupOf_f_append _ _ _ hPw]
    · rw [rotateOut_tgt_length, ht]

theorem getElem?_mergedNodes_offset {pre post : List ENode} {n : ℕ} (hn : pre.length = n) (M : List ENode)
    (hM : M.length = 8) (k : ℕ) (hk : k < 8) : (pre ++ M ++ post)[n + k]? = M[k]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), show n + k - pre.length = k by omega,
    List.getElem?_append_left (by omega)]

/-- **The value of the merged content**: when the nodes from `n` are `mergedNodes`, the last of them reads, at an index
list `A₂ J P_y L_y A₁ I L_x P_x B₂` cut as the reading of the merged face, the content `c₂` at `B₂ A₂ J` rotated back
by `k₂` letters, the content `c₁` at `A₁ I` rotated back by `k₁` letters, the cup joining `P_x` to `P_y` and the cup
joining `L_y` to `L_x`. -/
theorem mergedNodes_value (K : RecordKit) (r : Record) {pre post : List ENode} {n c₁ k₁ c₂ k₂ : ℕ}
    {pL pI : Option ℕ} {lL lI m : ℕ} (hex : r.exprs = pre ++ mergedNodes n c₁ k₁ c₂ k₂ pL pI lL lI m ++ post)
    (hn : pre.length = n) (hc₁ : c₁ < n) (hc₂ : c₂ < n)
    (hlL : ∀ p, pL = some p → (r.program.word p).length = lL)
    (hlI : ∀ p, pI = some p → (r.program.word p).length = lI)
    (A₂ J PY LY A₁ I LX PX B₂ : List ℕ)
    (hPY : PY.length = (accWordS r.program pI).length) (hPX : PX.length = (accWordS r.program pI).length)
    (hLY : LY.length = (accWordS r.program pL).length) (hLX : LX.length = (accWordS r.program pL).length)
    (h₂ : B₂.length + A₂.length + J.length = (nodeValue K r c₂).tgt.length)
    (h₁ : A₁.length + I.length = (nodeValue K r c₁).tgt.length)
    (hm : m = (accWordS r.program pI).length + B₂.length) :
    (nodeValue K r (n + 7)).f (A₂ ++ J ++ PY ++ LY ++ A₁ ++ I ++ LX ++ PX ++ B₂) [] =
      (nodeValue K r c₂).f ((B₂ ++ A₂ ++ J).drop ((nodeValue K r c₂).tgt.length - k₂) ++
          (B₂ ++ A₂ ++ J).take ((nodeValue K r c₂).tgt.length - k₂)) [] *
        (nodeValue K r c₁).f ((A₁ ++ I).drop ((nodeValue K r c₁).tgt.length - k₁) ++
          (A₁ ++ I).take ((nodeValue K r c₁).tgt.length - k₁)) [] *
        ((if PX = PY.reverse then 1 else 0) * (if LY = LX.reverse then 1 else 0)) ∧
    (nodeValue K r (n + 7)).tgt.length = (A₂ ++ J ++ PY ++ LY ++ A₁ ++ I ++ LX ++ PX ++ B₂).length := by
  have hM := mergedNodes_length n c₁ k₁ c₂ k₂ pL pI lL lI m
  have g : ∀ k, k < 8 → r.exprs[n + k]? = (mergedNodes n c₁ k₁ c₂ k₂ pL pI lL lI m)[k]? := fun k hk => by
    rw [hex]; exact getElem?_mergedNodes_offset hn _ hM k hk
  have g0 : r.exprs[n]? = some (.rotate c₁ k₁) := by
    have := g 0 (by omega); rw [Nat.add_zero] at this; rw [this]; cases pL <;> cases pI <;> rfl
  have g1 : r.exprs[n + 1]? = some (wrapFirst pL n) := by
    rw [g 1 (by omega)]; cases pL <;> cases pI <;> rfl
  have g2 : r.exprs[n + 1 + 1]? = some (wrapSecond pL (n + 1) lL) := by
    rw [g 2 (by omega)]; cases pL <;> cases pI <;> rfl
  have g3 : r.exprs[n + 3]? = some (.rotate c₂ k₂) := by
    rw [g 3 (by omega)]; cases pL <;> cases pI <;> rfl
  have g4 : r.exprs[n + 4]? = some (wrapFirst pI (n + 3)) := by
    rw [g 4 (by omega)]; cases pL <;> cases pI <;> rfl
  have g5 : r.exprs[n + 4 + 1]? = some (wrapSecond pI (n + 4) lI) := by
    rw [g 5 (by omega)]; cases pL <;> cases pI <;> rfl
  have g6 : r.exprs[n + 6]? = some (.juxt (n + 5) (n + 2)) := by
    rw [g 6 (by omega)]; cases pL <;> cases pI <;> rfl
  have g7 : r.exprs[n + 7]? = some (.rotate (n + 6) m) := by
    rw [g 7 (by omega)]; cases pL <;> cases pI <;> rfl
  have v0 := nodeValue_rotate_of (K := K) g0 (by omega)
  have t0 : (nodeValue K r n).tgt.length = (nodeValue K r c₁).tgt.length := by rw [v0, rotateOut_tgt_length]
  have w₁ := wrapNodes_value (K := K) (i := n + 1) (a := n) (by omega) pL lL g1 g2 hlL LY (A₁ ++ I) LX hLY hLX
    (by rw [t0]; simp; omega)
  have v3 := nodeValue_rotate_of (K := K) g3 (by omega)
  have t3 : (nodeValue K r (n + 3)).tgt.length = (nodeValue K r c₂).tgt.length := by
    rw [v3, rotateOut_tgt_length]
  have w₂ := wrapNodes_value (K := K) (i := n + 4) (a := n + 3) (by omega) pI lI g4 g5 hlI PX (B₂ ++ A₂ ++ J) PY
    hPX hPY (by rw [t3]; simp; omega)
  have v6 := nodeValue_juxt_of (K := K) g6 (by omega) (by omega)
  have v7 := nodeValue_rotate_of (K := K) g7 (by omega)
  have t5 : (nodeValue K r (n + 5)).tgt.length = PX.length + (B₂ ++ A₂ ++ J).length + PY.length := by
    rw [w₂.2, t3]; simp; omega
  have t2 : (nodeValue K r (n + 2)).tgt.length = LY.length + (A₁ ++ I).length + LX.length := by
    rw [w₁.2, t0]; simp; omega
  have w₁' := w₁.1
  have w₂' := w₂.1
  have e7 : A₂ ++ J ++ PY ++ LY ++ A₁ ++ I ++ LX ++ PX ++ B₂ =
      (A₂ ++ J ++ PY ++ LY ++ A₁ ++ I ++ LX) ++ (PX ++ B₂) := by simp
  have t6 : (nodeValue K r (n + 6)).tgt.length = (PX ++ B₂).length + (A₂ ++ J ++ PY ++ LY ++ A₁ ++ I ++ LX).length := by
    rw [v6]; simp only [NVal.tensor, List.length_append] at t5 t2 ⊢; omega
  refine ⟨?_, by rw [v7, rotateOut_tgt_length, t6]; simp; omega⟩
  rw [v7, e7, rotateOut_f_append m _ (PX ++ B₂) _ [] (by simp; omega) t6, v6]
  simp only [NVal.tensor, List.take_nil, List.drop_nil]
  have e6 : PX ++ B₂ ++ (A₂ ++ J ++ PY ++ LY ++ A₁ ++ I ++ LX) =
      (PX ++ (B₂ ++ A₂ ++ J) ++ PY) ++ (LY ++ (A₁ ++ I) ++ LX) := by simp
  rw [e6, List.take_left' (by rw [t5]; simp; omega), List.drop_left' (by rw [t5]; simp; omega), w₂', w₁', v3, v0,
    rotateOut_f_rot, rotateOut_f_rot]
  ring

end SymPlGH.Paper.Section14Record
