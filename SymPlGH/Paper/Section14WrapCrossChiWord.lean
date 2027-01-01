module

public import SymPlGH.Paper.Section14WrapCrossBentWord
public import SymPlGH.Paper.Section14WrapCrossGateWordTyped

/-!
# The crossings of the colour wires with a whole string carry its slots and factor (Lemma 14.51)

At a crossing wrap by a string `Y` of several letters the crossings `χ` of the colour wires of the port with `Y` are
composites of the colour passing `Y` from its left (`crossRightXW`, around the bent crossing of the whole string) and of
the dual colour passing it (a map `XD`), beside identities of the colour wires: for a string crossing the branch the
loop, the branch and the dual colour pass it (`chiGXW`), for a side of a rotation the colour and the dual colour pass it
(`sideChiGXW`), and the crossings of a wrap of a rotation are those of its two sides (`rotChiGW`). When each colour
passing the string carries the readers of the string at the slots `p` from its input to its output and factors, so do
the crossings (`crossXFac_chiGXW`, `crossXFac_sideChiGXW`, `crossXFac_rotChiGW`).

* `colPos`, `strPos`: the slots of the string after `k` colour wires, and of the string before the colour wires;
* `crossRightXW`, `chiGXW`, `sideChiGXW`, `rotChiGW`: the crossings of the colour wires with a whole string;
* `crossXFac_crossRightXW`, `crossXFac_idW`, `crossXFac_chiGXW`, `crossXFac_sideChiGXW`, `crossXFac_rotChiGW`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

/-- **The slots of a string after `k` colour wires**: nothing on the colour wires, the string at `p`. -/
def colPos (k : ℕ) (p : ℕ → Option ℕ) (i : ℕ) : Option ℕ := if i < k then none else p (i - k)

/-- **The slots of a string of `m` letters before the colour wires**: the string at `p`, nothing on the colour
wires. -/
def strPos (m : ℕ) (p : ℕ → Option ℕ) (i : ℕ) : Option ℕ := if i < m then p i else none

variable {n : ℕ} {S : CouponSignature n}

/-- **The colour passing a whole string from its left** `[c] ++ Y → Y ++ [c₁]`: the bent crossing beside the empty
identity, then the identities of `Y` and of the colour. -/
def crossRightXW {Y : List (Fin n)} {c c₁ : Fin n} (pinv : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ []))) :
    OExpr S (([] ++ ([c] ++ Y)) ++ []) (Y ++ [c₁]) :=
  Expr.comp (Expr.tensor pinv (Expr.id []))
    (castSource (by simp : Y ++ [c₁] = (Y ++ ([c₁] ++ [])) ++ []) (Expr.tensor (Expr.id Y) (Expr.id [c₁])))

/-- **The crossings of a whole string crossing the branch** `[c'₀, c₀, c₀] ++ Y → Y ++ [c'₁, c₁, c₁]`: the loop passes
the string, then the branch, then the dual colour. -/
def chiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n} (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) :
    OExpr S (([c'₀] ++ [c₀]) ++ (([] ++ ([c₀] ++ Y)) ++ [])) (([] ++ (Y ++ [c'₁])) ++ ([c₁] ++ [c₁])) :=
  Expr.comp (Expr.tensor (Expr.tensor (Expr.id [c'₀]) (Expr.id [c₀])) XR)
    (castSource h₁
      (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor XR (Expr.id [c₁])))
        (castSource h₂ (Expr.tensor XD (Expr.tensor (Expr.id [c₁]) (Expr.id [c₁]))))))

/-- **The crossings of the colour wires of one side with a whole string** `[c'₀, c₀] ++ Y → Y ++ [c'₁, c₁]`: the colour
passes the string, then the dual colour. -/
def sideChiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n} (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) :
    OExpr S ([c'₀] ++ (([] ++ ([c₀] ++ Y)) ++ [])) (([] ++ (Y ++ [c'₁])) ++ [c₁]) :=
  Expr.comp (Expr.tensor (Expr.id [c'₀]) XR) (castSource h (Expr.tensor XD (Expr.id [c₁])))

/-- **The crossings of a wrap of a rotation by a whole string** `CR ++ CL ++ Y → Y ++ CR ++ CL`: the colour wires `CL`
of the left side pass the string (`SL`) beside the colour wires `CR` of the right side, then those of the right side
(`SR`) beside the colour wires of the left side. -/
def rotChiGW {Y CR CL CR' CL' YL : List (Fin n)} (SL : OExpr S CL' (YL ++ CL)) (SR : OExpr S (CR ++ YL) (Y ++ CR'))
    (h : (CR ++ YL) ++ CL = CR ++ (YL ++ CL)) : OExpr S (CR ++ CL') ((Y ++ CR') ++ CL) :=
  Expr.comp (Expr.tensor (Expr.id CR) SL) (castSource h (Expr.tensor SR (Expr.id CL)))

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

section ChiWord

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The identity of a string carries its slots and factors.** -/
theorem crossXFac_idW (Y : List (Fin R.letters)) (p : ℕ → Option ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.id (S := R.signature) Y))
    (hc : R.ConsistentNode laws (Expr.id (S := R.signature) Y) ℓ) : CrossXFac laws p p (Expr.id Y) ℓ :=
  crossXFac_of_square (R.unitOf_id_square laws Y ℓ hc p) ⟨1, by rw [R.unitOf_id laws Y ℓ hc, Matrix.mul_one]⟩

set_option maxHeartbeats 4000000 in
/-- **The colour passing a whole string from its left** (`crossRightXW`): when its bent crossing carries the readers
of the string at `p` and factors, so does it. -/
theorem crossXFac_crossRightXW {Y : List (Fin R.letters)} {c c₁ : Fin R.letters}
    {pinv : OExpr R.signature ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ []))} (p : ℕ → Option ℕ)
    {ℓ : Expr.Labels R.Perms R.readerCount (crossRightXW pinv)} (hc : R.ConsistentNode laws (crossRightXW pinv) ℓ)
    (hP : CrossXFac laws (R.appendPosO [] (fun _ => none) (R.appendPosO [c] (fun _ => none) p))
      (R.appendPosO Y p (R.appendPosO [c₁] (fun _ => none) (fun _ => none))) pinv ℓ.2.1.2.1) :
    CrossXFac laws (colPos 1 p) (strPos Y.length p) (crossRightXW pinv) ℓ := by
  unfold crossRightXW at ℓ hc ⊢
  have h1 := crossXFac_tensor_one_right hc.1 (R.unitOf_id laws [] _ hc.1.2.1) hP
  refine crossXFac_congr (p := R.appendPosO ([] ++ ([c] ++ Y))
      (R.appendPosO [] (fun _ => none) (R.appendPosO [c] (fun _ => none) p)) (fun _ => none))
    (fun k hk => ?_) (fun k _ => rfl) (crossXFac_comp_castSource _ hc h1 (fun k _ => rfl) ?_)
  · simp only [List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add] at hk
    simp only [RecordDatum.appendPosO, colPos, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  intro ℓg _ hcg
  have hv := unitOf_id_id_eq_one Y [c₁] ℓg hcg
  refine crossXFac_of_square ?_ ⟨1, by rw [hv, Matrix.mul_one]⟩
  rw [hv, Matrix.one_mul, Matrix.mul_one]
  refine R.selAtO_congr laws _ _ _ fun k hk => ?_
  simp only [List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add] at hk
  simp only [RecordDatum.appendPosO, strPos, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
  split_ifs <;> first | rfl | (congr 1; omega) | omega

set_option maxHeartbeats 8000000 in
/-- **The crossings of a whole string crossing the branch** (`chiGXW`): when, at the labels of the pieces, the colour
passing the string `XR` (twice) and the dual colour passing it `XD` carry the readers of the string at `p` and factor,
so do the crossings. -/
theorem crossXFac_chiGXW {Y : List (Fin R.letters)} {c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁]))}
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) (p : ℕ → Option ℕ)
    {ℓ : Expr.Labels R.Perms R.readerCount (chiGXW XR XD h₁ h₂)} (hc : R.ConsistentNode laws (chiGXW XR XD h₁ h₂) ℓ)
    (PR : Expr.Labels R.Perms R.readerCount XR → Prop) (PD : Expr.Labels R.Perms R.readerCount XD → Prop)
    (hR : ∀ ℓR, R.ConsistentNode laws XR ℓR → PR ℓR → CrossXFac laws (colPos 1 p) (strPos Y.length p) XR ℓR)
    (hD : ∀ ℓD, R.ConsistentNode laws XD ℓD → PD ℓD → CrossXFac laws (colPos 1 p) (strPos Y.length p) XD ℓD)
    (hP₁ : PR ℓ.2.1.2.2) (hP₂ : PR (castSourceLabInv h₁ _ ℓ.2.2).2.1.2.2.2.1)
    (hP₃ : PD (castSourceLabInv h₂ _ (castSourceLabInv h₁ _ ℓ.2.2).2.2).2.1) :
    CrossXFac laws (colPos 3 p) (strPos Y.length p) (chiGXW XR XD h₁ h₂) ℓ := by
  unfold chiGXW at ℓ hc ⊢
  have h1 := crossXFac_tensor_one_left (w := [c'₀] ++ [c₀]) hc.1 (unitOf_id_id_eq_one [c'₀] [c₀] _ hc.1.1)
    (hR _ hc.1.2.1 hP₁)
  refine crossXFac_congr (p := R.appendPosO ([c'₀] ++ [c₀]) (fun _ => none) (colPos 1 p)) (fun k hk => ?_)
    (fun k _ => rfl) (crossXFac_comp_castSource h₁ hc h1
      (m' := R.appendPosO [c'₀] (fun _ => none) (R.appendPosO (([] ++ ([c₀] ++ Y)) ++ []) (colPos 1 p)
        (fun _ => none))) (fun k hk => ?_) ?_)
  · simp only [colPos, RecordDatum.appendPosO, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  · simp only [List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add] at hk
    simp only [colPos, strPos, RecordDatum.appendPosO, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  intro ℓg hg hcg
  have eg : ℓg = castSourceLabInv h₁ _ ℓ.2.2 := eq_of_heq (hg.trans (castSourceLabInv_heq _ _ _).symm)
  subst eg
  have hR₂' := hR _ hcg.1.2.1.1 hP₂
  have h2 := crossXFac_tensor_one_left (w := [c'₀]) hcg.1 (R.unitOf_id laws [c'₀] _ hcg.1.1)
    (crossXFac_tensor_one_right hcg.1.2.1 (R.unitOf_id laws [c₁] _ hcg.1.2.1.2.1) hR₂')
  refine crossXFac_congr (fun _ _ => rfl) (fun k hk => ?_) (crossXFac_comp_castSource h₂ hcg h2
    (m' := R.appendPosO ([c'₀] ++ (Y ++ [])) (colPos 1 p) (fun _ => none))
    (fun k hk => ?_) (fun ℓh hh hch => by
      have eh : ℓh = castSourceLabInv h₂ _ (castSourceLabInv h₁ _ ℓ.2.2).2.2 :=
        eq_of_heq (hh.trans (castSourceLabInv_heq _ _ _).symm)
      subst eh
      exact crossXFac_tensor_one_right (p := colPos 1 p) hch
        (unitOf_id_id_eq_one [c₁] [c₁] _ hch.2.1) (hD _ hch.1 hP₃)))
  · simp only [List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add] at hk
    simp only [strPos, RecordDatum.appendPosO, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  · simp only [List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add] at hk
    simp only [colPos, strPos, RecordDatum.appendPosO, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega

set_option maxHeartbeats 4000000 in
/-- **The crossings of the colour wires of one side with a whole string** (`sideChiGXW`). -/
theorem crossXFac_sideChiGXW {Y : List (Fin R.letters)} {c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁]))}
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) (p : ℕ → Option ℕ)
    {ℓ : Expr.Labels R.Perms R.readerCount (sideChiGXW XR XD h)} (hc : R.ConsistentNode laws (sideChiGXW XR XD h) ℓ)
    (hR : CrossXFac laws (colPos 1 p) (strPos Y.length p) XR ℓ.2.1.2.2)
    (hD : R.ConsistentNode laws XD (castSourceLabInv h _ ℓ.2.2).2.1 →
      CrossXFac laws (colPos 1 p) (strPos Y.length p) XD (castSourceLabInv h _ ℓ.2.2).2.1) :
    CrossXFac laws (colPos 2 p) (strPos Y.length p) (sideChiGXW XR XD h) ℓ := by
  unfold sideChiGXW at ℓ hc ⊢
  have h1 := crossXFac_tensor_one_left (w := [c'₀]) hc.1 (R.unitOf_id laws [c'₀] _ hc.1.1) hR
  refine crossXFac_congr (p := R.appendPosO [c'₀] (fun _ => none) (colPos 1 p)) (fun k hk => ?_)
    (fun k hk => ?_) (crossXFac_comp_castSource h hc h1
      (m' := R.appendPosO ([c'₀] ++ (Y ++ [])) (colPos 1 p) (fun _ => none))
      (fun k hk => ?_) (fun ℓh hh hch => by
        have eh : ℓh = castSourceLabInv h _ ℓ.2.2 := eq_of_heq (hh.trans (castSourceLabInv_heq _ _ _).symm)
        subst eh
        exact crossXFac_tensor_one_right (p := colPos 1 p) hch (R.unitOf_id laws [c₁] _ hch.2.1) (hD hch.1)))
  · simp only [colPos, RecordDatum.appendPosO, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  · simp only [List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add] at hk
    simp only [strPos, RecordDatum.appendPosO, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  · simp only [List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add] at hk
    simp only [colPos, strPos, RecordDatum.appendPosO, List.length_append, List.length_singleton, List.length_nil, List.length_cons, Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1; omega) | omega

set_option maxHeartbeats 4000000 in
/-- **The crossings of a wrap of a rotation by a whole string** (`rotChiGW`): when the crossings of each side carry the
readers of the string at `p` (after the colour wires of the side) and factor, so do the crossings of the wrap. -/
theorem crossXFac_rotChiGW {Y CR CL CR' CL' YL : List (Fin R.letters)} {SL : OExpr R.signature CL' (YL ++ CL)}
    {SR : OExpr R.signature (CR ++ YL) (Y ++ CR')} (h : (CR ++ YL) ++ CL = CR ++ (YL ++ CL)) (p : ℕ → Option ℕ)
    (hYL : YL.length = Y.length)
    {ℓ : Expr.Labels R.Perms R.readerCount (rotChiGW SL SR h)} (hc : R.ConsistentNode laws (rotChiGW SL SR h) ℓ)
    (hL : CrossXFac laws (colPos CL.length p) (strPos Y.length p) SL ℓ.2.1.2.2)
    (hR : R.ConsistentNode laws SR (castSourceLabInv h _ ℓ.2.2).2.1 →
      CrossXFac laws (colPos CR.length p) (strPos Y.length p) SR (castSourceLabInv h _ ℓ.2.2).2.1) :
    CrossXFac laws (colPos (CR.length + CL.length) p) (strPos Y.length p) (rotChiGW SL SR h) ℓ := by
  unfold rotChiGW at ℓ hc ⊢
  have h1 := crossXFac_tensor_one_left (w := CR) hc.1 (R.unitOf_id laws CR _ hc.1.1) hL
  refine crossXFac_congr (p := R.appendPosO CR (fun _ => none) (colPos CL.length p)) (fun k hk => ?_)
    (fun k hk => ?_) (crossXFac_comp_castSource h hc h1
      (m' := R.appendPosO (CR ++ YL) (colPos CR.length p) (fun _ => none))
      (fun k hk => ?_) (fun ℓh hh hch => by
        have eh : ℓh = castSourceLabInv h _ ℓ.2.2 := eq_of_heq (hh.trans (castSourceLabInv_heq _ _ _).symm)
        subst eh
        exact crossXFac_tensor_one_right (p := colPos CR.length p) hch (R.unitOf_id laws CL _ hch.2.1) (hR hch.1)))
  · simp only [colPos, RecordDatum.appendPosO]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  · simp only [List.length_append] at hk
    simp only [strPos, RecordDatum.appendPosO, List.length_append]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  · simp only [List.length_append] at hk
    simp only [colPos, strPos, RecordDatum.appendPosO, List.length_append, hYL]
    split_ifs <;> first | rfl | (congr 1; omega) | omega

end ChiWord

end SymPlGH.Paper.StepsDiscs
