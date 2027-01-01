module

public import SymPlGH.Paper.Section14WrapCrossGateWord

/-!
# The colour passing a whole string from its left carries its slots and factors (Lemma 14.51)

In the proof of Lemma 14.51 the crossings of the letters with the colour wires are unitary and respect the numbered
parts number by number. At a crossing wrap by a string `Y` of several letters the colour passes the whole string from
its left by the bent crossing `crossPinvXW rc E rk` (`[c] ++ Y → Y ++ [c₁]`): the read cup `rc` of `Y` beside the
identities of the colour and of `Y`, the crossing `E` of the colour with `Y^∨` from the right beside the identities of
`Y`, and the read cap `rk` of `Y` after the identities of `Y` and of the colour. When the read cup factors at the slots
`p` of `Y` and `q` of `Y^∨`, the crossing carries the slots `q` of `Y^∨` and has a right inverse, and the read cap absorbs
the readers at these slots and has a right inverse, the bent crossing carries the readers of `Y` at `p` from its input to
its output and these readers factor through it (`crossXFac_crossPinvXW`).

* `crossXFac_comp_castSource`, `crossXFac_castSource`: composites and casts of the source;
* `crossPinvXW`: the bent crossing of a whole string;
* `crossXFac_crossPinvXW`: **the bent crossing of a whole string carries its slots and factors**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **The colour passing a whole string `Y` from its left** `[c] ++ Y → Y ++ [c₁]`: the read cup of `Y` beside the
identities of the colour and of `Y`, the crossing `E` of the colour with `Y^∨` from the right beside the identities of
`Y`, and the read cap of `Y` after the identities of `Y` and of the colour. -/
def crossPinvXW {Y Yd : List (Fin n)} {c c₁ : Fin n} (rc : OExpr S [] (Y ++ Yd)) (E : OExpr S (Yd ++ [c]) ([c₁] ++ Yd))
    (rk : OExpr S (Yd ++ Y) []) : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ [])) :=
  Expr.comp (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id Y)))
    (castSource (by simp : Y ++ ((Yd ++ [c]) ++ Y) = (Y ++ Yd) ++ ([c] ++ Y))
      (Expr.comp (Expr.tensor (Expr.id Y) (Expr.tensor E (Expr.id Y)))
        (castSource (by simp : Y ++ ([c₁] ++ (Yd ++ Y)) = Y ++ (([c₁] ++ Yd) ++ Y))
          (Expr.tensor (Expr.id Y) (Expr.tensor (Expr.id [c₁]) rk)))))

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Bent

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A cast of the source keeps carrying the readers and factoring**, at heterogeneously equal labels, the readers
of the input agreeing. -/
theorem crossXFac_castSource {u u' v : List (Fin R.letters)} (h : u = u') {p p' q : ℕ → Option ℕ}
    {e : OExpr R.signature u v} (ℓ : Expr.Labels R.Perms R.readerCount (castSource h e))
    (hp : ∀ k < u.length, p k = p' k)
    (he : ∀ ℓe, HEq ℓe ℓ → R.ConsistentNode laws e ℓe → CrossXFac laws p q e ℓe)
    (hc : R.ConsistentNode laws (castSource h e) ℓ) : CrossXFac laws p' q (castSource h e) ℓ := by
  subst h
  exact crossXFac_congr hp (fun _ _ => rfl) (he ℓ HEq.rfl hc)

/-- **A composite with a cast of the source of its second arm**, the readers of the middle word agreeing. -/
theorem crossXFac_comp_castSource {u v v' w : List (Fin R.letters)} {p m m' q : ℕ → Option ℕ}
    {f : OExpr R.signature u v} (h : v' = v) {g : OExpr R.signature v' w}
    {ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f (castSource h g))}
    (hc : R.ConsistentNode laws (Expr.comp f (castSource h g)) ℓ) (hf : CrossXFac laws p m f ℓ.2.1)
    (hm : ∀ k < v'.length, m' k = m k)
    (hg : ∀ ℓg, HEq ℓg ℓ.2.2 → R.ConsistentNode laws g ℓg → CrossXFac laws m' q g ℓg) :
    CrossXFac laws p q (Expr.comp f (castSource h g)) ℓ :=
  crossXFac_comp hc hf (crossXFac_castSource h ℓ.2.2 hm hg hc.2.1)

variable (laws)

/-- The value of a tensor product of two identities is `1`. -/
theorem unitOf_tensor_id_id_one (w w' : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')) ℓ) :
    R.unitOf laws (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')) ℓ = 1 :=
  unitOf_id_id_eq_one w w' ℓ hc

/-- The top label of a tensor product of two identities is `1`. -/
theorem topLabel_tensor_id_id (w w' : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')) ℓ) :
    R.topLabel (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')) ℓ = 1 := by
  show ℓ.1 = 1
  rw [hc.2.2]
  show ℓ.2.1 * ℓ.2.2 = 1
  rw [hc.1, hc.2.1, one_mul]

/-- **The read cup beside the identities of the colour and of the string** (the first layer of the bent crossing of a
whole string): it carries the readers of the input string at `p` to the last string of its output and factors, the
read cup factoring at the slots `p` of the string and `q` of its dual. -/
theorem crossXFac_bentW1 {Y Yd : List (Fin R.letters)} {c : Fin R.letters} (rc : OExpr R.signature [] (Y ++ Yd))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id Y))))
    (hc : R.ConsistentNode laws (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id Y))) ℓ) (p q : ℕ → Option ℕ)
    (hF : CrossFac (R.selAtO laws (Y ++ Yd) (R.appendPosO Y p q)) (R.unitOf laws rc ℓ.2.1)) :
    CrossXFac laws (R.appendPosO [] (fun _ => none) (R.appendPosO [c] (fun _ => none) p))
      (R.appendPosO (Y ++ Yd) (R.appendPosO Y p q) (R.appendPosO [c] (fun _ => none) p))
      (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id Y))) ℓ := by
  classical
  have hg1 := unitOf_tensor_id_id_one laws [c] Y ℓ.2.2 hc.2.1
  have hsqg : R.unitOf laws (Expr.tensor (Expr.id [c]) (Expr.id Y)) ℓ.2.2 *
      R.selAtO laws ([c] ++ Y) (R.appendPosO [c] (fun _ => none) p) =
      R.selAtO laws ([c] ++ Y) (R.appendPosO [c] (fun _ => none) p) *
        R.unitOf laws (Expr.tensor (Expr.id [c]) (Expr.id Y)) ℓ.2.2 := by
    rw [hg1, Matrix.one_mul, Matrix.mul_one]
  have hsq := R.unitOf_tensor_square laws rc _ ℓ hc (topLabel_tensor_id_id laws [c] Y ℓ.2.2 hc.2.1)
    (R.unitOf_none_square laws rc ℓ.2.1) hsqg
  refine ⟨?_, crossFac_tensor_one_right_reads laws rc _ ℓ hc hg1 _ _ hF⟩
  rw [Matrix.mul_assoc, hsq, ← Matrix.mul_assoc, R.selAtO_absorb laws _ _ _ (fun k _ => ?_)]
  unfold RecordDatum.appendPosO
  split_ifs <;> simp

/-- **The crossing beside the identities of the string** (the middle layer of the bent crossing of a whole string):
it carries the readers of the dual string at `q` past the colour and has a right inverse. -/
theorem crossXFac_bentW2 {Y Yd : List (Fin R.letters)} {c c₁ : Fin R.letters} (E : OExpr R.signature (Yd ++ [c]) ([c₁] ++ Yd))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id Y) (Expr.tensor E (Expr.id Y))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id Y) (Expr.tensor E (Expr.id Y))) ℓ) (p q : ℕ → Option ℕ)
    (htop : R.topLabel E ℓ.2.2.2.1 = 1)
    (hsq : R.unitOf laws E ℓ.2.2.2.1 * R.selAtO laws (Yd ++ [c]) (R.appendPosO Yd q (fun _ => none)) =
      R.selAtO laws ([c₁] ++ Yd) (R.appendPosO [c₁] (fun _ => none) q) * R.unitOf laws E ℓ.2.2.2.1)
    (hW : ∃ (W : Matrix (R.Reg × WordIdx R.letterDim (Yd ++ [c])) (R.Reg × WordIdx R.letterDim ([c₁] ++ Yd)) L.K), R.unitOf laws E ℓ.2.2.2.1 * W = 1) :
    CrossXFac laws (R.appendPosO Y p (R.appendPosO (Yd ++ [c]) (R.appendPosO Yd q (fun _ => none)) p))
      (R.appendPosO Y p (R.appendPosO ([c₁] ++ Yd) (R.appendPosO [c₁] (fun _ => none) q) p))
      (Expr.tensor (Expr.id Y) (Expr.tensor E (Expr.id Y))) ℓ := by
  classical
  have hcI := hc.2.1
  have hsqI := R.unitOf_tensor_square laws E (Expr.id Y) ℓ.2.2 hcI hcI.2.1 hsq
    (R.unitOf_id_square laws Y _ hcI.2.1 p)
  have htI : R.topLabel (Expr.tensor E (Expr.id Y)) ℓ.2.2 = 1 := by
    show ℓ.2.2.1 = 1
    rw [hcI.2.2, htop, one_mul]
    exact hcI.2.1
  have hsqA := R.unitOf_tensor_square laws (Expr.id Y) _ ℓ hc htI (R.unitOf_id_square laws Y _ hc.1 p) hsqI
  obtain ⟨W, hW⟩ := hW
  obtain ⟨WI, hWI⟩ := R.unitOf_tensor_rightInv laws E (Expr.id Y) ℓ.2.2 hcI W 1 hW
    (by rw [R.unitOf_id laws Y _ hcI.2.1, Matrix.one_mul])
  obtain ⟨WA, hWA⟩ := R.unitOf_tensor_rightInv laws (Expr.id Y) _ ℓ hc 1 WI
    (by rw [R.unitOf_id laws Y _ hc.1, Matrix.one_mul]) hWI
  exact crossXFac_of_square hsqA ⟨WA, hWA⟩

/-- **The read cap after the identities of the string and of the colour** (the last layer of the bent crossing of a
whole string): the read cap absorbing the readers at its slots and having a right inverse, it carries the readers of
the string at `p` and has a right inverse. -/
theorem crossXFac_bentW3 {Y Yd : List (Fin R.letters)} {c₁ : Fin R.letters} (rk : OExpr R.signature (Yd ++ Y) [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id Y) (Expr.tensor (Expr.id [c₁]) rk)))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id Y) (Expr.tensor (Expr.id [c₁]) rk)) ℓ) (p q : ℕ → Option ℕ)
    (htop : R.topLabel rk ℓ.2.2.2.2 = 1)
    (hab : R.unitOf laws rk ℓ.2.2.2.2 * R.selAtO laws (Yd ++ Y) (R.appendPosO Yd q p) = R.unitOf laws rk ℓ.2.2.2.2)
    (hW : ∃ (W : Matrix (R.Reg × WordIdx R.letterDim (Yd ++ Y)) (R.Reg × WordIdx R.letterDim []) L.K), R.unitOf laws rk ℓ.2.2.2.2 * W = 1) :
    CrossXFac laws (R.appendPosO Y p (R.appendPosO [c₁] (fun _ => none) (R.appendPosO Yd q p)))
      (R.appendPosO Y p (R.appendPosO [c₁] (fun _ => none) (fun _ => none)))
      (Expr.tensor (Expr.id Y) (Expr.tensor (Expr.id [c₁]) rk)) ℓ := by
  classical
  have hcI := hc.2.1
  have hsqk : R.unitOf laws rk ℓ.2.2.2.2 * R.selAtO laws (Yd ++ Y) (R.appendPosO Yd q p) =
      R.selAtO laws [] (fun _ => none) * R.unitOf laws rk ℓ.2.2.2.2 := by
    rw [hab]
    simp [RecordDatum.selAtO]
  have hsqI := R.unitOf_tensor_square laws (Expr.id [c₁]) rk ℓ.2.2 hcI htop
    (R.unitOf_id_square laws [c₁] _ hcI.1 (fun _ => none)) hsqk
  have htI : R.topLabel (Expr.tensor (Expr.id [c₁]) rk) ℓ.2.2 = 1 := by
    show ℓ.2.2.1 = 1
    rw [hcI.2.2, htop, mul_one]
    exact hcI.1
  have hsqA := R.unitOf_tensor_square laws (Expr.id Y) _ ℓ hc htI (R.unitOf_id_square laws Y _ hc.1 p) hsqI
  obtain ⟨W, hW⟩ := hW
  obtain ⟨WI, hWI⟩ := R.unitOf_tensor_rightInv laws (Expr.id [c₁]) rk ℓ.2.2 hcI 1 W
    (by rw [R.unitOf_id laws [c₁] _ hcI.1, Matrix.one_mul]) hW
  obtain ⟨WA, hWA⟩ := R.unitOf_tensor_rightInv laws (Expr.id Y) _ ℓ hc 1 WI
    (by rw [R.unitOf_id laws Y _ hc.1, Matrix.one_mul]) hWI
  exact crossXFac_of_square hsqA ⟨WA, hWA⟩

set_option maxHeartbeats 1600000 in
/-- **The bent crossing of a whole string carries its slots and factors** (Lemma 14.51): when the read cup factors at
the slots `p` of the string and `q` of its dual, the crossing (of top label `1`) carries the slots `q` of the dual
string past the colour and has a right inverse, and the read cap (of top label `1`) absorbs the readers at the slots `q`
and `p` and has a right inverse, the bent crossing carries the readers of the string at `p` from its input to its output
and these readers factor through it. -/
theorem crossXFac_crossPinvXW {Y Yd : List (Fin R.letters)} {c c₁ : Fin R.letters}
    (rc : OExpr R.signature [] (Y ++ Yd)) (E : OExpr R.signature (Yd ++ [c]) ([c₁] ++ Yd))
    (rk : OExpr R.signature (Yd ++ Y) []) (ℓ : Expr.Labels R.Perms R.readerCount (crossPinvXW rc E rk))
    (hc : R.ConsistentNode laws (crossPinvXW rc E rk) ℓ) (p q : ℕ → Option ℕ)
    (hF : CrossFac (R.selAtO laws (Y ++ Yd) (R.appendPosO Y p q)) (R.unitOf laws rc ℓ.2.1.2.1))
    (hE : ∀ ℓE, R.ConsistentNode laws E ℓE → R.topLabel E ℓE = 1 ∧
      R.unitOf laws E ℓE * R.selAtO laws (Yd ++ [c]) (R.appendPosO Yd q (fun _ => none)) =
        R.selAtO laws ([c₁] ++ Yd) (R.appendPosO [c₁] (fun _ => none) q) * R.unitOf laws E ℓE ∧
      ∃ (W : Matrix (R.Reg × WordIdx R.letterDim (Yd ++ [c])) (R.Reg × WordIdx R.letterDim ([c₁] ++ Yd)) L.K), R.unitOf laws E ℓE * W = 1)
    (hk : ∀ ℓk, R.ConsistentNode laws rk ℓk → R.topLabel rk ℓk = 1 ∧
      R.unitOf laws rk ℓk * R.selAtO laws (Yd ++ Y) (R.appendPosO Yd q p) = R.unitOf laws rk ℓk ∧
      ∃ (W : Matrix (R.Reg × WordIdx R.letterDim (Yd ++ Y)) (R.Reg × WordIdx R.letterDim []) L.K), R.unitOf laws rk ℓk * W = 1) :
    CrossXFac laws (R.appendPosO [] (fun _ => none) (R.appendPosO [c] (fun _ => none) p))
      (R.appendPosO Y p (R.appendPosO [c₁] (fun _ => none) (fun _ => none))) (crossPinvXW rc E rk) ℓ := by
  classical
  unfold crossPinvXW at ℓ hc ⊢
  refine crossXFac_comp_castSource (m' := R.appendPosO Y p (R.appendPosO (Yd ++ [c]) (R.appendPosO Yd q (fun _ => none)) p))
    _ hc (crossXFac_bentW1 laws rc ℓ.2.1 hc.1 p q hF) ?_ ?_
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    unfold RecordDatum.appendPosO
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  intro ℓg _ hcg
  refine crossXFac_comp_castSource (m' := R.appendPosO Y p (R.appendPosO [c₁] (fun _ => none) (R.appendPosO Yd q p)))
    _ hcg (crossXFac_bentW2 laws E ℓg.2.1 hcg.1 p q
    (hE _ hcg.1.2.1.1).1 (hE _ hcg.1.2.1.1).2.1 (hE _ hcg.1.2.1.1).2.2) ?_ ?_
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    unfold RecordDatum.appendPosO
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  intro ℓk _ hck
  exact crossXFac_bentW3 laws rk ℓk hck p q (hk _ hck.2.1.2.1).1 (hk _ hck.2.1.2.1).2.1 (hk _ hck.2.1.2.1).2.2

end Bent

end SymPlGH.Paper.StepsDiscs
